import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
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
# A063003: Difference between 3^n and the next larger or equal power of 2.

The programs for A063003, the canonical program `A063003.P12736392218044754336` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063003 has offset 0).

The definition of A063003 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063003.P12736392218044754336

`2^ceil(log2(3^n))-3^n`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063003

/-- `2^ceil(log2(3^n))-3^n` -/
def P12736392218044754336.Spec : Prop :=
  ∀ n, P12736392218044754336.a n = (A063003 n : ℚ)

end A063003

/-! ## A063003.P10300418954068151829

`A063005(A204399(n))`
-/

namespace A063003.P10300418954068151829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063005 (A204399 n).toNat

end

end A063003.P10300418954068151829

namespace A063003

/-- `A063005(A204399(n))` -/
def P10300418954068151829.Spec : Prop :=
  ∀ n, P10300418954068151829.a n = A063003 n

end A063003

/-! ## A063003.P8988351620655662272

`xor(a(n-1)+3^(n-1), 3*a(n-1))` with `a(0)=0`
-/

namespace A063003.P8988351620655662272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (SequenceMachineLib.roundAway ((a (n - 1) : ℚ) + (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (3 * a (n - 1))

end

end A063003.P8988351620655662272

namespace A063003

/-- `xor(a(n-1)+3^(n-1), 3*a(n-1))` -/
def P8988351620655662272.Spec : Prop :=
  ∀ n, P8988351620655662272.a n = A063003 n

end A063003

/-! ## A063003.P17558041840702306717

`A000079(A020914(n))%A000244(n)`
-/

namespace A063003.P17558041840702306717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000079 (A020914 n).toNat) (A000244 n)

end

end A063003.P17558041840702306717

namespace A063003

/-- `A000079(A020914(n))%A000244(n)` -/
def P17558041840702306717.Spec : Prop :=
  ∀ n, P17558041840702306717.a n = A063003 n

end A063003

/-! ## A063003.P9443395976526231968

`A005061(n)%A098232(n)`
-/

namespace A063003.P9443395976526231968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005061 n) (A098232 n)

end

end A063003.P9443395976526231968

namespace A063003

/-- `A005061(n)%A098232(n)` -/
def P9443395976526231968.Spec : Prop :=
  ∀ n, P9443395976526231968.a n = A063003 n

end A063003

/-! ## A063003.P14322336247572329415

`A085350(n)%A098232(n)`
-/

namespace A063003.P14322336247572329415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A085350 n) (A098232 n)

end

end A063003.P14322336247572329415

namespace A063003

/-- `A085350(n)%A098232(n)` -/
def P14322336247572329415.Spec : Prop :=
  ∀ n, P14322336247572329415.a n = A063003 n

end A063003

/-!
# A063004: Difference between 2^n and the next larger or equal power of 3.

The programs for A063004, the canonical program `A063004.P6189448999932225502` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063004 has offset 0).

The definition of A063004 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063004.P6189448999932225502

`3^ceil(log(2^n)/log(3))-2^n`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063004

/-- `3^ceil(log(2^n)/log(3))-2^n` -/
def P6189448999932225502.Spec : Prop :=
  ∀ n, P6189448999932225502.a n = (A063004 n : ℚ)

end A063004

/-! ## A063004.P5614983351372595138

`abs(2^n-A000244(A156301(n)))`
-/

namespace A063004.P5614983351372595138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) - A000244 (A156301 n).toNat|

end

end A063004.P5614983351372595138

namespace A063004

/-- `abs(2^n-A000244(A156301(n)))` -/
def P5614983351372595138.Spec : Prop :=
  ∀ n, P5614983351372595138.a n = A063004 n

end A063004

/-! ## A063004.P16606617678184857474

`A001047(n)%(2^n+2*a(n-1))` with `a(0)=0`
-/

namespace A063004.P16606617678184857474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (A001047 n) ((2 ^ n : ℤ) + 2 * a (n - 1))

end

end A063004.P16606617678184857474

namespace A063004

/-- `A001047(n)%(2^n+2*a(n-1))` -/
def P16606617678184857474.Spec : Prop :=
  ∀ n, P16606617678184857474.a n = A063004 n

end A063004

/-! ## A063004.P4873002708439364034

`(3^n-2^n)%A000244(floor(n/log2(3))+1)`
-/

namespace A063004.P4873002708439364034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((3 ^ n : ℤ) - (2 ^ n : ℤ)) (A000244 (⌊(n : ℝ) / Real.logb 2 (3 : ℝ)⌋ + 1).toNat)

end

end A063004.P4873002708439364034

namespace A063004

/-- `(3^n-2^n)%A000244(floor(n/log2(3))+1)` -/
def P4873002708439364034.Spec : Prop :=
  ∀ n, P4873002708439364034.a n = A063004 n

end A063004

/-! ## A063004.P1435966575607731561

`xor(1, A171960(2^n))`
-/

namespace A063004.P1435966575607731561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A171960 (2 ^ n))

end

end A063004.P1435966575607731561

namespace A063004

/-- `xor(1, A171960(2^n))` -/
def P1435966575607731561.Spec : Prop :=
  ∀ n, P1435966575607731561.a n = A063004 n

end A063004

/-!
# A063005: Difference between 2^n and the next smaller or equal power of 3.

The programs for A063005, the canonical program `A063005.P5081767072072148156` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063005 has offset 0).

The definition of A063005 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A136409, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A063005.P5081767072072148156

`A000079(n)-3^A136409(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A063005

/-- `A000079(n)-3^A136409(n)` -/
def P5081767072072148156.Spec : Prop :=
  ∀ n, P5081767072072148156.a n = (A063005 n : ℚ)

end A063005

/-! ## A063005.P5266322921051951954

`∑[A328334(abs(1-n))]`
-/

namespace A063005.P5266322921051951954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328334 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063005.P5266322921051951954

namespace A063005

/-- `∑[A328334(abs(1-n))]` -/
def P5266322921051951954.Spec : Prop :=
  ∀ n, P5266322921051951954.a n = A063005 n

end A063005

/-! ## A063005.P11397025361726994839

`2^n-3^floor(log(2^n)/log(3))`
-/

namespace A063005.P11397025361726994839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) - (3 : ℚ) ^ (⌊Real.log (2 ^ n : ℝ) / Real.log (3 : ℝ)⌋ : ℤ)

end

end A063005.P11397025361726994839

namespace A063005

/-- `2^n-3^floor(log(2^n)/log(3))` -/
def P11397025361726994839.Spec : Prop :=
  ∀ n, P11397025361726994839.a n = (A063005 n : ℚ)

end A063005

/-! ## A063005.P1245158475672674116

`A365459(2^n)`
-/

namespace A063005.P1245158475672674116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365459 (2 ^ n)

end

end A063005.P1245158475672674116

namespace A063005

/-- `A365459(2^n)` -/
def P1245158475672674116.Spec : Prop :=
  ∀ n, P1245158475672674116.a n = A063005 n

end A063005

/-! ## A063005.P10293271426276544826

`A030102(A264980(n)-1)`
-/

namespace A063005.P10293271426276544826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030102 (A264980 n - 1).toNat

end

end A063005.P10293271426276544826

namespace A063005

/-- `A030102(A264980(n)-1)` -/
def P10293271426276544826.Spec : Prop :=
  ∀ n, P10293271426276544826.a n = A063005 n

end A063005

/-!
# A063006: Coefficients in a 10-adic square root of 1.

The programs for A063006, there is no canonical definition to state claims against.
-/

/-! ## A063006.P11984175967451916945

`A018247(n)+A091663(n)-A091661(n)`
-/

namespace A063006.P11984175967451916945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018247 n + (A091663 n - A091661 n)

end

end A063006.P11984175967451916945

/-! ## A063006.P6104408347249252289

`A018248(n)+A091664(n)-A091661(n)`
-/

namespace A063006.P6104408347249252289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018248 n + (A091664 n - A091661 n)

end

end A063006.P6104408347249252289

/-! ## A063006.P15804484307238448080

`A120817(n)+A120818(n)-A091661(n)`
-/

namespace A063006.P15804484307238448080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120817 n + (A120818 n - A091661 n)

end

end A063006.P15804484307238448080

/-! ## A063006.P12350928056249802942

`A225405(n)+A225408(n)-A091661(n)`
-/

namespace A063006.P12350928056249802942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225405 n + (A225408 n - A091661 n)

end

end A063006.P12350928056249802942

/-! ## A063006.P14087302649573848807

`A290372(n)+A290375(n)-A091661(n)`
-/

namespace A063006.P14087302649573848807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290372 n + (A290375 n - A091661 n)

end

end A063006.P14087302649573848807

/-! ## A063006.P5787673745994020623

`A290373(n)+A290374(n)-A091661(n)`
-/

namespace A063006.P5787673745994020623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290373 n + (A290374 n - A091661 n)

end

end A063006.P5787673745994020623

/-! ## A063006.P356688870764492264

`A216102(n+1)+A216103(n+1)-A091661(n)`
-/

namespace A063006.P356688870764492264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216102 (n + 1) + (A216103 (n + 1) - A091661 n)

end

end A063006.P356688870764492264

/-!
# A063007: T(n,k) = binomial(n,k)*binomial(n+k,k), 0 <= k <= n, triangle read by rows.

The programs for A063007, the canonical program `A063007.P1972805215499155810` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063007 has offset 0).

The definition of A063007 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))*C(row(n)+col(n), col(n))` (program `A063007.P1972805215499155810`, by `A063007.P1972805215499155810.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063007.P1972805215499155810

`C(row(n), col(n))*C(row(n)+col(n), col(n))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063007

/-- `C(row(n), col(n))*C(row(n)+col(n), col(n))` -/
def P1972805215499155810.Spec : Prop :=
  ∀ n, (P1972805215499155810.a n : ℤ) = A063007 n

theorem P1972805215499155810.correct : P1972805215499155810.Spec := by
  intro n
  simp only [A063007]

end A063007

/-! ## A063007.P17586967267358486540

`(row(n)+col(n))!/(col(n)!²*(row(n)-col(n))!)`
-/

namespace A063007.P17586967267358486540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n) : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n) ^ 2 * Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ)

end

end A063007.P17586967267358486540

namespace A063007

/-- `(row(n)+col(n))!/(col(n)!²*(row(n)-col(n))!)` -/
def P17586967267358486540.Spec : Prop :=
  ∀ n, P17586967267358486540.a n = (A063007 n : ℚ)

end A063007

/-! ## A063007.P17713709722297746720

`(1+col(n))*A088617(n)`
-/

namespace A063007.P17713709722297746720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + SequenceMachineLib.triCol n : ℤ) * A088617 n

end

end A063007.P17713709722297746720

namespace A063007

/-- `(1+col(n))*A088617(n)` -/
def P17713709722297746720.Spec : Prop :=
  ∀ n, P17713709722297746720.a n = A063007 n

end A063007

/-! ## A063007.P10822195348689460385

`C(row(n), col(n))*A046899(n)`
-/

namespace A063007.P10822195348689460385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) * A046899 n

end

end A063007.P10822195348689460385

namespace A063007

/-- `C(row(n), col(n))*A046899(n)` -/
def P10822195348689460385.Spec : Prop :=
  ∀ n, P10822195348689460385.a n = A063007 n

end A063007

/-! ## A063007.P7369777189540775064

`A007318(n)*A046899(n)`
-/

namespace A063007.P7369777189540775064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A046899 n

end

end A063007.P7369777189540775064

namespace A063007

/-- `A007318(n)*A046899(n)` -/
def P7369777189540775064.Spec : Prop :=
  ∀ n, P7369777189540775064.a n = A063007 n

end A063007

/-! ## A063007.P15574663083053183477

`A009766(n)*A074909(n)`
-/

namespace A063007.P15574663083053183477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009766 n * A074909 n

end

end A063007.P15574663083053183477

namespace A063007

/-- `A009766(n)*A074909(n)` -/
def P15574663083053183477.Spec : Prop :=
  ∀ n, P15574663083053183477.a n = A063007 n

end A063007

/-! ## A063007.P18002282971334105373

`A002260(n+1)*A088617(n)`
-/

namespace A063007.P18002282971334105373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A088617 n

end

end A063007.P18002282971334105373

namespace A063007

/-- `A002260(n+1)*A088617(n)` -/
def P18002282971334105373.Spec : Prop :=
  ∀ n, P18002282971334105373.a n = A063007 n

end A063007

/-! ## A063007.P18293504077715177552

`A027555(n)*A293600(n+1)`
-/

namespace A063007.P18293504077715177552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027555 n * A293600 (n + 1)

end

end A063007.P18293504077715177552

namespace A063007

/-- `A027555(n)*A293600(n+1)` -/
def P18293504077715177552.Spec : Prop :=
  ∀ n, P18293504077715177552.a n = A063007 n

end A063007

/-! ## A063007.P8743647746927004030

`ceil(A134059(n)/3)*A046899(n)`
-/

namespace A063007.P8743647746927004030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A046899 n

end

end A063007.P8743647746927004030

namespace A063007

/-- `ceil(A134059(n)/3)*A046899(n)` -/
def P8743647746927004030.Spec : Prop :=
  ∀ n, P8743647746927004030.a n = A063007 n

end A063007

/-! ## A063007.P6965735885956797087

`A007318(n)*A092392(A061579(n))`
-/

namespace A063007.P6965735885956797087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A092392 (A061579 n).toNat

end

end A063007.P6965735885956797087

namespace A063007

/-- `A007318(n)*A092392(A061579(n))` -/
def P6965735885956797087.Spec : Prop :=
  ∀ n, P6965735885956797087.a n = A063007 n

end A063007

/-! ## A063007.P10162546435917587668

`A007318(n)*A059481(A007401(n+1))`
-/

namespace A063007.P10162546435917587668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A059481 (A007401 (n + 1)).toNat

end

end A063007.P10162546435917587668

namespace A063007

/-- `A007318(n)*A059481(A007401(n+1))` -/
def P10162546435917587668.Spec : Prop :=
  ∀ n, P10162546435917587668.a n = A063007 n

end A063007

/-! ## A063007.P6440228480596318052

`A056040(2*A002262(n))*A085478(n)`
-/

namespace A063007.P6440228480596318052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 (2 * A002262 n).toNat * A085478 n

end

end A063007.P6440228480596318052

namespace A063007

/-- `A056040(2*A002262(n))*A085478(n)` -/
def P6440228480596318052.Spec : Prop :=
  ∀ n, P6440228480596318052.a n = A063007 n

end A063007

/-! ## A063007.P16915758059785900848

`(A171824(n)-A092392(n))*A007318(n)`
-/

namespace A063007.P16915758059785900848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A171824 n - A092392 n) * A007318 n

end

end A063007.P16915758059785900848

namespace A063007

/-- `(A171824(n)-A092392(n))*A007318(n)` -/
def P16915758059785900848.Spec : Prop :=
  ∀ n, P16915758059785900848.a n = A063007 n

end A063007

/-! ## A063007.P14725551286839747678

`A046899(n)/A092392(n)*A104684(n)`
-/

namespace A063007.P14725551286839747678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046899 n : ℚ) / (A092392 n : ℚ) * (A104684 n : ℚ)

end

end A063007.P14725551286839747678

namespace A063007

/-- `A046899(n)/A092392(n)*A104684(n)` -/
def P14725551286839747678.Spec : Prop :=
  ∀ n, P14725551286839747678.a n = (A063007 n : ℚ)

end A063007

/-! ## A063007.P6254493668119332164

`A104684(A061579(n))`
-/

namespace A063007.P6254493668119332164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104684 (A061579 n).toNat

end

end A063007.P6254493668119332164

namespace A063007

/-- `A104684(A061579(n))` -/
def P6254493668119332164.Spec : Prop :=
  ∀ n, P6254493668119332164.a n = A063007 n

end A063007

/-! ## A063007.P13414469197667121394

`A007318(n)/A118384(n)*A376467(n)`
-/

namespace A063007.P13414469197667121394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) / (A118384 n : ℚ) * (A376467 n : ℚ)

end

end A063007.P13414469197667121394

namespace A063007

/-- `A007318(n)/A118384(n)*A376467(n)` -/
def P13414469197667121394.Spec : Prop :=
  ∀ n, P13414469197667121394.a n = (A063007 n : ℚ)

end A063007

/-! ## A063007.P10726825726822156726

`A109983(A061885(n))`
-/

namespace A063007.P10726825726822156726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109983 (A061885 n).toNat

end

end A063007.P10726825726822156726

namespace A063007

/-- `A109983(A061885(n))` -/
def P10726825726822156726.Spec : Prop :=
  ∀ n, P10726825726822156726.a n = A063007 n

end A063007

/-! ## A063007.P10070363125154152766

`A069466(n)/A094527(n)`
-/

namespace A063007.P10070363125154152766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069466 n : ℚ) / (A094527 n : ℚ)

end

end A063007.P10070363125154152766

namespace A063007

/-- `A069466(n)/A094527(n)` -/
def P10070363125154152766.Spec : Prop :=
  ∀ n, P10070363125154152766.a n = (A063007 n : ℚ)

end A063007

/-! ## A063007.P18175598993738950739

`A089627(A245300(n))`
-/

namespace A063007.P18175598993738950739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089627 (A245300 n).toNat

end

end A063007.P18175598993738950739

namespace A063007

/-- `A089627(A245300(n))` -/
def P18175598993738950739.Spec : Prop :=
  ∀ n, P18175598993738950739.a n = A063007 n

end A063007

/-! ## A063007.P6328788105763438439

`A073768(n)/A094587(n)`
-/

namespace A063007.P6328788105763438439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073768 n : ℚ) / (A094587 n : ℚ)

end

end A063007.P6328788105763438439

namespace A063007

/-- `A073768(n)/A094587(n)` -/
def P6328788105763438439.Spec : Prop :=
  ∀ n, P6328788105763438439.a n = (A063007 n : ℚ)

end A063007

/-!
# A063008: Canonical partition sequence (see A080577) encoded by prime factorization. The partition [p1,p2,p3,...] with p1 >= p2 >= p3 >= ... is encoded as 2^p1 * 3^p2 * 5^p3 * ... .

The programs for A063008, there is no canonical definition to state claims against.
-/

/-! ## A063008.P15363764905784618509

`A057335(A114994(n))`
-/

namespace A063008.P15363764905784618509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057335 (A114994 n).toNat

end

end A063008.P15363764905784618509

/-! ## A063008.P9644941578804407322

`A181821(A129129(n))`
-/

namespace A063008.P9644941578804407322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (A129129 n).toNat

end

end A063008.P9644941578804407322

/-! ## A063008.P10860449034878533860

`A108951(A333485(n))`
-/

namespace A063008.P10860449034878533860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108951 (A333485 n).toNat

end

end A063008.P10860449034878533860

/-! ## A063008.P9445450815289837564

`filter[A057335(n), A322585(#)]`
-/

namespace A063008.P9445450815289837564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A063008.P9445450815289837564

/-! ## A063008.P15309268781106667326

`A131888(2*n)`
-/

namespace A063008.P15309268781106667326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131888 (2 * n)

end

end A063008.P15309268781106667326

/-!
# A063009: Write n in binary then square as if written in base 10.

The programs for A063009, the canonical program `A063009.P15492951971823313216` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063009 has offset 0).

The definition of A063009 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063009.P15492951971823313216

`A007088(n)²`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A063009

/-- `A007088(n)²` -/
def P15492951971823313216.Spec : Prop :=
  ∀ n, P15492951971823313216.a n = A063009 n

theorem P15492951971823313216.correct : P15492951971823313216.Spec := by
  intro n
  simp only [A063009]

end A063009

/-! ## A063009.P1315442195340309194

`(A204093(n)/6)²`
-/

namespace A063009.P1315442195340309194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A204093 n : ℚ) / 6) ^ 2

end

end A063009.P1315442195340309194

namespace A063009

/-- `(A204093(n)/6)²` -/
def P1315442195340309194.Spec : Prop :=
  ∀ n, P1315442195340309194.a n = (A063009 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1315442195340309194.correct : P1315442195340309194.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P1315442195340309194.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A204093, A204093.P12830992095828407750.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P14393005334673111023

`(A204094(n)/7)²`
-/

namespace A063009.P14393005334673111023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A204094 n : ℚ) / 7) ^ 2

end

end A063009.P14393005334673111023

namespace A063009

/-- `(A204094(n)/7)²` -/
def P14393005334673111023.Spec : Prop :=
  ∀ n, P14393005334673111023.a n = (A063009 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14393005334673111023.correct : P14393005334673111023.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P14393005334673111023.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A204094, A204094.P6203249824050151500.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P9691667058868911189

`(A204095(n)/8)²`
-/

namespace A063009.P9691667058868911189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A204095 n : ℚ) / 8) ^ 2

end

end A063009.P9691667058868911189

namespace A063009

/-- `(A204095(n)/8)²` -/
def P9691667058868911189.Spec : Prop :=
  ∀ n, P9691667058868911189.a n = (A063009 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9691667058868911189.correct : P9691667058868911189.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P9691667058868911189.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A204095, A204095.P12496041222764549128.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P12491493958217325434

`(A097256(n)/9)²`
-/

namespace A063009.P12491493958217325434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A097256 n : ℚ) / 9) ^ 2

end

end A063009.P12491493958217325434

namespace A063009

/-- `(A097256(n)/9)²` -/
def P12491493958217325434.Spec : Prop :=
  ∀ n, P12491493958217325434.a n = (A063009 n : ℚ)

end A063009

/-! ## A063009.P11070238658365741488

`(A099820(n)/10)²`
-/

namespace A063009.P11070238658365741488
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A099820 n : ℚ) / 10) ^ 2

end

end A063009.P11070238658365741488

namespace A063009

/-- `(A099820(n)/10)²` -/
def P11070238658365741488.Spec : Prop :=
  ∀ n, P11070238658365741488.a n = (A063009 n : ℚ)

end A063009

/-! ## A063009.P10323949314821987805

`(A228071(n)+n)²`
-/

namespace A063009.P10323949314821987805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A228071 n + (n : ℤ)) ^ 2

end

end A063009.P10323949314821987805

namespace A063009

/-- `(A228071(n)+n)²` -/
def P10323949314821987805.Spec : Prop :=
  ∀ n, P10323949314821987805.a n = A063009 n

/-- Found by the tactic `unfold_references`. -/
theorem P10323949314821987805.correct : P10323949314821987805.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P10323949314821987805.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A228071, A228071.P9444289082571793754.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P788648519649576834

`(n-A269130(n))²`
-/

namespace A063009.P788648519649576834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A269130 n) ^ 2

end

end A063009.P788648519649576834

namespace A063009

/-- `(n-A269130(n))²` -/
def P788648519649576834.Spec : Prop :=
  ∀ n, P788648519649576834.a n = A063009 n

/-- Found by the tactic `unfold_references`. -/
theorem P788648519649576834.correct : P788648519649576834.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P788648519649576834.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A269130, A269130.P11293985648693636355.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P11238946485100691797

`(A169965(n+1)/2)²`
-/

namespace A063009.P11238946485100691797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A169965 (n + 1) : ℚ) / 2) ^ 2

end

end A063009.P11238946485100691797

namespace A063009

/-- `(A169965(n+1)/2)²` -/
def P11238946485100691797.Spec : Prop :=
  ∀ n, P11238946485100691797.a n = (A063009 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11238946485100691797.correct : P11238946485100691797.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P11238946485100691797.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A169965, A169965.P4332122273764269296.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P10774563735893042480

`(A169966(n+1)/3)²`
-/

namespace A063009.P10774563735893042480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A169966 (n + 1) : ℚ) / 3) ^ 2

end

end A063009.P10774563735893042480

namespace A063009

/-- `(A169966(n+1)/3)²` -/
def P10774563735893042480.Spec : Prop :=
  ∀ n, P10774563735893042480.a n = (A063009 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10774563735893042480.correct : P10774563735893042480.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P10774563735893042480.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A169966, A169966.P17934816075476850432.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P16709214085676332811

`(A169967(n+1)/4)²`
-/

namespace A063009.P16709214085676332811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A169967 (n + 1) : ℚ) / 4) ^ 2

end

end A063009.P16709214085676332811

namespace A063009

/-- `(A169967(n+1)/4)²` -/
def P16709214085676332811.Spec : Prop :=
  ∀ n, P16709214085676332811.a n = (A063009 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16709214085676332811.correct : P16709214085676332811.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P16709214085676332811.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A169967, A169967.P11381469564767287368.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P4489565089120197482

`(A169964(n+1)/5)²`
-/

namespace A063009.P4489565089120197482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A169964 (n + 1) : ℚ) / 5) ^ 2

end

end A063009.P4489565089120197482

namespace A063009

/-- `(A169964(n+1)/5)²` -/
def P4489565089120197482.Spec : Prop :=
  ∀ n, P4489565089120197482.a n = (A063009 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4489565089120197482.correct : P4489565089120197482.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P4489565089120197482.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A169964, A169964.P5476345950802300353.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P9552861030334086380

`A303596(A372060(n))²`
-/

namespace A063009.P9552861030334086380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303596 (A372060 n).toNat ^ 2

end

end A063009.P9552861030334086380

namespace A063009

/-- `A303596(A372060(n))²` -/
def P9552861030334086380.Spec : Prop :=
  ∀ n, P9552861030334086380.a n = A063009 n

end A063009

/-! ## A063009.P16603926743492445864

`(A097256(n)-A204095(n))²`
-/

namespace A063009.P16603926743492445864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097256 n - A204095 n) ^ 2

end

end A063009.P16603926743492445864

namespace A063009

/-- `(A097256(n)-A204095(n))²` -/
def P16603926743492445864.Spec : Prop :=
  ∀ n, P16603926743492445864.a n = A063009 n

end A063009

/-! ## A063009.P4377092295666757168

`(A204093(n)-A204094(n))²`
-/

namespace A063009.P4377092295666757168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A204093 n - A204094 n) ^ 2

end

end A063009.P4377092295666757168

namespace A063009

/-- `(A204093(n)-A204094(n))²` -/
def P4377092295666757168.Spec : Prop :=
  ∀ n, P4377092295666757168.a n = A063009 n

/-- Found by the tactic `unfold_references`. -/
theorem P4377092295666757168.correct : P4377092295666757168.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P4377092295666757168.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A204093, A204093.P12830992095828407750.a, A204094, A204094.P6203249824050151500.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P17229784785550186709

`(A204094(n)-A204095(n))²`
-/

namespace A063009.P17229784785550186709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A204094 n - A204095 n) ^ 2

end

end A063009.P17229784785550186709

namespace A063009

/-- `(A204094(n)-A204095(n))²` -/
def P17229784785550186709.Spec : Prop :=
  ∀ n, P17229784785550186709.a n = A063009 n

/-- Found by the tactic `unfold_references`. -/
theorem P17229784785550186709.correct : P17229784785550186709.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P17229784785550186709.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A204094, A204094.P6203249824050151500.a, A204095, A204095.P12496041222764549128.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P12778151087997877245

`(A169964(n+1)-A169967(n+1))²`
-/

namespace A063009.P12778151087997877245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A169964 (n + 1) - A169967 (n + 1)) ^ 2

end

end A063009.P12778151087997877245

namespace A063009

/-- `(A169964(n+1)-A169967(n+1))²` -/
def P12778151087997877245.Spec : Prop :=
  ∀ n, P12778151087997877245.a n = A063009 n

/-- Found by the tactic `unfold_references`. -/
theorem P12778151087997877245.correct : P12778151087997877245.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P12778151087997877245.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A169964, A169964.P5476345950802300353.a, A169967, A169967.P11381469564767287368.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P6942222392772002550

`(A169965(n+1)-A169966(n+1))²`
-/

namespace A063009.P6942222392772002550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A169965 (n + 1) - A169966 (n + 1)) ^ 2

end

end A063009.P6942222392772002550

namespace A063009

/-- `(A169965(n+1)-A169966(n+1))²` -/
def P6942222392772002550.Spec : Prop :=
  ∀ n, P6942222392772002550.a n = A063009 n

/-- Found by the tactic `unfold_references`. -/
theorem P6942222392772002550.correct : P6942222392772002550.Spec := by
  intro n
  simp only [A063009, Nat.add_sub_cancel, A063009.P6942222392772002550.a, A063009.P15492951971823313216.a, A007088, A007088.P12432121332583687413.a, A169965, A169965.P4332122273764269296.a, A169966, A169966.P17934816075476850432.a, A097256, A097256.P15554420871632320681.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063009

/-! ## A063009.P16542923680529491514

`A304747(A303768(n))²`
-/

namespace A063009.P16542923680529491514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304747 (A303768 n).toNat ^ 2

end

end A063009.P16542923680529491514

namespace A063009

/-- `A304747(A303768(n))²` -/
def P16542923680529491514.Spec : Prop :=
  ∀ n, P16542923680529491514.a n = A063009 n

end A063009

/-! ## A063009.P17702304091052946999

`A265747(A197911(n))²`
-/

namespace A063009.P17702304091052946999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265747 (A197911 n).toNat ^ 2

end

end A063009.P17702304091052946999

namespace A063009

/-- `A265747(A197911(n))²` -/
def P17702304091052946999.Spec : Prop :=
  ∀ n, P17702304091052946999.a n = A063009 n

end A063009

/-!
# A063010: Carryless binary square of n; also Moser-de Bruijn sequence written in binary.

The programs for A063010, there is no canonical definition to state claims against.
-/

/-! ## A063010.P17546035821834669110

`A062033(n)/10`
-/

namespace A063010.P17546035821834669110
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062033 n : ℚ) / 10

end

end A063010.P17546035821834669110

/-! ## A063010.P16385656847439807736

`A215022(A062877(n))`
-/

namespace A063010.P16385656847439807736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215022 (A062877 n).toNat

end

end A063010.P16385656847439807736

/-! ## A063010.P9383329861359011394

`A014417(A036795(n)-1)`
-/

namespace A063010.P9383329861359011394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014417 (A036795 n - 1).toNat

end

end A063010.P9383329861359011394

/-! ## A063010.P1481546903268623737

`A007088(∑[ceil(xor(n, -n)²/3)]/2)`
-/

namespace A063010.P1481546903268623737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Int.xor (n : ℤ) (-(n : ℤ)) ^ 2 : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2)).toNat

end

end A063010.P1481546903268623737

/-! ## A063010.P3384958842808188301

`A039724(A000695(n))`
-/

namespace A063010.P3384958842808188301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039724 (A000695 n).toNat

end

end A063010.P3384958842808188301

/-! ## A063010.P6252122635945967084

`A185544(A062880(n))`
-/

namespace A063010.P6252122635945967084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (A062880 n).toNat

end

end A063010.P6252122635945967084

/-! ## A063010.P2197413275474750089

`A109827(A033043(n))`
-/

namespace A063010.P2197413275474750089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109827 (A033043 n).toNat

end

end A063010.P2197413275474750089

/-! ## A063010.P17149318151246672366

`A140267(A033046(n))`
-/

namespace A063010.P17149318151246672366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140267 (A033046 n).toNat

end

end A063010.P17149318151246672366

/-!
# A063011: Ordered products of the sides of primitive Pythagorean triangles.

The programs for A063011, there is no canonical definition to state claims against.
-/

/-! ## A063011.P7540789736945524060

`60*A081752(n+1)`
-/

namespace A063011.P7540789736945524060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  60 * A081752 (n + 1)

end

end A063011.P7540789736945524060

/-! ## A063011.P7899969804711171198

`A088509(n+1)*A088510(n+1)*A088511(n+1)`
-/

namespace A063011.P7899969804711171198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088509 (n + 1) * A088510 (n + 1) * A088511 (n + 1)

end

end A063011.P7899969804711171198

/-! ## A063011.P5440470371343377569

`A169823(A081752(n+1))`
-/

namespace A063011.P5440470371343377569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169823 (A081752 (n + 1)).toNat

end

end A063011.P5440470371343377569

/-!
# A063012: Sum of distinct powers of 20; i.e., numbers with digits in {0,1} base 20; i.e., write n in base 2 and read as if written in base 20.

The programs for A063012, the canonical program `A063012.P7233086639279911272` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063012 has offset 0).

The definition of A063012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063012.P7233086639279911272

`a(n-2^floor(log2(n)))+20^floor(log2(n))` with `a(0)=0`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063012

/-- `a(n-2^floor(log2(n)))+20^floor(log2(n))` -/
def P7233086639279911272.Spec : Prop :=
  ∀ n, (P7233086639279911272.a n : ℤ) = A063012 n

theorem P7233086639279911272.correct : P7233086639279911272.Spec := by
  intro n
  simp only [A063012]

end A063012

/-! ## A063012.P8973072653022760094

`A007095(A197352(n))`
-/

namespace A063012.P8973072653022760094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (A197352 n).toNat

end

end A063012.P8973072653022760094

namespace A063012

/-- `A007095(A197352(n))` -/
def P8973072653022760094.Spec : Prop :=
  ∀ n, P8973072653022760094.a n = A063012 n

end A063012

/-!
# A063013: Numbers where k-th digit from right is either 0 or k.

The programs for A063013, there is no canonical definition to state claims against.
-/

/-! ## A063013.P14978003625751106617

`A007623(A276091(n))`
-/

namespace A063013.P14978003625751106617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007623 (A276091 n).toNat

end

end A063013.P14978003625751106617

/-! ## A063013.P2183067476119972172

`A102684(A099820(n))`
-/

namespace A063013.P2183067476119972172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102684 (A099820 n).toNat

end

end A063013.P2183067476119972172

/-! ## A063013.P11523482905622866659

`A102682(A007088(2*n))/2`
-/

namespace A063013.P11523482905622866659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102682 (A007088 (2 * n)).toNat : ℚ) / 2

end

end A063013.P11523482905622866659

/-! ## A063013.P11303068812584688305

`A071287(A097261(n))`
-/

namespace A063013.P11303068812584688305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071287 (A097261 n).toNat

end

end A063013.P11303068812584688305

/-!
# A063014: Number of solutions to n^2 = b^2 + c^2 (with c >= b >= 0).

The programs for A063014, the canonical program `A063014.P2435970929241132637` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063014 has offset 0).

The definition of A063014 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000161, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A063014.P2435970929241132637

`A000161(n²)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A063014

/-- `A000161(n²)` -/
def P2435970929241132637.Spec : Prop :=
  ∀ n, P2435970929241132637.a n = A063014 n

theorem P2435970929241132637.correct : P2435970929241132637.Spec := by
  intro n
  simp only [A063014]

end A063014

/-! ## A063014.P3862688853425695810

`ceil(A046109(n)/8)`
-/

namespace A063014.P3862688853425695810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A046109 n : ℚ) / 8⌉

end

end A063014.P3862688853425695810

namespace A063014

/-- `ceil(A046109(n)/8)` -/
def P3862688853425695810.Spec : Prop :=
  ∀ n, P3862688853425695810.a n = A063014 n

end A063014

/-! ## A063014.P16616415542440856631

`∑{d}[n, A024362(#)]+1`
-/

namespace A063014.P16616415542440856631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A024362 d + 1

end

end A063014.P16616415542440856631

namespace A063014

/-- `∑{d}[n, A024362(#)]+1` -/
def P16616415542440856631.Spec : Prop :=
  ∀ n, P16616415542440856631.a n = A063014 n

end A063014

/-! ## A063014.P17285627106857026177

`1+A046080(abs(1-n)+1)`
-/

namespace A063014.P17285627106857026177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A046080 (|1 - (n : ℤ)| + 1).toNat

end

end A063014.P17285627106857026177

namespace A063014

/-- `1+A046080(abs(1-n)+1)` -/
def P17285627106857026177.Spec : Prop :=
  ∀ n, P17285627106857026177.a n = A063014 n

end A063014

/-! ## A063014.P4433670209597402118

`ceil(A256452(abs(1-n)+1)/2)`
-/

namespace A063014.P4433670209597402118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A256452 (|1 - (n : ℤ)| + 1).toNat : ℚ) / 2⌉

end

end A063014.P4433670209597402118

namespace A063014

/-- `ceil(A256452(abs(1-n)+1)/2)` -/
def P4433670209597402118.Spec : Prop :=
  ∀ n, P4433670209597402118.a n = A063014 n

end A063014

/-! ## A063014.P5822184284421812942

`A003602(A046109(n))`
-/

namespace A063014.P5822184284421812942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A046109 n).toNat

end

end A063014.P5822184284421812942

namespace A063014

/-- `A003602(A046109(n))` -/
def P5822184284421812942.Spec : Prop :=
  ∀ n, P5822184284421812942.a n = A063014 n

end A063014

/-! ## A063014.P4478881945486177799

`A016727(n)-A181786(n)`
-/

namespace A063014.P4478881945486177799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016727 n - A181786 n

end

end A063014.P4478881945486177799

namespace A063014

/-- `A016727(n)-A181786(n)` -/
def P4478881945486177799.Spec : Prop :=
  ∀ n, P4478881945486177799.a n = A063014 n

end A063014

/-! ## A063014.P12774365152375687006

`A046080(A028310(n))%(n+1)+1`
-/

namespace A063014.P12774365152375687006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046080 (A028310 n).toNat) (n + 1 : ℤ) + 1

end

end A063014.P12774365152375687006

namespace A063014

/-- `A046080(A028310(n))%(n+1)+1` -/
def P12774365152375687006.Spec : Prop :=
  ∀ n, P12774365152375687006.a n = A063014 n

end A063014

/-! ## A063014.P11377489869324177042

`A000005(2^∑{d}[n, A024362(#)])`
-/

namespace A063014.P11377489869324177042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (∑ d ∈ Nat.divisors (f1 n), A024362 d : ℤ))).toNat

end

end A063014.P11377489869324177042

namespace A063014

/-- `A000005(2^∑{d}[n, A024362(#)])` -/
def P11377489869324177042.Spec : Prop :=
  ∀ n, P11377489869324177042.a n = A063014 n

end A063014

/-! ## A063014.P15614636100483578779

`A328712(abs(1-n)+1+n)+1`
-/

namespace A063014.P15614636100483578779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328712 (|1 - (n : ℤ)| + 1 + (n : ℤ)).toNat + 1

end

end A063014.P15614636100483578779

namespace A063014

/-- `A328712(abs(1-n)+1+n)+1` -/
def P15614636100483578779.Spec : Prop :=
  ∀ n, P15614636100483578779.a n = A063014 n

end A063014

/-! ## A063014.P14815918419205164628

`A036702(n)-A394684(n)`
-/

namespace A063014.P14815918419205164628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036702 n - A394684 n

end

end A063014.P14815918419205164628

namespace A063014

/-- `A036702(n)-A394684(n)` -/
def P14815918419205164628.Spec : Prop :=
  ∀ n, P14815918419205164628.a n = A063014 n

end A063014

/-! ## A063014.P16205495039944444008

`A000603(n)-(A394684(n)+A036700(n))`
-/

namespace A063014.P16205495039944444008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000603 n - (A394684 n + A036700 n)

end

end A063014.P16205495039944444008

namespace A063014

/-- `A000603(n)-(A394684(n)+A036700(n))` -/
def P16205495039944444008.Spec : Prop :=
  ∀ n, P16205495039944444008.a n = A063014 n

end A063014

/-! ## A063014.P2033525128384631081

`A025426(n²)+1`
-/

namespace A063014.P2033525128384631081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025426 (n ^ 2) + 1

end

end A063014.P2033525128384631081

namespace A063014

/-- `A025426(n²)+1` -/
def P2033525128384631081.Spec : Prop :=
  ∀ n, P2033525128384631081.a n = A063014 n

end A063014

/-! ## A063014.P8652746934959580760

`A255212(∑[n+3])`
-/

namespace A063014.P8652746934959580760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255212 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063014.P8652746934959580760

namespace A063014

/-- `A255212(∑[n+3])` -/
def P8652746934959580760.Spec : Prop :=
  ∀ n, P8652746934959580760.a n = A063014 n

end A063014

/-! ## A063014.P17012924275560055762

`A025441(n²)+1`
-/

namespace A063014.P17012924275560055762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025441 (n ^ 2) + 1

end

end A063014.P17012924275560055762

namespace A063014

/-- `A025441(n²)+1` -/
def P17012924275560055762.Spec : Prop :=
  ∀ n, P17012924275560055762.a n = A063014 n

end A063014

/-! ## A063014.P3401868648080831002

`ceil(A000925(n²)/2)`
-/

namespace A063014.P3401868648080831002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000925 (n ^ 2) : ℚ) / 2⌉

end

end A063014.P3401868648080831002

namespace A063014

/-- `ceil(A000925(n²)/2)` -/
def P3401868648080831002.Spec : Prop :=
  ∀ n, P3401868648080831002.a n = A063014 n

end A063014

/-! ## A063014.P14757818055171554249

`A063725(n²)/2+1`
-/

namespace A063014.P14757818055171554249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063725 (n ^ 2) : ℚ) / 2 + 1

end

end A063014.P14757818055171554249

namespace A063014

/-- `A063725(n²)/2+1` -/
def P14757818055171554249.Spec : Prop :=
  ∀ n, P14757818055171554249.a n = (A063014 n : ℚ)

end A063014

/-! ## A063014.P6889038065054184869

`A025435(A253909(n))`
-/

namespace A063014.P6889038065054184869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025435 (A253909 n).toNat

end

end A063014.P6889038065054184869

namespace A063014

/-- `A025435(A253909(n))` -/
def P6889038065054184869.Spec : Prop :=
  ∀ n, P6889038065054184869.a n = A063014 n

end A063014

/-! ## A063014.P9825248160677269904

`A399197(A191871(n))`
-/

namespace A063014.P9825248160677269904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399197 (A191871 n).toNat

end

end A063014.P9825248160677269904

namespace A063014

/-- `A399197(A191871(n))` -/
def P9825248160677269904.Spec : Prop :=
  ∀ n, P9825248160677269904.a n = A063014 n

end A063014

/-! ## A063014.P11441678396928384375

`A110656(A004018(n²))`
-/

namespace A063014.P11441678396928384375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A004018 (n ^ 2)).toNat

end

end A063014.P11441678396928384375

namespace A063014

/-- `A110656(A004018(n²))` -/
def P11441678396928384375.Spec : Prop :=
  ∀ n, P11441678396928384375.a n = A063014 n

end A063014

/-!
# A063015: Numbers k such that k + mu(k) is prime.

The programs for A063015, the canonical program `A063015.P1688984176363202503` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063015 has offset 1).

The definition of A063015 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3584 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063015.P1688984176363202503

`record[(n+1)*A010051(A008683(n+1)+n+1)]`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063015

/-- `record[(n+1)*A010051(A008683(n+1)+n+1)]` -/
def P1688984176363202503.Spec : Prop :=
  ∀ n, P1688984176363202503.a n = A063015 (n + 1)

theorem P1688984176363202503.correct : P1688984176363202503.Spec := by
  intro n
  simp only [A063015, Nat.add_sub_cancel]

end A063015

/-! ## A063015.P11759624661352541815

`eq[1, A001222(A008683(n+1)+n+1)]+1`
-/

namespace A063015.P11759624661352541815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A008683 (n + 1) + (n + 1 : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A063015.P11759624661352541815

namespace A063015

/-- `eq[1, A001222(A008683(n+1)+n+1)]+1` -/
def P11759624661352541815.Spec : Prop :=
  ∀ n, (P11759624661352541815.a n : ℤ) = A063015 (n + 1)

end A063015

/-! ## A063015.P16769881870249226759

`eq[2, A000005(A008683(n+1)+n+1)]+1`
-/

namespace A063015.P16769881870249226759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A008683 (n + 1) + (n + 1 : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A063015.P16769881870249226759

namespace A063015

/-- `eq[2, A000005(A008683(n+1)+n+1)]+1` -/
def P16769881870249226759.Spec : Prop :=
  ∀ n, (P16769881870249226759.a n : ℤ) = A063015 (n + 1)

end A063015

/-! ## A063015.P9041667569890319449

`eq[3, A053475(A008683(n+1)+n+1)]+1`
-/

namespace A063015.P9041667569890319449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053475 (A008683 (n + 1) + (n : ℤ) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A063015.P9041667569890319449

namespace A063015

/-- `eq[3, A053475(A008683(n+1)+n+1)]+1` -/
def P9041667569890319449.Spec : Prop :=
  ∀ n, (P9041667569890319449.a n : ℤ) = A063015 (n + 1)

end A063015

/-! ## A063015.P5879244263836491956

`record[(2*n+1-n)*A010051(A076369(n+1))]`
-/

namespace A063015.P5879244263836491956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n + 1 : ℤ) - (n : ℤ)) * A010051 (A076369 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063015.P5879244263836491956

namespace A063015

/-- `record[(2*n+1-n)*A010051(A076369(n+1))]` -/
def P5879244263836491956.Spec : Prop :=
  ∀ n, P5879244263836491956.a n = A063015 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5879244263836491956.correct : P5879244263836491956.Spec := by
  intro n
  simp only [A063015, Nat.add_sub_cancel, A063015.P5879244263836491956.f1, A063015.P5879244263836491956.a, A063015.P1688984176363202503.f1, A063015.P1688984176363202503.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A076369, A076369.P8196715672845264258.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063015

/-! ## A063015.P2952236479286155079

`record[A010051(A076369(n+1))*A057723(n+1)]`
-/

namespace A063015.P2952236479286155079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A076369 (n + 1)).toNat * A057723 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063015.P2952236479286155079

namespace A063015

/-- `record[A010051(A076369(n+1))*A057723(n+1)]` -/
def P2952236479286155079.Spec : Prop :=
  ∀ n, P2952236479286155079.a n = A063015 (n + 1)

end A063015

/-! ## A063015.P15877168778132505174

`record[A010051(A076369(n+1))*A076685(n+1)]`
-/

namespace A063015.P15877168778132505174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A076369 (n + 1)).toNat * A076685 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063015.P15877168778132505174

namespace A063015

/-- `record[A010051(A076369(n+1))*A076685(n+1)]` -/
def P15877168778132505174.Spec : Prop :=
  ∀ n, P15877168778132505174.a n = A063015 (n + 1)

end A063015

/-! ## A063015.P1411553195327374945

`record[A010051(A076369(n+1))*A336465(n+1)]`
-/

namespace A063015.P1411553195327374945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A076369 (n + 1)).toNat * A336465 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063015.P1411553195327374945

namespace A063015

/-- `record[A010051(A076369(n+1))*A336465(n+1)]` -/
def P1411553195327374945.Spec : Prop :=
  ∀ n, P1411553195327374945.a n = A063015 (n + 1)

end A063015

/-!
# A063016: a(n) is the product of Catalan(n) and (2^(n+1) - 1).

The programs for A063016, the canonical program `A063016.P14975510898561426144` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063016 has offset 0).

The definition of A063016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063016.P14975510898561426144

`A000108(n)*(2^(n+1)-1)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063016

/-- `A000108(n)*(2^(n+1)-1)` -/
def P14975510898561426144.Spec : Prop :=
  ∀ n, P14975510898561426144.a n = A063016 n

theorem P14975510898561426144.correct : P14975510898561426144.Spec := by
  intro n
  simp only [A063016]

end A063016

/-! ## A063016.P4908442052090740823

`(2^(n+1)-1)*C(2*n, n)/(n+1)`
-/

namespace A063016.P4908442052090740823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 ^ (n + 1) : ℤ) - 1) * (Nat.choose (2 * n) n : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A063016.P4908442052090740823

namespace A063016

/-- `(2^(n+1)-1)*C(2*n, n)/(n+1)` -/
def P4908442052090740823.Spec : Prop :=
  ∀ n, P4908442052090740823.a n = (A063016 n : ℚ)

end A063016

/-! ## A063016.P5657902314023762210

`∑{#}[n, C(2*n, n)/(n+1)*2^#]`
-/

namespace A063016.P5657902314023762210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (2 * n) n : ℚ) / (n + 1 : ℚ) * (2 ^ k : ℚ)

end

end A063016.P5657902314023762210

namespace A063016

/-- `∑{#}[n, C(2*n, n)/(n+1)*2^#]` -/
def P5657902314023762210.Spec : Prop :=
  ∀ n, P5657902314023762210.a n = (A063016 n : ℚ)

end A063016

/-! ## A063016.P18327972632971432210

`∑[2^n]*A000108(n)`
-/

namespace A063016.P18327972632971432210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A000108 n

end

end A063016.P18327972632971432210

namespace A063016

/-- `∑[2^n]*A000108(n)` -/
def P18327972632971432210.Spec : Prop :=
  ∀ n, P18327972632971432210.a n = A063016 n

end A063016

/-! ## A063016.P5411928411791288736

`abs(A168491(n))*∑[2^n]`
-/

namespace A063016.P5411928411791288736
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A168491 n| * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063016.P5411928411791288736

namespace A063016

/-- `abs(A168491(n))*∑[2^n]` -/
def P5411928411791288736.Spec : Prop :=
  ∀ n, P5411928411791288736.a n = A063016 n

end A063016

/-! ## A063016.P11243177648678398301

`∑[2^n]*A120588(n+1)`
-/

namespace A063016.P11243177648678398301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A120588 (n + 1)

end

end A063016.P11243177648678398301

namespace A063016

/-- `∑[2^n]*A120588(n+1)` -/
def P11243177648678398301.Spec : Prop :=
  ∀ n, P11243177648678398301.a n = A063016 n

end A063016

/-! ## A063016.P5328993975896128106

`(A120304(n)+2)*∑[2^n]`
-/

namespace A063016.P5328993975896128106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A120304 n + 2) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063016.P5328993975896128106

namespace A063016

/-- `(A120304(n)+2)*∑[2^n]` -/
def P5328993975896128106.Spec : Prop :=
  ∀ n, P5328993975896128106.a n = A063016 n

end A063016

/-! ## A063016.P12608758379246781414

`∑[2^n]*A028304(2*n)`
-/

namespace A063016.P12608758379246781414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A028304 (2 * n)

end

end A063016.P12608758379246781414

namespace A063016

/-- `∑[2^n]*A028304(2*n)` -/
def P12608758379246781414.Spec : Prop :=
  ∀ n, P12608758379246781414.a n = A063016 n

end A063016

/-! ## A063016.P11145749632991791034

`∑[2^n]*A208355(2*n)`
-/

namespace A063016.P11145749632991791034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A208355 (2 * n)

end

end A063016.P11145749632991791034

namespace A063016

/-- `∑[2^n]*A208355(2*n)` -/
def P11145749632991791034.Spec : Prop :=
  ∀ n, P11145749632991791034.a n = A063016 n

end A063016

/-! ## A063016.P11084478396363784808

`abs(A115140(n+1))*∑[2^n]`
-/

namespace A063016.P11084478396363784808
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115140 (n + 1)| * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A063016.P11084478396363784808

namespace A063016

/-- `abs(A115140(n+1))*∑[2^n]` -/
def P11084478396363784808.Spec : Prop :=
  ∀ n, P11084478396363784808.a n = A063016 n

end A063016

/-! ## A063016.P13396755002040274100

`∑[2^n]*Δ[A166588(2*n)]`
-/

namespace A063016.P13396755002040274100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166588 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * (f2 (n + 1) - f2 n)

end

end A063016.P13396755002040274100

namespace A063016

/-- `∑[2^n]*Δ[A166588(2*n)]` -/
def P13396755002040274100.Spec : Prop :=
  ∀ n, P13396755002040274100.a n = A063016 n

end A063016

/-! ## A063016.P3254706287525436202

`record[A052551(n)*A097331(n)]`
-/

namespace A063016.P3254706287525436202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 n * A097331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063016.P3254706287525436202

namespace A063016

/-- `record[A052551(n)*A097331(n)]` -/
def P3254706287525436202.Spec : Prop :=
  ∀ n, P3254706287525436202.a n = A063016 n

end A063016

/-! ## A063016.P17965384679657892635

`record[A052955(n)*A126120(n)]`
-/

namespace A063016.P17965384679657892635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 n * A126120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063016.P17965384679657892635

namespace A063016

/-- `record[A052955(n)*A126120(n)]` -/
def P17965384679657892635.Spec : Prop :=
  ∀ n, P17965384679657892635.a n = A063016 n

end A063016

/-! ## A063016.P802670074142472899

`A025225(n+1)-A000108(n)`
-/

namespace A063016.P802670074142472899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025225 (n + 1) - A000108 n

end

end A063016.P802670074142472899

namespace A063016

/-- `A025225(n+1)-A000108(n)` -/
def P802670074142472899.Spec : Prop :=
  ∀ n, P802670074142472899.a n = A063016 n

end A063016

/-! ## A063016.P12976958018078102798

`A115125(n+1)-A000108(n)`
-/

namespace A063016.P12976958018078102798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115125 (n + 1) - A000108 n

end

end A063016.P12976958018078102798

namespace A063016

/-- `A115125(n+1)-A000108(n)` -/
def P12976958018078102798.Spec : Prop :=
  ∀ n, P12976958018078102798.a n = A063016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12976958018078102798.correct : P12976958018078102798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063016] [A063016.P12976958018078102798.a, A063016.P14975510898561426144.a] [A000108, A000108.P17551949696095299361.a, A115125, A115125.P4477060475348718991.a]

end A063016

/-! ## A063016.P5829956497438103964

`A120588(n+1)*A126646(n)`
-/

namespace A063016.P5829956497438103964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 (n + 1) * A126646 n

end

end A063016.P5829956497438103964

namespace A063016

/-- `A120588(n+1)*A126646(n)` -/
def P5829956497438103964.Spec : Prop :=
  ∀ n, P5829956497438103964.a n = A063016 n

end A063016

/-! ## A063016.P9018545936438407599

`2*A151374(n)-A000108(n)`
-/

namespace A063016.P9018545936438407599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A151374 n - A000108 n

end

end A063016.P9018545936438407599

namespace A063016

/-- `2*A151374(n)-A000108(n)` -/
def P9018545936438407599.Spec : Prop :=
  ∀ n, P9018545936438407599.a n = A063016 n

/-- Found by the tactic `unfold_references`. -/
theorem P9018545936438407599.correct : P9018545936438407599.Spec := by
  intro n
  simp only [A063016, Nat.add_sub_cancel, A063016.P9018545936438407599.a, A063016.P14975510898561426144.a, A000108, A000108.P17551949696095299361.a, A151374, A151374.P6151249607190276974.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063016

/-! ## A063016.P10081862722888472322

`A028303(2*n)*A126646(n)`
-/

namespace A063016.P10081862722888472322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028303 (2 * n) * A126646 n

end

end A063016.P10081862722888472322

namespace A063016

/-- `A028303(2*n)*A126646(n)` -/
def P10081862722888472322.Spec : Prop :=
  ∀ n, P10081862722888472322.a n = A063016 n

end A063016

/-! ## A063016.P2609641367023776938

`abs(∑[A000079(n)]*A168491(n))`
-/

namespace A063016.P2609641367023776938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(∑ j ∈ Finset.range (n + 1), f1 j) * A168491 n|

end

end A063016.P2609641367023776938

namespace A063016

/-- `abs(∑[A000079(n)]*A168491(n))` -/
def P2609641367023776938.Spec : Prop :=
  ∀ n, P2609641367023776938.a n = A063016 n

end A063016

/-! ## A063016.P2440843435076731230

`A000225(n+1)*A126120(2*n)`
-/

namespace A063016.P2440843435076731230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A126120 (2 * n)

end

end A063016.P2440843435076731230

namespace A063016

/-- `A000225(n+1)*A126120(2*n)` -/
def P2440843435076731230.Spec : Prop :=
  ∀ n, P2440843435076731230.a n = A063016 n

end A063016

/-!
# A063017: a(n) = Catalan(n)*(3^(n+1) - 2^(n+1) + 1)/2.

The programs for A063017, the canonical program `A063017.P16922203086566482910` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063017 has offset 0).

The definition of A063017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063017.P16922203086566482910

`C(2*n, n)/(n+1)*(3^(n+1)-2^(n+1)+1)/2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063017

/-- `C(2*n, n)/(n+1)*(3^(n+1)-2^(n+1)+1)/2` -/
def P16922203086566482910.Spec : Prop :=
  ∀ n, P16922203086566482910.a n = (A063017 n : ℚ)

end A063017

/-! ## A063017.P10006700475524086484

`A000108(n)*(3^(n+1)-2^(n+1)+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A063017.P10006700475524086484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 n * ((3 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) + 1) : ℚ) / 2

end

end A063017.P10006700475524086484

namespace A063017

/-- `A000108(n)*(3^(n+1)-2^(n+1)+1)/2` -/
def P10006700475524086484.Spec : Prop :=
  ∀ n, P10006700475524086484.a n = (A063017 n : ℚ)

end A063017

/-! ## A063017.P2753531760692309361

`(∑[3^n]+1-2^n)*A000108(n)`
-/

namespace A063017.P2753531760692309361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (1 - (2 ^ n : ℤ))) * A000108 n

end

end A063017.P2753531760692309361

namespace A063017

/-- `(∑[3^n]+1-2^n)*A000108(n)` -/
def P2753531760692309361.Spec : Prop :=
  ∀ n, P2753531760692309361.a n = A063017 n

end A063017

/-! ## A063017.P4362376949226182716

`A000108(n)*∑[A083313(n)]`
-/

namespace A063017.P4362376949226182716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083313 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063017.P4362376949226182716

namespace A063017

/-- `A000108(n)*∑[A083313(n)]` -/
def P4362376949226182716.Spec : Prop :=
  ∀ n, P4362376949226182716.a n = A063017 n

end A063017

/-! ## A063017.P9997850676649850595

`A000108(n)*A053156(n+1)`
-/

namespace A063017.P9997850676649850595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 n * A053156 (n + 1)

end

end A063017.P9997850676649850595

namespace A063017

/-- `A000108(n)*A053156(n+1)` -/
def P9997850676649850595.Spec : Prop :=
  ∀ n, P9997850676649850595.a n = A063017 n

end A063017

/-! ## A063017.P1500651154104438520

`A028303(2*n)*A053156(n+1)`
-/

namespace A063017.P1500651154104438520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028303 (2 * n) * A053156 (n + 1)

end

end A063017.P1500651154104438520

namespace A063017

/-- `A028303(2*n)*A053156(n+1)` -/
def P1500651154104438520.Spec : Prop :=
  ∀ n, P1500651154104438520.a n = A063017 n

end A063017

/-! ## A063017.P12263982408574494789

`A028304(2*n)*A053156(n+1)`
-/

namespace A063017.P12263982408574494789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028304 (2 * n) * A053156 (n + 1)

end

end A063017.P12263982408574494789

namespace A063017

/-- `A028304(2*n)*A053156(n+1)` -/
def P12263982408574494789.Spec : Prop :=
  ∀ n, P12263982408574494789.a n = A063017 n

end A063017

/-! ## A063017.P13085856139585177934

`A053156(n+1)*A057977(2*n)`
-/

namespace A063017.P13085856139585177934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053156 (n + 1) * A057977 (2 * n)

end

end A063017.P13085856139585177934

namespace A063017

/-- `A053156(n+1)*A057977(2*n)` -/
def P13085856139585177934.Spec : Prop :=
  ∀ n, P13085856139585177934.a n = A063017 n

end A063017

/-!
# A063018: Reversion of x - x^2 - x^3 - x^4.

The programs for A063018, there is no canonical definition to state claims against.
-/

/-! ## A063018.P7168543320719825086

`A004525(A063031(n)+A063024(n))`
-/

namespace A063018.P7168543320719825086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A063031 n + A063024 n).toNat

end

end A063018.P7168543320719825086

/-! ## A063018.P355588479435240399

`A004526(A063031(n)+A063024(n))`
-/

namespace A063018.P355588479435240399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A063031 n + A063024 n).toNat

end

end A063018.P355588479435240399

/-! ## A063018.P11053234248523455072

`A025480(A063031(n)+A063024(n))`
-/

namespace A063018.P11053234248523455072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A063031 n + A063024 n).toNat

end

end A063018.P11053234248523455072

/-! ## A063018.P15442518813634529370

`A078898(A063031(n)+A063024(n))`
-/

namespace A063018.P15442518813634529370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A063031 n + A063024 n).toNat

end

end A063018.P15442518813634529370

/-! ## A063018.P16418316434378994322

`A110654(A063031(n)+A063024(n))`
-/

namespace A063018.P16418316434378994322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A063031 n + A063024 n).toNat

end

end A063018.P16418316434378994322

/-!
# A063019: Reversion of y - y^2 + y^3 - y^4.

The programs for A063019, there is no canonical definition to state claims against.
-/

/-! ## A063019.P9890303130345152816

`A292751(n)/n!`
-/

namespace A063019.P9890303130345152816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292751 n : ℚ) / (Nat.factorial n : ℚ)

end

end A063019.P9890303130345152816

/-! ## A063019.P13133661862168406360

`A292751(n)/A000142(n)`
-/

namespace A063019.P13133661862168406360
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292751 n : ℚ) / (A000142 n : ℚ)

end

end A063019.P13133661862168406360

/-! ## A063019.P5205601484996701418

`A292751(n)/Δ[A003422(n)]`
-/

namespace A063019.P5205601484996701418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292751 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A063019.P5205601484996701418

/-! ## A063019.P3764730334940790194

`A292751(n)/A131758(∑[n]+n)`
-/

namespace A063019.P3764730334940790194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292751 n : ℚ) / (A131758 (∑ j ∈ Finset.range (n + 1), f1 j + n) : ℚ)

end

end A063019.P3764730334940790194

/-! ## A063019.P6984788870408196107

`A292751(n)/A143084(A000217(n))`
-/

namespace A063019.P6984788870408196107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292751 n : ℚ) / (A143084 (A000217 n).toNat : ℚ)

end

end A063019.P6984788870408196107

/-!
# A063020: Reversion of y - y^2 - y^3 + y^4.

The programs for A063020, there is no canonical definition to state claims against.
-/

/-! ## A063020.P9847789541379665844

`A004525(A063032(n)+A063027(n))`
-/

namespace A063020.P9847789541379665844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A063032 n + A063027 n).toNat

end

end A063020.P9847789541379665844

/-! ## A063020.P6856143057864943470

`A004526(A063032(n)+A063027(n))`
-/

namespace A063020.P6856143057864943470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A063032 n + A063027 n).toNat

end

end A063020.P6856143057864943470

/-! ## A063020.P12913941349062715110

`A025480(A063032(n)+A063027(n))`
-/

namespace A063020.P12913941349062715110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A063032 n + A063027 n).toNat

end

end A063020.P12913941349062715110

/-! ## A063020.P2325003644828501310

`A026741(A063032(n)+A063027(n))`
-/

namespace A063020.P2325003644828501310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A063032 n + A063027 n).toNat

end

end A063020.P2325003644828501310

/-! ## A063020.P16034640412916731525

`A078898(A063032(n)+A063027(n))`
-/

namespace A063020.P16034640412916731525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A063032 n + A063027 n).toNat

end

end A063020.P16034640412916731525

/-!
# A063021: Reversion of y - y^2 - y^5.

The programs for A063021, there is no canonical definition to state claims against.
-/

/-! ## A063021.P3634162764571980615

`∑[A187187(A076866(n)+1)-A168049(n)]`
-/

namespace A063021.P3634162764571980615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187187 (A076866 n + 1).toNat - A168049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063021.P3634162764571980615

/-! ## A063021.P2488994286756617823

`∑[A187188(A261894(n+1))-A168049(n)]`
-/

namespace A063021.P2488994286756617823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187188 (A261894 (n + 1)).toNat - A168049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063021.P2488994286756617823

/-! ## A063021.P4212522017898355610

`A189175(A152947(n+1))%A092048(n+1)`
-/

namespace A063021.P4212522017898355610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A189175 (A152947 (n + 1)).toNat) (A092048 (n + 1))

end

end A063021.P4212522017898355610

/-! ## A063021.P18370420401723181556

`A046155(A002467(n))`
-/

namespace A063021.P18370420401723181556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046155 (A002467 n).toNat

end

end A063021.P18370420401723181556

/-!
# A063022: Reversion of y - y^2 - y^3 - y^5.

The programs for A063022, there is no canonical definition to state claims against.
-/

/-! ## A063022.P6294771895393625650

`A371713(A028310(n))%A107649(n+1)`
-/

namespace A063022.P6294771895393625650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A371713 (A028310 n).toNat) (A107649 (n + 1))

end

end A063022.P6294771895393625650

/-! ## A063022.P17840574557171055938

`A242748(A150652(n))`
-/

namespace A063022.P17840574557171055938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242748 (A150652 n).toNat

end

end A063022.P17840574557171055938

/-! ## A063022.P6280470246835681903

`A008676(A149060(n+1))`
-/

namespace A063022.P6280470246835681903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (A149060 (n + 1)).toNat

end

end A063022.P6280470246835681903

/-!
# A063023: Reversion of y - y^2 - y^4 - y^5.

The programs for A063023, there is no canonical definition to state claims against.
-/

/-! ## A063023.P15694189267748985343

`A008617(A242622(n+1))`
-/

namespace A063023.P15694189267748985343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A242622 (n + 1)).toNat

end

end A063023.P15694189267748985343

/-! ## A063023.P15018249891993735145

`∑[A008647(abs(A276666(n)))]`
-/

namespace A063023.P15018249891993735145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 |A276666 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063023.P15018249891993735145

/-!
# A063024: Reversion of y - y^2 - y^3 - y^4 - y^5.

The programs for A063024, there is no canonical definition to state claims against.
-/

/-! ## A063024.P16777835062485245197

`A005843(A063018(n))-A063031(n)`
-/

namespace A063024.P16777835062485245197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A063018 n).toNat - A063031 n

end

end A063024.P16777835062485245197

/-! ## A063024.P1678564106571110806

`A008612(or(A005230(n+1), A134045(n)))`
-/

namespace A063024.P1678564106571110806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (Int.lor (A005230 (n + 1)) (A134045 n)).toNat

end

end A063024.P1678564106571110806

/-! ## A063024.P14821200206776964828

`A318577(2^n)-floor(n/6)`
-/

namespace A063024.P14821200206776964828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318577 (2 ^ n) - ⌊(n : ℚ) / 6⌋

end

end A063024.P14821200206776964828

/-!
# A063025: Reversion of y - y^2 + y^3 - y^4 - y^5.

The programs for A063025, there is no canonical definition to state claims against.
-/

/-! ## A063025.P8939397132264738189

`A145456(A145461(n+2))+A063019(n)`
-/

namespace A063025.P8939397132264738189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145456 (A145461 (n + 2)).toNat + A063019 n

end

end A063025.P8939397132264738189

/-! ## A063025.P15669336813092217880

`A145456(A145461(n+2))+A292751(n)/n!`
-/

namespace A063025.P15669336813092217880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145456 (A145461 (n + 2)).toNat : ℚ) + (A292751 n : ℚ) / (Nat.factorial n : ℚ)

end

end A063025.P15669336813092217880

/-! ## A063025.P11821275129976964790

`A033183(A270613(3*n+1))*A181196(n+1)`
-/

namespace A063025.P11821275129976964790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033183 (A270613 (3 * n + 1)).toNat * A181196 (n + 1)

end

end A063025.P11821275129976964790

/-!
# A063026: Reversion of y - y^2 + y^4 - y^5.

The programs for A063026, there is no canonical definition to state claims against.
-/

/-! ## A063026.P3312826863857868207

`∑[A024317(5+A343909(n))]`
-/

namespace A063026.P3312826863857868207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024317 (5 + A343909 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063026.P3312826863857868207

/-! ## A063026.P1775752806369457364

`A185714(2*(A097085(n)+2))`
-/

namespace A063026.P1775752806369457364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185714 (2 * (A097085 n + 2)).toNat

end

end A063026.P1775752806369457364

/-! ## A063026.P16458822554164344140

`A257639(∑[A103941(n)])%(2^n)`
-/

namespace A063026.P16458822554164344140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103941 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A257639 (∑ j ∈ Finset.range (n + 1), f1 j).toNat) (2 ^ n : ℤ)

end

end A063026.P16458822554164344140

/-! ## A063026.P13710283108481567755

`A003056(A003510(n)-A097899(n))`
-/

namespace A063026.P13710283108481567755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A003510 n - A097899 n).toNat

end

end A063026.P13710283108481567755

/-! ## A063026.P18292840311041355074

`A055086(A064095(n))-A096751(n)`
-/

namespace A063026.P18292840311041355074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A064095 n).toNat - A096751 n

end

end A063026.P18292840311041355074

/-!
# A063027: Reversion of y - y^2 - y^3 + y^4 - y^5.

The programs for A063027, there is no canonical definition to state claims against.
-/

/-! ## A063027.P15459571356598520384

`A005041(round(ϕ*a(n-1))²)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A063027.P15459571356598520384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  A005041 (SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ)) ^ 2).toNat

end

end A063027.P15459571356598520384

/-! ## A063027.P8358947031045819442

`A008651(A105872(n+1))`
-/

namespace A063027.P8358947031045819442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A105872 (n + 1)).toNat

end

end A063027.P8358947031045819442

/-! ## A063027.P1488727245484038047

`A085858(A343565(n+2))`
-/

namespace A063027.P1488727245484038047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085858 (A343565 (n + 2)).toNat

end

end A063027.P1488727245484038047

/-!
# A063028: Reversion of x - x^2 + x^5.

The programs for A063028, there is no canonical definition to state claims against.
-/

/-! ## A063028.P3954350817955537428

`A165190(A057960(n+1))`
-/

namespace A063028.P3954350817955537428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (A057960 (n + 1)).toNat

end

end A063028.P3954350817955537428

/-! ## A063028.P12662397435297461177

`A307789(n)-A340998(A000678(n))`
-/

namespace A063028.P12662397435297461177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307789 n - A340998 ((A000678 n).toNat + 140)

end

end A063028.P12662397435297461177

/-!
# A063029: Reversion of y - y^2 - y^3 + y^5.

The programs for A063029, there is no canonical definition to state claims against.
-/

/-! ## A063029.P12839460346287059443

`A103221(A095980(n)+A066258(n))`
-/

namespace A063029.P12839460346287059443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A095980 n + A066258 n).toNat

end

end A063029.P12839460346287059443

/-! ## A063029.P8811291785358853752

`A008616(A249946(n)+A062510(n))`
-/

namespace A063029.P8811291785358853752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A249946 n + A062510 n).toNat

end

end A063029.P8811291785358853752

/-! ## A063029.P14906035213253793080

`A008615(or(A295760(n+1), A329665(n)))`
-/

namespace A063029.P14906035213253793080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (Int.lor (A295760 (n + 1)) (A329665 n)).toNat

end

end A063029.P14906035213253793080

/-!
# A063030: Reversion of y - y^2 - y^4 + y^5.

The programs for A063030, there is no canonical definition to state claims against.
-/

/-! ## A063030.P8738738301759603094

`A372531(∏{digits}[n, gcd(#, #!²)])%A083766(n+1)`
-/

namespace A063030.P8738738301759603094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372531 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.gcd x (Nat.factorial x ^ 2)).prod) (A083766 (n + 1))

end

end A063030.P8738738301759603094

/-! ## A063030.P16455055254499090420

`A332249(A268172(n)²)`
-/

namespace A063030.P16455055254499090420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332249 (A268172 n ^ 2).toNat

end

end A063030.P16455055254499090420

/-! ## A063030.P6892495166658551600

`A008617(A137398(n+2))`
-/

namespace A063030.P6892495166658551600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008617 (A137398 (n + 2)).toNat

end

end A063030.P6892495166658551600

/-!
# A063031: Reversion of y - y^2 - y^3 - y^4 + y^5.

The programs for A063031, there is no canonical definition to state claims against.
-/

/-! ## A063031.P1345946756319232799

`A005843(A063018(n))-A063024(n)`
-/

namespace A063031.P1345946756319232799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A063018 n).toNat - A063024 n

end

end A063031.P1345946756319232799

/-! ## A063031.P15255269373878799572

`A008676(xor(3, A151064(n)))`
-/

namespace A063031.P15255269373878799572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (Int.xor 3 (A151064 n)).toNat

end

end A063031.P15255269373878799572

/-! ## A063031.P11651994083699944744

`A033182(xor(6, A072263(n)))`
-/

namespace A063031.P11651994083699944744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (Int.xor 6 (A072263 n)).toNat

end

end A063031.P11651994083699944744

/-!
# A063032: Reversion of y - y^2 - y^3 + y^4 + y^5.

The programs for A063032, there is no canonical definition to state claims against.
-/

/-! ## A063032.P12450553747084139137

`A195174(A323229(n)-A122092(n))`
-/

namespace A063032.P12450553747084139137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195174 (A323229 n - A122092 n).toNat

end

end A063032.P12450553747084139137

/-! ## A063032.P11587656134509174649

`A052709(n)-A241771(A059893(n+1))`
-/

namespace A063032.P11587656134509174649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052709 n - A241771 (A059893 (n + 1)).toNat

end

end A063032.P11587656134509174649

/-! ## A063032.P2090944478776493496

`A052709(n)-A052709(A301576(n+1))`
-/

namespace A063032.P2090944478776493496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052709 n - A052709 (A301576 (n + 1)).toNat

end

end A063032.P2090944478776493496

/-!
# A063035: Number of integers <= 10^n that contain a square factor (i.e., belong to A013929).

The programs for A063035, there is no canonical definition to state claims against.
-/

/-! ## A063035.P10112443927787995266

`10^(n+1)-A071172(n+1)`
-/

namespace A063035.P10112443927787995266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ (n + 1) : ℤ) - A071172 (n + 1)

end

end A063035.P10112443927787995266

/-! ## A063035.P14721515671264104206

`A381391(n+1)+A267574(n+1)`
-/

namespace A063035.P14721515671264104206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381391 (n + 1) + A267574 (n + 1)

end

end A063035.P14721515671264104206

/-! ## A063035.P722776699096938468

`A267712(n+1)+A381391(n+1)-A006880(n+1)`
-/

namespace A063035.P722776699096938468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267712 (n + 1) + (A381391 (n + 1) - A006880 (n + 1))

end

end A063035.P722776699096938468

/-!
# A063036: Difference between average of smallest prime greater than n^3 and largest prime less than (n+1)^3 and n-th pronic [=n(n+1)].

The programs for A063036, there is no canonical definition to state claims against.
-/

/-! ## A063036.P6823007653301684678

`A055086(A282224(2*(n+2)))+(2*(n+1))²`
-/

namespace A063036.P6823007653301684678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A282224 (2 * (n + 2))).toNat + ((2 * (n + 1)) ^ 2 : ℤ)

end

end A063036.P6823007653301684678

/-!
# A063037: Numbers without 3 consecutive equal binary digits.

The programs for A063037, the canonical program `A063037.P8126518578568400068` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063037 has offset 1).

The definition of A063037 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063037.P8126518578568400068

`∪[A000975(n), A037969(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A063037

/-- `∪[A000975(n), A037969(n+1)]` -/
def P8126518578568400068.Spec : Prop :=
  ∀ n, (P8126518578568400068.a n : ℤ) = A063037 (n + 1)

theorem P8126518578568400068.correct : P8126518578568400068.Spec := by
  intro n
  simp only [A063037, Nat.add_sub_cancel]

end A063037

/-! ## A063037.P14639521254286406597

`∪[A037969(n+1), A086638(n)]`
-/

namespace A063037.P14639521254286406597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086638 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A063037.P14639521254286406597

namespace A063037

/-- `∪[A037969(n+1), A086638(n)]` -/
def P14639521254286406597.Spec : Prop :=
  ∀ n, (P14639521254286406597.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P16323256688116827165

`∪[A037969(n+1), A138587(n)]`
-/

namespace A063037.P16323256688116827165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138587 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A063037.P16323256688116827165

namespace A063037

/-- `∪[A037969(n+1), A138587(n)]` -/
def P16323256688116827165.Spec : Prop :=
  ∀ n, (P16323256688116827165.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P3548895666550049677

`A003726(A356899(n+1)+1)`
-/

namespace A063037.P3548895666550049677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003726 (A356899 (n + 1) + 1).toNat

end

end A063037.P3548895666550049677

namespace A063037

/-- `A003726(A356899(n+1)+1)` -/
def P3548895666550049677.Spec : Prop :=
  ∀ n, P3548895666550049677.a n = A063037 (n + 1)

end A063037

/-! ## A063037.P7812994576209188207

`A003796(A356899(n+1)+1)`
-/

namespace A063037.P7812994576209188207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003796 (A356899 (n + 1) + 1).toNat

end

end A063037.P7812994576209188207

namespace A063037

/-- `A003796(A356899(n+1)+1)` -/
def P7812994576209188207.Spec : Prop :=
  ∀ n, P7812994576209188207.a n = A063037 (n + 1)

end A063037

/-! ## A063037.P4174667503213812309

`∩[A003726(n+1), A003796(n+1)]`
-/

namespace A063037.P4174667503213812309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003726 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003796 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063037.P4174667503213812309

namespace A063037

/-- `∩[A003726(n+1), A003796(n+1)]` -/
def P4174667503213812309.Spec : Prop :=
  ∀ n, (P4174667503213812309.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P13089021431174186416

`comp[A136037(n+1)]`
-/

namespace A063037.P13089021431174186416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136037 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063037.P13089021431174186416

namespace A063037

/-- `comp[A136037(n+1)]` -/
def P13089021431174186416.Spec : Prop :=
  ∀ n, (P13089021431174186416.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P16783915852126408431

`lt[A284559(n), 3]`
-/

namespace A063037.P16783915852126408431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284559 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A063037.P16783915852126408431

namespace A063037

/-- `lt[A284559(n), 3]` -/
def P16783915852126408431.Spec : Prop :=
  ∀ n, (P16783915852126408431.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P16649199238434548136

`eq[1, A004526(A284559(n)+1)]`
-/

namespace A063037.P16649199238434548136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A284559 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063037.P16649199238434548136

namespace A063037

/-- `eq[1, A004526(A284559(n)+1)]` -/
def P16649199238434548136.Spec : Prop :=
  ∀ n, (P16649199238434548136.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P3825105721048362452

`eq[2, A168587(A284559(n)+1)]`
-/

namespace A063037.P3825105721048362452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168587 (A284559 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063037.P3825105721048362452

namespace A063037

/-- `eq[2, A168587(A284559(n)+1)]` -/
def P3825105721048362452.Spec : Prop :=
  ∀ n, (P3825105721048362452.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P1544715265525123994

`eq[2, A208864(A284559(n)+1)]`
-/

namespace A063037.P1544715265525123994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208864 (A284559 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063037.P1544715265525123994

namespace A063037

/-- `eq[2, A208864(A284559(n)+1)]` -/
def P1544715265525123994.Spec : Prop :=
  ∀ n, (P1544715265525123994.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P9958540841893256348

`eq[1, A261031(A284559(n)-1)]`
-/

namespace A063037.P9958540841893256348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261031 (A284559 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063037.P9958540841893256348

namespace A063037

/-- `eq[1, A261031(A284559(n)-1)]` -/
def P9958540841893256348.Spec : Prop :=
  ∀ n, (P9958540841893256348.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P6180990976447569296

`eq[2, A267649(A284559(n)-1)]`
-/

namespace A063037.P6180990976447569296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267649 (A284559 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063037.P6180990976447569296

namespace A063037

/-- `eq[2, A267649(A284559(n)-1)]` -/
def P6180990976447569296.Spec : Prop :=
  ∀ n, (P6180990976447569296.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P18404393361755414025

`eq[2, A300404(A284559(n)-1)]`
-/

namespace A063037.P18404393361755414025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300404 (A284559 n - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063037.P18404393361755414025

namespace A063037

/-- `eq[2, A300404(A284559(n)-1)]` -/
def P18404393361755414025.Spec : Prop :=
  ∀ n, (P18404393361755414025.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P8585975243165479295

`eq[1, A284559(5*A284559(n))]`
-/

namespace A063037.P8585975243165479295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284559 (5 * A284559 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063037.P8585975243165479295

namespace A063037

/-- `eq[1, A284559(5*A284559(n))]` -/
def P8585975243165479295.Spec : Prop :=
  ∀ n, (P8585975243165479295.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P4276887400969042159

`eq[A284559(n), A323174(A284559(n)²)]`
-/

namespace A063037.P4276887400969042159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284559 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323174 (A284559 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063037.P4276887400969042159

namespace A063037

/-- `eq[A284559(n), A323174(A284559(n)²)]` -/
def P4276887400969042159.Spec : Prop :=
  ∀ n, (P4276887400969042159.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P4288844903075611086

`eq[A000120(A284559(n)+1), A284559(n)]`
-/

namespace A063037.P4288844903075611086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A284559 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284559 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063037.P4288844903075611086

namespace A063037

/-- `eq[A000120(A284559(n)+1), A284559(n)]` -/
def P4288844903075611086.Spec : Prop :=
  ∀ n, (P4288844903075611086.a n : ℤ) = A063037 (n + 1)

end A063037

/-! ## A063037.P18233199528740977103

`eq[A002260(A284559(n)+1), A284559(n)]`
-/

namespace A063037.P18233199528740977103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A284559 n + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284559 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A063037.P18233199528740977103

namespace A063037

/-- `eq[A002260(A284559(n)+1), A284559(n)]` -/
def P18233199528740977103.Spec : Prop :=
  ∀ n, (P18233199528740977103.a n : ℤ) = A063037 (n + 1)

end A063037

/-!
# A063038: a(n) = floor(n*sqrt(n)) - d(n), where d(n) is the number of divisors function.

The programs for A063038, the canonical program `A063038.P10011791712976178041` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063038 has offset 1).

The definition of A063038 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063038.P10011791712976178041

`A000093(n+1)-A000005(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A063038

/-- `A000093(n+1)-A000005(n+1)` -/
def P10011791712976178041.Spec : Prop :=
  ∀ n, P10011791712976178041.a n = A063038 (n + 1)

theorem P10011791712976178041.correct : P10011791712976178041.Spec := by
  intro n
  simp only [A063038, Nat.add_sub_cancel]

end A063038

/-! ## A063038.P881736223435151819

`A000196((n+1)^3)-A000005(n+1)`
-/

namespace A063038.P881736223435151819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 ((n + 1) ^ 3) - A000005 (n + 1)

end

end A063038.P881736223435151819

namespace A063038

/-- `A000196((n+1)^3)-A000005(n+1)` -/
def P881736223435151819.Spec : Prop :=
  ∀ n, P881736223435151819.a n = A063038 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P881736223435151819.correct : P881736223435151819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063038] [A063038.P881736223435151819.a, A063038.P10011791712976178041.a] [A000005, A000005.P16091521709108585461.a, A000093, A000093.P17445405278724815419.a, A000196, A000196.P15434771586934192083.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A063038

/-! ## A063038.P2639740338511323366

`floor(sqrt((n+1)^3)-∏{e}[n+1, #+1])`
-/

namespace A063038.P2639740338511323366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((n + 1) ^ 3 : ℝ) - ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℝ)⌋

end

end A063038.P2639740338511323366

namespace A063038

/-- `floor(sqrt((n+1)^3)-∏{e}[n+1, #+1])` -/
def P2639740338511323366.Spec : Prop :=
  ∀ n, P2639740338511323366.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P6916074706189040358

`floor((n+1)^(3/2))-∏{e}[n+1, #+1]`
-/

namespace A063038.P6916074706189040358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) ^ ((3 : ℚ) / 2 : ℝ)⌋ - ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A063038.P6916074706189040358

namespace A063038

/-- `floor((n+1)^(3/2))-∏{e}[n+1, #+1]` -/
def P6916074706189040358.Spec : Prop :=
  ∀ n, P6916074706189040358.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P4538168240873705786

`floor(sqrt((n+1)^3))-2^∑{e}[n+1, log2(#+1)]`
-/

namespace A063038.P4538168240873705786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt ((n + 1) ^ 3) : ℝ) - (2 : ℝ) ^ (∑ p ∈ Nat.primeFactors (f1 n), Real.logb 2 (Nat.factorization (f1 n) p + 1 : ℝ))

end

end A063038.P4538168240873705786

namespace A063038

/-- `floor(sqrt((n+1)^3))-2^∑{e}[n+1, log2(#+1)]` -/
def P4538168240873705786.Spec : Prop :=
  ∀ n, P4538168240873705786.a n = (A063038 (n + 1) : ℝ)

end A063038

/-! ## A063038.P75727559725629329

`floor(sqrt((n+1)^3))-Δ[A006218(n)]`
-/

namespace A063038.P75727559725629329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt ((n + 1) ^ 3) : ℤ) - (f1 (n + 1) - f1 n)

end

end A063038.P75727559725629329

namespace A063038

/-- `floor(sqrt((n+1)^3))-Δ[A006218(n)]` -/
def P75727559725629329.Spec : Prop :=
  ∀ n, P75727559725629329.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P15846345805099076259

`floor(sqrt((n+1)^3))-Δ[A054519(n)]`
-/

namespace A063038.P15846345805099076259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt ((n + 1) ^ 3) : ℤ) - (f1 (n + 1) - f1 n)

end

end A063038.P15846345805099076259

namespace A063038

/-- `floor(sqrt((n+1)^3))-Δ[A054519(n)]` -/
def P15846345805099076259.Spec : Prop :=
  ∀ n, P15846345805099076259.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P17089064709936005855

`floor(sqrt((n+1)^3))-(∑{d}[n+1, 1-A000010(#)]+n+1)`
-/

namespace A063038.P17089064709936005855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt ((n + 1) ^ 3) : ℤ) - (∑ d ∈ Nat.divisors (f1 n), (1 - A000010 d) + (n + 1 : ℤ))

end

end A063038.P17089064709936005855

namespace A063038

/-- `floor(sqrt((n+1)^3))-(∑{d}[n+1, 1-A000010(#)]+n+1)` -/
def P17089064709936005855.Spec : Prop :=
  ∀ n, P17089064709936005855.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P2585538402509145817

`∑[A035936(n)]-A000005(n+1)`
-/

namespace A063038.P2585538402509145817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035936 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000005 (n + 1)

end

end A063038.P2585538402509145817

namespace A063038

/-- `∑[A035936(n)]-A000005(n+1)` -/
def P2585538402509145817.Spec : Prop :=
  ∀ n, P2585538402509145817.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P3894819751486125394

`A065608(n+1)+A055682(n+1)`
-/

namespace A063038.P3894819751486125394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065608 (n + 1) + A055682 (n + 1)

end

end A063038.P3894819751486125394

namespace A063038

/-- `A065608(n+1)+A055682(n+1)` -/
def P3894819751486125394.Spec : Prop :=
  ∀ n, P3894819751486125394.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P9690354763106774815

`A186146(n+1)-A062249(n+1)`
-/

namespace A063038.P9690354763106774815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186146 (n + 1) - A062249 (n + 1)

end

end A063038.P9690354763106774815

namespace A063038

/-- `A186146(n+1)-A062249(n+1)` -/
def P9690354763106774815.Spec : Prop :=
  ∀ n, P9690354763106774815.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P16218424363031310268

`A000203(n+1)+A055682(n+1)-A000005(n+1)`
-/

namespace A063038.P16218424363031310268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A055682 (n + 1) - A000005 (n + 1))

end

end A063038.P16218424363031310268

namespace A063038

/-- `A000203(n+1)+A055682(n+1)-A000005(n+1)` -/
def P16218424363031310268.Spec : Prop :=
  ∀ n, P16218424363031310268.a n = A063038 (n + 1)

end A063038

/-! ## A063038.P14126932289421632916

`abs(A000005(n+1)-sqrt(A065733(n+1)))`
-/

namespace A063038.P14126932289421632916
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  |(A000005 (n + 1) : ℝ) - Real.sqrt (A065733 (n + 1) : ℝ)|

end

end A063038.P14126932289421632916

namespace A063038

/-- `abs(A000005(n+1)-sqrt(A065733(n+1)))` -/
def P14126932289421632916.Spec : Prop :=
  ∀ n, P14126932289421632916.a n = (A063038 (n + 1) : ℝ)

end A063038

/-!
# A063039: LCM of unsigned Stirling numbers of the first kind, s(n,k) for 1 <= k <= n; s(n,k) = number of permutations of {1,2,..,n} with k cycles.

The programs for A063039, there is no canonical definition to state claims against.
-/

/-! ## A063039.P8137702584408555887

`A071625(A042718(n))*A354479(n+1)`
-/

namespace A063039.P8137702584408555887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071625 (A042718 n).toNat * A354479 (n + 1)

end

end A063039.P8137702584408555887

/-! ## A063039.P5888055656664405596

`lcm(A045778(A027608(n)), A354479(n+1))`
-/

namespace A063039.P5888055656664405596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A045778 (A027608 n).toNat) (A354479 (n + 1))

end

end A063039.P5888055656664405596

/-! ## A063039.P5325647407308859572

`A090822(A001160(n+1))*A112289(n+1)`
-/

namespace A063039.P5325647407308859572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090822 (A001160 (n + 1)).toNat * A112289 (n + 1)

end

end A063039.P5325647407308859572

/-!
# A063042: Collatz-2 (A063041) trajectory starting at 3.

The programs for A063042, the canonical program `A063042.P13782016128077578882` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063042 has offset 0).

The definition of A063042 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063042.P9358732161349667527

`A063041(a(n-1))` with `a(0)=3`
-/

namespace A063042.P9358732161349667527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A063041 (a (n - 1)).toNat

end

end A063042.P9358732161349667527

namespace A063042

/-- `A063041(a(n-1))` -/
def P9358732161349667527.Spec : Prop :=
  ∀ n, P9358732161349667527.a n = A063042 n

end A063042

/-! ## A063042.P13782016128077578882

`a(n-5)` with `a(0)=3, a(1)=7, a(2)=36, a(3)=18, a(4)=9`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063042

/-- `a(n-5)` -/
def P13782016128077578882.Spec : Prop :=
  ∀ n, (P13782016128077578882.a n : ℤ) = A063042 n

theorem P13782016128077578882.correct : P13782016128077578882.Spec := by
  intro n
  simp only [A063042]

end A063042

/-!
# A063043: Collatz-2 (A063041) trajectory starting at 17.

The programs for A063043, there is no canonical definition to state claims against.
-/

/-! ## A063043.P6084666819291685725

`A063041(a(n-1))` with `a(0)=17`
-/

namespace A063043.P6084666819291685725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [17] fun n a =>
  A063041 (a (n - 1)).toNat

end

end A063043.P6084666819291685725

/-!
# A063044: Collatz-2 (A063041) trajectory starting at 29.

The programs for A063044, there is no canonical definition to state claims against.
-/

/-! ## A063044.P441339726830329042

`A063041(a(n-1))` with `a(0)=29`
-/

namespace A063044.P441339726830329042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [29] fun n a =>
  A063041 (a (n - 1)).toNat

end

end A063044.P441339726830329042

/-!
# A063045: Largest value in Collatz-2 (A063041) trajectory starting at n.

The programs for A063045, there is no canonical definition to state claims against.
-/

/-! ## A063045.P1120819620403121672

`A204106(A003639(n+1)^A086847(n+1))`
-/

namespace A063045.P1120819620403121672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204106 (SequenceMachineLib.roundAway ((A003639 (n + 1) : ℚ) ^ (A086847 (n + 1) : ℤ))).toNat

end

end A063045.P1120819620403121672

/-! ## A063045.P3189815270036908788

`A286529(A281996(n+2))²`
-/

namespace A063045.P3189815270036908788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286529 (A281996 (n + 2)).toNat ^ 2

end

end A063045.P3189815270036908788

/-! ## A063045.P18221020414331821856

`A278238(or(49, A278238(n+1)))`
-/

namespace A063045.P18221020414331821856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278238 (Int.lor 49 (A278238 (n + 1))).toNat

end

end A063045.P18221020414331821856

/-! ## A063045.P375718399728164226

`A288488(∏{p}[A030129(n+4)+1, #-1]+1)`
-/

namespace A063045.P375718399728164226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030129 (n + 4) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288488 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((p : ℤ) - 1) + 1).toNat

end

end A063045.P375718399728164226

/-! ## A063045.P3584565425059830141

`A081445(gcd(A054541(n+1), A349155(3*n+1)))`
-/

namespace A063045.P3584565425059830141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081445 (Int.gcd (A054541 (n + 1)) (A349155 (3 * n + 1)))

end

end A063045.P3584565425059830141

/-!
# A063047: Minimum m where (c_n)^m is mutinous (i.e., part of sequence A027854), where c_n is the n-th positive integer not a prime power.

The programs for A063047, there is no canonical definition to state claims against.
-/

/-! ## A063047.P16237961087765130945

`A116178(2*n)+A106036(A089637(n))`
-/

namespace A063047.P16237961087765130945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116178 (2 * n) + A106036 (A089637 n).toNat

end

end A063047.P16237961087765130945

/-! ## A063047.P16331220544874806535

`A211097(A387138(2*(n+2))+A136707(n))`
-/

namespace A063047.P16331220544874806535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211097 (A387138 (2 * (n + 2)) + A136707 n).toNat

end

end A063047.P16331220544874806535

/-! ## A063047.P6940160589909232873

`gcd(A064415(3*n+5), A316470(A187473(2*n+3)))`
-/

namespace A063047.P6940160589909232873
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A064415 (3 * n + 5)) (A316470 (A187473 (2 * n + 3)).toNat)

end

end A063047.P6940160589909232873

/-!
# A063048: Numbers n such that the Reverse and Add! trajectory of n (presumably) does not reach a palindrome and does not join the trajectory of any term m < n.

The programs for A063048, there is no canonical definition to state claims against.
-/

/-! ## A063048.P10468849031542653480

`record[gcd(A023108(n+1), A306359(n+1))]`
-/

namespace A063048.P10468849031542653480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A023108 (n + 1)) (A306359 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063048.P10468849031542653480

/-! ## A063048.P9646789297547455840

`record[A244568(A088753(n+1))]`
-/

namespace A063048.P9646789297547455840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244568 (A088753 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063048.P9646789297547455840

/-!
# A063049: Integers n > 196 such that the 'Reverse and Add!' trajectory of n joins the trajectory of 196.

The programs for A063049, there is no canonical definition to state claims against.
-/

/-! ## A063049.P13999542253375459613

`filter[A023108(n+2), A316343(#)]`
-/

namespace A063049.P13999542253375459613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023108 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A316343 (f1 j).toNat = 1) n)

end

end A063049.P13999542253375459613

/-! ## A063049.P3692623761310136714

`A023108(lt[A178470(n), A007094(n)])`
-/

namespace A063049.P3692623761310136714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178470 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007094 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023108 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A063049.P3692623761310136714

/-! ## A063049.P14240565951645308414

`A023108(A032559(n+2))`
-/

namespace A063049.P14240565951645308414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023108 (A032559 (n + 2)).toNat

end

end A063049.P14240565951645308414

/-!
# A063050: a(n) = number of 'Reverse and Add!' operations that have to be applied to the n-th term of A063049 in order to obtain a term in the trajectory of 196.

The programs for A063050, there is no canonical definition to state claims against.
-/

/-! ## A063050.P17973082153129296806

`A331843(A163901(n)%A237593(n+1))`
-/

namespace A063050.P17973082153129296806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331843 (Int.tmod (A163901 n) (A237593 (n + 1))).toNat

end

end A063050.P17973082153129296806

/-! ## A063050.P9068430148049038438

`A333805(A348653(n)+A210941(2*n+3))`
-/

namespace A063050.P9068430148049038438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333805 (A348653 n + A210941 (2 * n + 3)).toNat

end

end A063050.P9068430148049038438

/-! ## A063050.P11175479855324033394

`A298307(A366152(n)%A166478(2*n+5))`
-/

namespace A063050.P11175479855324033394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298307 (Int.tmod (A366152 n) (A166478 (2 * n + 5))).toNat

end

end A063050.P11175479855324033394

/-! ## A063050.P8971085073610566920

`A128915(C(A007318(n), A324848(3*n+2)))`
-/

namespace A063050.P8971085073610566920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128915 (Nat.choose (A007318 n).toNat (A324848 (3 * n + 2)).toNat)

end

end A063050.P8971085073610566920

/-! ## A063050.P7543737264591594437

`A000700(A373127(2*(n+2))+A303401(n+1))`
-/

namespace A063050.P7543737264591594437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (A373127 (2 * (n + 2)) + A303401 (n + 1)).toNat

end

end A063050.P7543737264591594437

/-!
# A063051: 'Reverse and Add!' trajectory of 879.

The programs for A063051, there is no canonical definition to state claims against.
-/

/-! ## A063051.P1135790420072077839

`A056964(a(n-1))` with `a(0)=879`
-/

namespace A063051.P1135790420072077839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [879] fun n a =>
  A056964 (a (n - 1)).toNat

end

end A063051.P1135790420072077839

/-!
# A063053: a(n) = number of 'Reverse and Add!' operations that have to be applied to the n-th term of A063052 in order to obtain a term in the trajectory of 879.

The programs for A063053, there is no canonical definition to state claims against.
-/

/-! ## A063053.P3976268204139285345

`and(A107813(n+1), A337206(A049455(n+1)))`
-/

namespace A063053.P3976268204139285345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107813 (n + 1)) (A337206 (A049455 (n + 1)).toNat)

end

end A063053.P3976268204139285345

/-! ## A063053.P13627414709385221468

`A365661(gcd(A003415(n+3), A334265(n+4)))`
-/

namespace A063053.P13627414709385221468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365661 (Int.gcd (A003415 (n + 3)) (A334265 (n + 4)))

end

end A063053.P13627414709385221468

/-! ## A063053.P13924356441200806762

`A340102(A261034(n+3)-A005843(n+2))`
-/

namespace A063053.P13924356441200806762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340102 (A261034 (n + 3) - A005843 (n + 2)).toNat

end

end A063053.P13924356441200806762

/-! ## A063053.P15149037297244852041

`A123221(Δ[A328867(n+5)])`
-/

namespace A063053.P15149037297244852041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328867 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123221 (f1 (n + 1) - f1 n).toNat

end

end A063053.P15149037297244852041

/-! ## A063053.P8301248276227763182

`A339742(gcd(A058034(n), A360557(n+1)))`
-/

namespace A063053.P8301248276227763182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339742 (Int.gcd (A058034 n) (A360557 (n + 1)))

end

end A063053.P8301248276227763182

/-! ## A063053.P10893322688688822795

`A106351(gcd(A038712(n+1), A358683(n+1)))`
-/

namespace A063053.P10893322688688822795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106351 (Int.gcd (A038712 (n + 1)) (A358683 (n + 1)))

end

end A063053.P10893322688688822795

/-! ## A063053.P7110976408981703648

`A056926(∑{e}[A324698(n+1)+1, A166486(#)])`
-/

namespace A063053.P7110976408981703648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324698 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A166486 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A063053.P7110976408981703648

/-! ## A063053.P9765997049982490167

`A000164(floor(A051771(n)/A062401(3*n+2)))`
-/

namespace A063053.P9765997049982490167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 ⌊(A051771 n : ℚ) / (A062401 (3 * n + 2) : ℚ)⌋.toNat

end

end A063053.P9765997049982490167

/-!
# A063059: a(n) = number of 'Reverse and Add!' operations that have to be applied to the n-th term of A063058 in order to obtain a term in the trajectory of 7059.

The programs for A063059, there is no canonical definition to state claims against.
-/

/-! ## A063059.P8298122627932662290

`A022927(11*A124388(n))`
-/

namespace A063059.P8298122627932662290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022927 (11 * A124388 n).toNat

end

end A063059.P8298122627932662290

/-! ## A063059.P11097163504770725198

`gcd(2, A064834(A063058(n)))`
-/

namespace A063059.P11097163504770725198
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A064834 (A063058 n).toNat)

end

end A063059.P11097163504770725198

/-! ## A063059.P6301610026007796161

`gcd(A057331(A090750(n+1)), A108598(n+1))`
-/

namespace A063059.P6301610026007796161
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A057331 (A090750 (n + 1)).toNat) (A108598 (n + 1))

end

end A063059.P6301610026007796161

/-! ## A063059.P9381962785177469527

`A055881(gcd(A043372(n+1), A102677(n))+1)`
-/

namespace A063059.P9381962785177469527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 (Int.gcd (A043372 (n + 1)) (A102677 n) + 1)

end

end A063059.P9381962785177469527

/-!
# A063062: a(n) = number of 'Reverse and Add!' operations that have to be applied to the n-th term of A063061 in order to obtain a term in the trajectory of 10553.

The programs for A063062, there is no canonical definition to state claims against.
-/

/-! ## A063062.P3406491897676529610

`gcd(A010684(A027379(2*(n+7))), A032248(n))`
-/

namespace A063062.P3406491897676529610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010684 (A027379 (2 * (n + 7))).toNat) (A032248 (n + 10))

end

end A063062.P3406491897676529610

/-! ## A063062.P14009131780700604215

`A010684(and(A019565(n), -A007095(n)))`
-/

namespace A063062.P14009131780700604215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 (Int.land (A019565 n) (-A007095 n)).toNat

end

end A063062.P14009131780700604215

/-! ## A063062.P18391563481205229556

`gcd(A001779(n), A010684(A339809(n)+1))`
-/

namespace A063062.P18391563481205229556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001779 n) (A010684 (A339809 n + 1).toNat)

end

end A063062.P18391563481205229556

/-! ## A063062.P12507857435790833278

`gcd(A010684(A075019(1+n)), A032248(n))`
-/

namespace A063062.P12507857435790833278
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010684 (A075019 (1 + n)).toNat) (A032248 (n + 10))

end

end A063062.P12507857435790833278

/-! ## A063062.P7089944251698303366

`or(1, A196563(A359651(n+1)))`
-/

namespace A063062.P7089944251698303366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A196563 (A359651 (n + 1)).toNat)

end

end A063062.P7089944251698303366

/-! ## A063062.P7937862751746348007

`A010684(A007095(n)*A008347(n))`
-/

namespace A063062.P7937862751746348007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 (A007095 n * A008347 n).toNat

end

end A063062.P7937862751746348007

/-! ## A063062.P101731892873684774

`A037227(or(A052382(n+1), A271740(n)))`
-/

namespace A063062.P101731892873684774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037227 (Int.lor (A052382 (n + 1)) (A271740 n)).toNat

end

end A063062.P101731892873684774

/-! ## A063062.P1733964396636687450

`A038712(or(A052382(n+1), A271740(n)))`
-/

namespace A063062.P1733964396636687450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038712 (Int.lor (A052382 (n + 1)) (A271740 n)).toNat

end

end A063062.P1733964396636687450

/-!
# A063065: a(n) = number of 'Reverse and Add!' operations that have to be applied to the n-th term of A063064 in order to obtain a term in the trajectory of 10563.

The programs for A063065, there is no canonical definition to state claims against.
-/

/-! ## A063065.P1989564793708770518

`A363329(A028795(n+1))`
-/

namespace A063065.P1989564793708770518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363329 (A028795 (n + 1)).toNat

end

end A063065.P1989564793708770518

/-! ## A063065.P12019513151891285066

`A136655(∏{e}[A028795(n+1), #])`
-/

namespace A063065.P12019513151891285066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028795 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136655 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A063065.P12019513151891285066

/-! ## A063065.P16684067914724790968

`gcd(A046170(n+1), A336850(n+1))`
-/

namespace A063065.P16684067914724790968
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A046170 (n + 1)) (A336850 (n + 1))

end

end A063065.P16684067914724790968

/-! ## A063065.P4603884313601178706

`gcd(A157754(A028795(n+1)), A324405(n+1))`
-/

namespace A063065.P4603884313601178706
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A157754 (A028795 (n + 1)).toNat) (A324405 (n + 1))

end

end A063065.P4603884313601178706

/-! ## A063065.P10921873367960068955

`gcd(A227455(n+1), A227500(A196158(n+1)))`
-/

namespace A063065.P10921873367960068955
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A227455 (n + 1)) (A227500 (A196158 (n + 1)).toNat)

end

end A063065.P10921873367960068955

/-!
# A063066: Numbers expressible as (a^2-1)(b^2-1).

The programs for A063066, there is no canonical definition to state claims against.
-/

/-! ## A063066.P14620279749004968122

`A050435(n+1)*A267263(A155610(n))`
-/

namespace A063066.P14620279749004968122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050435 (n + 1) * A267263 (A155610 n).toNat

end

end A063066.P14620279749004968122

/-! ## A063066.P2620847001579426171

`A050435(n+1)*A267263(A182176(n))`
-/

namespace A063066.P2620847001579426171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050435 (n + 1) * A267263 (A182176 n).toNat

end

end A063066.P2620847001579426171

/-!
# A063069: Positive integers n such that phi(n) - d(n) = phi(n+1) - d(n+1) where d(n) is the number of divisors of n.

The programs for A063069, there is no canonical definition to state claims against.
-/

/-! ## A063069.P10647985707788672841

`A066219(A160360(n+1)+3)`
-/

namespace A063069.P10647985707788672841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066219 (A160360 (n + 1) + 3).toNat

end

end A063069.P10647985707788672841

/-!
# A063070: a(n) = phi(n) - d(n), where d(n) is the number of divisors function (A000005).

The programs for A063070, the canonical program `A063070.P5416196495209204381` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063070 has offset 1).

The definition of A063070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063070.P7474483319686590862

`∑{d}[n+1, #*A008683((n+1)/#)-1]`
-/

namespace A063070.P7474483319686590862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) * A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat - 1)

end

end A063070.P7474483319686590862

namespace A063070

/-- `∑{d}[n+1, #*A008683((n+1)/#)-1]` -/
def P7474483319686590862.Spec : Prop :=
  ∀ n, P7474483319686590862.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P5416196495209204381

`A000010(n+1)-A000005(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A063070

/-- `A000010(n+1)-A000005(n+1)` -/
def P5416196495209204381.Spec : Prop :=
  ∀ n, P5416196495209204381.a n = A063070 (n + 1)

theorem P5416196495209204381.correct : P5416196495209204381.Spec := by
  intro n
  simp only [A063070, Nat.add_sub_cancel]

end A063070

/-! ## A063070.P637702222903516998

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-∏{e}[n+1, #+1]`
-/

namespace A063070.P637702222903516998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - ((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℚ)

end

end A063070.P637702222903516998

namespace A063070

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-∏{e}[n+1, #+1]` -/
def P637702222903516998.Spec : Prop :=
  ∀ n, P637702222903516998.a n = (A063070 (n + 1) : ℚ)

end A063070

/-! ## A063070.P3349557963635172308

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-∑{d}[n+1, gcd(n, #)]`
-/

namespace A063070.P3349557963635172308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - ((∑ d ∈ Nat.divisors (f3 n), Nat.gcd n d : ℕ) : ℚ)

end

end A063070.P3349557963635172308

namespace A063070

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-∑{d}[n+1, gcd(n, #)]` -/
def P3349557963635172308.Spec : Prop :=
  ∀ n, P3349557963635172308.a n = (A063070 (n + 1) : ℚ)

end A063070

/-! ## A063070.P17403724810391950240

`∑{d}[n+1, #-1]-(∑{d}[n+1, #]-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])`
-/

namespace A063070.P17403724810391950240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), ((d : ℤ) - 1) : ℤ) : ℚ) - (((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℚ) - (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f4 n), ((p : ℤ) - 1) : ℤ) : ℚ))

end

end A063070.P17403724810391950240

namespace A063070

/-- `∑{d}[n+1, #-1]-(∑{d}[n+1, #]-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])` -/
def P17403724810391950240.Spec : Prop :=
  ∀ n, P17403724810391950240.a n = (A063070 (n + 1) : ℚ)

end A063070

/-! ## A063070.P5509321137424997834

`1-A351561(1+n)+n`
-/

namespace A063070.P5509321137424997834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A351561 (1 + n) + (n : ℤ)

end

end A063070.P5509321137424997834

namespace A063070

/-- `1-A351561(1+n)+n` -/
def P5509321137424997834.Spec : Prop :=
  ∀ n, P5509321137424997834.a n = A063070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5509321137424997834.correct : P5509321137424997834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063070] [A063070.P5509321137424997834.a, A063070.P5416196495209204381.a] [A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A351561, A351561.P9711075868512573755.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051953, A051953.P11179276897610979764.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A063070

/-! ## A063070.P15256652162754793843

`∑{d}[n+1, A007431(#)-1]`
-/

namespace A063070.P15256652162754793843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A007431 d - 1)

end

end A063070.P15256652162754793843

namespace A063070

/-- `∑{d}[n+1, A007431(#)-1]` -/
def P15256652162754793843.Spec : Prop :=
  ∀ n, P15256652162754793843.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P14618996075517972889

`Δ[A002088(n)]-∏{e}[n+1, #+1]`
-/

namespace A063070.P14618996075517972889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

end

end A063070.P14618996075517972889

namespace A063070

/-- `Δ[A002088(n)]-∏{e}[n+1, #+1]` -/
def P14618996075517972889.Spec : Prop :=
  ∀ n, P14618996075517972889.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P7695020703730881913

`A000010(n+1)-∏{e}[n+1, #+1]`
-/

namespace A063070.P7695020703730881913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A063070.P7695020703730881913

namespace A063070

/-- `A000010(n+1)-∏{e}[n+1, #+1]` -/
def P7695020703730881913.Spec : Prop :=
  ∀ n, P7695020703730881913.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P12230768368565023769

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-1-A032741(n+1)`
-/

namespace A063070.P12230768368565023769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - 1 - (A032741 (n + 1) : ℚ)

end

end A063070.P12230768368565023769

namespace A063070

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-1-A032741(n+1)` -/
def P12230768368565023769.Spec : Prop :=
  ∀ n, P12230768368565023769.a n = (A063070 (n + 1) : ℚ)

end A063070

/-! ## A063070.P2765082699436854030

`Δ[A005728(n)-A006218(n)]`
-/

namespace A063070.P2765082699436854030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n - A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063070.P2765082699436854030

namespace A063070

/-- `Δ[A005728(n)-A006218(n)]` -/
def P2765082699436854030.Spec : Prop :=
  ∀ n, P2765082699436854030.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P4608878107128330553

`Δ[A005728(n)-A054519(n)]`
-/

namespace A063070.P4608878107128330553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n - A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063070.P4608878107128330553

namespace A063070

/-- `Δ[A005728(n)-A054519(n)]` -/
def P4608878107128330553.Spec : Prop :=
  ∀ n, P4608878107128330553.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P12688146219738112855

`Δ[A002088(n)]-A000005(n+1)`
-/

namespace A063070.P12688146219738112855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000005 (n + 1)

end

end A063070.P12688146219738112855

namespace A063070

/-- `Δ[A002088(n)]-A000005(n+1)` -/
def P12688146219738112855.Spec : Prop :=
  ∀ n, P12688146219738112855.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P17029027566832829529

`Δ[A005728(n)]-A000005(n+1)`
-/

namespace A063070.P17029027566832829529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000005 (n + 1)

end

end A063070.P17029027566832829529

namespace A063070

/-- `Δ[A005728(n)]-A000005(n+1)` -/
def P17029027566832829529.Spec : Prop :=
  ∀ n, P17029027566832829529.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P1629120964847546075

`A000010(n+1)-Δ[A006218(n)]`
-/

namespace A063070.P1629120964847546075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - (f1 (n + 1) - f1 n)

end

end A063070.P1629120964847546075

namespace A063070

/-- `A000010(n+1)-Δ[A006218(n)]` -/
def P1629120964847546075.Spec : Prop :=
  ∀ n, P1629120964847546075.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P13005912245609749961

`A000010(n+1)-Δ[A054519(n)]`
-/

namespace A063070.P13005912245609749961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - (f1 (n + 1) - f1 n)

end

end A063070.P13005912245609749961

namespace A063070

/-- `A000010(n+1)-Δ[A054519(n)]` -/
def P13005912245609749961.Spec : Prop :=
  ∀ n, P13005912245609749961.a n = A063070 (n + 1)

end A063070

/-! ## A063070.P1656926179126932511

`A082513(n+1)+A037228(n+1)`
-/

namespace A063070.P1656926179126932511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082513 (n + 1) + A037228 (n + 1)

end

end A063070.P1656926179126932511

namespace A063070

/-- `A082513(n+1)+A037228(n+1)` -/
def P1656926179126932511.Spec : Prop :=
  ∀ n, P1656926179126932511.a n = A063070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1656926179126932511.correct : P1656926179126932511.Spec := by
  intro n
  simp only [A063070, Nat.add_sub_cancel, A063070.P1656926179126932511.a, A063070.P5416196495209204381.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A037228, A037228.P4220557198165153324.a, A082513, A082513.P14151738527547448767.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063070

/-! ## A063070.P11638406047672308790

`A065387(n+1)-A007503(n+1)`
-/

namespace A063070.P11638406047672308790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065387 (n + 1) - A007503 (n + 1)

end

end A063070.P11638406047672308790

namespace A063070

/-- `A065387(n+1)-A007503(n+1)` -/
def P11638406047672308790.Spec : Prop :=
  ∀ n, P11638406047672308790.a n = A063070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11638406047672308790.correct : P11638406047672308790.Spec := by
  intro n
  simp only [A063070, Nat.add_sub_cancel, A063070.P11638406047672308790.a, A063070.P5416196495209204381.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A007503, A007503.P13484425310514315912.a, A065387, A065387.P11284875715279330998.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063070

/-! ## A063070.P11052910569141590562

`A049820(n+1)-A051953(n+1)`
-/

namespace A063070.P11052910569141590562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049820 (n + 1) - A051953 (n + 1)

end

end A063070.P11052910569141590562

namespace A063070

/-- `A049820(n+1)-A051953(n+1)` -/
def P11052910569141590562.Spec : Prop :=
  ∀ n, P11052910569141590562.a n = A063070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11052910569141590562.correct : P11052910569141590562.Spec := by
  intro n
  simp only [A063070, Nat.add_sub_cancel, A063070.P11052910569141590562.a, A063070.P5416196495209204381.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A049820, A049820.P9428372222244335888.a, A051953, A051953.P11179276897610979764.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063070

/-! ## A063070.P17715595652712275996

`A065608(n+1)-A051612(n+1)`
-/

namespace A063070.P17715595652712275996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065608 (n + 1) - A051612 (n + 1)

end

end A063070.P17715595652712275996

namespace A063070

/-- `A065608(n+1)-A051612(n+1)` -/
def P17715595652712275996.Spec : Prop :=
  ∀ n, P17715595652712275996.a n = A063070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17715595652712275996.correct : P17715595652712275996.Spec := by
  intro n
  simp only [A063070, Nat.add_sub_cancel, A063070.P17715595652712275996.a, A063070.P5416196495209204381.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A051612, A051612.P4135239823752248514.a, A065608, A065608.P12445239359989980431.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063070

/-!
# A063071: Numbers k such that sigma(k)*omega(k) = sigma(k+1)*omega(k+1), where omega(k) is the number of distinct prime divisors of n (A001221).

The programs for A063071, there is no canonical definition to state claims against.
-/

/-! ## A063071.P13811659970918718505

`A002961(lt[A033483(n), A071321(n+1)])`
-/

namespace A063071.P13811659970918718505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033483 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071321 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002961 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A063071.P13811659970918718505

/-!
# A063072: Sum of divisors of Ramanujan's highly composite numbers, or sigma(A002182(n)).

The programs for A063072, there is no canonical definition to state claims against.
-/

/-! ## A063072.P5386800269960607929

`A000203(A002182(n+1))`
-/

namespace A063072.P5386800269960607929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A002182 (n + 1)).toNat

end

end A063072.P5386800269960607929

/-! ## A063072.P10204842837357751371

`A072824(n+1)+A002182(n+1)`
-/

namespace A063072.P10204842837357751371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + A002182 (n + 1)

end

end A063072.P10204842837357751371

/-! ## A063072.P1583829941198163391

`A072824(n+1)+A135372(1+n)-1`
-/

namespace A063072.P1583829941198163391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + (A135372 (1 + n) - 1)

end

end A063072.P1583829941198163391

/-! ## A063072.P11581092455443886275

`A072824(n+1)+A301413(n+1)*A319865(n+1)`
-/

namespace A063072.P11581092455443886275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + A301413 (n + 1) * A319865 (n + 1)

end

end A063072.P11581092455443886275

/-! ## A063072.P11010809978880396625

`A072824(n+1)+record[A365901(n+1)]`
-/

namespace A063072.P11010809978880396625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063072.P11010809978880396625

/-! ## A063072.P11439908325170386101

`A072824(n+1)+∑[A262501(A028310(n))]`
-/

namespace A063072.P11439908325170386101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262501 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063072.P11439908325170386101

/-! ## A063072.P9003902913541165040

`A072824(n+1)+sqrt(A046952(n+1))`
-/

namespace A063072.P9003902913541165040
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A072824 (n + 1) : ℝ) + Real.sqrt (A046952 (n + 1) : ℝ)

end

end A063072.P9003902913541165040

/-! ## A063072.P4872669285387101277

`A072824(n+1)+A152047(n+1)*A152048(n+1)`
-/

namespace A063072.P4872669285387101277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + A152047 (n + 1) * A152048 (n + 1)

end

end A063072.P4872669285387101277

/-! ## A063072.P8828943834376106674

`A356425(A306802(n+1))`
-/

namespace A063072.P8828943834376106674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356425 (A306802 (n + 1)).toNat

end

end A063072.P8828943834376106674

/-! ## A063072.P4942440937128175009

`A072824(n+1)+A025487(A306802(n+1))`
-/

namespace A063072.P4942440937128175009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + A025487 (A306802 (n + 1)).toNat

end

end A063072.P4942440937128175009

/-! ## A063072.P12529519118376728851

`A072824(n+1)+A061799(A002183(n+1))`
-/

namespace A063072.P12529519118376728851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072824 (n + 1) + A061799 (A002183 (n + 1)).toNat

end

end A063072.P12529519118376728851

/-!
# A063073: Square of determinant of character table of the dihedral group with 2n elements.

The programs for A063073, there is no canonical definition to state claims against.
-/

/-! ## A063073.P1229144238571633514

`A008574((n+1)^A062828(n+2))`
-/

namespace A063073.P1229144238571633514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (A062828 (n + 2) : ℤ))).toNat

end

end A063073.P1229144238571633514

/-!
# A063074: Number of partitions of 2n^2 whose Ferrers-plot fits within a 2n X 2n box; number of ways to cut a 2n X 2n chessboard into two equal-area pieces along a non-descending line from lower left to upper right.

The programs for A063074, there is no canonical definition to state claims against.
-/

/-! ## A063074.P11013863548937576008

`A029895(2*n)`
-/

namespace A063074.P11013863548937576008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (2 * n)

end

end A063074.P11013863548937576008

/-! ## A063074.P17913817497882021566

`A067059(C(2*n+2*n+1, 2)+2*n)`
-/

namespace A063074.P17913817497882021566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067059 (Nat.choose (2 * n + 2 * n + 1) 2 + 2 * n)

end

end A063074.P17913817497882021566

/-! ## A063074.P8321112223186975601

`record[A029895(and(n+1, n))]`
-/

namespace A063074.P8321112223186975601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (Nat.land (n + 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P8321112223186975601

/-! ## A063074.P15694289215850300832

`record[A029895(A029906(n))]`
-/

namespace A063074.P15694289215850300832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (A029906 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P15694289215850300832

/-! ## A063074.P14794938067922821588

`record[A029895(A026741(n)+1)]`
-/

namespace A063074.P14794938067922821588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (A026741 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P14794938067922821588

/-! ## A063074.P13740594508878951336

`record[A029895(A106617(n)+1)]`
-/

namespace A063074.P13740594508878951336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (A106617 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P13740594508878951336

/-! ## A063074.P7433198853844118907

`record[A029895(A093178(n)-1)]`
-/

namespace A063074.P7433198853844118907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (A093178 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P7433198853844118907

/-! ## A063074.P15089568137254297553

`record[A029895(n/A093178(n))]`
-/

namespace A063074.P15089568137254297553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (SequenceMachineLib.roundAway ((n : ℚ) / (A093178 n : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P15089568137254297553

/-! ## A063074.P12602719398193904550

`record[A029895(gcd(n, A270010(n)))]`
-/

namespace A063074.P12602719398193904550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (Int.gcd (n : ℤ) (A270010 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P12602719398193904550

/-! ## A063074.P3278049797265770987

`record[A029895(lcm(n, A056594(n)))]`
-/

namespace A063074.P3278049797265770987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029895 (Int.lcm (n : ℤ) (A056594 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063074.P3278049797265770987

/-!
# A063075: Number of partitions of 2n^2 whose Ferrers-plot fits within a 2n X 2n box and cover an n X n box; number of ways to cut a 2n X 2n chessboard into two equal-area pieces along a non-descending line from lower left to upper right and passing through the center.

The programs for A063075, there is no canonical definition to state claims against.
-/

/-! ## A063075.P5058838928951022883

`A277346(2*n)`
-/

namespace A063075.P5058838928951022883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277346 (2 * n)

end

end A063075.P5058838928951022883

/-! ## A063075.P7308387837884634818

`A125806(∑[4*n])`
-/

namespace A063075.P7308387837884634818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125806 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063075.P7308387837884634818

/-! ## A063075.P10945406797503067541

`record[A125806(gcd(n, A114327(n)))]`
-/

namespace A063075.P10945406797503067541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125806 (Int.gcd (n : ℤ) (A114327 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063075.P10945406797503067541

/-! ## A063075.P9382401714696693596

`record[A125806(∑[A014682(n)+1])]`
-/

namespace A063075.P9382401714696693596
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125806 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063075.P9382401714696693596

/-! ## A063075.P13985091849316619007

`record[A125806(∑[A266981(n+1)])]`
-/

namespace A063075.P13985091849316619007
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266981 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125806 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063075.P13985091849316619007

/-!
# A063076: Differences of A011757 ("Primes with square indices").

The programs for A063076, the canonical program `A063076.P5267493948838015482` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063076 has offset 1).

The definition of A063076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063076.P5267493948838015482

`A000040((n+2)²)-A000040((n+1)²)`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063076

/-- `A000040((n+2)²)-A000040((n+1)²)` -/
def P5267493948838015482.Spec : Prop :=
  ∀ n, P5267493948838015482.a n = A063076 (n + 1)

theorem P5267493948838015482.correct : P5267493948838015482.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel]

end A063076

/-! ## A063076.P2931730628326884611

`Δ[A011757(1+n)]`
-/

namespace A063076.P2931730628326884611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011757 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P2931730628326884611

namespace A063076

/-- `Δ[A011757(1+n)]` -/
def P2931730628326884611.Spec : Prop :=
  ∀ n, P2931730628326884611.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P12036348361076096958

`Δ[record[A011757(A323889(n))]]`
-/

namespace A063076.P12036348361076096958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011757 (A323889 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P12036348361076096958

namespace A063076

/-- `Δ[record[A011757(A323889(n))]]` -/
def P12036348361076096958.Spec : Prop :=
  ∀ n, P12036348361076096958.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P12009561865951629417

`A011757(n+2)-A011757(n+1)`
-/

namespace A063076.P12009561865951629417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011757 (n + 2) - A011757 (n + 1)

end

end A063076.P12009561865951629417

namespace A063076

/-- `A011757(n+2)-A011757(n+1)` -/
def P12009561865951629417.Spec : Prop :=
  ∀ n, P12009561865951629417.a n = A063076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12009561865951629417.correct : P12009561865951629417.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel, A063076.P12009561865951629417.a, A063076.P5267493948838015482.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A011757, A011757.P9513370563335708444.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063076

/-! ## A063076.P1137477535008006618

`Δ[A213926(n+1)+A000040(n+1)]`
-/

namespace A063076.P1137477535008006618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213926 (n + 1) + A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P1137477535008006618

namespace A063076

/-- `Δ[A213926(n+1)+A000040(n+1)]` -/
def P1137477535008006618.Spec : Prop :=
  ∀ n, P1137477535008006618.a n = A063076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1137477535008006618.correct : P1137477535008006618.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel, A063076.P1137477535008006618.f1, A063076.P1137477535008006618.a, A063076.P5267493948838015482.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A213926, A213926.P7531459219814302167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063076

/-! ## A063076.P11574734569646188899

`Δ[A092504(n+1)-A000040(n+1)]`
-/

namespace A063076.P11574734569646188899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092504 (n + 1) - A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P11574734569646188899

namespace A063076

/-- `Δ[A092504(n+1)-A000040(n+1)]` -/
def P11574734569646188899.Spec : Prop :=
  ∀ n, P11574734569646188899.a n = A063076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11574734569646188899.correct : P11574734569646188899.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel, A063076.P11574734569646188899.f1, A063076.P11574734569646188899.a, A063076.P5267493948838015482.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A092504, A092504.P5803117585915799915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063076

/-! ## A063076.P16546182911133639458

`Δ[A001248(n+1)-A123914(n+1)]`
-/

namespace A063076.P16546182911133639458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) - A123914 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P16546182911133639458

namespace A063076

/-- `Δ[A001248(n+1)-A123914(n+1)]` -/
def P16546182911133639458.Spec : Prop :=
  ∀ n, P16546182911133639458.a n = A063076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16546182911133639458.correct : P16546182911133639458.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel, A063076.P16546182911133639458.f1, A063076.P16546182911133639458.a, A063076.P5267493948838015482.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A123914, A123914.P8916338796586414767.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063076

/-! ## A063076.P2627673579404820589

`A092504(n+2)-(A092504(n+1)+A001223(n+1))`
-/

namespace A063076.P2627673579404820589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092504 (n + 2) - (A092504 (n + 1) + A001223 (n + 1))

end

end A063076.P2627673579404820589

namespace A063076

/-- `A092504(n+2)-(A092504(n+1)+A001223(n+1))` -/
def P2627673579404820589.Spec : Prop :=
  ∀ n, P2627673579404820589.a n = A063076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2627673579404820589.correct : P2627673579404820589.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel, A063076.P2627673579404820589.a, A063076.P5267493948838015482.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A092504, A092504.P5803117585915799915.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063076

/-! ## A063076.P1089873511314438421

`A001223(n+1)+A213926(n+2)-A213926(n+1)`
-/

namespace A063076.P1089873511314438421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1) + (A213926 (n + 2) - A213926 (n + 1))

end

end A063076.P1089873511314438421

namespace A063076

/-- `A001223(n+1)+A213926(n+2)-A213926(n+1)` -/
def P1089873511314438421.Spec : Prop :=
  ∀ n, P1089873511314438421.a n = A063076 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1089873511314438421.correct : P1089873511314438421.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel, A063076.P1089873511314438421.a, A063076.P5267493948838015482.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A213926, A213926.P7531459219814302167.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063076

/-! ## A063076.P13574089591274674674

`A000040(n+1)*A161846(n+1)/A161847(n+1)`
-/

namespace A063076.P13574089591274674674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) * A161846 (n + 1) : ℚ) / (A161847 (n + 1) : ℚ)

end

end A063076.P13574089591274674674

namespace A063076

/-- `A000040(n+1)*A161846(n+1)/A161847(n+1)` -/
def P13574089591274674674.Spec : Prop :=
  ∀ n, P13574089591274674674.a n = (A063076 (n + 1) : ℚ)

end A063076

/-! ## A063076.P16411271842072370459

`Δ[A323526(n+2)]`
-/

namespace A063076.P16411271842072370459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323526 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P16411271842072370459

namespace A063076

/-- `Δ[A323526(n+2)]` -/
def P16411271842072370459.Spec : Prop :=
  ∀ n, P16411271842072370459.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P11769935683384302399

`A323526(n+3)-A323526(n+2)`
-/

namespace A063076.P11769935683384302399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323526 (n + 3) - A323526 (n + 2)

end

end A063076.P11769935683384302399

namespace A063076

/-- `A323526(n+3)-A323526(n+2)` -/
def P11769935683384302399.Spec : Prop :=
  ∀ n, P11769935683384302399.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P2668638342755256118

`Δ[A296857(A000040(n+1))]`
-/

namespace A063076.P2668638342755256118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296857 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P2668638342755256118

namespace A063076

/-- `Δ[A296857(A000040(n+1))]` -/
def P2668638342755256118.Spec : Prop :=
  ∀ n, P2668638342755256118.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P1127037228117417145

`Δ[p?[A064517(n+1)]]`
-/

namespace A063076.P1127037228117417145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064517 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P1127037228117417145

namespace A063076

/-- `Δ[p?[A064517(n+1)]]` -/
def P1127037228117417145.Spec : Prop :=
  ∀ n, P1127037228117417145.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P7782393619640416718

`p?[A064517(2*n+1)]-p?[A064517(n+1)]`
-/

namespace A063076.P7782393619640416718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064517 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064517 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A063076.P7782393619640416718

namespace A063076

/-- `p?[A064517(2*n+1)]-p?[A064517(n+1)]` -/
def P7782393619640416718.Spec : Prop :=
  ∀ n, P7782393619640416718.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P18037455427500682937

`Δ[p?[A323528(n+1)]]`
-/

namespace A063076.P18037455427500682937
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323528 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P18037455427500682937

namespace A063076

/-- `Δ[p?[A323528(n+1)]]` -/
def P18037455427500682937.Spec : Prop :=
  ∀ n, P18037455427500682937.a n = A063076 (n + 1)

end A063076

/-! ## A063076.P7238004330552708151

`Δ[A001748((n+1)²)/3]`
-/

namespace A063076.P7238004330552708151
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001748 ((n + 1) ^ 2) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P7238004330552708151

namespace A063076

/-- `Δ[A001748((n+1)²)/3]` -/
def P7238004330552708151.Spec : Prop :=
  ∀ n, P7238004330552708151.a n = (A063076 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7238004330552708151.correct : P7238004330552708151.Spec := by
  intro n
  simp only [A063076, Nat.add_sub_cancel, A063076.P7238004330552708151.f1, A063076.P7238004330552708151.a, A063076.P5267493948838015482.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063076

/-! ## A063076.P17447840240808686218

`Δ[A156037((n+1)²)]`
-/

namespace A063076.P17447840240808686218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 ((n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063076.P17447840240808686218

namespace A063076

/-- `Δ[A156037((n+1)²)]` -/
def P17447840240808686218.Spec : Prop :=
  ∀ n, P17447840240808686218.a n = A063076 (n + 1)

end A063076

/-!
# A063077: a(n) = phi(n^2 + 1) - 2n.

The programs for A063077, the canonical program `A063077.P15723209612401757287` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063077 has offset 1).

The definition of A063077 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010((n+1)²+1)-2*(n+1)` (program `A063077.P15723209612401757287`, by `A063077.P15723209612401757287.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063077.P11986447229254903331

`A333169(n+1)-2*(n+1)`
-/

namespace A063077.P11986447229254903331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333169 (n + 1) - (2 * (n + 1) : ℤ)

end

end A063077.P11986447229254903331

namespace A063077

/-- `A333169(n+1)-2*(n+1)` -/
def P11986447229254903331.Spec : Prop :=
  ∀ n, P11986447229254903331.a n = A063077 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11986447229254903331.correct : P11986447229254903331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063077] [A063077.P11986447229254903331.a, A063077.P15723209612401757287.a] [A000010, A000010.P4673923239450215316.a, A333169, A333169.P11111623842642408816.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A063077

/-! ## A063077.P15723209612401757287

`A000010((n+1)²+1)-2*(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A063077

/-- `A000010((n+1)²+1)-2*(n+1)` -/
def P15723209612401757287.Spec : Prop :=
  ∀ n, P15723209612401757287.a n = A063077 (n + 1)

theorem P15723209612401757287.correct : P15723209612401757287.Spec := by
  intro n
  simp only [A063077, Nat.add_sub_cancel]

end A063077

/-! ## A063077.P7225986720127766107

`Δ[A333170(n)]-2*(n+1)`
-/

namespace A063077.P7225986720127766107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333170 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (2 * (n + 1) : ℤ)

end

end A063077.P7225986720127766107

namespace A063077

/-- `Δ[A333170(n)]-2*(n+1)` -/
def P7225986720127766107.Spec : Prop :=
  ∀ n, P7225986720127766107.a n = A063077 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7225986720127766107.correct : P7225986720127766107.Spec := by
  sequence_tactic Tactics.window7_closers_references [A063077] [A063077.P7225986720127766107.f1, A063077.P7225986720127766107.a, A063077.P15723209612401757287.a] [A000010, A000010.P4673923239450215316.a, A333170, A333170.P5470037590830885907.f1, A333170.P5470037590830885907.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A333169, A333169.P11111623842642408816.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A063077

/-! ## A063077.P15228645301807618996

`Δ[A333170(n)-A002061(n)]-2`
-/

namespace A063077.P15228645301807618996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333170 n - A002061 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A063077.P15228645301807618996

namespace A063077

/-- `Δ[A333170(n)-A002061(n)]-2` -/
def P15228645301807618996.Spec : Prop :=
  ∀ n, P15228645301807618996.a n = A063077 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15228645301807618996.correct : P15228645301807618996.Spec := by
  sequence_tactic Tactics.window7_closers_references [A063077] [A063077.P15228645301807618996.f1, A063077.P15228645301807618996.a, A063077.P15723209612401757287.a] [A000010, A000010.P4673923239450215316.a, A002061, A002061.P13016590216674735232.a, A333170, A333170.P5470037590830885907.f1, A333170.P5470037590830885907.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A333169, A333169.P11111623842642408816.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A063077

/-! ## A063077.P1507607887452381068

`A079530((n+1)²+1)-n`
-/

namespace A063077.P1507607887452381068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079530 ((n + 1) ^ 2 + 1) - (n : ℤ)

end

end A063077.P1507607887452381068

namespace A063077

/-- `A079530((n+1)²+1)-n` -/
def P1507607887452381068.Spec : Prop :=
  ∀ n, P1507607887452381068.a n = A063077 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1507607887452381068.correct : P1507607887452381068.Spec := by
  sequence_tactic Tactics.window7_closers_references [A063077] [A063077.P1507607887452381068.a, A063077.P15723209612401757287.a] [A000010, A000010.P4673923239450215316.a, A079530, A079530.P17975653137824060118.a, A000196, A000196.P15434771586934192083.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A063077

/-! ## A063077.P9881330775221339438

`n²-A219428((n+1)²+1)-1`
-/

namespace A063077.P9881330775221339438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A219428 ((n + 1) ^ 2 + 1) - 1

end

end A063077.P9881330775221339438

namespace A063077

/-- `n²-A219428((n+1)²+1)-1` -/
def P9881330775221339438.Spec : Prop :=
  ∀ n, P9881330775221339438.a n = A063077 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9881330775221339438.correct : P9881330775221339438.Spec := by
  intro n
  simp only [A063077, Nat.add_sub_cancel, A063077.P9881330775221339438.a, A063077.P15723209612401757287.a, A000010, A000010.P4673923239450215316.a, A219428, A219428.P9184341513320465947.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A063077

/-! ## A063077.P9050768236717616516

`A002522(n)-A062830(A002522(n+1))`
-/

namespace A063077.P9050768236717616516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n - A062830 (A002522 (n + 1)).toNat

end

end A063077.P9050768236717616516

namespace A063077

/-- `A002522(n)-A062830(A002522(n+1))` -/
def P9050768236717616516.Spec : Prop :=
  ∀ n, P9050768236717616516.a n = A063077 (n + 1)

end A063077

/-!
# A063079: Bisection of A001790.

The programs for A063079, there is no canonical definition to state claims against.
-/

/-! ## A063079.P9814080460522903520

`record[-((2*n-1)*a(n-1)/gcd(n, a(n-1)))]` with `a(0)=1, a(1)=1`
-/

namespace A063079.P9814080460522903520
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  -(((2 * n : ℤ) - 1 : ℚ) * (f1 (n - 1) / (Int.gcd (n : ℤ) (SequenceMachineLib.roundAway (f1 (n - 1))) : ℚ)))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063079.P9814080460522903520

/-! ## A063079.P13399565174617134634

`A001790(Δ[n²])`
-/

namespace A063079.P13399565174617134634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A063079.P13399565174617134634

/-! ## A063079.P3016402957542577011

`A322756(Δ[n²])/2`
-/

namespace A063079.P3016402957542577011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322756 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A063079.P3016402957542577011

/-! ## A063079.P3730701693491692555

`record[A001790(gcd(n, ∑[n]))]`
-/

namespace A063079.P3730701693491692555
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063079.P3730701693491692555

/-! ## A063079.P4474676682704620989

`record[A001790(lcm(2, n)/2)]`
-/

namespace A063079.P4474676682704620989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063079.P4474676682704620989

/-! ## A063079.P9318316105310045414

`record[A001790(n*n%2)]`
-/

namespace A063079.P9318316105310045414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 (n * (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063079.P9318316105310045414

/-! ## A063079.P14981140643138050139

`(4*n+1)*A001795(n)`
-/

namespace A063079.P14981140643138050139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * A001795 n

end

end A063079.P14981140643138050139

/-! ## A063079.P7490386326816015148

`record[A001790(A006369(n))]`
-/

namespace A063079.P7490386326816015148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 (A006369 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063079.P7490386326816015148

/-! ## A063079.P17249160151241411460

`record[A001790(A026741(n))]`
-/

namespace A063079.P17249160151241411460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 (A026741 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063079.P17249160151241411460

/-! ## A063079.P10832531322313072956

`A000265(n+1)*A098597(2*n+1)`
-/

namespace A063079.P10832531322313072956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1) * A098597 (2 * n + 1)

end

end A063079.P10832531322313072956

/-!
# A063080: Numbers k such that k/d(k) is prime, where d(k) is the number of divisors of k.

The programs for A063080, the canonical program `A063080.P4928130091208807274` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063080 has offset 1).

The definition of A063080 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1050 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063080.P4928130091208807274

`filter[A082293(1+n), A336040(#)]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A063080

/-- `filter[A082293(1+n), A336040(#)]` -/
def P4928130091208807274.Spec : Prop :=
  ∀ n, P4928130091208807274.a n = A063080 (n + 1)

theorem P4928130091208807274.correct : P4928130091208807274.Spec := by
  intro n
  simp only [A063080, Nat.add_sub_cancel]

end A063080

/-! ## A063080.P10313394544201715205

`∩[A033950(n+1), A082293(n+1)]`
-/

namespace A063080.P10313394544201715205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063080.P10313394544201715205

namespace A063080

/-- `∩[A033950(n+1), A082293(n+1)]` -/
def P10313394544201715205.Spec : Prop :=
  ∀ n, (P10313394544201715205.a n : ℤ) = A063080 (n + 1)

end A063080

/-! ## A063080.P320918896577354313

`∩[eq[1, A090387(n+1)]+1, A082293(n+1)]`
-/

namespace A063080.P320918896577354313
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090387 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A063080.P320918896577354313

namespace A063080

/-- `∩[eq[1, A090387(n+1)]+1, A082293(n+1)]` -/
def P320918896577354313.Spec : Prop :=
  ∀ n, (P320918896577354313.a n : ℤ) = A063080 (n + 1)

end A063080

/-! ## A063080.P18072777458767193218

`∩[A082293(n+1), eq[1, A336040(n+1)]+1]`
-/

namespace A063080.P18072777458767193218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336040 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A063080.P18072777458767193218

namespace A063080

/-- `∩[A082293(n+1), eq[1, A336040(n+1)]+1]` -/
def P18072777458767193218.Spec : Prop :=
  ∀ n, (P18072777458767193218.a n : ℤ) = A063080 (n + 1)

end A063080

/-! ## A063080.P13476833786217779712

`∩[A036762(n+1)*A039819(n+1), A082293(n+1)]`
-/

namespace A063080.P13476833786217779712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036762 (n + 1) * A039819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A063080.P13476833786217779712

namespace A063080

/-- `∩[A036762(n+1)*A039819(n+1), A082293(n+1)]` -/
def P13476833786217779712.Spec : Prop :=
  ∀ n, (P13476833786217779712.a n : ℤ) = A063080 (n + 1)

end A063080

/-! ## A063080.P13445334267944829050

`record[A122377(A082293(n+2))]`
-/

namespace A063080.P13445334267944829050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122377 (A082293 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063080.P13445334267944829050

namespace A063080

/-- `record[A122377(A082293(n+2))]` -/
def P13445334267944829050.Spec : Prop :=
  ∀ n, P13445334267944829050.a n = A063080 (n + 1)

end A063080

/-! ## A063080.P1758813987817620925

`∩[A082293(n+1), lt[A298734(n+1), 2]+1]`
-/

namespace A063080.P1758813987817620925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298734 (n + 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f3 j < (f4 j : ℤ)) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A063080.P1758813987817620925

namespace A063080

/-- `∩[A082293(n+1), lt[A298734(n+1), 2]+1]` -/
def P1758813987817620925.Spec : Prop :=
  ∀ n, (P1758813987817620925.a n : ℤ) = A063080 (n + 1)

end A063080

/-! ## A063080.P1844366212729612557

`∩[A082293(n+1), eq[n+1, A009230(n+1)]+1]`
-/

namespace A063080.P1844366212729612557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009230 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) = f4 j) n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A063080.P1844366212729612557

namespace A063080

/-- `∩[A082293(n+1), eq[n+1, A009230(n+1)]+1]` -/
def P1844366212729612557.Spec : Prop :=
  ∀ n, (P1844366212729612557.a n : ℤ) = A063080 (n + 1)

end A063080

/-! ## A063080.P10851195445023686682

`filter[A121176(n+3), A336040(#)]`
-/

namespace A063080.P10851195445023686682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121176 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A336040 (f1 j).toNat = 1) n)

end

end A063080.P10851195445023686682

namespace A063080

/-- `filter[A121176(n+3), A336040(#)]` -/
def P10851195445023686682.Spec : Prop :=
  ∀ n, P10851195445023686682.a n = A063080 (n + 1)

end A063080

/-! ## A063080.P4998118022651318067

`∩[eq[1, A124332(n+1)]+1, A082293(n+1)]`
-/

namespace A063080.P4998118022651318067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124332 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082293 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A063080.P4998118022651318067

namespace A063080

/-- `∩[eq[1, A124332(n+1)]+1, A082293(n+1)]` -/
def P4998118022651318067.Spec : Prop :=
  ∀ n, (P4998118022651318067.a n : ℤ) = A063080 (n + 1)

end A063080

/-!
# A063081: Dimension of the space of weight 2n cusp forms for Gamma_0( 13 ).

The programs for A063081, the canonical program `A063081.P17591370148031591876` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063081 has offset 1).

The definition of A063081 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063081.P17591370148031591876

`a(n-6)+14` with `a(0)=0, a(1)=3, a(2)=5, a(3)=7, a(4)=9, a(5)=13, a(6)=13`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063081

/-- `a(n-6)+14` -/
def P17591370148031591876.Spec : Prop :=
  ∀ n, (P17591370148031591876.a n : ℤ) = A063081 (n + 1)

theorem P17591370148031591876.correct : P17591370148031591876.Spec := by
  intro n
  simp only [A063081, Nat.add_sub_cancel]

end A063081

/-! ## A063081.P932605883295070650

`ogf((3x+5x^2+4x^3+x^4+x^5)/(1-x^2-x^3+x^5))`
-/

namespace A063081.P932605883295070650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 5, 4, 1, 1] [1, 0, -1, -1, 0, 1] n

end

end A063081.P932605883295070650

namespace A063081

/-- `ogf((3x+5x^2+4x^3+x^4+x^5)/(1-x^2-x^3+x^5))` -/
def P932605883295070650.Spec : Prop :=
  ∀ n, P932605883295070650.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P9407979401597294951

`2*n+(2*comp[comp[3*n]+n]+1)%comp[3*n]`
-/

namespace A063081.P9407979401597294951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) % SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

end

end A063081.P9407979401597294951

namespace A063081

/-- `2*n+(2*comp[comp[3*n]+n]+1)%comp[3*n]` -/
def P9407979401597294951.Spec : Prop :=
  ∀ n, (P9407979401597294951.a n : ℤ) = A063081 (n + 1)

end A063081

/-! ## A063081.P12412655080958194011

`A063195(n+1)+2*n`
-/

namespace A063081.P12412655080958194011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063195 (n + 1) + (2 * n : ℤ)

end

end A063081.P12412655080958194011

namespace A063081

/-- `A063195(n+1)+2*n` -/
def P12412655080958194011.Spec : Prop :=
  ∀ n, P12412655080958194011.a n = A063081 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12412655080958194011.correct : P12412655080958194011.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063081] [A063081.P12412655080958194011.a, A063081.P17591370148031591876.a] [A063195, A063195.P13832119539085982749.a]

end A063081

/-! ## A063081.P18260177383618270242

`A063087(n+1)-or(1, n)`
-/

namespace A063081.P18260177383618270242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063087 (n + 1) - (Nat.lor 1 n : ℤ)

end

end A063081.P18260177383618270242

namespace A063081

/-- `A063087(n+1)-or(1, n)` -/
def P18260177383618270242.Spec : Prop :=
  ∀ n, P18260177383618270242.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P10195320882363753512

`A063105(n+1)-(4*n+2)`
-/

namespace A063081.P10195320882363753512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063105 (n + 1) - (4 * n + 2 : ℤ)

end

end A063081.P10195320882363753512

namespace A063081

/-- `A063105(n+1)-(4*n+2)` -/
def P10195320882363753512.Spec : Prop :=
  ∀ n, P10195320882363753512.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P277894697324020966

`A063129(n+1)-(8*n+4)`
-/

namespace A063081.P277894697324020966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063129 (n + 1) - (8 * n + 4 : ℤ)

end

end A063081.P277894697324020966

namespace A063081

/-- `A063129(n+1)-(8*n+4)` -/
def P277894697324020966.Spec : Prop :=
  ∀ n, P277894697324020966.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P6866012995633276022

`A016813(n)-A063199(n+1)`
-/

namespace A063081.P6866012995633276022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n - A063199 (n + 1)

end

end A063081.P6866012995633276022

namespace A063081

/-- `A016813(n)-A063199(n+1)` -/
def P6866012995633276022.Spec : Prop :=
  ∀ n, P6866012995633276022.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P5975898335651046750

`A016933(n)-A063203(n+1)`
-/

namespace A063081.P5975898335651046750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016933 n - A063203 (n + 1)

end

end A063081.P5975898335651046750

namespace A063081

/-- `A016933(n)-A063203(n+1)` -/
def P5975898335651046750.Spec : Prop :=
  ∀ n, P5975898335651046750.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P17060529001413493349

`A063141(n+1)-A017329(n)`
-/

namespace A063081.P17060529001413493349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063141 (n + 1) - A017329 n

end

end A063081.P17060529001413493349

namespace A063081

/-- `A063141(n+1)-A017329(n)` -/
def P17060529001413493349.Spec : Prop :=
  ∀ n, P17060529001413493349.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P3764176184772638650

`A017317(n)-A063215(n+1)`
-/

namespace A063081.P3764176184772638650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017317 n - A063215 (n + 1)

end

end A063081.P3764176184772638650

namespace A063081

/-- `A017317(n)-A063215(n+1)` -/
def P3764176184772638650.Spec : Prop :=
  ∀ n, P3764176184772638650.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P1310387798507041913

`A017581(n)-A063223(n+1)`
-/

namespace A063081.P1310387798507041913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017581 n - A063223 (n + 1)

end

end A063081.P1310387798507041913

namespace A063081

/-- `A017581(n)-A063223(n+1)` -/
def P1310387798507041913.Spec : Prop :=
  ∀ n, P1310387798507041913.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P2068901772014262189

`A063087(n+1)-A109613(n)`
-/

namespace A063081.P2068901772014262189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063087 (n + 1) - A109613 n

end

end A063081.P2068901772014262189

namespace A063081

/-- `A063087(n+1)-A109613(n)` -/
def P2068901772014262189.Spec : Prop :=
  ∀ n, P2068901772014262189.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P14292133535179361299

`A063165(n+1)-A147587(n)`
-/

namespace A063081.P14292133535179361299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063165 (n + 1) - A147587 n

end

end A063081.P14292133535179361299

namespace A063081

/-- `A063165(n+1)-A147587(n)` -/
def P14292133535179361299.Spec : Prop :=
  ∀ n, P14292133535179361299.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P6402954050278233880

`A063105(n+1)%A016825(n)`
-/

namespace A063081.P6402954050278233880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063105 (n + 1)) (A016825 n)

end

end A063081.P6402954050278233880

namespace A063081

/-- `A063105(n+1)%A016825(n)` -/
def P6402954050278233880.Spec : Prop :=
  ∀ n, P6402954050278233880.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P14448297517936419276

`A063129(n+1)%A016825(n)`
-/

namespace A063081.P14448297517936419276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063129 (n + 1)) (A016825 n)

end

end A063081.P14448297517936419276

namespace A063081

/-- `A063129(n+1)%A016825(n)` -/
def P14448297517936419276.Spec : Prop :=
  ∀ n, P14448297517936419276.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P9396879616943958090

`A063089(n+1)-A047241(n+1)`
-/

namespace A063081.P9396879616943958090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063089 (n + 1) - A047241 (n + 1)

end

end A063081.P9396879616943958090

namespace A063081

/-- `A063089(n+1)-A047241(n+1)` -/
def P9396879616943958090.Spec : Prop :=
  ∀ n, P9396879616943958090.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P5821949871539549293

`A063099(n+1)-A047235(n+1)`
-/

namespace A063081.P5821949871539549293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063099 (n + 1) - A047235 (n + 1)

end

end A063081.P5821949871539549293

namespace A063081

/-- `A063099(n+1)-A047235(n+1)` -/
def P5821949871539549293.Spec : Prop :=
  ∀ n, P5821949871539549293.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P5547876586167245959

`A063218(n+1)-A047270(n+1)`
-/

namespace A063081.P5547876586167245959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063218 (n + 1) - A047270 (n + 1)

end

end A063081.P5547876586167245959

namespace A063081

/-- `A063218(n+1)-A047270(n+1)` -/
def P5547876586167245959.Spec : Prop :=
  ∀ n, P5547876586167245959.a n = A063081 (n + 1)

end A063081

/-! ## A063081.P7386880168747620552

`A063097(n+1)-A047410(n+1)`
-/

namespace A063081.P7386880168747620552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063097 (n + 1) - A047410 (n + 1)

end

end A063081.P7386880168747620552

namespace A063081

/-- `A063097(n+1)-A047410(n+1)` -/
def P7386880168747620552.Spec : Prop :=
  ∀ n, P7386880168747620552.a n = A063081 (n + 1)

end A063081

/-!
# A063082: Squares arising in A063076.

The programs for A063082, there is no canonical definition to state claims against.
-/

/-! ## A063082.P14376526391964125993

`A063076(A145290(n+1))`
-/

namespace A063082.P14376526391964125993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063076 (A145290 (n + 1)).toNat

end

end A063082.P14376526391964125993

/-! ## A063082.P17367586138601942523

`A161846(A145290(1+n))`
-/

namespace A063082.P17367586138601942523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161846 (A145290 (1 + n)).toNat

end

end A063082.P17367586138601942523

/-!
# A063083: Number of permutations of n elements with an odd number of fixed points.

The programs for A063083, the canonical program `A063083.P13772755646552137030` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063083 has offset 0).

The definition of A063083 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063083.P13772755646552137030

`n*a(n-1)+(-2)^(n-1)` with `a(0)=0`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063083

/-- `n*a(n-1)+(-2)^(n-1)` -/
def P13772755646552137030.Spec : Prop :=
  ∀ n, P13772755646552137030.a n = (A063083 n : ℚ)

end A063083

/-! ## A063083.P5246593210322919402

`n!-A062282(n)`
-/

namespace A063083.P5246593210322919402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) - A062282 n

end

end A063083.P5246593210322919402

namespace A063083

/-- `n!-A062282(n)` -/
def P5246593210322919402.Spec : Prop :=
  ∀ n, P5246593210322919402.a n = A063083 n

end A063083

/-! ## A063083.P1675068205681954606

`(-2)^(n-1)+n*a(n-1)` with `a(0)=0`
-/

namespace A063083.P1675068205681954606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (-2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (n : ℚ) * a (n - 1)

end

end A063083.P1675068205681954606

namespace A063083

/-- `(-2)^(n-1)+n*a(n-1)` -/
def P1675068205681954606.Spec : Prop :=
  ∀ n, P1675068205681954606.a n = (A063083 n : ℚ)

end A063083

/-! ## A063083.P16137105350773032190

`A062282(n)-A000023(n)`
-/

namespace A063083.P16137105350773032190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062282 n - A000023 n

end

end A063083.P16137105350773032190

namespace A063083

/-- `A062282(n)-A000023(n)` -/
def P16137105350773032190.Spec : Prop :=
  ∀ n, P16137105350773032190.a n = A063083 n

end A063083

/-! ## A063083.P1728239357088325038

`A088336(n)+A088506(n)-A062282(n)`
-/

namespace A063083.P1728239357088325038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088336 n + (A088506 n - A062282 n)

end

end A063083.P1728239357088325038

namespace A063083

/-- `A088336(n)+A088506(n)-A062282(n)` -/
def P1728239357088325038.Spec : Prop :=
  ∀ n, P1728239357088325038.a n = A063083 n

end A063083

/-! ## A063083.P5650175434899108148

`A000142(n)-A062282(n)`
-/

namespace A063083.P5650175434899108148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A062282 n

end

end A063083.P5650175434899108148

namespace A063083

/-- `A000142(n)-A062282(n)` -/
def P5650175434899108148.Spec : Prop :=
  ∀ n, P5650175434899108148.a n = A063083 n

end A063083

/-! ## A063083.P7216644889004462269

`A028421(∑[n])-A062282(n)`
-/

namespace A063083.P7216644889004462269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028421 (∑ j ∈ Finset.range (n + 1), f1 j) - A062282 n

end

end A063083.P7216644889004462269

namespace A063083

/-- `A028421(∑[n])-A062282(n)` -/
def P7216644889004462269.Spec : Prop :=
  ∀ n, P7216644889004462269.a n = A063083 n

end A063083

/-! ## A063083.P3720560604745954445

`Δ[A003422(n)]-A062282(n)`
-/

namespace A063083.P3720560604745954445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A062282 n

end

end A063083.P3720560604745954445

namespace A063083

/-- `Δ[A003422(n)]-A062282(n)` -/
def P3720560604745954445.Spec : Prop :=
  ∀ n, P3720560604745954445.a n = A063083 n

end A063083

/-!
# A063084: a(n) = pi(n-1)*n - pi(n)*(n-1), where pi() = A000720().

The programs for A063084, the canonical program `A063084.P11297547496359058065` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063084 has offset 1).

The definition of A063084 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063084.P8404122749253384237

`∑[Δ[(1-A105700(n))²]*n]`
-/

namespace A063084.P8404122749253384237
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A105700 n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063084.P8404122749253384237

namespace A063084

/-- `∑[Δ[(1-A105700(n))²]*n]` -/
def P8404122749253384237.Spec : Prop :=
  ∀ n, P8404122749253384237.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P14565112435349105350

`A000720(n+1)-∑{p}[1+n, C(#, n)]`
-/

namespace A063084.P14565112435349105350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n : ℕ) : ℤ)

end

end A063084.P14565112435349105350

namespace A063084

/-- `A000720(n+1)-∑{p}[1+n, C(#, n)]` -/
def P14565112435349105350.Spec : Prop :=
  ∀ n, P14565112435349105350.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P5551935992035551167

`∑[A010051(n+1)]-∑{p}[1+n, C(#, n)]`
-/

namespace A063084.P5551935992035551167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n : ℕ) : ℤ)

end

end A063084.P5551935992035551167

namespace A063084

/-- `∑[A010051(n+1)]-∑{p}[1+n, C(#, n)]` -/
def P5551935992035551167.Spec : Prop :=
  ∀ n, P5551935992035551167.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P11298158708987025253

`∑[∑{p}[n+1, val(#, n+1)]]-A061397(n+1)`
-/

namespace A063084.P11298158708987025253
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A061397 (n + 1)

end

end A063084.P11298158708987025253

namespace A063084

/-- `∑[∑{p}[n+1, val(#, n+1)]]-A061397(n+1)` -/
def P11298158708987025253.Spec : Prop :=
  ∀ n, P11298158708987025253.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P1530450433531186464

`1-∑{p}[n+1, C(#, n)]+n-A062298(n+1)`
-/

namespace A063084.P1530450433531186464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n : ℕ) : ℤ) + (n : ℤ) - A062298 (n + 1)

end

end A063084.P1530450433531186464

namespace A063084

/-- `1-∑{p}[n+1, C(#, n)]+n-A062298(n+1)` -/
def P1530450433531186464.Spec : Prop :=
  ∀ n, P1530450433531186464.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P232914641701961731

`abs(1-∑{p}[n+1, C(#, n)]+n)-(1+A065855(n+1))`
-/

namespace A063084.P232914641701961731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n : ℕ) : ℤ) + (n : ℤ)| - (1 + A065855 (n + 1))

end

end A063084.P232914641701961731

namespace A063084

/-- `abs(1-∑{p}[n+1, C(#, n)]+n)-(1+A065855(n+1))` -/
def P232914641701961731.Spec : Prop :=
  ∀ n, P232914641701961731.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P30079972186287814

`A230980(n)-A166260(n+1)`
-/

namespace A063084.P30079972186287814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n - A166260 (n + 1)

end

end A063084.P30079972186287814

namespace A063084

/-- `A230980(n)-A166260(n+1)` -/
def P30079972186287814.Spec : Prop :=
  ∀ n, P30079972186287814.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P7152863532520067809

`A000720(n+1)-A061397(n+1)`
-/

namespace A063084.P7152863532520067809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - A061397 (n + 1)

end

end A063084.P7152863532520067809

namespace A063084

/-- `A000720(n+1)-A061397(n+1)` -/
def P7152863532520067809.Spec : Prop :=
  ∀ n, P7152863532520067809.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P11297547496359058065

`A005451(n+1)-A086936(n+1)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A063084

/-- `A005451(n+1)-A086936(n+1)` -/
def P11297547496359058065.Spec : Prop :=
  ∀ n, P11297547496359058065.a n = A063084 (n + 1)

theorem P11297547496359058065.correct : P11297547496359058065.Spec := by
  intro n
  simp only [A063084, Nat.add_sub_cancel]

end A063084

/-! ## A063084.P1109132388856488715

`A191558(n+1)-A062298(n+1)`
-/

namespace A063084.P1109132388856488715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (n + 1) - A062298 (n + 1)

end

end A063084.P1109132388856488715

namespace A063084

/-- `A191558(n+1)-A062298(n+1)` -/
def P1109132388856488715.Spec : Prop :=
  ∀ n, P1109132388856488715.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P11992130438593807678

`A230980(n)+1-A089026(n+1)`
-/

namespace A063084.P11992130438593807678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n + (1 - A089026 (n + 1))

end

end A063084.P11992130438593807678

namespace A063084

/-- `A230980(n)+1-A089026(n+1)` -/
def P11992130438593807678.Spec : Prop :=
  ∀ n, P11992130438593807678.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P7778296790279857600

`A100486(n+1)-A346180(n+1)`
-/

namespace A063084.P7778296790279857600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100486 (n + 1) - A346180 (n + 1)

end

end A063084.P7778296790279857600

namespace A063084

/-- `A100486(n+1)-A346180(n+1)` -/
def P7778296790279857600.Spec : Prop :=
  ∀ n, P7778296790279857600.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P15059684990534586492

`A230980(n)-n*A010051(n+1)`
-/

namespace A063084.P15059684990534586492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n - (n : ℤ) * A010051 (n + 1)

end

end A063084.P15059684990534586492

namespace A063084

/-- `A230980(n)-n*A010051(n+1)` -/
def P15059684990534586492.Spec : Prop :=
  ∀ n, P15059684990534586492.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P2877755826621455917

`A230980(n)-n*A080339(n+1)`
-/

namespace A063084.P2877755826621455917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n - (n : ℤ) * A080339 (n + 1)

end

end A063084.P2877755826621455917

namespace A063084

/-- `A230980(n)-n*A080339(n+1)` -/
def P2877755826621455917.Spec : Prop :=
  ∀ n, P2877755826621455917.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P11742929817611013125

`∑[A010051(n+1)]-A061397(n+1)`
-/

namespace A063084.P11742929817611013125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A061397 (n + 1)

end

end A063084.P11742929817611013125

namespace A063084

/-- `∑[A010051(n+1)]-A061397(n+1)` -/
def P11742929817611013125.Spec : Prop :=
  ∀ n, P11742929817611013125.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P6860866194276421144

`A000720(n+1)-(n+1)*A010051(n+1)`
-/

namespace A063084.P6860866194276421144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) - (n + 1 : ℤ) * A010051 (n + 1)

end

end A063084.P6860866194276421144

namespace A063084

/-- `A000720(n+1)-(n+1)*A010051(n+1)` -/
def P6860866194276421144.Spec : Prop :=
  ∀ n, P6860866194276421144.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P11016704399192569769

`A000720(A151800(n))-A089026(n+1)`
-/

namespace A063084.P11016704399192569769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A151800 n).toNat - A089026 (n + 1)

end

end A063084.P11016704399192569769

namespace A063084

/-- `A000720(A151800(n))-A089026(n+1)` -/
def P11016704399192569769.Spec : Prop :=
  ∀ n, P11016704399192569769.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P2497807181786325371

`A000217(A014684(n+1))-A256885(n+1)`
-/

namespace A063084.P2497807181786325371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A014684 (n + 1)).toNat - A256885 (n + 1)

end

end A063084.P2497807181786325371

namespace A063084

/-- `A000217(A014684(n+1))-A256885(n+1)` -/
def P2497807181786325371.Spec : Prop :=
  ∀ n, P2497807181786325371.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P10032245375147129362

`A101203(n+1)-(A101203(n)+A062298(n+1))`
-/

namespace A063084.P10032245375147129362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (n + 1) - (A101203 n + A062298 (n + 1))

end

end A063084.P10032245375147129362

namespace A063084

/-- `A101203(n+1)-(A101203(n)+A062298(n+1))` -/
def P10032245375147129362.Spec : Prop :=
  ∀ n, P10032245375147129362.a n = A063084 (n + 1)

end A063084

/-! ## A063084.P3796333527834057637

`A101256(n+1)-(A101203(n)+A065855(n+1))`
-/

namespace A063084.P3796333527834057637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101256 (n + 1) - (A101203 n + A065855 (n + 1))

end

end A063084.P3796333527834057637

namespace A063084

/-- `A101256(n+1)-(A101203(n)+A065855(n+1))` -/
def P3796333527834057637.Spec : Prop :=
  ∀ n, P3796333527834057637.a n = A063084 (n + 1)

end A063084

/-!
# A063085: a(n) = usigma(n) - (phi(n) + d(n)), where usigma(n) is the sum of the unitary divisors of n and d(n) is the number of divisors of n.

The programs for A063085, the canonical program `A063085.P6521993689276977213` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063085 has offset 1).

The definition of A063085 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063085.P1810149344494842841

`A098189(n+1)-Δ[A006218(n)]`
-/

namespace A063085.P1810149344494842841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098189 (n + 1) - (f1 (n + 1) - f1 n)

end

end A063085.P1810149344494842841

namespace A063085

/-- `A098189(n+1)-Δ[A006218(n)]` -/
def P1810149344494842841.Spec : Prop :=
  ∀ n, P1810149344494842841.a n = A063085 (n + 1)

end A063085

/-! ## A063085.P6521993689276977213

`A046520(1+n)-A048146(n+1)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A063085

/-- `A046520(1+n)-A048146(n+1)` -/
def P6521993689276977213.Spec : Prop :=
  ∀ n, P6521993689276977213.a n = A063085 (n + 1)

theorem P6521993689276977213.correct : P6521993689276977213.Spec := by
  intro n
  simp only [A063085, Nat.add_sub_cancel]

end A063085

/-! ## A063085.P6385403204561453108

`A034448(1+n)-A061468(n+1)`
-/

namespace A063085.P6385403204561453108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (1 + n) - A061468 (n + 1)

end

end A063085.P6385403204561453108

namespace A063085

/-- `A034448(1+n)-A061468(n+1)` -/
def P6385403204561453108.Spec : Prop :=
  ∀ n, P6385403204561453108.a n = A063085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6385403204561453108.correct : P6385403204561453108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063085] [A063085.P6385403204561453108.a, A063085.P6521993689276977213.a] [A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A046520, A046520.P408125302691526791.a, A048146, A048146.P9985884013456677192.a, A061468, A061468.P5735709615131522244.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A384050, A384050.P7808103291810137926.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a]

end A063085

/-! ## A063085.P7091002151522329924

`A098189(1+n)-A000005(n+1)`
-/

namespace A063085.P7091002151522329924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098189 (1 + n) - A000005 (n + 1)

end

end A063085.P7091002151522329924

namespace A063085

/-- `A098189(1+n)-A000005(n+1)` -/
def P7091002151522329924.Spec : Prop :=
  ∀ n, P7091002151522329924.a n = A063085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7091002151522329924.correct : P7091002151522329924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063085] [A063085.P7091002151522329924.a, A063085.P6521993689276977213.a] [A000005, A000005.P16091521709108585461.a, A046520, A046520.P408125302691526791.a, A048146, A048146.P9985884013456677192.a, A098189, A098189.P4675613756573831951.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A003557, A003557.P6364735403900941810.a, A051731, A051731.P11318043630102858095.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A254503, A254503.P16877197465467938331.a, A000007, A000007.P6599383543502402472.a, A002618, A002618.P8397693677428532773.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A048158, A048158.P1757030368331788429.a, A384050, A384050.P7808103291810137926.a]

end A063085

/-! ## A063085.P14976842803095594228

`A064212(n+1)-A233541(n+1)`
-/

namespace A063085.P14976842803095594228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064212 (n + 1) - A233541 (n + 1)

end

end A063085.P14976842803095594228

namespace A063085

/-- `A064212(n+1)-A233541(n+1)` -/
def P14976842803095594228.Spec : Prop :=
  ∀ n, P14976842803095594228.a n = A063085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14976842803095594228.correct : P14976842803095594228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063085] [A063085.P14976842803095594228.a, A063085.P6521993689276977213.a] [A046520, A046520.P408125302691526791.a, A048146, A048146.P9985884013456677192.a, A064212, A064212.P10229143328642602721.a, A233541, A233541.P8613134617587554925.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A384050, A384050.P7808103291810137926.a]

end A063085

/-! ## A063085.P14168447644627352516

`A345451(n+1)-A073757(n+1)`
-/

namespace A063085.P14168447644627352516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345451 (n + 1) - A073757 (n + 1)

end

end A063085.P14168447644627352516

namespace A063085

/-- `A345451(n+1)-A073757(n+1)` -/
def P14168447644627352516.Spec : Prop :=
  ∀ n, P14168447644627352516.a n = A063085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14168447644627352516.correct : P14168447644627352516.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063085] [A063085.P14168447644627352516.a, A063085.P6521993689276977213.a] [A046520, A046520.P408125302691526791.a, A048146, A048146.P9985884013456677192.a, A073757, A073757.P6861480467973211752.a, A345451, A345451.P7254326500789221208.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A384050, A384050.P7808103291810137926.a]

end A063085

/-! ## A063085.P16339082592237419201

`A345451(n+1)+1-A061468(n+1)`
-/

namespace A063085.P16339082592237419201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345451 (n + 1) + (1 - A061468 (n + 1))

end

end A063085.P16339082592237419201

namespace A063085

/-- `A345451(n+1)+1-A061468(n+1)` -/
def P16339082592237419201.Spec : Prop :=
  ∀ n, P16339082592237419201.a n = A063085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16339082592237419201.correct : P16339082592237419201.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063085] [A063085.P16339082592237419201.a, A063085.P6521993689276977213.a] [A046520, A046520.P408125302691526791.a, A048146, A048146.P9985884013456677192.a, A061468, A061468.P5735709615131522244.a, A345451, A345451.P7254326500789221208.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A384050, A384050.P7808103291810137926.a]

end A063085

/-! ## A063085.P1406853360110484521

`A034448(n+1)-(A000010(n+1)+A000005(n+1))`
-/

namespace A063085.P1406853360110484521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - (A000010 (n + 1) + A000005 (n + 1))

end

end A063085.P1406853360110484521

namespace A063085

/-- `A034448(n+1)-(A000010(n+1)+A000005(n+1))` -/
def P1406853360110484521.Spec : Prop :=
  ∀ n, P1406853360110484521.a n = A063085 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1406853360110484521.correct : P1406853360110484521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063085] [A063085.P1406853360110484521.a, A063085.P6521993689276977213.a] [A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A034448, A034448.P10900256174600810407.f1, A034448.P10900256174600810407.a, A046520, A046520.P408125302691526791.a, A048146, A048146.P9985884013456677192.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A254503, A254503.P16877197465467938331.a, A002618, A002618.P8397693677428532773.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, A384050, A384050.P7808103291810137926.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, A055231, A055231.P8962300905713718501.a, A057521, A057521.P7284310941140114823.a]

end A063085

/-! ## A063085.P2038248165701512710

`A098189(n+1)-∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]`
-/

namespace A063085.P2038248165701512710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098189 (n + 1) - ∑ k ∈ Finset.range (f1 n + 1), (⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋ - ⌊(n : ℚ) / (k + 1 : ℚ)⌋)

end

end A063085.P2038248165701512710

namespace A063085

/-- `A098189(n+1)-∑{#}[n, floor((n+1)/(#+1))-floor(n/(#+1))]` -/
def P2038248165701512710.Spec : Prop :=
  ∀ n, P2038248165701512710.a n = A063085 (n + 1)

end A063085

/-!
# A063086: a(n) = gcd(1 + prime(n+1), 1 + prime(n)).

The programs for A063086, the canonical program `A063086.P5598111624573631494` is in `Seq.B001.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063086 has offset 1).

The definition of A063086 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(1+A000040(n+2), 1+A000040(n+1))` (program `A063086.P5598111624573631494`, by `A063086.P5598111624573631494.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063086.P5598111624573631494

`gcd(1+A000040(n+2), 1+A000040(n+1))`

The canonical program, it is in `Seq.B001.C003`.
-/

namespace A063086

/-- `gcd(1+A000040(n+2), 1+A000040(n+1))` -/
def P5598111624573631494.Spec : Prop :=
  ∀ n, (P5598111624573631494.a n : ℤ) = A063086 (n + 1)

theorem P5598111624573631494.correct : P5598111624573631494.Spec := by
  intro n
  simp only [A063086, Nat.add_sub_cancel]

end A063086

/-! ## A063086.P9984572204187854457

`A180617(n+1)/A309772(n+1)`
-/

namespace A063086.P9984572204187854457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A180617 (n + 1) : ℚ) / (A309772 (n + 1) : ℚ)

end

end A063086.P9984572204187854457

namespace A063086

/-- `A180617(n+1)/A309772(n+1)` -/
def P9984572204187854457.Spec : Prop :=
  ∀ n, P9984572204187854457.a n = (A063086 (n + 1) : ℚ)

end A063086

/-! ## A063086.P11683879308177536840

`gcd(A001223(n+1), A008864(n+1))`
-/

namespace A063086.P11683879308177536840
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001223 (n + 1)) (A008864 (n + 1))

end

end A063086.P11683879308177536840

namespace A063086

/-- `gcd(A001223(n+1), A008864(n+1))` -/
def P11683879308177536840.Spec : Prop :=
  ∀ n, (P11683879308177536840.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P4133426944501475471

`gcd(A055670(n+1), A078612(n+1))`
-/

namespace A063086.P4133426944501475471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055670 (n + 1)) (A078612 (n + 1))

end

end A063086.P4133426944501475471

namespace A063086

/-- `gcd(A055670(n+1), A078612(n+1))` -/
def P4133426944501475471.Spec : Prop :=
  ∀ n, (P4133426944501475471.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P6669638109677088930

`gcd(A135731(n+1), A175216(n+1))`
-/

namespace A063086.P6669638109677088930
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A135731 (n + 1)) (A175216 (n + 1))

end

end A063086.P6669638109677088930

namespace A063086

/-- `gcd(A135731(n+1), A175216(n+1))` -/
def P6669638109677088930.Spec : Prop :=
  ∀ n, (P6669638109677088930.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P15662751966883239566

`gcd(A036690(n+1), A352851(n+1))`
-/

namespace A063086.P15662751966883239566
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A036690 (n + 1)) (A352851 (n + 1))

end

end A063086.P15662751966883239566

namespace A063086

/-- `gcd(A036690(n+1), A352851(n+1))` -/
def P15662751966883239566.Spec : Prop :=
  ∀ n, (P15662751966883239566.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P5413138539709948276

`gcd(A123134(n+1), A345727(n+1))`
-/

namespace A063086.P5413138539709948276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A123134 (n + 1)) (A345727 (n + 1))

end

end A063086.P5413138539709948276

namespace A063086

/-- `gcd(A123134(n+1), A345727(n+1))` -/
def P5413138539709948276.Spec : Prop :=
  ∀ n, (P5413138539709948276.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P3127184266733509162

`gcd(A028815(n+1), A055670(n+2))`
-/

namespace A063086.P3127184266733509162
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028815 (n + 1)) (A055670 (n + 2))

end

end A063086.P3127184266733509162

namespace A063086

/-- `gcd(A028815(n+1), A055670(n+2))` -/
def P3127184266733509162.Spec : Prop :=
  ∀ n, (P3127184266733509162.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P5455932729100102926

`gcd(sqrt(A001248(n+1))+1, A291463(n+1))`
-/

namespace A063086.P5455932729100102926
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (Real.sqrt (A001248 (n + 1) : ℝ) + 1)) (A291463 (n + 1))

end

end A063086.P5455932729100102926

namespace A063086

/-- `gcd(sqrt(A001248(n+1))+1, A291463(n+1))` -/
def P5455932729100102926.Spec : Prop :=
  ∀ n, (P5455932729100102926.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P5246233960429415180

`gcd(A000040(n+1)+1, Δ[A000040(n+1)])`
-/

namespace A063086.P5246233960429415180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000040 (n + 1) + 1) (f1 (n + 1) - f1 n)

end

end A063086.P5246233960429415180

namespace A063086

/-- `gcd(A000040(n+1)+1, Δ[A000040(n+1)])` -/
def P5246233960429415180.Spec : Prop :=
  ∀ n, (P5246233960429415180.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P971086808884916410

`gcd(A008864(A028310(n+1)), A008864(n+2))`
-/

namespace A063086.P971086808884916410
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008864 (A028310 (n + 1)).toNat) (A008864 (n + 2))

end

end A063086.P971086808884916410

namespace A063086

/-- `gcd(A008864(A028310(n+1)), A008864(n+2))` -/
def P971086808884916410.Spec : Prop :=
  ∀ n, (P971086808884916410.a n : ℤ) = A063086 (n + 1)

end A063086

/-! ## A063086.P6311068396434099225

`A008864(n+1)/A309772(n+1)*A008864(n+2)`
-/

namespace A063086.P6311068396434099225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008864 (n + 1) : ℚ) / (A309772 (n + 1) : ℚ) * (A008864 (n + 2) : ℚ)

end

end A063086.P6311068396434099225

namespace A063086

/-- `A008864(n+1)/A309772(n+1)*A008864(n+2)` -/
def P6311068396434099225.Spec : Prop :=
  ∀ n, P6311068396434099225.a n = (A063086 (n + 1) : ℚ)

end A063086

/-! ## A063086.P6704581917101329438

`A342670(p?[2*n+1])`
-/

namespace A063086.P6704581917101329438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342670 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A063086.P6704581917101329438

namespace A063086

/-- `A342670(p?[2*n+1])` -/
def P6704581917101329438.Spec : Prop :=
  ∀ n, P6704581917101329438.a n = A063086 (n + 1)

end A063086

/-! ## A063086.P16558095850755875622

`A341530(A000040(n+1))`
-/

namespace A063086.P16558095850755875622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341530 (A000040 (n + 1)).toNat

end

end A063086.P16558095850755875622

namespace A063086

/-- `A341530(A000040(n+1))` -/
def P16558095850755875622.Spec : Prop :=
  ∀ n, P16558095850755875622.a n = A063086 (n + 1)

end A063086

/-! ## A063086.P5966620595373577840

`A355932(A006005(n+1))`
-/

namespace A063086.P5966620595373577840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355932 (A006005 (n + 1)).toNat

end

end A063086.P5966620595373577840

namespace A063086

/-- `A355932(A006005(n+1))` -/
def P5966620595373577840.Spec : Prop :=
  ∀ n, P5966620595373577840.a n = A063086 (n + 1)

end A063086

/-!
# A063087: Dimension of the space of weight 2n cusp forms for Gamma_0( 19 ).

The programs for A063087, the canonical program `A063087.P5783863079483175208` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063087 has offset 1).

The definition of A063087 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063087.P5783863079483175208

`ogf((1+3x+4x^2+x^3+x^4)/(1-x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063087

/-- `ogf((1+3x+4x^2+x^3+x^4)/(1-x-x^3+x^4))` -/
def P5783863079483175208.Spec : Prop :=
  ∀ n, P5783863079483175208.a n = A063087 (n + 1)

theorem P5783863079483175208.correct : P5783863079483175208.Spec := by
  intro n
  simp only [A063087, Nat.add_sub_cancel]

end A063087

/-! ## A063087.P8090044754677333402

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=8, a(3)=10, a(4)=14`
-/

namespace A063087.P8090044754677333402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 8, 10, 14] fun n a =>
  a (n - 1) + a (n - 3) - a (n - 4)

end

end A063087.P8090044754677333402

namespace A063087

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P8090044754677333402.Spec : Prop :=
  ∀ n, P8090044754677333402.a n = A063087 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8090044754677333402.correct : P8090044754677333402.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063087, Nat.add_sub_cancel, A063087.P8090044754677333402.a, A063087.P5783863079483175208.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063087

/-! ## A063087.P4244083545785260112

`a(n-3)+10` with `a(0)=1, a(1)=4, a(2)=8, a(3)=10`
-/

namespace A063087.P4244083545785260112
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 8, 10] fun n a =>
  a (n - 3) + 10

end

end A063087.P4244083545785260112

namespace A063087

/-- `a(n-3)+10` -/
def P4244083545785260112.Spec : Prop :=
  ∀ n, (P4244083545785260112.a n : ℤ) = A063087 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4244083545785260112.correct : P4244083545785260112.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063087, Nat.add_sub_cancel, A063087.P4244083545785260112.a, A063087.P5783863079483175208.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063087

/-! ## A063087.P4225207712264657507

`∑[1+a(n²%3)]` with `a(0)=1, a(1)=3`
-/

namespace A063087.P4225207712264657507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  1 + f1 (n ^ 2 % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063087.P4225207712264657507

namespace A063087

/-- `∑[1+a(n²%3)]` -/
def P4225207712264657507.Spec : Prop :=
  ∀ n, (P4225207712264657507.a n : ℤ) = A063087 (n + 1)

end A063087

/-! ## A063087.P2300823837930253910

`floor(2/acot(ceil(5*n/3)))`
-/

namespace A063087.P2300823837930253910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (⌈5 * ((n : ℚ) / 3)⌉ : ℝ)⌋

end

end A063087.P2300823837930253910

namespace A063087

/-- `floor(2/acot(ceil(5*n/3)))` -/
def P2300823837930253910.Spec : Prop :=
  ∀ n, P2300823837930253910.a n = A063087 (n + 1)

end A063087

/-! ## A063087.P15060603081703258743

`round(2/acot(ceil(5*n/3)))`
-/

namespace A063087.P15060603081703258743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / SequenceMachineLib.acot (⌈5 * ((n : ℚ) / 3)⌉ : ℝ))

end

end A063087.P15060603081703258743

namespace A063087

/-- `round(2/acot(ceil(5*n/3)))` -/
def P15060603081703258743.Spec : Prop :=
  ∀ n, P15060603081703258743.a n = A063087 (n + 1)

end A063087

/-! ## A063087.P3663862744595313272

`∑[floor(atan(n))+4-gcd(3, n)]`
-/

namespace A063087.P3663862744595313272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n : ℝ)⌋ + (4 - (Nat.gcd 3 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063087.P3663862744595313272

namespace A063087

/-- `∑[floor(atan(n))+4-gcd(3, n)]` -/
def P3663862744595313272.Spec : Prop :=
  ∀ n, P3663862744595313272.a n = A063087 (n + 1)

end A063087

/-! ## A063087.P14507013182618816695

`∑[floor(atan(n))+C(3, n%3)]`
-/

namespace A063087.P14507013182618816695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (n : ℝ)⌋ + (Nat.choose 3 (n % 3) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063087.P14507013182618816695

namespace A063087

/-- `∑[floor(atan(n))+C(3, n%3)]` -/
def P14507013182618816695.Spec : Prop :=
  ∀ n, P14507013182618816695.a n = A063087 (n + 1)

end A063087

/-! ## A063087.P14609929824784339699

`∑[abs(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=4, a(3)=2, a(4)=4`
-/

namespace A063087.P14609929824784339699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4, 2, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063087.P14609929824784339699

namespace A063087

/-- `∑[abs(a(n-3))]` -/
def P14609929824784339699.Spec : Prop :=
  ∀ n, (P14609929824784339699.a n : ℤ) = A063087 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14609929824784339699.correct : P14609929824784339699.Spec := by
  sequence_tactic Tactics.keepers_merged [A063087] [A063087.P14609929824784339699.f1, A063087.P14609929824784339699.a, A063087.P5783863079483175208.a] []

end A063087

/-! ## A063087.P4963110905068403684

`∑[dr(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=4, a(3)=2, a(4)=4`
-/

namespace A063087.P4963110905068403684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4, 2, 4] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063087.P4963110905068403684

namespace A063087

/-- `∑[dr(a(n-3))]` -/
def P4963110905068403684.Spec : Prop :=
  ∀ n, (P4963110905068403684.a n : ℤ) = A063087 (n + 1)

end A063087

/-! ## A063087.P6283181030890599755

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=4, a(3)=2, a(4)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A063087.P6283181030890599755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4, 2, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063087.P6283181030890599755

namespace A063087

/-- `∑[floor(a(n-3))]` -/
def P6283181030890599755.Spec : Prop :=
  ∀ n, (P6283181030890599755.a n : ℤ) = A063087 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6283181030890599755.correct : P6283181030890599755.Spec := by
  sequence_tactic Tactics.keepers_merged [A063087] [A063087.P6283181030890599755.f1, A063087.P6283181030890599755.a, A063087.P5783863079483175208.a] []

end A063087

/-! ## A063087.P7393250940429227231

`A063200(n+1)+2*n`
-/

namespace A063087.P7393250940429227231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063200 (n + 1) + (2 * n : ℤ)

end

end A063087.P7393250940429227231

namespace A063087

/-- `A063200(n+1)+2*n` -/
def P7393250940429227231.Spec : Prop :=
  ∀ n, P7393250940429227231.a n = A063087 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7393250940429227231.correct : P7393250940429227231.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063087, Nat.add_sub_cancel, A063087.P7393250940429227231.a, A063087.P5783863079483175208.a, A063200, A063200.P16842438131777264556.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 2, -1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063087

/-! ## A063087.P3272841279840749654

`A063089(n+1)-2*n`
-/

namespace A063087.P3272841279840749654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063089 (n + 1) - (2 * n : ℤ)

end

end A063087.P3272841279840749654

namespace A063087

/-- `A063089(n+1)-2*n` -/
def P3272841279840749654.Spec : Prop :=
  ∀ n, P3272841279840749654.a n = A063087 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3272841279840749654.correct : P3272841279840749654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063087, Nat.add_sub_cancel, A063087.P3272841279840749654.a, A063087.P5783863079483175208.a, A063089, A063089.P2137032872820124832.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063087

/-! ## A063087.P5358396489311219547

`A063099(n+1)-Δ[n²]`
-/

namespace A063087.P5358396489311219547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063099 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A063087.P5358396489311219547

namespace A063087

/-- `A063099(n+1)-Δ[n²]` -/
def P5358396489311219547.Spec : Prop :=
  ∀ n, P5358396489311219547.a n = A063087 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5358396489311219547.correct : P5358396489311219547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063087] [A063087.P5358396489311219547.f1, A063087.P5358396489311219547.a, A063087.P5783863079483175208.a] [A063099, A063099.P12951045834725687478.a]

end A063087

/-! ## A063087.P12849300433658349618

`ceil(A063220(n+1)/2)-1`
-/

namespace A063087.P12849300433658349618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A063220 (n + 1) : ℚ) / 2⌉ - 1

end

end A063087.P12849300433658349618

namespace A063087

/-- `ceil(A063220(n+1)/2)-1` -/
def P12849300433658349618.Spec : Prop :=
  ∀ n, P12849300433658349618.a n = A063087 (n + 1)

end A063087

/-! ## A063087.P10982321588232718538

`A063218(n+1)-2*(n+1)`
-/

namespace A063087.P10982321588232718538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063218 (n + 1) - (2 * (n + 1) : ℤ)

end

end A063087.P10982321588232718538

namespace A063087

/-- `A063218(n+1)-2*(n+1)` -/
def P10982321588232718538.Spec : Prop :=
  ∀ n, P10982321588232718538.a n = A063087 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10982321588232718538.correct : P10982321588232718538.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063087, Nat.add_sub_cancel, A063087.P10982321588232718538.a, A063087.P5783863079483175208.a, A063218, A063218.P18234836807558141581.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [3, 5, 6, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063087

/-! ## A063087.P13726250929796425579

`A298786(n)+A011655(n)`
-/

namespace A063087.P13726250929796425579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298786 n + A011655 n

end

end A063087.P13726250929796425579

namespace A063087

/-- `A298786(n)+A011655(n)` -/
def P13726250929796425579.Spec : Prop :=
  ∀ n, P13726250929796425579.a n = A063087 (n + 1)

end A063087

/-! ## A063087.P15517897668823268288

`A008611(n+1)+A008486(n)`
-/

namespace A063087.P15517897668823268288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (n + 1) + A008486 n

end

end A063087.P15517897668823268288

namespace A063087

/-- `A008611(n+1)+A008486(n)` -/
def P15517897668823268288.Spec : Prop :=
  ∀ n, P15517897668823268288.a n = A063087 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15517897668823268288.correct : P15517897668823268288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063087] [A063087.P15517897668823268288.a, A063087.P5783863079483175208.a] [A008486, A008486.P11623131867527198563.a, A008611, A008611.P13529448793166959438.a]

end A063087

/-! ## A063087.P15795558756986073968

`A063224(n+1)+A004277(n)`
-/

namespace A063087.P15795558756986073968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063224 (n + 1) + A004277 n

end

end A063087.P15795558756986073968

namespace A063087

/-- `A063224(n+1)+A004277(n)` -/
def P15795558756986073968.Spec : Prop :=
  ∀ n, P15795558756986073968.a n = A063087 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15795558756986073968.correct : P15795558756986073968.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063087, Nat.add_sub_cancel, A063087.P15795558756986073968.a, A063087.P5783863079483175208.a, A004277, A004277.P16884561295845951342.a, A063224, A063224.P2851558114836419567.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, -2, 1] [1, 1, 1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063087

/-! ## A063087.P16664535957564882906

`A047281(n+1)+A028310(n)`
-/

namespace A063087.P16664535957564882906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047281 (n + 1) + A028310 n

end

end A063087.P16664535957564882906

namespace A063087

/-- `A047281(n+1)+A028310(n)` -/
def P16664535957564882906.Spec : Prop :=
  ∀ n, P16664535957564882906.a n = A063087 (n + 1)

end A063087

/-!
# A063088: a(n) = Sum_{k=1..n} phi(k) - Sum{k=1..n} d(k), where d() is the number of divisors function.

The programs for A063088, the canonical program `A063088.P233869695303598364` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063088 has offset 1).

The definition of A063088 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063088.P233869695303598364

`A002088(n+1)-A006218(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A063088

/-- `A002088(n+1)-A006218(n+1)` -/
def P233869695303598364.Spec : Prop :=
  ∀ n, P233869695303598364.a n = A063088 (n + 1)

theorem P233869695303598364.correct : P233869695303598364.Spec := by
  intro n
  simp only [A063088, Nat.add_sub_cancel]

end A063088

/-! ## A063088.P6720065869463418645

`∑[A063070(1+n)]`
-/

namespace A063088.P6720065869463418645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063070 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P6720065869463418645

namespace A063088

/-- `∑[A063070(1+n)]` -/
def P6720065869463418645.Spec : Prop :=
  ∀ n, P6720065869463418645.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P17506861496688038569

`∑[1-A351561(1+n)+n]`
-/

namespace A063088.P17506861496688038569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A351561 (1 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P17506861496688038569

namespace A063088

/-- `∑[1-A351561(1+n)+n]` -/
def P17506861496688038569.Spec : Prop :=
  ∀ n, P17506861496688038569.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P4123913931798560547

`A063070(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A063088.P4123913931798560547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A063070 (n + 1) + a (n - 1)

end

end A063088.P4123913931798560547

namespace A063088

/-- `A063070(n+1)+a(n-1)` -/
def P4123913931798560547.Spec : Prop :=
  ∀ n, P4123913931798560547.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P12403282823082425785

`∑[Δ[A002088(n)]-∏{e}[n+1, #+1]]`
-/

namespace A063088.P12403282823082425785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - ((∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P12403282823082425785

namespace A063088

/-- `∑[Δ[A002088(n)]-∏{e}[n+1, #+1]]` -/
def P12403282823082425785.Spec : Prop :=
  ∀ n, P12403282823082425785.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P11975844487775540016

`∑[A000010(n+1)-∏{e}[n+1, #+1]]`
-/

namespace A063088.P11975844487775540016
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P11975844487775540016

namespace A063088

/-- `∑[A000010(n+1)-∏{e}[n+1, #+1]]` -/
def P11975844487775540016.Spec : Prop :=
  ∀ n, P11975844487775540016.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P923086710008876488

`∑[n-A219428(n+1)-∏{e}[n+1, #+1]]`
-/

namespace A063088.P923086710008876488
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A219428 (n + 1) - ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P923086710008876488

namespace A063088

/-- `∑[n-A219428(n+1)-∏{e}[n+1, #+1]]` -/
def P923086710008876488.Spec : Prop :=
  ∀ n, P923086710008876488.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P9757897918522994808

`∑[A319998(2*(n+1))/2-∏{e}[n+1, #+1]]`
-/

namespace A063088.P9757897918522994808
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319998 (2 * (n + 1)) : ℚ) / 2 - ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P9757897918522994808

namespace A063088

/-- `∑[A319998(2*(n+1))/2-∏{e}[n+1, #+1]]` -/
def P9757897918522994808.Spec : Prop :=
  ∀ n, P9757897918522994808.a n = (A063088 (n + 1) : ℚ)

end A063088

/-! ## A063088.P12787506039114426426

`∑[A002618(n+1)/(n+1)-∏{e}[n+1, #+1]]`
-/

namespace A063088.P12787506039114426426
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002618 (n + 1) : ℚ) / (n + 1 : ℚ) - ((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P12787506039114426426

namespace A063088

/-- `∑[A002618(n+1)/(n+1)-∏{e}[n+1, #+1]]` -/
def P12787506039114426426.Spec : Prop :=
  ∀ n, P12787506039114426426.a n = (A063088 (n + 1) : ℚ)

end A063088

/-! ## A063088.P7447796311262143275

`∑[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-A000005(n+1)]`
-/

namespace A063088.P7447796311262143275
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f3 n), ((p : ℤ) - 1) : ℤ) : ℚ) - (A000005 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P7447796311262143275

namespace A063088

/-- `∑[(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-A000005(n+1)]` -/
def P7447796311262143275.Spec : Prop :=
  ∀ n, P7447796311262143275.a n = (A063088 (n + 1) : ℚ)

end A063088

/-! ## A063088.P8375663688094366668

`A015614(n+1)-A077597(n)`
-/

namespace A063088.P8375663688094366668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015614 (n + 1) - A077597 n

end

end A063088.P8375663688094366668

namespace A063088

/-- `A015614(n+1)-A077597(n)` -/
def P8375663688094366668.Spec : Prop :=
  ∀ n, P8375663688094366668.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P15088011363565998970

`A091369(n+1)-A397992(n)`
-/

namespace A063088.P15088011363565998970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091369 (n + 1) - A397992 n

end

end A063088.P15088011363565998970

namespace A063088

/-- `A091369(n+1)-A397992(n)` -/
def P15088011363565998970.Spec : Prop :=
  ∀ n, P15088011363565998970.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P5332368967393968899

`A015613(n+1)-A002541(n+1)`
-/

namespace A063088.P5332368967393968899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015613 (n + 1) - A002541 (n + 1)

end

end A063088.P5332368967393968899

namespace A063088

/-- `A015613(n+1)-A002541(n+1)` -/
def P5332368967393968899.Spec : Prop :=
  ∀ n, P5332368967393968899.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P7067147442049475169

`A005728(n+1)-A054519(n+1)`
-/

namespace A063088.P7067147442049475169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 (n + 1) - A054519 (n + 1)

end

end A063088.P7067147442049475169

namespace A063088

/-- `A005728(n+1)-A054519(n+1)` -/
def P7067147442049475169.Spec : Prop :=
  ∀ n, P7067147442049475169.a n = A063088 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7067147442049475169.correct : P7067147442049475169.Spec := by
  intro n
  simp only [A063088, Nat.add_sub_cancel, A063088.P7067147442049475169.a, A063088.P233869695303598364.a, A002088, A002088.P11293466613211840242.a, A005728, A005728.P12032251568510858139.a, A006218, A006218.P9218434490128439557.a, A054519, A054519.P3292618312068876157.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063088

/-! ## A063088.P11958497261474570791

`A092249(n+1)-A006218(n+1)`
-/

namespace A063088.P11958497261474570791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092249 (n + 1) - A006218 (n + 1)

end

end A063088.P11958497261474570791

namespace A063088

/-- `A092249(n+1)-A006218(n+1)` -/
def P11958497261474570791.Spec : Prop :=
  ∀ n, P11958497261474570791.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P1545902460150865436

`A161664(n+1)-A063985(n+1)`
-/

namespace A063088.P1545902460150865436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161664 (n + 1) - A063985 (n + 1)

end

end A063088.P1545902460150865436

namespace A063088

/-- `A161664(n+1)-A063985(n+1)` -/
def P1545902460150865436.Spec : Prop :=
  ∀ n, P1545902460150865436.a n = A063088 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1545902460150865436.correct : P1545902460150865436.Spec := by
  intro n
  simp only [A063088, Nat.add_sub_cancel, A063088.P1545902460150865436.a, A063088.P233869695303598364.a, A002088, A002088.P11293466613211840242.a, A006218, A006218.P9218434490128439557.a, A063985, A063985.P3942861327483730228.a, A161664, A161664.P17260438586018701071.a, A000005, A000005.P16091521709108585461.a, A000010, A000010.P4673923239450215316.a, A000217, A000217.P10269402890581615239.a, A003557, A003557.P6364735403900941810.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A063088

/-! ## A063088.P4549058084817480573

`A187263(n+1)-A161886(n+1)`
-/

namespace A063088.P4549058084817480573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187263 (n + 1) - A161886 (n + 1)

end

end A063088.P4549058084817480573

namespace A063088

/-- `A187263(n+1)-A161886(n+1)` -/
def P4549058084817480573.Spec : Prop :=
  ∀ n, P4549058084817480573.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P501618343212474514

`A236632(n+1)-A292769(n+1)`
-/

namespace A063088.P501618343212474514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236632 (n + 1) - A292769 (n + 1)

end

end A063088.P501618343212474514

namespace A063088

/-- `A236632(n+1)-A292769(n+1)` -/
def P501618343212474514.Spec : Prop :=
  ∀ n, P501618343212474514.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P9875407616862416751

`A292768(n+1)-A366983(n+1)`
-/

namespace A063088.P9875407616862416751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292768 (n + 1) - A366983 (n + 1)

end

end A063088.P9875407616862416751

namespace A063088

/-- `A292768(n+1)-A366983(n+1)` -/
def P9875407616862416751.Spec : Prop :=
  ∀ n, P9875407616862416751.a n = A063088 (n + 1)

end A063088

/-! ## A063088.P3371419196313016937

`∑[A000010(n+1)-Δ[A006218(n)]]`
-/

namespace A063088.P3371419196313016937
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063088.P3371419196313016937

namespace A063088

/-- `∑[A000010(n+1)-Δ[A006218(n)]]` -/
def P3371419196313016937.Spec : Prop :=
  ∀ n, P3371419196313016937.a n = A063088 (n + 1)

end A063088

/-!
# A063089: Dimension of the space of weight 2n cusp forms for Gamma_0( 21 ).

The programs for A063089, the canonical program `A063089.P2137032872820124832` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063089 has offset 1).

The definition of A063089 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063089.P2137032872820124832

`ogf((1+5x+6x^2+3x^3+x^4)/(1-x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063089

/-- `ogf((1+5x+6x^2+3x^3+x^4)/(1-x-x^3+x^4))` -/
def P2137032872820124832.Spec : Prop :=
  ∀ n, P2137032872820124832.a n = A063089 (n + 1)

theorem P2137032872820124832.correct : P2137032872820124832.Spec := by
  intro n
  simp only [A063089, Nat.add_sub_cancel]

end A063089

/-! ## A063089.P14942946763193973802

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=12, a(3)=16, a(4)=22`
-/

namespace A063089.P14942946763193973802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 12, 16, 22] fun n a =>
  a (n - 1) + a (n - 3) - a (n - 4)

end

end A063089.P14942946763193973802

namespace A063089

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P14942946763193973802.Spec : Prop :=
  ∀ n, P14942946763193973802.a n = A063089 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14942946763193973802.correct : P14942946763193973802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P14942946763193973802.a, A063089.P2137032872820124832.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063089

/-! ## A063089.P15524174935424758879

`a(n-3)+16` with `a(0)=1, a(1)=6, a(2)=12, a(3)=16`
-/

namespace A063089.P15524174935424758879
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6, 12, 16] fun n a =>
  a (n - 3) + 16

end

end A063089.P15524174935424758879

namespace A063089

/-- `a(n-3)+16` -/
def P15524174935424758879.Spec : Prop :=
  ∀ n, (P15524174935424758879.a n : ℤ) = A063089 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15524174935424758879.correct : P15524174935424758879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P15524174935424758879.a, A063089.P2137032872820124832.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063089

/-! ## A063089.P7663188243514702442

`floor(2/acot(ceil(8*n/3)))`
-/

namespace A063089.P7663188243514702442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (⌈8 * ((n : ℚ) / 3)⌉ : ℝ)⌋

end

end A063089.P7663188243514702442

namespace A063089

/-- `floor(2/acot(ceil(8*n/3)))` -/
def P7663188243514702442.Spec : Prop :=
  ∀ n, P7663188243514702442.a n = A063089 (n + 1)

end A063089

/-! ## A063089.P12072066699813465522

`round(2/acot(ceil(8*n/3)))`
-/

namespace A063089.P12072066699813465522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / SequenceMachineLib.acot (⌈8 * ((n : ℚ) / 3)⌉ : ℝ))

end

end A063089.P12072066699813465522

namespace A063089

/-- `round(2/acot(ceil(8*n/3)))` -/
def P12072066699813465522.Spec : Prop :=
  ∀ n, P12072066699813465522.a n = A063089 (n + 1)

end A063089

/-! ## A063089.P1798927324327697177

`∑[abs(a(n-3))]` with `a(0)=1, a(1)=5, a(2)=6, a(3)=4, a(4)=6`
-/

namespace A063089.P1798927324327697177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 6, 4, 6] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063089.P1798927324327697177

namespace A063089

/-- `∑[abs(a(n-3))]` -/
def P1798927324327697177.Spec : Prop :=
  ∀ n, (P1798927324327697177.a n : ℤ) = A063089 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1798927324327697177.correct : P1798927324327697177.Spec := by
  sequence_tactic Tactics.keepers_merged [A063089] [A063089.P1798927324327697177.f1, A063089.P1798927324327697177.a, A063089.P2137032872820124832.a] []

end A063089

/-! ## A063089.P15517964054076151876

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=5, a(2)=6, a(3)=4, a(4)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A063089.P15517964054076151876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 6, 4, 6] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063089.P15517964054076151876

namespace A063089

/-- `∑[floor(a(n-3))]` -/
def P15517964054076151876.Spec : Prop :=
  ∀ n, (P15517964054076151876.a n : ℤ) = A063089 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15517964054076151876.correct : P15517964054076151876.Spec := by
  sequence_tactic Tactics.keepers_merged [A063089] [A063089.P15517964054076151876.f1, A063089.P15517964054076151876.a, A063089.P2137032872820124832.a] []

end A063089

/-! ## A063089.P4507435679102895367

`fp[n²%(2*n+1)/8]`
-/

namespace A063089.P4507435679102895367
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 % (2 * n + 1) : ℕ) : ℚ) / 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063089.P4507435679102895367

namespace A063089

/-- `fp[n²%(2*n+1)/8]` -/
def P4507435679102895367.Spec : Prop :=
  ∀ n, (P4507435679102895367.a n : ℤ) = A063089 (n + 1)

end A063089

/-! ## A063089.P9475434931588016223

`∑[a(n-3)%7]` with `a(0)=1, a(1)=5, a(2)=6, a(3)=4, a(4)=6`
-/

namespace A063089.P9475434931588016223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 6, 4, 6] fun n f1 =>
  f1 (n - 3) % 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063089.P9475434931588016223

namespace A063089

/-- `∑[a(n-3)%7]` -/
def P9475434931588016223.Spec : Prop :=
  ∀ n, (P9475434931588016223.a n : ℤ) = A063089 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9475434931588016223.correct : P9475434931588016223.Spec := by
  sequence_tactic Tactics.keepers_merged [A063089] [A063089.P9475434931588016223.f1, A063089.P9475434931588016223.a, A063089.P2137032872820124832.a] []

end A063089

/-! ## A063089.P10207818984100379376

`6-(and(2, a(n-2))-a(n-1))` with `a(0)=1, a(1)=6`
-/

namespace A063089.P10207818984100379376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  6 - (Int.land 2 (a (n - 2)) - a (n - 1))

end

end A063089.P10207818984100379376

namespace A063089

/-- `6-(and(2, a(n-2))-a(n-1))` -/
def P10207818984100379376.Spec : Prop :=
  ∀ n, P10207818984100379376.a n = A063089 (n + 1)

end A063089

/-! ## A063089.P17199506187448096942

`comp[2*(n+1)]+∑[5-gcd(3, n)]-1`
-/

namespace A063089.P17199506187448096942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (Nat.gcd 3 n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) + (∑ j ∈ Finset.range (n + 1), f2 j - 1)

end

end A063089.P17199506187448096942

namespace A063089

/-- `comp[2*(n+1)]+∑[5-gcd(3, n)]-1` -/
def P17199506187448096942.Spec : Prop :=
  ∀ n, P17199506187448096942.a n = A063089 (n + 1)

end A063089

/-! ## A063089.P5885042217352611705

`A063099(n+1)-1`
-/

namespace A063089.P5885042217352611705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063099 (n + 1) - 1

end

end A063089.P5885042217352611705

namespace A063089

/-- `A063099(n+1)-1` -/
def P5885042217352611705.Spec : Prop :=
  ∀ n, P5885042217352611705.a n = A063089 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5885042217352611705.correct : P5885042217352611705.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P5885042217352611705.a, A063089.P2137032872820124832.a, A063099, A063099.P12951045834725687478.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 5, 6, 2, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063089

/-! ## A063089.P10800545204213041918

`A063218(n+1)-2`
-/

namespace A063089.P10800545204213041918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063218 (n + 1) - 2

end

end A063089.P10800545204213041918

namespace A063089

/-- `A063218(n+1)-2` -/
def P10800545204213041918.Spec : Prop :=
  ∀ n, P10800545204213041918.a n = A063089 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P10800545204213041918.correct : P10800545204213041918.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P10800545204213041918.a, A063089.P2137032872820124832.a, A063218, A063218.P18234836807558141581.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [3, 5, 6, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063089

/-! ## A063089.P13928967062559241948

`A063087(n+1)+2*n`
-/

namespace A063089.P13928967062559241948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063087 (n + 1) + (2 * n : ℤ)

end

end A063089.P13928967062559241948

namespace A063089

/-- `A063087(n+1)+2*n` -/
def P13928967062559241948.Spec : Prop :=
  ∀ n, P13928967062559241948.a n = A063089 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13928967062559241948.correct : P13928967062559241948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P13928967062559241948.a, A063089.P2137032872820124832.a, A063087, A063087.P5783863079483175208.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3, 4, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063089

/-! ## A063089.P17832634935756413371

`A063117(n+1)-4*n`
-/

namespace A063089.P17832634935756413371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063117 (n + 1) - (4 * n : ℤ)

end

end A063089.P17832634935756413371

namespace A063089

/-- `A063117(n+1)-4*n` -/
def P17832634935756413371.Spec : Prop :=
  ∀ n, P17832634935756413371.a n = A063089 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17832634935756413371.correct : P17832634935756413371.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P17832634935756413371.a, A063089.P2137032872820124832.a, A063117, A063117.P1815007750341895627.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 9, 10, 7, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063089

/-! ## A063089.P18407355315323525633

`round(A219529(n)+sin(n%6)²)`
-/

namespace A063089.P18407355315323525633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A219529 n : ℝ) + Real.sin ((n % 6 : ℕ) : ℝ) ^ 2)

end

end A063089.P18407355315323525633

namespace A063089

/-- `round(A219529(n)+sin(n%6)²)` -/
def P18407355315323525633.Spec : Prop :=
  ∀ n, P18407355315323525633.a n = A063089 (n + 1)

end A063089

/-! ## A063089.P6384997038971460528

`A063111(n+1)-2*(n+1)`
-/

namespace A063089.P6384997038971460528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063111 (n + 1) - (2 * (n + 1) : ℤ)

end

end A063089.P6384997038971460528

namespace A063089

/-- `A063111(n+1)-2*(n+1)` -/
def P6384997038971460528.Spec : Prop :=
  ∀ n, P6384997038971460528.a n = A063089 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6384997038971460528.correct : P6384997038971460528.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P6384997038971460528.a, A063089.P2137032872820124832.a, A063111, A063111.P5455928878559464136.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063089

/-! ## A063089.P14841158562145547111

`A063238(n+1)-4*(n+1)`
-/

namespace A063089.P14841158562145547111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063238 (n + 1) - (4 * (n + 1) : ℤ)

end

end A063089.P14841158562145547111

namespace A063089

/-- `A063238(n+1)-4*(n+1)` -/
def P14841158562145547111.Spec : Prop :=
  ∀ n, P14841158562145547111.a n = A063089 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14841158562145547111.correct : P14841158562145547111.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063089, Nat.add_sub_cancel, A063089.P14841158562145547111.a, A063089.P2137032872820124832.a, A063238, A063238.P12572586050936441908.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [5, 9, 10, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063089

/-! ## A063089.P11370272660303859549

`floor(2/acot(3*n))-A005843(floor(n/3))`
-/

namespace A063089.P11370272660303859549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 / SequenceMachineLib.acot (3 * n : ℝ)⌋ - A005843 ⌊(n : ℚ) / 3⌋.toNat

end

end A063089.P11370272660303859549

namespace A063089

/-- `floor(2/acot(3*n))-A005843(floor(n/3))` -/
def P11370272660303859549.Spec : Prop :=
  ∀ n, P11370272660303859549.a n = A063089 (n + 1)

end A063089

/-! ## A063089.P3838768983214139279

`A219529(n)+A011655(n)`
-/

namespace A063089.P3838768983214139279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219529 n + A011655 n

end

end A063089.P3838768983214139279

namespace A063089

/-- `A219529(n)+A011655(n)` -/
def P3838768983214139279.Spec : Prop :=
  ∀ n, P3838768983214139279.a n = A063089 (n + 1)

end A063089

/-!
# A063090: a(n)/(n*n!) is the average number of comparisons needed to find a node in a binary search tree containing n nodes inserted in a random order.

The programs for A063090, the canonical program `A063090.P15246123476556136101` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063090 has offset 1).

The definition of A063090 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063090.P15246123476556136101

`(2*(n+1)-1)*n!+(n+2)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063090

/-- `(2*(n+1)-1)*n!+(n+2)*a(n-1)` -/
def P15246123476556136101.Spec : Prop :=
  ∀ n, P15246123476556136101.a n = A063090 (n + 1)

theorem P15246123476556136101.correct : P15246123476556136101.Spec := by
  intro n
  simp only [A063090, Nat.add_sub_cancel]

end A063090

/-! ## A063090.P16588003914349877936

`A288964(n+1)+(n+1)!*(n+1)`
-/

namespace A063090.P16588003914349877936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288964 (n + 1) + (Nat.factorial (n + 1) * (n + 1) : ℤ)

end

end A063090.P16588003914349877936

namespace A063090

/-- `A288964(n+1)+(n+1)!*(n+1)` -/
def P16588003914349877936.Spec : Prop :=
  ∀ n, P16588003914349877936.a n = A063090 (n + 1)

end A063090

/-! ## A063090.P14827939948192090694

`Δ[n!]+(n+1)!+(n+2)*a(n-1)` with `a(0)=1`
-/

namespace A063090.P14827939948192090694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((Nat.factorial (n + 1) : ℤ) + (n + 2 : ℤ) * a (n - 1))

end

end A063090.P14827939948192090694

namespace A063090

/-- `Δ[n!]+(n+1)!+(n+2)*a(n-1)` -/
def P14827939948192090694.Spec : Prop :=
  ∀ n, P14827939948192090694.a n = A063090 (n + 1)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P14827939948192090694.correct : P14827939948192090694.Spec := by
  intro n
  simp only [A063090, Nat.add_sub_cancel, A063090.P14827939948192090694.f1, A063090.P14827939948192090694.a, A063090.P15246123476556136101.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A063090

/-! ## A063090.P5349168514642653206

`Δ[∑[A288964(n)]+(n+1)!]`
-/

namespace A063090.P5349168514642653206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288964 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (Nat.factorial (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063090.P5349168514642653206

namespace A063090

/-- `Δ[∑[A288964(n)]+(n+1)!]` -/
def P5349168514642653206.Spec : Prop :=
  ∀ n, P5349168514642653206.a n = A063090 (n + 1)

end A063090

/-! ## A063090.P7567499657174941717

`A288964(n+1)+Δ[(n+1)!]`
-/

namespace A063090.P7567499657174941717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288964 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A063090.P7567499657174941717

namespace A063090

/-- `A288964(n+1)+Δ[(n+1)!]` -/
def P7567499657174941717.Spec : Prop :=
  ∀ n, P7567499657174941717.a n = A063090 (n + 1)

end A063090

/-! ## A063090.P14687859718528753932

`A288964(n+1)+A001563(n+1)`
-/

namespace A063090.P14687859718528753932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288964 (n + 1) + A001563 (n + 1)

end

end A063090.P14687859718528753932

namespace A063090

/-- `A288964(n+1)+A001563(n+1)` -/
def P14687859718528753932.Spec : Prop :=
  ∀ n, P14687859718528753932.a n = A063090 (n + 1)

end A063090

/-! ## A063090.P7342715153252742964

`2*A001705(n+1)-A001563(n+1)`
-/

namespace A063090.P7342715153252742964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001705 (n + 1) - A001563 (n + 1)

end

end A063090.P7342715153252742964

namespace A063090

/-- `2*A001705(n+1)-A001563(n+1)` -/
def P7342715153252742964.Spec : Prop :=
  ∀ n, P7342715153252742964.a n = A063090 (n + 1)

end A063090

/-!
# A063091: Prime(n) such that gcd(1+prime(n+1), 1+prime(n)) = gcd(-1+prime(n+1), -1+prime(n)).

The programs for A063091, there is no canonical definition to state claims against.
-/

/-! ## A063091.P12090789716812828973

`∪[A001359(n+1), A059801(A000142(3*n))]`
-/

namespace A063091.P12090789716812828973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059801 (A000142 (3 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A063091.P12090789716812828973

/-! ## A063091.P5581821862758411978

`∪[A054799(n+1), A217075(A000666(3*n))]`
-/

namespace A063091.P5581821862758411978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217075 (A000666 (3 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A063091.P5581821862758411978

/-! ## A063091.P10972617360648031986

`∪[A001359(n+1), A088580(A350354(3*n))]`
-/

namespace A063091.P10972617360648031986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088580 (A350354 (3 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A063091.P10972617360648031986

/-! ## A063091.P6972443147692407197

`∪[A001359(n+1), A059801(A073431(2*n+1))]`
-/

namespace A063091.P6972443147692407197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059801 (A073431 (2 * n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A063091.P6972443147692407197

/-! ## A063091.P8443472432776502661

`∪[A001359(n+1), A034694(A111139(3*n+1))]`
-/

namespace A063091.P8443472432776502661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034694 (A111139 (3 * n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A063091.P8443472432776502661

/-!
# A063092: a(0)=1, a(1)=2 and, for n>1, a(n) = a(n-1) + 11*a(n-2).

The programs for A063092, the canonical program `A063092.P9419264726208611187` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063092 has offset 0).

The definition of A063092 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+11*a(n-2)` (program `A063092.P9419264726208611187`, by `A063092.P9419264726208611187.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A063092.P16434396722031248436

`ogf((1+x)/(1-x-11x^2))`
-/

namespace A063092.P16434396722031248436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -1, -11] n

end

end A063092.P16434396722031248436

namespace A063092

/-- `ogf((1+x)/(1-x-11x^2))` -/
def P16434396722031248436.Spec : Prop :=
  ∀ n, P16434396722031248436.a n = A063092 n

/-- Found by the tactic `generating_function`. -/
theorem P16434396722031248436.correct : P16434396722031248436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063092, Nat.add_sub_cancel, A063092.P16434396722031248436.a, A063092.P9419264726208611187.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A063092

/-! ## A063092.P9419264726208611187

`a(n-1)+11*a(n-2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063092

/-- `a(n-1)+11*a(n-2)` -/
def P9419264726208611187.Spec : Prop :=
  ∀ n, (P9419264726208611187.a n : ℤ) = A063092 n

theorem P9419264726208611187.correct : P9419264726208611187.Spec := by
  intro n
  simp only [A063092]

end A063092

/-! ## A063092.P10935829701395894922

`lcm(11, a(n-2))+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A063092.P10935829701395894922
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm 11 (a (n - 2)) + a (n - 1)

end

end A063092.P10935829701395894922

namespace A063092

/-- `lcm(11, a(n-2))+a(n-1)` -/
def P10935829701395894922.Spec : Prop :=
  ∀ n, (P10935829701395894922.a n : ℤ) = A063092 n

end A063092

/-! ## A063092.P10702259202376026997

`12*a(n-2)-(a(n-2)-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A063092.P10702259202376026997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  12 * a (n - 2) - (a (n - 2) - a (n - 1))

end

end A063092.P10702259202376026997

namespace A063092

/-- `12*a(n-2)-(a(n-2)-a(n-1))` -/
def P10702259202376026997.Spec : Prop :=
  ∀ n, P10702259202376026997.a n = A063092 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10702259202376026997.correct : P10702259202376026997.Spec := by
  sequence_tactic Tactics.keepers_merged [A063092] [A063092.P10702259202376026997.a, A063092.P9419264726208611187.a] []

end A063092

/-! ## A063092.P2813112198956003526

`∑{#}[n, (-1)^(n-#)*C(n, #)*A122069(#)]`
-/

namespace A063092.P2813112198956003526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A122069 k : ℚ)

end

end A063092.P2813112198956003526

namespace A063092

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A122069(#)]` -/
def P2813112198956003526.Spec : Prop :=
  ∀ n, P2813112198956003526.a n = (A063092 n : ℚ)

end A063092

/-! ## A063092.P11833412985625265997

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A099013(#)]`
-/

namespace A063092.P11833412985625265997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A099013 k : ℚ)

end

end A063092.P11833412985625265997

namespace A063092

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A099013(#)]` -/
def P11833412985625265997.Spec : Prop :=
  ∀ n, P11833412985625265997.a n = (A063092 n : ℚ)

end A063092

/-!
# A063093: Dimension of the space of weight 2n cusp forms for Gamma_0( 25 ).

The programs for A063093, the canonical program `A063093.P2165217873853411307` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063093 has offset 1).

The definition of A063093 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063093.P17508846966913365703

`ogf((5x+4x^2+x^3)/(1-x-x^2+x^3))`
-/

namespace A063093.P17508846966913365703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 4, 1] [1, -1, -1, 1] n

end

end A063093.P17508846966913365703

namespace A063093

/-- `ogf((5x+4x^2+x^3)/(1-x-x^2+x^3))` -/
def P17508846966913365703.Spec : Prop :=
  ∀ n, P17508846966913365703.a n = A063093 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17508846966913365703.correct : P17508846966913365703.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063093, Nat.add_sub_cancel, A063093.P17508846966913365703.a, A063093.P2165217873853411307.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063093

/-! ## A063093.P2165217873853411307

`10*(n+1)-a(n-1)-16` with `a(0)=0, a(1)=5`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063093

/-- `10*(n+1)-a(n-1)-16` -/
def P2165217873853411307.Spec : Prop :=
  ∀ n, P2165217873853411307.a n = A063093 (n + 1)

theorem P2165217873853411307.correct : P2165217873853411307.Spec := by
  intro n
  simp only [A063093, Nat.add_sub_cancel]

end A063093

/-! ## A063093.P5749007210767201913

`fp[or(1, n+1)/5]`
-/

namespace A063093.P5749007210767201913
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 1) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063093.P5749007210767201913

namespace A063093

/-- `fp[or(1, n+1)/5]` -/
def P5749007210767201913.Spec : Prop :=
  ∀ n, (P5749007210767201913.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P10353696859877175657

`fp[lcm(2, n+2)/10]`
-/

namespace A063093.P10353696859877175657
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (n + 2) : ℚ) / 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063093.P10353696859877175657

namespace A063093

/-- `fp[lcm(2, n+2)/10]` -/
def P10353696859877175657.Spec : Prop :=
  ∀ n, (P10353696859877175657.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P8168203828973215383

`record[ceil(n-tan(n%10))]`
-/

namespace A063093.P8168203828973215383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) - Real.tan ((n % 10 : ℕ) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063093.P8168203828973215383

namespace A063093

/-- `record[ceil(n-tan(n%10))]` -/
def P8168203828973215383.Spec : Prop :=
  ∀ n, P8168203828973215383.a n = A063093 (n + 1)

end A063093

/-! ## A063093.P17362137163203637724

`a(n-2)+10` with `a(0)=0, a(1)=5, a(2)=9`
-/

namespace A063093.P17362137163203637724
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 5, 9] fun n a =>
  a (n - 2) + 10

end

end A063093.P17362137163203637724

namespace A063093

/-- `a(n-2)+10` -/
def P17362137163203637724.Spec : Prop :=
  ∀ n, (P17362137163203637724.a n : ℤ) = A063093 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17362137163203637724.correct : P17362137163203637724.Spec := by
  sequence_tactic Tactics.keepers_merged [A063093] [A063093.P17362137163203637724.a, A063093.P2165217873853411307.a] []

end A063093

/-! ## A063093.P8271453368111138601

`5*n-∑{p}[n, C(2, #)]`
-/

namespace A063093.P8271453368111138601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.choose 2 p : ℕ) : ℤ)

end

end A063093.P8271453368111138601

namespace A063093

/-- `5*n-∑{p}[n, C(2, #)]` -/
def P8271453368111138601.Spec : Prop :=
  ∀ n, P8271453368111138601.a n = A063093 (n + 1)

end A063093

/-! ## A063093.P12195371980844090249

`∑[abs(a(n-2))]` with `a(0)=0, a(1)=5, a(2)=4, a(3)=6`
-/

namespace A063093.P12195371980844090249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 5, 4, 6] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063093.P12195371980844090249

namespace A063093

/-- `∑[abs(a(n-2))]` -/
def P12195371980844090249.Spec : Prop :=
  ∀ n, (P12195371980844090249.a n : ℤ) = A063093 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12195371980844090249.correct : P12195371980844090249.Spec := by
  sequence_tactic Tactics.keepers_merged [A063093] [A063093.P12195371980844090249.f1, A063093.P12195371980844090249.a, A063093.P2165217873853411307.a] []

end A063093

/-! ## A063093.P8542263356303952656

`∑[10-a(n-1)]` with `a(0)=0, a(1)=5, a(2)=4`
-/

namespace A063093.P8542263356303952656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 5, 4] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063093.P8542263356303952656

namespace A063093

/-- `∑[10-a(n-1)]` -/
def P8542263356303952656.Spec : Prop :=
  ∀ n, P8542263356303952656.a n = A063093 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8542263356303952656.correct : P8542263356303952656.Spec := by
  sequence_tactic Tactics.keepers_merged [A063093] [A063093.P8542263356303952656.f1, A063093.P8542263356303952656.a, A063093.P2165217873853411307.a] []

end A063093

/-! ## A063093.P9523339604769754855

`fp[(gcd(2, n+1)+n)/5]`
-/

namespace A063093.P9523339604769754855
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (n + 1) + n : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063093.P9523339604769754855

namespace A063093

/-- `fp[(gcd(2, n+1)+n)/5]` -/
def P9523339604769754855.Spec : Prop :=
  ∀ n, (P9523339604769754855.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P11226681322763887010

`fp[or(1, n+1)]+4*n`
-/

namespace A063093.P11226681322763887010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + 4 * n

end

end A063093.P11226681322763887010

namespace A063093

/-- `fp[or(1, n+1)]+4*n` -/
def P11226681322763887010.Spec : Prop :=
  ∀ n, (P11226681322763887010.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P2691181246085790220

`fp[(and(1, n)+n+1)/5]`
-/

namespace A063093.P2691181246085790220
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + (n + 1) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063093.P2691181246085790220

namespace A063093

/-- `fp[(and(1, n)+n+1)/5]` -/
def P2691181246085790220.Spec : Prop :=
  ∀ n, (P2691181246085790220.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P7534328065545602415

`∑[∑[ogf((5x+4x^2+x^3)/(1+x))]]`
-/

namespace A063093.P7534328065545602415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 4, 1] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063093.P7534328065545602415

namespace A063093

/-- `∑[∑[ogf((5x+4x^2+x^3)/(1+x))]]` -/
def P7534328065545602415.Spec : Prop :=
  ∀ n, P7534328065545602415.a n = A063093 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7534328065545602415.correct : P7534328065545602415.Spec := by
  sequence_tactic Tactics.keepers_merged [A063093] [A063093.P7534328065545602415.f2, A063093.P7534328065545602415.f1, A063093.P7534328065545602415.a, A063093.P2165217873853411307.a] []

end A063093

/-! ## A063093.P8513370066281683709

`fp[(n+2)/(val(n+2, 2)+5)]`
-/

namespace A063093.P8513370066281683709
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (SequenceMachineLib.valuation (n + 2) 2 + 5 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063093.P8513370066281683709

namespace A063093

/-- `fp[(n+2)/(val(n+2, 2)+5)]` -/
def P8513370066281683709.Spec : Prop :=
  ∀ n, (P8513370066281683709.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P14393872343291122490

`fp[(n+2)/(xor(n, n-1)+4)]`
-/

namespace A063093.P14393872343291122490
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (Int.xor (n : ℤ) ((n : ℤ) - 1) + 4 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063093.P14393872343291122490

namespace A063093

/-- `fp[(n+2)/(xor(n, n-1)+4)]` -/
def P14393872343291122490.Spec : Prop :=
  ∀ n, (P14393872343291122490.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P5955340674672211142

`fp[(n+2)/(5*xor(n+1, n+2))]`
-/

namespace A063093.P5955340674672211142
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (5 * Nat.xor (n + 1) (n + 2) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A063093.P5955340674672211142

namespace A063093

/-- `fp[(n+2)/(5*xor(n+1, n+2))]` -/
def P5955340674672211142.Spec : Prop :=
  ∀ n, (P5955340674672211142.a n : ℤ) = A063093 (n + 1)

end A063093

/-! ## A063093.P10822369961444494046

`A063097(n+1)-2`
-/

namespace A063093.P10822369961444494046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063097 (n + 1) - 2

end

end A063093.P10822369961444494046

namespace A063093

/-- `A063097(n+1)-2` -/
def P10822369961444494046.Spec : Prop :=
  ∀ n, P10822369961444494046.a n = A063093 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10822369961444494046.correct : P10822369961444494046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063093] [A063093.P10822369961444494046.a, A063093.P2165217873853411307.a] [A063097, A063097.P5701228531185743437.a]

end A063093

/-! ## A063093.P7815157130285647027

`A063225(n+1)-3`
-/

namespace A063093.P7815157130285647027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063225 (n + 1) - 3

end

end A063093.P7815157130285647027

namespace A063093

/-- `A063225(n+1)-3` -/
def P7815157130285647027.Spec : Prop :=
  ∀ n, P7815157130285647027.a n = A063093 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7815157130285647027.correct : P7815157130285647027.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063093] [A063093.P7815157130285647027.a, A063093.P2165217873853411307.a] [A063225, A063225.P3912696840087263572.a]

end A063093

/-! ## A063093.P15886308383140980755

`A008458(n)-or(1, n)`
-/

namespace A063093.P15886308383140980755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n - (Nat.lor 1 n : ℤ)

end

end A063093.P15886308383140980755

namespace A063093

/-- `A008458(n)-or(1, n)` -/
def P15886308383140980755.Spec : Prop :=
  ∀ n, P15886308383140980755.a n = A063093 (n + 1)

end A063093

/-! ## A063093.P1104267890348162826

`A008706(n)-char[2*n]`
-/

namespace A063093.P1104267890348162826
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A063093.P1104267890348162826

namespace A063093

/-- `A008706(n)-char[2*n]` -/
def P1104267890348162826.Spec : Prop :=
  ∀ n, P1104267890348162826.a n = A063093 (n + 1)

end A063093

/-!
# A063094: Dimension of the space of weight 2n cusp forms for Gamma_0( 26 ).

The programs for A063094, the canonical program `A063094.P12872989258638112436` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063094 has offset 1).

The definition of A063094 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063094.P12872989258638112436

`ogf((2+7x+4x^2+x^3)/(1-x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063094

/-- `ogf((2+7x+4x^2+x^3)/(1-x-x^2+x^3))` -/
def P12872989258638112436.Spec : Prop :=
  ∀ n, P12872989258638112436.a n = A063094 (n + 1)

theorem P12872989258638112436.correct : P12872989258638112436.Spec := by
  intro n
  simp only [A063094, Nat.add_sub_cancel]

end A063094

/-! ## A063094.P2685090664525873812

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=2, a(1)=9, a(2)=15, a(3)=23`
-/

namespace A063094.P2685090664525873812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 9, 15, 23] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3)

end

end A063094.P2685090664525873812

namespace A063094

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P2685090664525873812.Spec : Prop :=
  ∀ n, P2685090664525873812.a n = A063094 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2685090664525873812.correct : P2685090664525873812.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063094, Nat.add_sub_cancel, A063094.P2685090664525873812.a, A063094.P12872989258638112436.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063094

/-! ## A063094.P12013425033750332175

`a(n-2)+14` with `a(0)=2, a(1)=9, a(2)=15`
-/

namespace A063094.P12013425033750332175
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 9, 15] fun n a =>
  a (n - 2) + 14

end

end A063094.P12013425033750332175

namespace A063094

/-- `a(n-2)+14` -/
def P12013425033750332175.Spec : Prop :=
  ∀ n, (P12013425033750332175.a n : ℤ) = A063094 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12013425033750332175.correct : P12013425033750332175.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063094, Nat.add_sub_cancel, A063094.P12013425033750332175.a, A063094.P12872989258638112436.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063094

/-! ## A063094.P2213645726046708266

`∑[abs(a(n-2))]` with `a(0)=2, a(1)=7, a(2)=6, a(3)=8`
-/

namespace A063094.P2213645726046708266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 7, 6, 8] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063094.P2213645726046708266

namespace A063094

/-- `∑[abs(a(n-2))]` -/
def P2213645726046708266.Spec : Prop :=
  ∀ n, (P2213645726046708266.a n : ℤ) = A063094 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2213645726046708266.correct : P2213645726046708266.Spec := by
  sequence_tactic Tactics.keepers_merged [A063094] [A063094.P2213645726046708266.f1, A063094.P2213645726046708266.a, A063094.P12872989258638112436.a] []

end A063094

/-! ## A063094.P16841117170293826746

`∑[14-a(n-1)]` with `a(0)=2, a(1)=7, a(2)=6`
-/

namespace A063094.P16841117170293826746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 7, 6] fun n f1 =>
  14 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063094.P16841117170293826746

namespace A063094

/-- `∑[14-a(n-1)]` -/
def P16841117170293826746.Spec : Prop :=
  ∀ n, P16841117170293826746.a n = A063094 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16841117170293826746.correct : P16841117170293826746.Spec := by
  sequence_tactic Tactics.keepers_merged [A063094] [A063094.P16841117170293826746.f1, A063094.P16841117170293826746.a, A063094.P12872989258638112436.a] []

end A063094

/-! ## A063094.P15558986639804484072

`(n%2)^n+7*n+1`
-/

namespace A063094.P15558986639804484072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 2) ^ n + (7 * n + 1)

end

end A063094.P15558986639804484072

namespace A063094

/-- `(n%2)^n+7*n+1` -/
def P15558986639804484072.Spec : Prop :=
  ∀ n, (P15558986639804484072.a n : ℤ) = A063094 (n + 1)

end A063094

/-! ## A063094.P5488864003246191021

`∏{p}[n, #%2]+7*n+1`
-/

namespace A063094.P5488864003246191021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), p % 2 + (7 * n + 1)

end

end A063094.P5488864003246191021

namespace A063094

/-- `∏{p}[n, #%2]+7*n+1` -/
def P5488864003246191021.Spec : Prop :=
  ∀ n, (P5488864003246191021.a n : ℤ) = A063094 (n + 1)

end A063094

/-! ## A063094.P6622076000204098857

`7*n+2-char[2*(n+1)]`
-/

namespace A063094.P6622076000204098857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n : ℤ) + (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A063094.P6622076000204098857

namespace A063094

/-- `7*n+2-char[2*(n+1)]` -/
def P6622076000204098857.Spec : Prop :=
  ∀ n, P6622076000204098857.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P2077183735540533013

`abs(2-A063237(n+1))`
-/

namespace A063094.P2077183735540533013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A063237 (n + 1)|

end

end A063094.P2077183735540533013

namespace A063094

/-- `abs(2-A063237(n+1))` -/
def P2077183735540533013.Spec : Prop :=
  ∀ n, P2077183735540533013.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P16084843534713591057

`xor(A054977(n), A238290(n))`
-/

namespace A063094.P16084843534713591057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A054977 n) (A238290 n)

end

end A063094.P16084843534713591057

namespace A063094

/-- `xor(A054977(n), A238290(n))` -/
def P16084843534713591057.Spec : Prop :=
  ∀ n, P16084843534713591057.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P14572759685287084316

`A063126(n+1)%A017113(n)`
-/

namespace A063094.P14572759685287084316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063126 (n + 1)) (A017113 n)

end

end A063094.P14572759685287084316

namespace A063094

/-- `A063126(n+1)%A017113(n)` -/
def P14572759685287084316.Spec : Prop :=
  ∀ n, P14572759685287084316.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P11918942307428567937

`A063142(n+1)%A017593(n)`
-/

namespace A063094.P11918942307428567937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063142 (n + 1)) (A017593 n)

end

end A063094.P11918942307428567937

namespace A063094

/-- `A063142(n+1)%A017593(n)` -/
def P11918942307428567937.Spec : Prop :=
  ∀ n, P11918942307428567937.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P3899152186365497628

`A063150(n+1)%A147587(n)`
-/

namespace A063094.P3899152186365497628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063150 (n + 1)) (A147587 n)

end

end A063094.P3899152186365497628

namespace A063094

/-- `A063150(n+1)%A147587(n)` -/
def P3899152186365497628.Spec : Prop :=
  ∀ n, P3899152186365497628.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P6536712620998574068

`A177060(n)%A063237(n+1)`
-/

namespace A063094.P6536712620998574068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A177060 n) (A063237 (n + 1))

end

end A063094.P6536712620998574068

namespace A063094

/-- `A177060(n)%A063237(n+1)` -/
def P6536712620998574068.Spec : Prop :=
  ∀ n, P6536712620998574068.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P14735721861197036065

`A063157(n+1)%A004770(n+1)`
-/

namespace A063094.P14735721861197036065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063157 (n + 1)) (A004770 (n + 1))

end

end A063094.P14735721861197036065

namespace A063094

/-- `A063157(n+1)%A004770(n+1)` -/
def P14735721861197036065.Spec : Prop :=
  ∀ n, P14735721861197036065.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P15314357280106748897

`A063133(n+1)%A113803(n+1)`
-/

namespace A063094.P15314357280106748897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063133 (n + 1)) (A113803 (n + 1))

end

end A063094.P15314357280106748897

namespace A063094

/-- `A063133(n+1)%A113803(n+1)` -/
def P15314357280106748897.Spec : Prop :=
  ∀ n, P15314357280106748897.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P4383710055760260674

`A063130(n+1)%A143988(n+1)`
-/

namespace A063094.P4383710055760260674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063130 (n + 1)) (A143988 (n + 1))

end

end A063094.P4383710055760260674

namespace A063094

/-- `A063130(n+1)%A143988(n+1)` -/
def P4383710055760260674.Spec : Prop :=
  ∀ n, P4383710055760260674.a n = A063094 (n + 1)

end A063094

/-! ## A063094.P6847758954052845712

`Δ[A008253(n)+(1-n)²]`
-/

namespace A063094.P6847758954052845712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008253 n + (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063094.P6847758954052845712

namespace A063094

/-- `Δ[A008253(n)+(1-n)²]` -/
def P6847758954052845712.Spec : Prop :=
  ∀ n, P6847758954052845712.a n = A063094 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6847758954052845712.correct : P6847758954052845712.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063094, Nat.add_sub_cancel, A063094.P6847758954052845712.f1, A063094.P6847758954052845712.a, A063094.P12872989258638112436.a, A008253, A008253.P16794731694829351209.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 7, 4, 1] [1, -1, -1, 1] [1, -2, 0, 2, -1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063094

/-! ## A063094.P15710762481706717631

`Δ[A009946(n)-(n+1)²]`
-/

namespace A063094.P15710762481706717631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 n - ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A063094.P15710762481706717631

namespace A063094

/-- `Δ[A009946(n)-(n+1)²]` -/
def P15710762481706717631.Spec : Prop :=
  ∀ n, P15710762481706717631.a n = A063094 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15710762481706717631.correct : P15710762481706717631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063094, Nat.add_sub_cancel, A063094.P15710762481706717631.f1, A063094.P15710762481706717631.a, A063094.P12872989258638112436.a, A009946, A009946.P18323634591044186742.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [2, 7, 4, 1] [1, -1, -1, 1] [1, -2, 0, 2, -1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063094

/-! ## A063094.P3964180721254399496

`record[A138995(n+1)+or(1, n)]`
-/

namespace A063094.P3964180721254399496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138995 (n + 1) + (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A063094.P3964180721254399496

namespace A063094

/-- `record[A138995(n+1)+or(1, n)]` -/
def P3964180721254399496.Spec : Prop :=
  ∀ n, P3964180721254399496.a n = A063094 (n + 1)

end A063094

/-!
# A063095: Record prime gap among first n+1 primes.

The programs for A063095, the canonical program `A063095.P14469741695097852107` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063095 has offset 1).

The definition of A063095 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A063095.P14469741695097852107

`fp[fp[A001223(n+1)]]`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A063095

/-- `fp[fp[A001223(n+1)]]` -/
def P14469741695097852107.Spec : Prop :=
  ∀ n, (P14469741695097852107.a n : ℤ) = A063095 (n + 1)

theorem P14469741695097852107.correct : P14469741695097852107.Spec := by
  intro n
  simp only [A063095, Nat.add_sub_cancel]

end A063095

/-! ## A063095.P32234185044501033

`A005250(∑[char[A005669(n+1)-1]])`
-/

namespace A063095.P32234185044501033
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005669 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005250 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A063095.P32234185044501033

namespace A063095

/-- `A005250(∑[char[A005669(n+1)-1]])` -/
def P32234185044501033.Spec : Prop :=
  ∀ n, P32234185044501033.a n = A063095 (n + 1)

end A063095

/-! ## A063095.P4812085983771286879

`fp[fp[A075526(n+1)]]`
-/

namespace A063095.P4812085983771286879
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A063095.P4812085983771286879

namespace A063095

/-- `fp[fp[A075526(n+1)]]` -/
def P4812085983771286879.Spec : Prop :=
  ∀ n, (P4812085983771286879.a n : ℤ) = A063095 (n + 1)

end A063095

/-! ## A063095.P7878901555040612991

`fp[fp[A054541(n+2)]]`
-/

namespace A063095.P7878901555040612991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A063095.P7878901555040612991

namespace A063095

/-- `fp[fp[A054541(n+2)]]` -/
def P7878901555040612991.Spec : Prop :=
  ∀ n, (P7878901555040612991.a n : ℤ) = A063095 (n + 1)

end A063095

/-! ## A063095.P11952253429367937139

`fp[fp[A125266(n+2)]]`
-/

namespace A063095.P11952253429367937139
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A063095.P11952253429367937139

namespace A063095

/-- `fp[fp[A125266(n+2)]]` -/
def P11952253429367937139.Spec : Prop :=
  ∀ n, (P11952253429367937139.a n : ℤ) = A063095 (n + 1)

end A063095

/-! ## A063095.P8398649263621514044

`fp[fp[A219606(2*n+1)]]`
-/

namespace A063095.P8398649263621514044
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219606 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A063095.P8398649263621514044

namespace A063095

/-- `fp[fp[A219606(2*n+1)]]` -/
def P8398649263621514044.Spec : Prop :=
  ∀ n, (P8398649263621514044.a n : ℤ) = A063095 (n + 1)

end A063095

/-! ## A063095.P5457091880230340039

`fp[fp[A262138(2*n+1)]]`
-/

namespace A063095.P5457091880230340039
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262138 (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A063095.P5457091880230340039

namespace A063095

/-- `fp[fp[A262138(2*n+1)]]` -/
def P5457091880230340039.Spec : Prop :=
  ∀ n, (P5457091880230340039.a n : ℤ) = A063095 (n + 1)

end A063095

/-! ## A063095.P5675207122861961003

`fp[A307325(n+1)-1]+1`
-/

namespace A063095.P5675207122861961003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307325 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A063095.P5675207122861961003

namespace A063095

/-- `fp[A307325(n+1)-1]+1` -/
def P5675207122861961003.Spec : Prop :=
  ∀ n, (P5675207122861961003.a n : ℤ) = A063095 (n + 1)

end A063095

/-! ## A063095.P268941466196761553

`A327441(A000040(n+2)-A327441(n+2))`
-/

namespace A063095.P268941466196761553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327441 (A000040 (n + 2) - A327441 (n + 2)).toNat

end

end A063095.P268941466196761553

namespace A063095

/-- `A327441(A000040(n+2)-A327441(n+2))` -/
def P268941466196761553.Spec : Prop :=
  ∀ n, P268941466196761553.a n = A063095 (n + 1)

end A063095

/-! ## A063095.P7994278104611768830

`A327441(A000040(1+n))`
-/

namespace A063095.P7994278104611768830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327441 (A000040 (1 + n)).toNat

end

end A063095.P7994278104611768830

namespace A063095

/-- `A327441(A000040(1+n))` -/
def P7994278104611768830.Spec : Prop :=
  ∀ n, P7994278104611768830.a n = A063095 (n + 1)

end A063095

/-! ## A063095.P10673405356805897097

`A327441(p?[2*n+1]-1)`
-/

namespace A063095.P10673405356805897097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327441 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) - 1)

end

end A063095.P10673405356805897097

namespace A063095

/-- `A327441(p?[2*n+1]-1)` -/
def P10673405356805897097.Spec : Prop :=
  ∀ n, P10673405356805897097.a n = A063095 (n + 1)

end A063095

/-!
# A063096: Non-record differences among consecutive primes.

The programs for A063096, there is no canonical definition to state claims against.
-/

/-! ## A063096.P8113702485982207192

`2*eq[1, Δ[A077019(n)]]`
-/

namespace A063096.P8113702485982207192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077019 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A063096.P8113702485982207192

/-! ## A063096.P8117551084932888496

`2*comp[floor(A005250(1+n)/2)]`
-/

namespace A063096.P8117551084932888496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005250 (1 + n) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063096.P8117551084932888496

/-! ## A063096.P10295416621289684475

`2*comp[floor(A085237(n+1)/2)]`
-/

namespace A063096.P10295416621289684475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A085237 (n + 1) : ℚ) / 2⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A063096.P10295416621289684475

/-! ## A063096.P5268866256328615064

`A005843(eq[1, Δ[A077019(n)]])`
-/

namespace A063096.P5268866256328615064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077019 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A063096.P5268866256328615064

/-! ## A063096.P17167876308530484135

`A004280(eq[1, Δ[A077019(n)]])+3`
-/

namespace A063096.P17167876308530484135
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077019 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + 3

end

end A063096.P17167876308530484135

/-! ## A063096.P4785833519884456051

`A008586(eq[1, Δ[A077019(n)]])/2`
-/

namespace A063096.P4785833519884456051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077019 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008586 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 2

end

end A063096.P4785833519884456051

/-! ## A063096.P16180687134785650226

`A008592(eq[1, Δ[A077019(n)]])/5`
-/

namespace A063096.P16180687134785650226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077019 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008592 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 5

end

end A063096.P16180687134785650226

/-!
# A063097: Dimension of the space of weight 2n cusp forms for Gamma_0( 29 ).

The programs for A063097, the canonical program `A063097.P5701228531185743437` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063097 has offset 1).

The definition of A063097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063097.P14174276532051785805

`ogf((2+5x+2x^2+x^3)/(1-x-x^2+x^3))`
-/

namespace A063097.P14174276532051785805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5, 2, 1] [1, -1, -1, 1] n

end

end A063097.P14174276532051785805

namespace A063097

/-- `ogf((2+5x+2x^2+x^3)/(1-x-x^2+x^3))` -/
def P14174276532051785805.Spec : Prop :=
  ∀ n, P14174276532051785805.a n = A063097 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14174276532051785805.correct : P14174276532051785805.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063097, Nat.add_sub_cancel, A063097.P14174276532051785805.a, A063097.P5701228531185743437.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063097

/-! ## A063097.P5701228531185743437

`10*(n+1)-a(n-1)-12` with `a(0)=2, a(1)=7`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063097

/-- `10*(n+1)-a(n-1)-12` -/
def P5701228531185743437.Spec : Prop :=
  ∀ n, P5701228531185743437.a n = A063097 (n + 1)

theorem P5701228531185743437.correct : P5701228531185743437.Spec := by
  intro n
  simp only [A063097, Nat.add_sub_cancel]

end A063097

/-! ## A063097.P11596801781149138022

`10+a(n-2)` with `a(0)=2, a(1)=7, a(2)=11`
-/

namespace A063097.P11596801781149138022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 7, 11] fun n a =>
  10 + a (n - 2)

end

end A063097.P11596801781149138022

namespace A063097

/-- `10+a(n-2)` -/
def P11596801781149138022.Spec : Prop :=
  ∀ n, (P11596801781149138022.a n : ℤ) = A063097 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11596801781149138022.correct : P11596801781149138022.Spec := by
  sequence_tactic Tactics.keepers_merged [A063097] [A063097.P11596801781149138022.a, A063097.P5701228531185743437.a] []

end A063097

/-! ## A063097.P8772963598439382938

`∑[abs(a(n-2))]` with `a(0)=2, a(1)=5, a(2)=4, a(3)=6`
-/

namespace A063097.P8772963598439382938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 4, 6] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063097.P8772963598439382938

namespace A063097

/-- `∑[abs(a(n-2))]` -/
def P8772963598439382938.Spec : Prop :=
  ∀ n, (P8772963598439382938.a n : ℤ) = A063097 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8772963598439382938.correct : P8772963598439382938.Spec := by
  sequence_tactic Tactics.keepers_merged [A063097] [A063097.P8772963598439382938.f1, A063097.P8772963598439382938.a, A063097.P5701228531185743437.a] []

end A063097

/-! ## A063097.P35318572068693475

`∑[10-a(n-1)]` with `a(0)=2, a(1)=5, a(2)=4`
-/

namespace A063097.P35318572068693475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 5, 4] fun n f1 =>
  10 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063097.P35318572068693475

namespace A063097

/-- `∑[10-a(n-1)]` -/
def P35318572068693475.Spec : Prop :=
  ∀ n, P35318572068693475.a n = A063097 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P35318572068693475.correct : P35318572068693475.Spec := by
  sequence_tactic Tactics.keepers_merged [A063097] [A063097.P35318572068693475.f1, A063097.P35318572068693475.a, A063097.P5701228531185743437.a] []

end A063097

/-! ## A063097.P11826957130647919538

`fp[or(1, n+1)/5]+2`
-/

namespace A063097.P11826957130647919538
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 1) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + 2

end

end A063097.P11826957130647919538

namespace A063097

/-- `fp[or(1, n+1)/5]+2` -/
def P11826957130647919538.Spec : Prop :=
  ∀ n, (P11826957130647919538.a n : ℤ) = A063097 (n + 1)

end A063097

/-! ## A063097.P12578523274145048783

`∑[∑[ogf((2+5x+2x^2+x^3)/(1+x))]]`
-/

namespace A063097.P12578523274145048783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5, 2, 1] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063097.P12578523274145048783

namespace A063097

/-- `∑[∑[ogf((2+5x+2x^2+x^3)/(1+x))]]` -/
def P12578523274145048783.Spec : Prop :=
  ∀ n, P12578523274145048783.a n = A063097 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12578523274145048783.correct : P12578523274145048783.Spec := by
  sequence_tactic Tactics.keepers_merged [A063097] [A063097.P12578523274145048783.f2, A063097.P12578523274145048783.f1, A063097.P12578523274145048783.a, A063097.P5701228531185743437.a] []

end A063097

/-! ## A063097.P2548119930636724990

`(n%2)^n+5*n+1`
-/

namespace A063097.P2548119930636724990
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 2) ^ n + (5 * n + 1)

end

end A063097.P2548119930636724990

namespace A063097

/-- `(n%2)^n+5*n+1` -/
def P2548119930636724990.Spec : Prop :=
  ∀ n, (P2548119930636724990.a n : ℤ) = A063097 (n + 1)

end A063097

/-! ## A063097.P9985972020593006666

`5*n+2-char[2*(n+1)]`
-/

namespace A063097.P9985972020593006666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) + (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A063097.P9985972020593006666

namespace A063097

/-- `5*n+2-char[2*(n+1)]` -/
def P9985972020593006666.Spec : Prop :=
  ∀ n, P9985972020593006666.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P65534980634650962

`∑[A260720(a(n-1))]` with `a(0)=2`
-/

namespace A063097.P65534980634650962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A260720 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063097.P65534980634650962

namespace A063097

/-- `∑[A260720(a(n-1))]` -/
def P65534980634650962.Spec : Prop :=
  ∀ n, P65534980634650962.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P5105227152222938038

`∑[A000010(a(and(1, n+1))+5)]` with `a(0)=2, a(1)=5`
-/

namespace A063097.P5105227152222938038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n f1 =>
  A000010 (f1 (Nat.land 1 (n + 1)) + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063097.P5105227152222938038

namespace A063097

/-- `∑[A000010(a(and(1, n+1))+5)]` -/
def P5105227152222938038.Spec : Prop :=
  ∀ n, P5105227152222938038.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P8519789619655371949

`xor(A054977(n), A146951(n))`
-/

namespace A063097.P8519789619655371949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A054977 n) (A146951 n)

end

end A063097.P8519789619655371949

namespace A063097

/-- `xor(A054977(n), A146951(n))` -/
def P8519789619655371949.Spec : Prop :=
  ∀ n, P8519789619655371949.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P12800476320823765701

`A063142(n+1)%A017017(n)`
-/

namespace A063097.P12800476320823765701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063142 (n + 1)) (A017017 n)

end

end A063097.P12800476320823765701

namespace A063097

/-- `A063142(n+1)%A017017(n)` -/
def P12800476320823765701.Spec : Prop :=
  ∀ n, P12800476320823765701.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P3345304042289462356

`A063126(n+1)%A017317(n)`
-/

namespace A063097.P3345304042289462356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063126 (n + 1)) (A017317 n)

end

end A063097.P3345304042289462356

namespace A063097

/-- `A063126(n+1)%A017317(n)` -/
def P3345304042289462356.Spec : Prop :=
  ∀ n, P3345304042289462356.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P4924860867649680554

`A063157(n+1)%A017329(n)`
-/

namespace A063097.P4924860867649680554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063157 (n + 1)) (A017329 n)

end

end A063097.P4924860867649680554

namespace A063097

/-- `A063157(n+1)%A017329(n)` -/
def P4924860867649680554.Spec : Prop :=
  ∀ n, P4924860867649680554.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P15331331297301082222

`A017581(n)%A063211(n+1)`
-/

namespace A063097.P15331331297301082222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017581 n) (A063211 (n + 1))

end

end A063097.P15331331297301082222

namespace A063097

/-- `A017581(n)%A063211(n+1)` -/
def P15331331297301082222.Spec : Prop :=
  ∀ n, P15331331297301082222.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P7739001933205113506

`lcm(A054977(n), A131229(n+1))`
-/

namespace A063097.P7739001933205113506
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A054977 n) (A131229 (n + 1))

end

end A063097.P7739001933205113506

namespace A063097

/-- `lcm(A054977(n), A131229(n+1))` -/
def P7739001933205113506.Spec : Prop :=
  ∀ n, (P7739001933205113506.a n : ℤ) = A063097 (n + 1)

end A063097

/-! ## A063097.P4726091953902444874

`A063147(n+1)%A063246(n+1)`
-/

namespace A063097.P4726091953902444874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063147 (n + 1)) (A063246 (n + 1))

end

end A063097.P4726091953902444874

namespace A063097

/-- `A063147(n+1)%A063246(n+1)` -/
def P4726091953902444874.Spec : Prop :=
  ∀ n, P4726091953902444874.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P12191529126044664153

`A063151(n+1)%A143988(n+1)`
-/

namespace A063097.P12191529126044664153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063151 (n + 1)) (A143988 (n + 1))

end

end A063097.P12191529126044664153

namespace A063097

/-- `A063151(n+1)%A143988(n+1)` -/
def P12191529126044664153.Spec : Prop :=
  ∀ n, P12191529126044664153.a n = A063097 (n + 1)

end A063097

/-! ## A063097.P9122290764009252599

`A063232(n+1)%A268044(n+1)`
-/

namespace A063097.P9122290764009252599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A063232 (n + 1)) (A268044 (n + 1))

end

end A063097.P9122290764009252599

namespace A063097

/-- `A063232(n+1)%A268044(n+1)` -/
def P9122290764009252599.Spec : Prop :=
  ∀ n, P9122290764009252599.a n = A063097 (n + 1)

end A063097

/-!
# A063098: Dimension of the space of weight 2n cusp forms for Gamma_0( 30 ).

The programs for A063098, the canonical program `A063098.P17734483402706951748` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063098 has offset 1).

The definition of A063098 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063098.P17734483402706951748

`ogf((3+8x+x^2)/(1-2x+x^2))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063098

/-- `ogf((3+8x+x^2)/(1-2x+x^2))` -/
def P17734483402706951748.Spec : Prop :=
  ∀ n, P17734483402706951748.a n = A063098 (n + 1)

theorem P17734483402706951748.correct : P17734483402706951748.Spec := by
  intro n
  simp only [A063098, Nat.add_sub_cancel]

end A063098

/-!
# A063099: Dimension of the space of weight 2n cusp forms for Gamma_0( 31 ).

The programs for A063099, the canonical program `A063099.P12951045834725687478` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A063099 has offset 1).

The definition of A063099 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A063099.P12951045834725687478

`ogf((2+5x+6x^2+2x^3+x^4)/(1-x-x^3+x^4))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A063099

/-- `ogf((2+5x+6x^2+2x^3+x^4)/(1-x-x^3+x^4))` -/
def P12951045834725687478.Spec : Prop :=
  ∀ n, P12951045834725687478.a n = A063099 (n + 1)

theorem P12951045834725687478.correct : P12951045834725687478.Spec := by
  intro n
  simp only [A063099, Nat.add_sub_cancel]

end A063099

/-! ## A063099.P5509965217010618833

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=2, a(1)=7, a(2)=13, a(3)=17, a(4)=23`
-/

namespace A063099.P5509965217010618833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 7, 13, 17, 23] fun n a =>
  a (n - 1) + a (n - 3) - a (n - 4)

end

end A063099.P5509965217010618833

namespace A063099

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P5509965217010618833.Spec : Prop :=
  ∀ n, P5509965217010618833.a n = A063099 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5509965217010618833.correct : P5509965217010618833.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063099, Nat.add_sub_cancel, A063099.P5509965217010618833.a, A063099.P12951045834725687478.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063099

/-! ## A063099.P13926399446587245033

`a(n-3)+16` with `a(0)=2, a(1)=7, a(2)=13, a(3)=17`
-/

namespace A063099.P13926399446587245033
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 7, 13, 17] fun n a =>
  a (n - 3) + 16

end

end A063099.P13926399446587245033

namespace A063099

/-- `a(n-3)+16` -/
def P13926399446587245033.Spec : Prop :=
  ∀ n, (P13926399446587245033.a n : ℤ) = A063099 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13926399446587245033.correct : P13926399446587245033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063099, Nat.add_sub_cancel, A063099.P13926399446587245033.a, A063099.P12951045834725687478.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A063099

/-! ## A063099.P11706732814297040732

`ceil(2/acot(ceil(8*n/3)))`
-/

namespace A063099.P11706732814297040732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (⌈8 * ((n : ℚ) / 3)⌉ : ℝ)⌉

end

end A063099.P11706732814297040732

namespace A063099

/-- `ceil(2/acot(ceil(8*n/3)))` -/
def P11706732814297040732.Spec : Prop :=
  ∀ n, P11706732814297040732.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P15915173639138504072

`∑[abs(a(n-3))]` with `a(0)=2, a(1)=5, a(2)=6, a(3)=4, a(4)=6`
-/

namespace A063099.P15915173639138504072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 6, 4, 6] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063099.P15915173639138504072

namespace A063099

/-- `∑[abs(a(n-3))]` -/
def P15915173639138504072.Spec : Prop :=
  ∀ n, (P15915173639138504072.a n : ℤ) = A063099 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15915173639138504072.correct : P15915173639138504072.Spec := by
  sequence_tactic Tactics.keepers_merged [A063099] [A063099.P15915173639138504072.f1, A063099.P15915173639138504072.a, A063099.P12951045834725687478.a] []

end A063099

/-! ## A063099.P6790634538632133418

`∑[floor(a(n-3))]` with `a(0)=2, a(1)=5, a(2)=6, a(3)=4, a(4)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A063099.P6790634538632133418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 6, 4, 6] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063099.P6790634538632133418

namespace A063099

/-- `∑[floor(a(n-3))]` -/
def P6790634538632133418.Spec : Prop :=
  ∀ n, (P6790634538632133418.a n : ℤ) = A063099 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6790634538632133418.correct : P6790634538632133418.Spec := by
  sequence_tactic Tactics.keepers_merged [A063099] [A063099.P6790634538632133418.f1, A063099.P6790634538632133418.a, A063099.P12951045834725687478.a] []

end A063099

/-! ## A063099.P18327784696339385905

`∑[a(n-3)%7]` with `a(0)=2, a(1)=5, a(2)=6, a(3)=4, a(4)=6`
-/

namespace A063099.P18327784696339385905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 5, 6, 4, 6] fun n f1 =>
  f1 (n - 3) % 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063099.P18327784696339385905

namespace A063099

/-- `∑[a(n-3)%7]` -/
def P18327784696339385905.Spec : Prop :=
  ∀ n, (P18327784696339385905.a n : ℤ) = A063099 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P18327784696339385905.correct : P18327784696339385905.Spec := by
  sequence_tactic Tactics.keepers_merged [A063099] [A063099.P18327784696339385905.f1, A063099.P18327784696339385905.a, A063099.P12951045834725687478.a] []

end A063099

/-! ## A063099.P857211558660812981

`∑[7-gcd(3, n)-C(2, n+1)]`
-/

namespace A063099.P857211558660812981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - (Nat.gcd 3 n : ℤ) - (Nat.choose 2 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A063099.P857211558660812981

namespace A063099

/-- `∑[7-gcd(3, n)-C(2, n+1)]` -/
def P857211558660812981.Spec : Prop :=
  ∀ n, P857211558660812981.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P944370744249357743

`A063089(n+1)+1`
-/

namespace A063099.P944370744249357743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063089 (n + 1) + 1

end

end A063099.P944370744249357743

namespace A063099

/-- `A063089(n+1)+1` -/
def P944370744249357743.Spec : Prop :=
  ∀ n, P944370744249357743.a n = A063099 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P944370744249357743.correct : P944370744249357743.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063099, Nat.add_sub_cancel, A063099.P944370744249357743.a, A063099.P12951045834725687478.a, A063089, A063089.P2137032872820124832.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 5, 6, 2, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063099

/-! ## A063099.P13477082772109742653

`A063218(n+1)-1`
-/

namespace A063099.P13477082772109742653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063218 (n + 1) - 1

end

end A063099.P13477082772109742653

namespace A063099

/-- `A063218(n+1)-1` -/
def P13477082772109742653.Spec : Prop :=
  ∀ n, P13477082772109742653.a n = A063099 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13477082772109742653.correct : P13477082772109742653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A063099, Nat.add_sub_cancel, A063099.P13477082772109742653.a, A063099.P12951045834725687478.a, A063218, A063218.P18234836807558141581.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 5, 6, 2, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [3, 5, 6, 1, 1] [1, -1, 0, -1, 1] [1] [1, -1, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A063099

/-! ## A063099.P12264550591394291739

`A063087(n+1)+Δ[n²]`
-/

namespace A063099.P12264550591394291739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063087 (n + 1) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A063099.P12264550591394291739

namespace A063099

/-- `A063087(n+1)+Δ[n²]` -/
def P12264550591394291739.Spec : Prop :=
  ∀ n, P12264550591394291739.a n = A063099 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12264550591394291739.correct : P12264550591394291739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063099] [A063099.P12264550591394291739.f1, A063099.P12264550591394291739.a, A063099.P12951045834725687478.a] [A063087, A063087.P5783863079483175208.a]

end A063099

/-! ## A063099.P6736500551997276169

`A063111(n+1)-Δ[n²]`
-/

namespace A063099.P6736500551997276169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063111 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A063099.P6736500551997276169

namespace A063099

/-- `A063111(n+1)-Δ[n²]` -/
def P6736500551997276169.Spec : Prop :=
  ∀ n, P6736500551997276169.a n = A063099 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6736500551997276169.correct : P6736500551997276169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063099] [A063099.P6736500551997276169.f1, A063099.P6736500551997276169.a, A063099.P12951045834725687478.a] [A063111, A063111.P5455928878559464136.a]

end A063099

/-! ## A063099.P1530432681110098068

`∑[A000203(a(n²%3))]-1` with `a(0)=3, a(1)=5`
-/

namespace A063099.P1530432681110098068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, 5] fun n f1 =>
  A000203 (f1 (n ^ 2 % 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A063099.P1530432681110098068

namespace A063099

/-- `∑[A000203(a(n²%3))]-1` -/
def P1530432681110098068.Spec : Prop :=
  ∀ n, P1530432681110098068.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P10711261945842798091

`A219529(n)+A130196(n)`
-/

namespace A063099.P10711261945842798091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219529 n + A130196 n

end

end A063099.P10711261945842798091

namespace A063099

/-- `A219529(n)+A130196(n)` -/
def P10711261945842798091.Spec : Prop :=
  ∀ n, P10711261945842798091.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P2538267349734112098

`A063213(n+1)+A004277(n)`
-/

namespace A063099.P2538267349734112098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063213 (n + 1) + A004277 n

end

end A063099.P2538267349734112098

namespace A063099

/-- `A063213(n+1)+A004277(n)` -/
def P2538267349734112098.Spec : Prop :=
  ∀ n, P2538267349734112098.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P4570560953051868697

`A063200(n+1)+A016813(n)`
-/

namespace A063099.P4570560953051868697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063200 (n + 1) + A016813 n

end

end A063099.P4570560953051868697

namespace A063099

/-- `A063200(n+1)+A016813(n)` -/
def P4570560953051868697.Spec : Prop :=
  ∀ n, P4570560953051868697.a n = A063099 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4570560953051868697.correct : P4570560953051868697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063099] [A063099.P4570560953051868697.a, A063099.P12951045834725687478.a] [A016813, A016813.P15626904835145642280.a, A063200, A063200.P16842438131777264556.a]

end A063099

/-! ## A063099.P3493346589516669955

`A194960(n+1)+A008706(n)`
-/

namespace A063099.P3493346589516669955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194960 (n + 1) + A008706 n

end

end A063099.P3493346589516669955

namespace A063099

/-- `A194960(n+1)+A008706(n)` -/
def P3493346589516669955.Spec : Prop :=
  ∀ n, P3493346589516669955.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P8362905736974594469

`A011655(n)+A219529(n)+1`
-/

namespace A063099.P8362905736974594469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n + (A219529 n + 1)

end

end A063099.P8362905736974594469

namespace A063099

/-- `A011655(n)+A219529(n)+1` -/
def P8362905736974594469.Spec : Prop :=
  ∀ n, P8362905736974594469.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P2480305885837472155

`A298024(n)+A302402(n)+1`
-/

namespace A063099.P2480305885837472155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298024 n + (A302402 n + 1)

end

end A063099.P2480305885837472155

namespace A063099

/-- `A298024(n)+A302402(n)+1` -/
def P2480305885837472155.Spec : Prop :=
  ∀ n, P2480305885837472155.a n = A063099 (n + 1)

end A063099

/-! ## A063099.P6024690177021056567

`A063238(n+1)-A004767(n)`
-/

namespace A063099.P6024690177021056567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063238 (n + 1) - A004767 n

end

end A063099.P6024690177021056567

namespace A063099

/-- `A063238(n+1)-A004767(n)` -/
def P6024690177021056567.Spec : Prop :=
  ∀ n, P6024690177021056567.a n = A063099 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6024690177021056567.correct : P6024690177021056567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A063099] [A063099.P6024690177021056567.a, A063099.P12951045834725687478.a] [A004767, A004767.P13352534504447192883.a, A063238, A063238.P12572586050936441908.a]

end A063099

