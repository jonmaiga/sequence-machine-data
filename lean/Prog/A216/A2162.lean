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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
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
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A216200: Number of disjoint trees that appear while iterating the sum of divisors function up to n.

The programs for A216200, the canonical program `A216200.P17127388835357656361` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216200 has offset 1).

The definition of A216200 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A054973, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A216200.P17127388835357656361

`a(n-1)+1-A054973(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A216200

/-- `a(n-1)+1-A054973(n+1)` -/
def P17127388835357656361.Spec : Prop :=
  ∀ n, P17127388835357656361.a n = A216200 (n + 1)

theorem P17127388835357656361.correct : P17127388835357656361.Spec := by
  intro n
  simp only [A216200, Nat.add_sub_cancel]

end A216200

/-! ## A216200.P1242299496589387698

`∑[1-A054973(1+n)]+1`
-/

namespace A216200.P1242299496589387698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A054973 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A216200.P1242299496589387698

namespace A216200

/-- `∑[1-A054973(1+n)]+1` -/
def P1242299496589387698.Spec : Prop :=
  ∀ n, P1242299496589387698.a n = A216200 (n + 1)

end A216200

/-! ## A216200.P12877470301912241192

`1-∑[A023443(A054973(1+n))]`
-/

namespace A216200.P12877470301912241192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A054973 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216200.P12877470301912241192

namespace A216200

/-- `1-∑[A023443(A054973(1+n))]` -/
def P12877470301912241192.Spec : Prop :=
  ∀ n, P12877470301912241192.a n = A216200 (n + 1)

end A216200

/-! ## A216200.P905049920669285133

`∑[1-A054973(A028310(n)+1)]`
-/

namespace A216200.P905049920669285133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A054973 (A028310 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216200.P905049920669285133

namespace A216200

/-- `∑[1-A054973(A028310(n)+1)]` -/
def P905049920669285133.Spec : Prop :=
  ∀ n, P905049920669285133.a n = A216200 (n + 1)

end A216200

/-! ## A216200.P8979175741578381874

`∑[A054977(n)-A054973(n+1)]`
-/

namespace A216200.P8979175741578381874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n - A054973 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216200.P8979175741578381874

namespace A216200

/-- `∑[A054977(n)-A054973(n+1)]` -/
def P8979175741578381874.Spec : Prop :=
  ∀ n, P8979175741578381874.a n = A216200 (n + 1)

end A216200

/-! ## A216200.P1830719524119518274

`2-A074753(n+2)+n`
-/

namespace A216200.P1830719524119518274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A074753 (n + 2) + (n : ℤ)

end

end A216200.P1830719524119518274

namespace A216200

/-- `2-A074753(n+2)+n` -/
def P1830719524119518274.Spec : Prop :=
  ∀ n, P1830719524119518274.a n = A216200 (n + 1)

end A216200

/-! ## A216200.P3458554400635753830

`A004736(∑[A054973(n+1)+n])`
-/

namespace A216200.P3458554400635753830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054973 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A216200.P3458554400635753830

namespace A216200

/-- `A004736(∑[A054973(n+1)+n])` -/
def P3458554400635753830.Spec : Prop :=
  ∀ n, P3458554400635753830.a n = A216200 (n + 1)

end A216200

/-! ## A216200.P14474495985269502572

`A025581(∑[A054973(n+1)+n]+n)`
-/

namespace A216200.P14474495985269502572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054973 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)).toNat

end

end A216200.P14474495985269502572

namespace A216200

/-- `A025581(∑[A054973(n+1)+n]+n)` -/
def P14474495985269502572.Spec : Prop :=
  ∀ n, P14474495985269502572.a n = A216200 (n + 1)

end A216200

/-!
# A216201: Square array T, read by antidiagonals : T(n,k) = 0 if n-k>=3 or if k-n>=4, T(2,0) = T(1,0) = T(0,0) = T(0,1) = T(0,2) = T(0,3) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216201, there is no canonical definition to state claims against.
-/

/-! ## A216201.P9748028635975248331

`and(A046048(A222479(n+1)), A216232(n))`
-/

namespace A216201.P9748028635975248331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A046048 (A222479 (n + 1)).toNat) (A216232 n)

end

end A216201.P9748028635975248331

/-! ## A216201.P1219720737436048388

`A216210(n)-A003982(A060538(n+1))`
-/

namespace A216201.P1219720737436048388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216210 n - A003982 (A060538 (n + 1)).toNat

end

end A216201.P1219720737436048388

/-! ## A216201.P15763651859866699706

`A161996(A011782(n))+A014473(n)`
-/

namespace A216201.P15763651859866699706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161996 (A011782 n).toNat + A014473 n

end

end A216201.P15763651859866699706

/-! ## A216201.P13049451872980062633

`A216210(n)-A025469(A019320(n))`
-/

namespace A216201.P13049451872980062633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216210 n - A025469 (A019320 n).toNat

end

end A216201.P13049451872980062633

/-! ## A216201.P1873757715823563605

`A007318(n)-A011734(A008965(n+1))`
-/

namespace A216201.P1873757715823563605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A011734 (A008965 (n + 1)).toNat

end

end A216201.P1873757715823563605

/-!
# A216206: a(n) = Product_{i=1..n} ((-2)^i-1).

The programs for A216206, there is no canonical definition to state claims against.
-/

/-! ## A216206.P3096125958193541433

`(-3)^n*A015013(n)`
-/

namespace A216206.P3096125958193541433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ n * A015013 n

end

end A216206.P3096125958193541433

/-! ## A216206.P11666814430156189797

`∏[(-2)^n-ceil(abs(sin(n)))]`
-/

namespace A216206.P11666814430156189797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n - ⌈|Real.sin (n : ℝ)|⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A216206.P11666814430156189797

/-! ## A216206.P10123890176272963314

`∏[(-2)^n+floor(acot(n))-1]`
-/

namespace A216206.P10123890176272963314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n + (⌊SequenceMachineLib.acot (n : ℝ)⌋ - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A216206.P10123890176272963314

/-! ## A216206.P646428312192956970

`((-2)^n-1)*a(n-1)` with `a(0)=1`
-/

namespace A216206.P646428312192956970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((-2) ^ n - 1) * a (n - 1)

end

end A216206.P646428312192956970

/-! ## A216206.P7637329100842936881

`∏[4*a(n-2)+3]` with `a(0)=1, a(1)=-3, a(2)=3`
-/

namespace A216206.P7637329100842936881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -3, 3] fun n f1 =>
  4 * f1 (n - 2) + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A216206.P7637329100842936881

/-!
# A216209: Triangle read by rows: T(n,k) = n+k with 0 <= k <= 2*n.

The programs for A216209, the canonical program `A216209.P12064982832230671157` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216209 has offset 0).

The definition of A216209 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216209.P12064982832230671157

`floor(sqrt(n))-floor(sqrt(n))²+n`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216209

/-- `floor(sqrt(n))-floor(sqrt(n))²+n` -/
def P12064982832230671157.Spec : Prop :=
  ∀ n, P12064982832230671157.a n = A216209 n

theorem P12064982832230671157.correct : P12064982832230671157.Spec := by
  intro n
  simp only [A216209]

end A216209

/-! ## A216209.P15504047754608951105

`n-fp[fp[n²-n]²]`
-/

namespace A216209.P15504047754608951105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0 ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A216209.P15504047754608951105

namespace A216209

/-- `n-fp[fp[n²-n]²]` -/
def P15504047754608951105.Spec : Prop :=
  ∀ n, P15504047754608951105.a n = A216209 n

end A216209

/-! ## A216209.P6525355709410575540

`abs(2*C(floor(sqrt(n)), 2)-n)`
-/

namespace A216209.P6525355709410575540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * Nat.choose (Nat.sqrt n) 2 : ℤ) - (n : ℤ)|

end

end A216209.P6525355709410575540

namespace A216209

/-- `abs(2*C(floor(sqrt(n)), 2)-n)` -/
def P6525355709410575540.Spec : Prop :=
  ∀ n, P6525355709410575540.a n = A216209 n

end A216209

/-! ## A216209.P4627075892065776519

`2*(n/2-C(∑[char[(n+1)²]], 2))`
-/

namespace A216209.P4627075892065776519
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℚ) / 2 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℚ))

end

end A216209.P4627075892065776519

namespace A216209

/-- `2*(n/2-C(∑[char[(n+1)²]], 2))` -/
def P4627075892065776519.Spec : Prop :=
  ∀ n, P4627075892065776519.a n = (A216209 n : ℚ)

end A216209

/-! ## A216209.P16178790171218750516

`A060511(floor(n^(1/2))²+n)`
-/

namespace A216209.P16178790171218750516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060511 (⌊(n : ℝ) ^ ((1 : ℚ) / 2 : ℝ)⌋ ^ 2 + (n : ℤ)).toNat

end

end A216209.P16178790171218750516

namespace A216209

/-- `A060511(floor(n^(1/2))²+n)` -/
def P16178790171218750516.Spec : Prop :=
  ∀ n, P16178790171218750516.a n = A216209 n

end A216209

/-! ## A216209.P17119246493781034693

`A053186(A007606(n+1)+A048760(n)²)`
-/

namespace A216209.P17119246493781034693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053186 (A007606 (n + 1) + A048760 n ^ 2).toNat

end

end A216209.P17119246493781034693

namespace A216209

/-- `A053186(A007606(n+1)+A048760(n)²)` -/
def P17119246493781034693.Spec : Prop :=
  ∀ n, P17119246493781034693.a n = A216209 n

end A216209

/-!
# A216210: Square array T read by antidiagonals: T(n,k) = 0 if n-k>=4 or if k-n>=4, T(3,0) = T(2,0) = TT(1,0) = T(0,0) = T(0,1) = T(0,2) = T(0,3) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216210, there is no canonical definition to state claims against.
-/

/-! ## A216210.P827444076704111069

`A007318(n)-A347579(A299388(n+1))`
-/

namespace A216210.P827444076704111069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A347579 (A299388 (n + 1)).toNat

end

end A216210.P827444076704111069

/-! ## A216210.P9018960641716698343

`and(A007318(n), A046048(A222479(n+1)))`
-/

namespace A216210.P9018960641716698343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007318 n) (A046048 (A222479 (n + 1)).toNat)

end

end A216210.P9018960641716698343

/-! ## A216210.P13800732874477148987

`A007318(n)-A082784(A059366(n))`
-/

namespace A216210.P13800732874477148987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A082784 (A059366 n).toNat

end

end A216210.P13800732874477148987

/-! ## A216210.P17844726261760897915

`A329052(n)-A160753(A304926(n+1))`
-/

namespace A216210.P17844726261760897915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329052 n - A160753 (A304926 (n + 1)).toNat

end

end A216210.P17844726261760897915

/-! ## A216210.P18043452506640657928

`and(A007318(n), A112725(1-∑{digits}[n, #]+n))`
-/

namespace A216210.P18043452506640657928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007318 n) (A112725 (1 - ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum : ℕ) : ℤ) + (n : ℤ)).toNat)

end

end A216210.P18043452506640657928

/-!
# A216211: Number of self-avoiding walks of any length from NW to SW corners of a grid or lattice with n rows and 4 columns.

The programs for A216211, the canonical program `A216211.P2250062938439441968` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216211 has offset 1).

The definition of A216211 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 135 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216211.P2250062938439441968

`ogf((1-8x+34x^2-66x^3+21x^4+85x^5-64x^6-45x^7+26x^8+11x^9-3x^10-x^11)/(1-12x+54x^2-124x^3+133x^4+16x^5-175x^6+94x^7+69x^8-40x^9-12x^10+4x^11+x^12))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216211

/-- `ogf((1-8x+34x^2-66x^3+21x^4+85x^5-64x^6-45x^7+26x^8+11x^9-3x^10-x^11)/(1-12x+54x^2-124x^3+133x^4+16x^5-175x^6+94x^7+69x^8-40x^9-12x^10+4x^11+x^12))` -/
def P2250062938439441968.Spec : Prop :=
  ∀ n, P2250062938439441968.a n = A216211 (n + 1)

theorem P2250062938439441968.correct : P2250062938439441968.Spec := by
  intro n
  simp only [A216211, Nat.add_sub_cancel]

end A216211

/-! ## A216211.P10314701840754809544

`A271465(A141214(n+1))`
-/

namespace A216211.P10314701840754809544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271465 (A141214 (n + 1)).toNat

end

end A216211.P10314701840754809544

namespace A216211

/-- `A271465(A141214(n+1))` -/
def P10314701840754809544.Spec : Prop :=
  ∀ n, P10314701840754809544.a n = A216211 (n + 1)

end A216211

/-!
# A216212: Number of n step walks (each step +-1 starting from 0) which are never more than 4 or less than -4.

The programs for A216212, the canonical program `A216212.P12229262614483568052` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216212 has offset 0).

The definition of A216212 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216212.P4916840664208780337

`ogf((1+2x-x^2-2x^3+x^4)/(1-5x^2+5x^4))`
-/

namespace A216212.P4916840664208780337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1, -2, 1] [1, 0, -5, 0, 5] n

end

end A216212.P4916840664208780337

namespace A216212

/-- `ogf((1+2x-x^2-2x^3+x^4)/(1-5x^2+5x^4))` -/
def P4916840664208780337.Spec : Prop :=
  ∀ n, P4916840664208780337.a n = A216212 n

/-- Found by the tactic `generating_function`. -/
theorem P4916840664208780337.correct : P4916840664208780337.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216212, Nat.add_sub_cancel, A216212.P4916840664208780337.a, A216212.P12229262614483568052.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216212

/-! ## A216212.P12229262614483568052

`5*a(n-2)-5*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=16`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216212

/-- `5*a(n-2)-5*a(n-4)` -/
def P12229262614483568052.Spec : Prop :=
  ∀ n, P12229262614483568052.a n = A216212 n

theorem P12229262614483568052.correct : P12229262614483568052.Spec := by
  intro n
  simp only [A216212]

end A216212

/-! ## A216212.P6208212693871287017

`record[A068913(A167499(n)-1)]`
-/

namespace A216212.P6208212693871287017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A167499 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216212.P6208212693871287017

namespace A216212

/-- `record[A068913(A167499(n)-1)]` -/
def P6208212693871287017.Spec : Prop :=
  ∀ n, P6208212693871287017.a n = A216212 n

end A216212

/-! ## A216212.P5748610559548069292

`record[A068913(A167487(n)-3)]`
-/

namespace A216212.P5748610559548069292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A167487 n - 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216212.P5748610559548069292

namespace A216212

/-- `record[A068913(A167487(n)-3)]` -/
def P5748610559548069292.Spec : Prop :=
  ∀ n, P5748610559548069292.a n = A216212 n

end A216212

/-! ## A216212.P14084720814403059102

`record[A068913(A000096(n)+5)]`
-/

namespace A216212.P14084720814403059102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A000096 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216212.P14084720814403059102

namespace A216212

/-- `record[A068913(A000096(n)+5)]` -/
def P14084720814403059102.Spec : Prop :=
  ∀ n, P14084720814403059102.a n = A216212 n

end A216212

/-! ## A216212.P4591538645763189516

`A068913(A000096(n+3)+5)`
-/

namespace A216212.P4591538645763189516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A000096 (n + 3) + 5).toNat

end

end A216212.P4591538645763189516

namespace A216212

/-- `A068913(A000096(n+3)+5)` -/
def P4591538645763189516.Spec : Prop :=
  ∀ n, P4591538645763189516.a n = A216212 n

end A216212

/-! ## A216212.P12223685539406427941

`record[A068913(A061579(A052905(n)))]`
-/

namespace A216212.P12223685539406427941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A061579 (A052905 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216212.P12223685539406427941

namespace A216212

/-- `record[A068913(A061579(A052905(n)))]` -/
def P12223685539406427941.Spec : Prop :=
  ∀ n, P12223685539406427941.a n = A216212 n

end A216212

/-!
# A216214: Number of (strongly) superprimitive binary sequences of length n.

The programs for A216214, there is no canonical definition to state claims against.
-/

/-! ## A216214.P5803881199816161447

`A061773(A000119(3^n))`
-/

namespace A216214.P5803881199816161447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061773 (A000119 (3 ^ n)).toNat

end

end A216214.P5803881199816161447

/-! ## A216214.P5579932931908914957

`A131996(∑[record[A172528(n)]])`
-/

namespace A216214.P5579932931908914957
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172528 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131996 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A216214.P5579932931908914957

/-! ## A216214.P17866874082940668110

`A123576(A123552(2*(n+1))+7)`
-/

namespace A216214.P17866874082940668110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123576 (A123552 (2 * (n + 1)) + 7).toNat

end

end A216214.P17866874082940668110

/-! ## A216214.P5336351446102096331

`A093997(A001047(n))+A006498(n)`
-/

namespace A216214.P5336351446102096331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093997 (A001047 n).toNat + A006498 n

end

end A216214.P5336351446102096331

/-! ## A216214.P17684399620131211391

`A135223(or(A171565(n), A241891(n)))`
-/

namespace A216214.P17684399620131211391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135223 (Int.lor (A171565 n) (A241891 n)).toNat

end

end A216214.P17684399620131211391

/-!
# A216215: Number of (weakly) superprimitive binary sequences of length n.

The programs for A216215, there is no canonical definition to state claims against.
-/

/-! ## A216215.P11405802710933080965

`2^n-A320434(A028310(n))`
-/

namespace A216215.P11405802710933080965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A320434 (A028310 n).toNat

end

end A216215.P11405802710933080965

/-! ## A216215.P14212003840361622733

`A055086(A056570(n))+A007748(n+1)`
-/

namespace A216215.P14212003840361622733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A056570 n).toNat + A007748 (n + 1)

end

end A216215.P14212003840361622733

/-! ## A216215.P480589610906890320

`2^n-A324827(A324801(n+1))`
-/

namespace A216215.P480589610906890320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A324827 (A324801 (n + 1)).toNat

end

end A216215.P480589610906890320

/-! ## A216215.P2463907250106037520

`A174427(A060818(n))+A000225(n)`
-/

namespace A216215.P2463907250106037520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174427 (A060818 n).toNat + A000225 n

end

end A216215.P2463907250106037520

/-!
# A216216: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=3 or if k-n>=3, T(2,0) = T(1,0) = T(0,0) = T(0,1) = T(0,2) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216216, the canonical program `A216216.P11155248753552215175` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216216 has offset 0).

The definition of A216216 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216216.P11155248753552215175

`3*T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216216

/-- `3*T(n-2,k-1)` -/
def P11155248753552215175.Spec : Prop :=
  ∀ n, (P11155248753552215175.a n : ℤ) = A216216 n

theorem P11155248753552215175.correct : P11155248753552215175.Spec := by
  intro n
  simp only [A216216]

end A216216

/-! ## A216216.P4562892813287689027

`C(A007814(A223048(n+1)), floor(n^(1/3)))`
-/

namespace A216216.P4562892813287689027
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007814 (A223048 (n + 1)).toNat).toNat ⌊(n : ℝ) ^ ((1 : ℚ) / 3 : ℝ)⌋.toNat

end

end A216216.P4562892813287689027

namespace A216216

/-- `C(A007814(A223048(n+1)), floor(n^(1/3)))` -/
def P4562892813287689027.Spec : Prop :=
  ∀ n, (P4562892813287689027.a n : ℤ) = A216216 n

end A216216

/-! ## A216216.P2848545454409695221

`A062892(A000749(n))+A048720(n)`
-/

namespace A216216.P2848545454409695221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062892 (A000749 n).toNat + A048720 n

end

end A216216.P2848545454409695221

namespace A216216

/-- `A062892(A000749(n))+A048720(n)` -/
def P2848545454409695221.Spec : Prop :=
  ∀ n, P2848545454409695221.a n = A216216 n

end A216216

/-! ## A216216.P17006655932531020492

`A328361(A116645(n))+A014473(n)`
-/

namespace A216216.P17006655932531020492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328361 (A116645 n).toNat + A014473 n

end

end A216216.P17006655932531020492

namespace A216216

/-- `A328361(A116645(n))+A014473(n)` -/
def P17006655932531020492.Spec : Prop :=
  ∀ n, P17006655932531020492.a n = A216216 n

end A216216

/-! ## A216216.P14203460428195466735

`A007318(n)-A066247(A083329(n))`
-/

namespace A216216.P14203460428195466735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A066247 (A083329 n).toNat

end

end A216216.P14203460428195466735

namespace A216216

/-- `A007318(n)-A066247(A083329(n))` -/
def P14203460428195466735.Spec : Prop :=
  ∀ n, P14203460428195466735.a n = A216216 n

end A216216

/-!
# A216218: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=2 or if k-n>=2, T(1,0) = T(0,0) = T(0,1) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216218, the canonical program `A216218.P14612741619452885798` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216218 has offset 0).

The definition of A216218 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216218.P14612741619452885798

`2*T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216218

/-- `2*T(n-2,k-1)` -/
def P14612741619452885798.Spec : Prop :=
  ∀ n, (P14612741619452885798.a n : ℤ) = A216218 n

theorem P14612741619452885798.correct : P14612741619452885798.Spec := by
  intro n
  simp only [A216218]

end A216218

/-! ## A216218.P10049203851242360324

`T(n-2,k-1)+T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A216218.P10049203851242360324
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2Left a n

end

end A216218.P10049203851242360324

namespace A216218

/-- `T(n-2,k-1)+T(n-2,k-1)` -/
def P10049203851242360324.Spec : Prop :=
  ∀ n, (P10049203851242360324.a n : ℤ) = A216218 n

/-- Found by the tactic `unfold_ring`. -/
theorem P10049203851242360324.correct : P10049203851242360324.Spec := by
  intro n
  simp only [A216218, Nat.add_sub_cancel, A216218.P10049203851242360324.a, A216218.P14612741619452885798.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A216218

/-! ## A216218.P1445119371779047373

`2*T(row(n)-2, col(n)-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A216218.P1445119371779047373
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 1)

end

end A216218.P1445119371779047373

namespace A216218

/-- `2*T(row(n)-2, col(n)-1)` -/
def P1445119371779047373.Spec : Prop :=
  ∀ n, (P1445119371779047373.a n : ℤ) = A216218 n

end A216218

/-! ## A216218.P4100382156859047964

`and(T(n-1,k)+T(n-1,k-1)+T(n-2,k), T(n-1,k)+T(n-1,k-1)+T(row(n)-2, col(n)-2))` with `a(0)=1`
-/

namespace A216218.P4100382156859047964
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.land (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n) (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2))

end

end A216218.P4100382156859047964

namespace A216218

/-- `and(T(n-1,k)+T(n-1,k-1)+T(n-2,k), T(n-1,k)+T(n-1,k-1)+T(row(n)-2, col(n)-2))` -/
def P4100382156859047964.Spec : Prop :=
  ∀ n, (P4100382156859047964.a n : ℤ) = A216218 n

end A216218

/-! ## A216218.P11020007622865777192

`A216228(row(n)+1+n)`
-/

namespace A216218.P11020007622865777192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216228 (SequenceMachineLib.triRow n + 1 + n)

end

end A216218.P11020007622865777192

namespace A216218

/-- `A216228(row(n)+1+n)` -/
def P11020007622865777192.Spec : Prop :=
  ∀ n, P11020007622865777192.a n = A216218 n

end A216218

/-! ## A216218.P1970174285367393101

`A080588(T(n-2,k-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A216218.P1970174285367393101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A080588 (SequenceMachineLib.triUp2Left a n).toNat

end

end A216218.P1970174285367393101

namespace A216218

/-- `A080588(T(n-2,k-1))` -/
def P1970174285367393101.Spec : Prop :=
  ∀ n, P1970174285367393101.a n = A216218 n

end A216218

/-! ## A216218.P8887286487478272694

`A005843(T(n-2,k-1))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A216218.P8887286487478272694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A005843 (SequenceMachineLib.triUp2Left a n).toNat

end

end A216218.P8887286487478272694

namespace A216218

/-- `A005843(T(n-2,k-1))` -/
def P8887286487478272694.Spec : Prop :=
  ∀ n, P8887286487478272694.a n = A216218 n

end A216218

/-! ## A216218.P2959378295390779819

`row(A014106(T(n-2,k-1)))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A216218.P2959378295390779819
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triRow (A014106 (SequenceMachineLib.triUp2Left a n)).toNat

end

end A216218.P2959378295390779819

namespace A216218

/-- `row(A014106(T(n-2,k-1)))` -/
def P2959378295390779819.Spec : Prop :=
  ∀ n, (P2959378295390779819.a n : ℤ) = A216218 n

end A216218

/-! ## A216218.P914398539779948162

`lcm(A051287(n), A332602(n))`
-/

namespace A216218.P914398539779948162
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A051287 n) (A332602 n)

end

end A216218.P914398539779948162

namespace A216218

/-- `lcm(A051287(n), A332602(n))` -/
def P914398539779948162.Spec : Prop :=
  ∀ n, (P914398539779948162.a n : ℤ) = A216218 n

end A216218

/-! ## A216218.P10364827485686989343

`A341509(A267089(n))`
-/

namespace A216218.P10364827485686989343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341509 (A267089 n).toNat

end

end A216218.P10364827485686989343

namespace A216218

/-- `A341509(A267089(n))` -/
def P10364827485686989343.Spec : Prop :=
  ∀ n, P10364827485686989343.a n = A216218 n

end A216218

/-!
# A216219: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=5 or if k-n>=5, T(4,0) = T(3,0) = T(2,0) = T(1,0) = T(0,0) = T(0,1) = T(0,2) = T(0,3) = T(0,4) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216219, there is no canonical definition to state claims against.
-/

/-! ## A216219.P13379703062803208722

`A225181(A182073(n))+A014473(n)`
-/

namespace A216219.P13379703062803208722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225181 (A182073 n).toNat + A014473 n

end

end A216219.P13379703062803208722

/-! ## A216219.P5759952442596014347

`A007318(n)-A340999(A304604(n+1))`
-/

namespace A216219.P5759952442596014347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A340999 ((A304604 (n + 1)).toNat + 204)

end

end A216219.P5759952442596014347

/-! ## A216219.P14423331349096286010

`A007318(n)-A340999(A304926(n+1))`
-/

namespace A216219.P14423331349096286010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A340999 ((A304926 (n + 1)).toNat + 204)

end

end A216219.P14423331349096286010

/-! ## A216219.P6347594477770487161

`A007318(n)-A340999(A316420(n+1))`
-/

namespace A216219.P6347594477770487161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A340999 ((A316420 (n + 1)).toNat + 204)

end

end A216219.P6347594477770487161

/-! ## A216219.P14320415402940212140

`abs(A130595(n))-A340999(A304926(n+1))`
-/

namespace A216219.P14320415402940212140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| - A340999 ((A304926 (n + 1)).toNat + 204)

end

end A216219.P14320415402940212140

/-!
# A216220: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=2 or if k-n>=4, T(1,0) = T(0,0) = T(0,1) = T(0,2) = T(0,3) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216220, the canonical program `A216220.P13804789147460118193` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216220 has offset 0).

The definition of A216220 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9860 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216220.P13804789147460118193

`A216238(comp[∑[n-1]])`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A216220

/-- `A216238(comp[∑[n-1]])` -/
def P13804789147460118193.Spec : Prop :=
  ∀ n, P13804789147460118193.a n = A216220 n

theorem P13804789147460118193.correct : P13804789147460118193.Spec := by
  intro n
  simp only [A216220]

end A216220

/-!
# A216223: Distance from Fibonacci(n) to the next perfect square.

The programs for A216223, the canonical program `A216223.P10131538684451385599` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216223 has offset 0).

The definition of A216223 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 481 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216223.P10131538684451385599

`ceil(sqrt(A000045(n)))²-A000045(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216223

/-- `ceil(sqrt(A000045(n)))²-A000045(n)` -/
def P10131538684451385599.Spec : Prop :=
  ∀ n, P10131538684451385599.a n = A216223 n

theorem P10131538684451385599.correct : P10131538684451385599.Spec := by
  intro n
  simp only [A216223]

end A216223

/-! ## A216223.P14796854015574857031

`ceil(sqrt(A212804(n+1)))²-A212804(n+1)`
-/

namespace A216223.P14796854015574857031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A212804 (n + 1) : ℝ)⌉ ^ 2 - A212804 (n + 1)

end

end A216223.P14796854015574857031

namespace A216223

/-- `ceil(sqrt(A212804(n+1)))²-A212804(n+1)` -/
def P14796854015574857031.Spec : Prop :=
  ∀ n, P14796854015574857031.a n = A216223 n

end A216223

/-! ## A216223.P6988858810615399326

`ceil(sqrt(A103609(2*n)))²-A001611(n)+1`
-/

namespace A216223.P6988858810615399326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A103609 (2 * n) : ℝ)⌉ ^ 2 - A001611 n + 1

end

end A216223.P6988858810615399326

namespace A216223

/-- `ceil(sqrt(A103609(2*n)))²-A001611(n)+1` -/
def P6988858810615399326.Spec : Prop :=
  ∀ n, P6988858810615399326.a n = A216223 n

end A216223

/-! ## A216223.P21908673054166425

`ceil(sqrt(A103609(2*n)))²-(A157725(n)-2)`
-/

namespace A216223.P21908673054166425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A103609 (2 * n) : ℝ)⌉ ^ 2 - (A157725 n - 2)

end

end A216223.P21908673054166425

namespace A216223

/-- `ceil(sqrt(A103609(2*n)))²-(A157725(n)-2)` -/
def P21908673054166425.Spec : Prop :=
  ∀ n, P21908673054166425.a n = A216223 n

end A216223

/-! ## A216223.P18059641297419652094

`ceil(sqrt(A157726(n)-3))²-(A157725(n)-2)`
-/

namespace A216223.P18059641297419652094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A157726 n - 3 : ℝ)⌉ ^ 2 - (A157725 n - 2)

end

end A216223.P18059641297419652094

namespace A216223

/-- `ceil(sqrt(A157726(n)-3))²-(A157725(n)-2)` -/
def P18059641297419652094.Spec : Prop :=
  ∀ n, P18059641297419652094.a n = A216223 n

/-- Found by the tactic `unfold_references`. -/
theorem P18059641297419652094.correct : P18059641297419652094.Spec := by
  intro n
  simp only [A216223, Nat.add_sub_cancel, A216223.P18059641297419652094.a, A216223.P10131538684451385599.a, A000045, A000045.P11838749114346432762.a, A157725, A157725.P13486500630838488650.a, A157726, A157726.P7037374530455403318.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A216223

/-! ## A216223.P1976783054090797943

`ceil(sqrt(A157725(n)-2))²-(A157729(n)-5)`
-/

namespace A216223.P1976783054090797943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A157725 n - 2 : ℝ)⌉ ^ 2 - (A157729 n - 5)

end

end A216223.P1976783054090797943

namespace A216223

/-- `ceil(sqrt(A157725(n)-2))²-(A157729(n)-5)` -/
def P1976783054090797943.Spec : Prop :=
  ∀ n, P1976783054090797943.a n = A216223 n

/-- Found by the tactic `unfold_references`. -/
theorem P1976783054090797943.correct : P1976783054090797943.Spec := by
  intro n
  simp only [A216223, Nat.add_sub_cancel, A216223.P1976783054090797943.a, A216223.P10131538684451385599.a, A000045, A000045.P11838749114346432762.a, A157725, A157725.P13486500630838488650.a, A157729, A157729.P2013707109334832467.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A216223

/-! ## A216223.P13265353886311474748

`ceil(sqrt(A157727(n)-4))²-(A157727(n)-4)`
-/

namespace A216223.P13265353886311474748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A157727 n - 4 : ℝ)⌉ ^ 2 - (A157727 n - 4)

end

end A216223.P13265353886311474748

namespace A216223

/-- `ceil(sqrt(A157727(n)-4))²-(A157727(n)-4)` -/
def P13265353886311474748.Spec : Prop :=
  ∀ n, P13265353886311474748.a n = A216223 n

/-- Found by the tactic `unfold_references`. -/
theorem P13265353886311474748.correct : P13265353886311474748.Spec := by
  intro n
  simp only [A216223, Nat.add_sub_cancel, A216223.P13265353886311474748.a, A216223.P10131538684451385599.a, A000045, A000045.P11838749114346432762.a, A157727, A157727.P751779701380853510.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A216223

/-! ## A216223.P14619169183605974682

`ceil(sqrt(A065220(n)+n))²-(A157729(n)-5)`
-/

namespace A216223.P14619169183605974682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A065220 n + (n : ℤ) : ℝ)⌉ ^ 2 - (A157729 n - 5)

end

end A216223.P14619169183605974682

namespace A216223

/-- `ceil(sqrt(A065220(n)+n))²-(A157729(n)-5)` -/
def P14619169183605974682.Spec : Prop :=
  ∀ n, P14619169183605974682.a n = A216223 n

/-- Found by the tactic `unfold_references`. -/
theorem P14619169183605974682.correct : P14619169183605974682.Spec := by
  intro n
  simp only [A216223, Nat.add_sub_cancel, A216223.P14619169183605974682.a, A216223.P10131538684451385599.a, A000045, A000045.P11838749114346432762.a, A065220, A065220.P6653459094866898540.a, A157729, A157729.P2013707109334832467.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A216223

/-!
# A216224: Natural growth of an aliquot sequence driven by a perfect number 2^(p-1)*((2^p)-1), but starting at 27.

The programs for A216224, there is no canonical definition to state claims against.
-/

/-! ## A216224.P17853012159068269277

`2*A000203(a(n-1))-a(n-1)` with `a(0)=27`
-/

namespace A216224.P17853012159068269277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [27] fun n a =>
  2 * A000203 (a (n - 1)).toNat - a (n - 1)

end

end A216224.P17853012159068269277

/-! ## A216224.P6870521473650450134

`A091818(a(n-1))+a(n-1)` with `a(0)=27`
-/

namespace A216224.P6870521473650450134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [27] fun n a =>
  A091818 (a (n - 1)).toNat + a (n - 1)

end

end A216224.P6870521473650450134

/-! ## A216224.P17245668105917128355

`A074400(a(n-1))-a(n-1)` with `a(0)=27`
-/

namespace A216224.P17245668105917128355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [27] fun n a =>
  A074400 (a (n - 1)).toNat - a (n - 1)

end

end A216224.P17245668105917128355

/-! ## A216224.P8144907255790938040

`A002659(a(n-1))+1-a(n-1)` with `a(0)=27`
-/

namespace A216224.P8144907255790938040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [27] fun n a =>
  A002659 (a (n - 1)).toNat + (1 - a (n - 1))

end

end A216224.P8144907255790938040

/-! ## A216224.P213688278906219793

`A318889(2*a(n-1))` with `a(0)=27`
-/

namespace A216224.P213688278906219793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [27] fun n a =>
  A318889 (2 * a (n - 1)).toNat

end

end A216224.P213688278906219793

/-!
# A216225: Distance between n^2 and next higher Fibonacci number.

The programs for A216225, there is no canonical definition to state claims against.
-/

/-! ## A216225.P6685637367404069486

`A361989(fp[sqrt(n+3)])`
-/

namespace A216225.P6685637367404069486
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 3 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361989 (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0)

end

end A216225.P6685637367404069486

/-! ## A216225.P17671891000966795708

`A256654(A253909(n))-A253909(n)`
-/

namespace A216225.P17671891000966795708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256654 (A253909 n).toNat - A253909 n

end

end A216225.P17671891000966795708

/-! ## A216225.P9866413890671732356

`A256654(A028310(n²))%A253909(n)`
-/

namespace A216225.P9866413890671732356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256654 (A028310 (n ^ 2)).toNat) (A253909 n)

end

end A216225.P9866413890671732356

/-! ## A216225.P881376885161173174

`A256654(A028310(n)^2)%A253909(n)`
-/

namespace A216225.P881376885161173174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256654 (A028310 n ^ 2).toNat) (A253909 n)

end

end A216225.P881376885161173174

/-! ## A216225.P11767869337400202044

`A256654(A028310(n)²)-A028310(n)²`
-/

namespace A216225.P11767869337400202044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256654 (A028310 n ^ 2).toNat - A028310 n ^ 2

end

end A216225.P11767869337400202044

/-! ## A216225.P7281193110657722549

`A256654(gcd(2*A008706(n), n)²)%A253909(n)`
-/

namespace A216225.P7281193110657722549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256654 (Int.gcd (2 * A008706 n) (n : ℤ) ^ 2)) (A253909 n)

end

end A216225.P7281193110657722549

/-! ## A216225.P11022910426156411988

`A256654(A253909(n))%A325001(A133263(n))`
-/

namespace A216225.P11022910426156411988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256654 (A253909 n).toNat) (A325001 (A133263 n).toNat)

end

end A216225.P11022910426156411988

/-!
# A216226: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=1 or if k-n>=4, T(0,0) = T(0,1) = T(0,2) = T(0,3) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216226, the canonical program `A216226.P5140723602891828750` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216226 has offset 0).

The definition of A216226 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216226.P7165598924016981198

`(T(n-1,k)+T(n-1,k-1))*A071035(2*(n+1))` with `a(0)=1`
-/

namespace A216226.P7165598924016981198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) * A071035 (2 * (n + 1))

end

end A216226.P7165598924016981198

namespace A216226

/-- `(T(n-1,k)+T(n-1,k-1))*A071035(2*(n+1))` -/
def P7165598924016981198.Spec : Prop :=
  ∀ n, P7165598924016981198.a n = A216226 n

end A216226

/-! ## A216226.P5140723602891828750

`(n+1+A078446(2*n+3))%2*(T(n-1,k)+T(n-1,k-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216226

/-- `(n+1+A078446(2*n+3))%2*(T(n-1,k)+T(n-1,k-1))` -/
def P5140723602891828750.Spec : Prop :=
  ∀ n, P5140723602891828750.a n = A216226 n

theorem P5140723602891828750.correct : P5140723602891828750.Spec := by
  intro n
  simp only [A216226]

end A216226

/-! ## A216226.P12348778282140532727

`A216054(n)-A102683(A000045(n+1))`
-/

namespace A216226.P12348778282140532727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216054 n - A102683 (A000045 (n + 1)).toNat

end

end A216226.P12348778282140532727

namespace A216226

/-- `A216054(n)-A102683(A000045(n+1))` -/
def P12348778282140532727.Spec : Prop :=
  ∀ n, P12348778282140532727.a n = A216226 n

end A216226

/-! ## A216226.P12587239974454039192

`A082601(n)-A331671(A059966(n+1))`
-/

namespace A216226.P12587239974454039192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082601 n - A331671 (A059966 (n + 1)).toNat

end

end A216226.P12587239974454039192

namespace A216226

/-- `A082601(n)-A331671(A059966(n+1))` -/
def P12587239974454039192.Spec : Prop :=
  ∀ n, P12587239974454039192.a n = A216226 n

end A216226

/-! ## A216226.P9977775680846124576

`A277504(n)-A038141(A245979(n+1))`
-/

namespace A216226.P9977775680846124576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277504 n - A038141 (A245979 (n + 1)).toNat

end

end A216226.P9977775680846124576

namespace A216226

/-- `A277504(n)-A038141(A245979(n+1))` -/
def P9977775680846124576.Spec : Prop :=
  ∀ n, P9977775680846124576.a n = A216226 n

end A216226

/-!
# A216227: Prime numbers that do not appear in the Euclid-Mullin sequence A000946.

The programs for A216227, there is no canonical definition to state claims against.
-/

/-! ## A216227.P11272902225292427900

`p?[2*∑[char[n²]+1]+1]`
-/

namespace A216227.P11272902225292427900
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f3 j = n then 1 else 0) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A216227.P11272902225292427900

/-! ## A216227.P1078432007712734221

`record[∑{p}[A241176(n+4), #]]`
-/

namespace A216227.P1078432007712734221
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241176 (n + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216227.P1078432007712734221

/-! ## A216227.P15239922039293941195

`A000040(ceil(n*atan(2))+3)`
-/

namespace A216227.P15239922039293941195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (⌈(n : ℝ) * Real.arctan (2 : ℝ)⌉ + 3).toNat

end

end A216227.P15239922039293941195

/-! ## A216227.P9021595205378531308

`A215848(1+comp[1+10*n])`
-/

namespace A216227.P9021595205378531308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 10 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A216227.P9021595205378531308

/-!
# A216228: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=1 or if k-n>=3, T(0,0) = T(0,1) = T(0,2) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216228, the canonical program `A216228.P9384540618623435211` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216228 has offset 0).

The definition of A216228 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216228.P14430372136380479475

`2*T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A216228.P14430372136380479475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 1, 1] fun n a =>
  2 * SequenceMachineLib.triUp2Left a n

end

end A216228.P14430372136380479475

namespace A216228

/-- `2*T(n-2,k-1)` -/
def P14430372136380479475.Spec : Prop :=
  ∀ n, (P14430372136380479475.a n : ℤ) = A216228 n

end A216228

/-! ## A216228.P10466156806072711009

`T(n-2,k-1)+T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1, a(4)=1`
-/

namespace A216228.P10466156806072711009
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 1, 1] fun n a =>
  SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2Left a n

end

end A216228.P10466156806072711009

namespace A216228

/-- `T(n-2,k-1)+T(n-2,k-1)` -/
def P10466156806072711009.Spec : Prop :=
  ∀ n, (P10466156806072711009.a n : ℤ) = A216228 n

end A216228

/-! ## A216228.P9384540618623435211

`A216218(A083920(n))-char[2]`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216228

/-- `A216218(A083920(n))-char[2]` -/
def P9384540618623435211.Spec : Prop :=
  ∀ n, P9384540618623435211.a n = A216228 n

theorem P9384540618623435211.correct : P9384540618623435211.Spec := by
  intro n
  simp only [A216228]

end A216228

/-! ## A216228.P9439147010056012557

`char[A245300(n)]*A216218(A083920(n))`
-/

namespace A216228.P9439147010056012557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245300 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A216218 (A083920 n).toNat

end

end A216228.P9439147010056012557

namespace A216228

/-- `char[A245300(n)]*A216218(A083920(n))` -/
def P9439147010056012557.Spec : Prop :=
  ∀ n, P9439147010056012557.a n = A216228 n

end A216228

/-! ## A216228.P504421289584742867

`char[A022998(n)]*A216218(A083920(n))`
-/

namespace A216228.P504421289584742867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022998 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A216218 (A083920 n).toNat

end

end A216228.P504421289584742867

namespace A216228

/-- `char[A022998(n)]*A216218(A083920(n))` -/
def P504421289584742867.Spec : Prop :=
  ∀ n, P504421289584742867.a n = A216228 n

end A216228

/-! ## A216228.P1913694652326833684

`and(A052996(n), A216218(A083920(n)))`
-/

namespace A216228.P1913694652326833684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A052996 n) (A216218 (A083920 n).toNat)

end

end A216228.P1913694652326833684

namespace A216228

/-- `and(A052996(n), A216218(A083920(n)))` -/
def P1913694652326833684.Spec : Prop :=
  ∀ n, P1913694652326833684.a n = A216228 n

end A216228

/-! ## A216228.P13470281632506627043

`and(A216218(A083920(n)), A267604(n))`
-/

namespace A216228.P13470281632506627043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A216218 (A083920 n).toNat) (A267604 n)

end

end A216228.P13470281632506627043

namespace A216228

/-- `and(A216218(A083920(n)), A267604(n))` -/
def P13470281632506627043.Spec : Prop :=
  ∀ n, P13470281632506627043.a n = A216228 n

end A216228

/-! ## A216228.P9395715370637393432

`A216218(A083920(n))%A045771(A015729(n+1))`
-/

namespace A216228.P9395715370637393432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A216218 (A083920 n).toNat) (A045771 (A015729 (n + 1)).toNat)

end

end A216228.P9395715370637393432

namespace A216228

/-- `A216218(A083920(n))%A045771(A015729(n+1))` -/
def P9395715370637393432.Spec : Prop :=
  ∀ n, P9395715370637393432.a n = A216228 n

end A216228

/-! ## A216228.P5130636818465125922

`A216218(A083920(n))%A008452(A015744(n))`
-/

namespace A216228.P5130636818465125922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A216218 (A083920 n).toNat) (A008452 (A015744 n).toNat)

end

end A216228.P5130636818465125922

namespace A216228

/-- `A216218(A083920(n))%A008452(A015744(n))` -/
def P5130636818465125922.Spec : Prop :=
  ∀ n, P5130636818465125922.a n = A216228 n

end A216228

/-!
# A216229: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=2 or if k-n>=3, T(1,0) = T(0,0) = T(0,1) = T(0,2) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216229, the canonical program `A216229.P16338263965708096273` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216229 has offset 0).

The definition of A216229 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9860 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216229.P16338263965708096273

`A216226(comp[∑[n-1]])`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A216229

/-- `A216226(comp[∑[n-1]])` -/
def P16338263965708096273.Spec : Prop :=
  ∀ n, P16338263965708096273.a n = A216229 n

theorem P16338263965708096273.correct : P16338263965708096273.Spec := by
  intro n
  simp only [A216229]

end A216229

/-!
# A216230: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=1 or if k-n>=2, T(0,0) = T(0,1) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216230, the canonical program `A216230.P10400160501646642978` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216230 has offset 0).

The definition of A216230 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216230.P5923996138649530812

`T(n-2,k-1)` with `a(0)=1, a(1)=1`
-/

namespace A216230.P5923996138649530812
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp2Left a n

end

end A216230.P5923996138649530812

namespace A216230

/-- `T(n-2,k-1)` -/
def P5923996138649530812.Spec : Prop :=
  ∀ n, (P5923996138649530812.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P10400160501646642978

`Δ[floor(sqrt(2*n))]`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216230

/-- `Δ[floor(sqrt(2*n))]` -/
def P10400160501646642978.Spec : Prop :=
  ∀ n, P10400160501646642978.a n = A216230 n

theorem P10400160501646642978.correct : P10400160501646642978.Spec := by
  intro n
  simp only [A216230]

end A216230

/-! ## A216230.P2917850597624331758

`char[∑[or(1, n-1)]]`
-/

namespace A216230.P2917850597624331758
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216230.P2917850597624331758

namespace A216230

/-- `char[∑[or(1, n-1)]]` -/
def P2917850597624331758.Spec : Prop :=
  ∀ n, (P2917850597624331758.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P10278575804720704953

`char[∑[-or(1, -n)]]`
-/

namespace A216230.P10278575804720704953
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216230.P10278575804720704953

namespace A216230

/-- `char[∑[-or(1, -n)]]` -/
def P10278575804720704953.Spec : Prop :=
  ∀ n, (P10278575804720704953.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P13519346661089963715

`Δ[fp[n²/2]]²`
-/

namespace A216230.P13519346661089963715
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A216230.P13519346661089963715

namespace A216230

/-- `Δ[fp[n²/2]]²` -/
def P13519346661089963715.Spec : Prop :=
  ∀ n, P13519346661089963715.a n = A216230 n

end A216230

/-! ## A216230.P7032468084485153259

`dr(Δ[floor(sqrt(n+n))])`
-/

namespace A216230.P7032468084485153259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (n + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A216230.P7032468084485153259

namespace A216230

/-- `dr(Δ[floor(sqrt(n+n))])` -/
def P7032468084485153259.Spec : Prop :=
  ∀ n, (P7032468084485153259.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P12422227163143094895

`char[n+∑[and(n, -2)]]`
-/

namespace A216230.P12422227163143094895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216230.P12422227163143094895

namespace A216230

/-- `char[n+∑[and(n, -2)]]` -/
def P12422227163143094895.Spec : Prop :=
  ∀ n, (P12422227163143094895.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P10613599703621088099

`char[fp[sqrt(2*n+3)]]`
-/

namespace A216230.P10613599703621088099
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 * n + 3 : ℝ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A216230.P10613599703621088099

namespace A216230

/-- `char[fp[sqrt(2*n+3)]]` -/
def P10613599703621088099.Spec : Prop :=
  ∀ n, (P10613599703621088099.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P3630183918334290991

`char[floor(sinh(log((n+1)²)))]`
-/

namespace A216230.P3630183918334290991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (Real.log ((n + 1) ^ 2 : ℝ))⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216230.P3630183918334290991

namespace A216230

/-- `char[floor(sinh(log((n+1)²)))]` -/
def P3630183918334290991.Spec : Prop :=
  ∀ n, (P3630183918334290991.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P14858727415886197927

`Δ[ceil(sqrt(2*n+1))]%2`
-/

namespace A216230.P14858727415886197927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2

end

end A216230.P14858727415886197927

namespace A216230

/-- `Δ[ceil(sqrt(2*n+1))]%2` -/
def P14858727415886197927.Spec : Prop :=
  ∀ n, P14858727415886197927.a n = A216230 n

end A216230

/-! ## A216230.P3421071022755059532

`and(1, Δ[ceil(sqrt(2*n+1))])`
-/

namespace A216230.P3421071022755059532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (n + 1) - f1 n)

end

end A216230.P3421071022755059532

namespace A216230

/-- `and(1, Δ[ceil(sqrt(2*n+1))])` -/
def P3421071022755059532.Spec : Prop :=
  ∀ n, P3421071022755059532.a n = A216230 n

end A216230

/-! ## A216230.P12461129479817024381

`dr(Δ[ceil(sqrt(2*n+1))])²`
-/

namespace A216230.P12461129479817024381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n) ^ 2

end

end A216230.P12461129479817024381

namespace A216230

/-- `dr(Δ[ceil(sqrt(2*n+1))])²` -/
def P12461129479817024381.Spec : Prop :=
  ∀ n, (P12461129479817024381.a n : ℤ) = A216230 n

end A216230

/-! ## A216230.P11284903357176547118

`sqrt(dr(Δ[ceil(sqrt(2*n+1))]))`
-/

namespace A216230.P11284903357176547118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n) : ℝ)

end

end A216230.P11284903357176547118

namespace A216230

/-- `sqrt(dr(Δ[ceil(sqrt(2*n+1))]))` -/
def P11284903357176547118.Spec : Prop :=
  ∀ n, P11284903357176547118.a n = (A216230 n : ℝ)

end A216230

/-! ## A216230.P17385595282676762443

`ceil(sin(Δ[ceil(sqrt(2*n+1))]))`
-/

namespace A216230.P17385595282676762443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (f1 (n + 1) - f1 n : ℝ)⌉

end

end A216230.P17385595282676762443

namespace A216230

/-- `ceil(sin(Δ[ceil(sqrt(2*n+1))]))` -/
def P17385595282676762443.Spec : Prop :=
  ∀ n, P17385595282676762443.a n = A216230 n

end A216230

/-! ## A216230.P8118427113626766391

`ceil(atan(Δ[ceil(sqrt(2*n+1))]))`
-/

namespace A216230.P8118427113626766391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (f1 (n + 1) - f1 n : ℝ)⌉

end

end A216230.P8118427113626766391

namespace A216230

/-- `ceil(atan(Δ[ceil(sqrt(2*n+1))]))` -/
def P8118427113626766391.Spec : Prop :=
  ∀ n, P8118427113626766391.a n = A216230 n

end A216230

/-! ## A216230.P16959736182246215294

`round(sinh(Δ[ceil(sqrt(2*n+1))]))`
-/

namespace A216230.P16959736182246215294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh (f1 (n + 1) - f1 n : ℝ))

end

end A216230.P16959736182246215294

namespace A216230

/-- `round(sinh(Δ[ceil(sqrt(2*n+1))]))` -/
def P16959736182246215294.Spec : Prop :=
  ∀ n, P16959736182246215294.a n = A216230 n

end A216230

/-! ## A216230.P3069281890682052948

`ceil(tanh(Δ[ceil(sqrt(2*n+1))]))`
-/

namespace A216230.P3069281890682052948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh (f1 (n + 1) - f1 n : ℝ)⌉

end

end A216230.P3069281890682052948

namespace A216230

/-- `ceil(tanh(Δ[ceil(sqrt(2*n+1))]))` -/
def P3069281890682052948.Spec : Prop :=
  ∀ n, P3069281890682052948.a n = A216230 n

end A216230

/-! ## A216230.P7812193294795377684

`acos(cos(Δ[ceil(sqrt(2*n+1))]))`
-/

namespace A216230.P7812193294795377684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (2 * n + 1 : ℝ)⌉

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arccos (Real.cos (f1 (n + 1) - f1 n : ℝ))

end

end A216230.P7812193294795377684

namespace A216230

/-- `acos(cos(Δ[ceil(sqrt(2*n+1))]))` -/
def P7812193294795377684.Spec : Prop :=
  ∀ n, P7812193294795377684.a n = (A216230 n : ℝ)

end A216230

/-! ## A216230.P13660266810932237983

`abs(Δ[fp[fp[sqrt(2*n+1)]]])`
-/

namespace A216230.P13660266810932237983
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 * n + 1 : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)|

end

end A216230.P13660266810932237983

namespace A216230

/-- `abs(Δ[fp[fp[sqrt(2*n+1)]]])` -/
def P13660266810932237983.Spec : Prop :=
  ∀ n, P13660266810932237983.a n = A216230 n

end A216230

/-!
# A216231: Fibonacci with priority for primes: a(0)=0, a(1)=1, for n >= 2, a(n) = a(n-1) + a(k), where 0 < k <= n-2 is maximal index such that a(n-1) + a(k) is prime. If there is no such k, then a(n) = a(n-1) + a(n-2).

The programs for A216231, there is no canonical definition to state claims against.
-/

/-! ## A216231.P11862759849154616546

`∑[A203947(A003418(n))]-1`
-/

namespace A216231.P11862759849154616546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203947 (A003418 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A216231.P11862759849154616546

/-! ## A216231.P15530411325865350626

`round(sqrt(A008615(floor((ϕ^n)²))))`
-/

namespace A216231.P15530411325865350626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A008615 ⌊(Real.goldenRatio ^ n) ^ 2⌋.toNat : ℝ))

end

end A216231.P15530411325865350626

/-! ## A216231.P4584580871910997049

`A084359(A086622(n))`
-/

namespace A216231.P4584580871910997049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084359 (A086622 n).toNat

end

end A216231.P4584580871910997049

/-! ## A216231.P17496768111767901829

`A394247(A003101(n))`
-/

namespace A216231.P17496768111767901829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394247 (A003101 n).toNat

end

end A216231.P17496768111767901829

/-! ## A216231.P1360783068302903986

`A121900(A293005(n))`
-/

namespace A216231.P1360783068302903986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121900 (A293005 n).toNat

end

end A216231.P1360783068302903986

/-!
# A216232: Square array A, read by antidiagonals: A(n,k) = 0 if n-k >= 3 or if k-n >= 5, A(2,0) = A(1,0) = A(0,0) = A(0,1) = A(0,2) = A(0,3) = A(0,4) = 1, A(n,k) = A(n-1,k) + A(n,k-1).

The programs for A216232, there is no canonical definition to state claims against.
-/

/-! ## A216232.P17509836416637952424

`A217765(n)-A321379(A037165(n+1))`
-/

namespace A216232.P17509836416637952424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217765 n - A321379 (A037165 (n + 1)).toNat

end

end A216232.P17509836416637952424

/-! ## A216232.P4943030711057142783

`A217765(n-A025466(A104220(n)))`
-/

namespace A216232.P4943030711057142783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217765 ((n : ℤ) - A025466 (A104220 n).toNat).toNat

end

end A216232.P4943030711057142783

/-! ## A216232.P3672065959770798477

`xor(A025466(A104220(n)), A217765(n))`
-/

namespace A216232.P3672065959770798477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A025466 (A104220 n).toNat) (A217765 n)

end

end A216232.P3672065959770798477

/-! ## A216232.P16085638374514460941

`A217765(n)-A025466(A217765(n)*A350212(n))`
-/

namespace A216232.P16085638374514460941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217765 n - A025466 (A217765 n * A350212 n).toNat

end

end A216232.P16085638374514460941

/-!
# A216233: Numbers whose squares have 2R-1 digits, such that the number represented by leftmost R digits and number represented by rightmost R digits divide each other evenly.

The programs for A216233, there is no canonical definition to state claims against.
-/

/-! ## A216233.P3326049965340911566

`A007916(∏{e}[A022008(n+1), #*A133957(n+4)])`
-/

namespace A216233.P3326049965340911566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022008 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p : ℤ) * A133957 (n + 4)).toNat

end

end A216233.P3326049965340911566

/-!
# A216234: Cumulated number of increasing admissible cuts of rooted plane trees of size n.

The programs for A216234, there is no canonical definition to state claims against.
-/

/-! ## A216234.P2766434504403857598

`A376953(a(n-1)*n)` with `a(0)=0`
-/

namespace A216234.P2766434504403857598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A376953 (a (n - 1) * (n : ℤ)).toNat

end

end A216234.P2766434504403857598

/-! ## A216234.P3054520355855823170

`A008612(A209902(n+1))`
-/

namespace A216234.P3054520355855823170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (A209902 (n + 1)).toNat

end

end A216234.P3054520355855823170

/-!
# A216235: Square array T, read by antidiagonals: T(n,k) = 0 if n-k >= 2 or if k-n >= 5, T(1,0) = T(0,0) = T(0,1) = T(0,2) = T(0,3) = T(0,4) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216235, there is no canonical definition to state claims against.
-/

/-! ## A216235.P16323513582639773182

`A216054(comp[∑[n-1]])`
-/

namespace A216235.P16323513582639773182
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216054 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A216235.P16323513582639773182

/-!
# A216236: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=4 or if k-n>=5, T(3,0) = T(2,0) = T(1,0) = T(0,0) = T(0,1) = T(0,2) = T(0,3) = T(0,4) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216236, there is no canonical definition to state claims against.
-/

/-! ## A216236.P9720959758625719640

`A217770(n)-A321379(A037165(n+1))`
-/

namespace A216236.P9720959758625719640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217770 n - A321379 (A037165 (n + 1)).toNat

end

end A216236.P9720959758625719640

/-! ## A216236.P18086786200557192699

`A007318(n)-A358724(A035206(n+1))`
-/

namespace A216236.P18086786200557192699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n - A358724 (A035206 (n + 1)).toNat

end

end A216236.P18086786200557192699

/-! ## A216236.P14623794484059443632

`A217770(n-A025466(A104220(n)))`
-/

namespace A216236.P14623794484059443632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217770 ((n : ℤ) - A025466 (A104220 n).toNat).toNat

end

end A216236.P14623794484059443632

/-! ## A216236.P6030735645882114757

`A217770(n)-A111025(A250120(n))`
-/

namespace A216236.P6030735645882114757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217770 n - A111025 (A250120 n).toNat

end

end A216236.P6030735645882114757

/-! ## A216236.P10333158901441552100

`A217770(n)*A337263(A272212(n))`
-/

namespace A216236.P10333158901441552100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217770 n * A337263 (A272212 n).toNat

end

end A216236.P10333158901441552100

/-!
# A216237: Happy palindromic numbers.

The programs for A216237, there is no canonical definition to state claims against.
-/

/-! ## A216237.P17853224445701740026

`∩[A002113(n+1), A007770(n+1)]`
-/

namespace A216237.P17853224445701740026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007770 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216237.P17853224445701740026

/-! ## A216237.P17170723225156345270

`record[A055483(A007770(n+1))]`
-/

namespace A216237.P17170723225156345270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055483 (A007770 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216237.P17170723225156345270

/-! ## A216237.P11470805885777062370

`filter[A007770(n+1), A136522(#)]`
-/

namespace A216237.P11470805885777062370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007770 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A216237.P11470805885777062370

/-! ## A216237.P12154987967616628372

`record[A055483(eq[1, A031176(n+1)]+1)]`
-/

namespace A216237.P12154987967616628372
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031176 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055483 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216237.P12154987967616628372

/-! ## A216237.P3399844325759622155

`record[A055483(lt[A103369(n+1), 2]+1)]`
-/

namespace A216237.P3399844325759622155
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103369 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055483 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216237.P3399844325759622155

/-!
# A216238: Square array T, read by antidiagonals: T(n,k) = 0 if n-k>=1 or if k-n>=5, T(0,0) = T(0,1) = T(0,2) = T(0,3) = T(0,4) = 1, T(n,k) = T(n-1,k) + T(n,k-1).

The programs for A216238, the canonical program `A216238.P1087461425349367447` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216238 has offset 0).

The definition of A216238 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216238.P1087461425349367447

`A216230(n)+floor(A216216(n+1)/2)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216238

/-- `A216230(n)+floor(A216216(n+1)/2)` -/
def P1087461425349367447.Spec : Prop :=
  ∀ n, P1087461425349367447.a n = A216238 n

theorem P1087461425349367447.correct : P1087461425349367447.Spec := by
  intro n
  simp only [A216238]

end A216238

/-! ## A216238.P8039264570000230429

`A004526(A216230(n)+A216216(n+1))`
-/

namespace A216238.P8039264570000230429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A216230 n + A216216 (n + 1)).toNat

end

end A216238.P8039264570000230429

namespace A216238

/-- `A004526(A216230(n)+A216216(n+1))` -/
def P8039264570000230429.Spec : Prop :=
  ∀ n, P8039264570000230429.a n = A216238 n

end A216238

/-! ## A216238.P10026608656801267449

`A217257(n)-A055641(A262616(n))`
-/

namespace A216238.P10026608656801267449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217257 n - A055641 (A262616 n).toNat

end

end A216238.P10026608656801267449

namespace A216238

/-- `A217257(n)-A055641(A262616(n))` -/
def P10026608656801267449.Spec : Prop :=
  ∀ n, P10026608656801267449.a n = A216238 n

end A216238

/-! ## A216238.P12018734641538216907

`A217315(n)-A055641(A262616(n))`
-/

namespace A216238.P12018734641538216907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217315 n - A055641 (A262616 n).toNat

end

end A216238.P12018734641538216907

namespace A216238

/-- `A217315(n)-A055641(A262616(n))` -/
def P12018734641538216907.Spec : Prop :=
  ∀ n, P12018734641538216907.a n = A216238 n

end A216238

/-! ## A216238.P5213996417213486199

`A011655(A071951(n+4))*A217257(n)`
-/

namespace A216238.P5213996417213486199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 (A071951 (n + 4)).toNat * A217257 n

end

end A216238.P5213996417213486199

namespace A216238

/-- `A011655(A071951(n+4))*A217257(n)` -/
def P5213996417213486199.Spec : Prop :=
  ∀ n, P5213996417213486199.a n = A216238 n

end A216238

/-!
# A216239: Total number of inversions in all derangement permutations of [n].

The programs for A216239, the canonical program `A216239.P12053647142512293104` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216239 has offset 0).

The definition of A216239 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216239.P12053647142512293104

`((3*n²-n+1)*A000166(n)+(n-1)*(-1)^n)/12`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216239

/-- `((3*n²-n+1)*A000166(n)+(n-1)*(-1)^n)/12` -/
def P12053647142512293104.Spec : Prop :=
  ∀ n, P12053647142512293104.a n = (A216239 n : ℚ)

end A216239

/-! ## A216239.P437644411956232538

`round(A284734(n+2)/403)`
-/

namespace A216239.P437644411956232538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A284734 (n + 2) : ℚ) / 403)

end

end A216239.P437644411956232538

namespace A216239

/-- `round(A284734(n+2)/403)` -/
def P437644411956232538.Spec : Prop :=
  ∀ n, P437644411956232538.a n = A216239 n

end A216239

/-!
# A216241: Number of n-step walks (each step +-1 starting from 0) which are never more than 5 or less than -5.

The programs for A216241, the canonical program `A216241.P11630865342568682381` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216241 has offset 0).

The definition of A216241 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216241.P10150481036426501864

`ogf((1+2x-2x^2-4x^3+x^4+2x^5)/(1-6x^2+9x^4-2x^6))`
-/

namespace A216241.P10150481036426501864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2, -4, 1, 2] [1, 0, -6, 0, 9, 0, -2] n

end

end A216241.P10150481036426501864

namespace A216241

/-- `ogf((1+2x-2x^2-4x^3+x^4+2x^5)/(1-6x^2+9x^4-2x^6))` -/
def P10150481036426501864.Spec : Prop :=
  ∀ n, P10150481036426501864.a n = A216241 n

/-- Found by the tactic `generating_function`. -/
theorem P10150481036426501864.correct : P10150481036426501864.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216241, Nat.add_sub_cancel, A216241.P10150481036426501864.a, A216241.P11630865342568682381.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A216241

/-! ## A216241.P11630865342568682381

`6*a(n-2)-9*a(n-4)+2*a(n-6)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=16, a(5)=32`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216241

/-- `6*a(n-2)-9*a(n-4)+2*a(n-6)` -/
def P11630865342568682381.Spec : Prop :=
  ∀ n, P11630865342568682381.a n = A216241 n

theorem P11630865342568682381.correct : P11630865342568682381.Spec := by
  intro n
  simp only [A216241]

end A216241

/-! ## A216241.P3825177662107831328

`2*A336678(n+1)-A016116(n+1)`
-/

namespace A216241.P3825177662107831328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A336678 (n + 1) - A016116 (n + 1)

end

end A216241.P3825177662107831328

namespace A216241

/-- `2*A336678(n+1)-A016116(n+1)` -/
def P3825177662107831328.Spec : Prop :=
  ∀ n, P3825177662107831328.a n = A216241 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3825177662107831328.correct : P3825177662107831328.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216241] [A216241.P3825177662107831328.a, A216241.P11630865342568682381.a] [A016116, A016116.P661627231399665482.a, A336678, A336678.P4291911260104477670.a]

end A216241

/-! ## A216241.P2108361666357132613

`A068913(A167499(n+4))`
-/

namespace A216241.P2108361666357132613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A167499 (n + 4)).toNat

end

end A216241.P2108361666357132613

namespace A216241

/-- `A068913(A167499(n+4))` -/
def P2108361666357132613.Spec : Prop :=
  ∀ n, P2108361666357132613.a n = A216241 n

end A216241

/-! ## A216241.P16393210561989195612

`record[A068913(A167499(n)-A008620(3*n))]`
-/

namespace A216241.P16393210561989195612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A167499 n - A008620 (3 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216241.P16393210561989195612

namespace A216241

/-- `record[A068913(A167499(n)-A008620(3*n))]` -/
def P16393210561989195612.Spec : Prop :=
  ∀ n, P16393210561989195612.a n = A216241 n

end A216241

/-! ## A216241.P8467986046092935176

`record[A068913(A061579(A055999(n)))]`
-/

namespace A216241.P8467986046092935176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068913 (A061579 (A055999 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A216241.P8467986046092935176

namespace A216241

/-- `record[A068913(A061579(A055999(n)))]` -/
def P8467986046092935176.Spec : Prop :=
  ∀ n, P8467986046092935176.a n = A216241 n

end A216241

/-!
# A216242: Triangular array read by rows: T(n,k) is the number of functions f:{1,2,...,n}->{1,2,...,n} with a height of k; n>=1, 0<=k<=n-1.

The programs for A216242, there is no canonical definition to state claims against.
-/

/-! ## A216242.P1082607475951201254

`or(A002262(A012840(n)), A071208(n+1))`
-/

namespace A216242.P1082607475951201254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002262 (A012840 n).toNat) (A071208 (n + 1))

end

end A216242.P1082607475951201254

/-!
# A216243: Partial sums of the squares of Lucas numbers (A000032).

The programs for A216243, the canonical program `A216243.P17518036523963729443` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216243 has offset 0).

The definition of A216243 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216243.P2816024128196607840

`ogf((4-7x-x^2)/(1-3x+3x^3-x^4))`
-/

namespace A216243.P2816024128196607840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -7, -1] [1, -3, 0, 3, -1] n

end

end A216243.P2816024128196607840

namespace A216243

/-- `ogf((4-7x-x^2)/(1-3x+3x^3-x^4))` -/
def P2816024128196607840.Spec : Prop :=
  ∀ n, P2816024128196607840.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2816024128196607840.correct : P2816024128196607840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P2816024128196607840.a, A216243.P17518036523963729443.a] [A215602, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P17518036523963729443

`A215602(n)+2`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A216243

/-- `A215602(n)+2` -/
def P17518036523963729443.Spec : Prop :=
  ∀ n, P17518036523963729443.a n = A216243 n

theorem P17518036523963729443.correct : P17518036523963729443.Spec := by
  intro n
  simp only [A216243]

end A216243

/-! ## A216243.P3638426642096286666

`A002878(n)+A176040(n)`
-/

namespace A216243.P3638426642096286666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002878 n + A176040 n

end

end A216243.P3638426642096286666

namespace A216243

/-- `A002878(n)+A176040(n)` -/
def P3638426642096286666.Spec : Prop :=
  ∀ n, P3638426642096286666.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3638426642096286666.correct : P3638426642096286666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P3638426642096286666.a, A216243.P17518036523963729443.a] [A002878, A002878.P5799880328717481799.a, A176040, A176040.P15364412585203840205.a, A215602, A215602.P476152105316514316.a]

end A216243

/-! ## A216243.P9421727027577979443

`∑[(floor((-ϕ)^n)+1)²]`
-/

namespace A216243.P9421727027577979443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(-Real.goldenRatio) ^ n⌋ + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216243.P9421727027577979443

namespace A216243

/-- `∑[(floor((-ϕ)^n)+1)²]` -/
def P9421727027577979443.Spec : Prop :=
  ∀ n, P9421727027577979443.a n = A216243 n

end A216243

/-! ## A216243.P13951025402547424813

`2*∑[A001254(n)/2]`
-/

namespace A216243.P13951025402547424813
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001254 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A216243.P13951025402547424813

namespace A216243

/-- `2*∑[A001254(n)/2]` -/
def P13951025402547424813.Spec : Prop :=
  ∀ n, P13951025402547424813.a n = (A216243 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13951025402547424813.correct : P13951025402547424813.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P13951025402547424813.f1, A216243.P13951025402547424813.a, A216243.P17518036523963729443.a] [A001254, A001254.P2744266004556785989.a, A215602, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P10945521404230745950

`2-Δ[gcd(2, n)-A000032(2*n)]`
-/

namespace A216243.P10945521404230745950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) - A000032 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f1 (n + 1) - f1 n)

end

end A216243.P10945521404230745950

namespace A216243

/-- `2-Δ[gcd(2, n)-A000032(2*n)]` -/
def P10945521404230745950.Spec : Prop :=
  ∀ n, P10945521404230745950.a n = A216243 n

end A216243

/-! ## A216243.P14707425186617071450

`A162483(n)+A033999(n)`
-/

namespace A216243.P14707425186617071450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162483 n + A033999 n

end

end A216243.P14707425186617071450

namespace A216243

/-- `A162483(n)+A033999(n)` -/
def P14707425186617071450.Spec : Prop :=
  ∀ n, P14707425186617071450.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14707425186617071450.correct : P14707425186617071450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P14707425186617071450.a, A216243.P17518036523963729443.a] [A033999, A033999.P17703899380244199787.a, A162483, A162483.P3733548346826831576.a, A215602, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P11324001742693227873

`A110391(n+1)-A004146(n)`
-/

namespace A216243.P11324001742693227873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110391 (n + 1) - A004146 n

end

end A216243.P11324001742693227873

namespace A216243

/-- `A110391(n+1)-A004146(n)` -/
def P11324001742693227873.Spec : Prop :=
  ∀ n, P11324001742693227873.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11324001742693227873.correct : P11324001742693227873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P11324001742693227873.a, A216243.P17518036523963729443.a] [A004146, A004146.P7346826017881566823.a, A110391, A110391.P7949160918366271779.a, A215602, A215602.P476152105316514316.a, A000032, A000032.P8352177345629330861.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P11918468298703691518

`lcm(A000032(n), A075193(n))+2`
-/

namespace A216243.P11918468298703691518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000032 n) (A075193 n) + 2

end

end A216243.P11918468298703691518

namespace A216243

/-- `lcm(A000032(n), A075193(n))+2` -/
def P11918468298703691518.Spec : Prop :=
  ∀ n, (P11918468298703691518.a n : ℤ) = A216243 n

end A216243

/-! ## A216243.P2768522466209182337

`A000032(n+1)*A000032(n)+2`
-/

namespace A216243.P2768522466209182337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) * A000032 n + 2

end

end A216243.P2768522466209182337

namespace A216243

/-- `A000032(n+1)*A000032(n)+2` -/
def P2768522466209182337.Spec : Prop :=
  ∀ n, P2768522466209182337.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2768522466209182337.correct : P2768522466209182337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P2768522466209182337.a, A216243.P17518036523963729443.a] [A000032, A000032.P8352177345629330861.a, A215602, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P6820959893442987118

`A033999(n)+A020878(2*n+1)`
-/

namespace A216243.P6820959893442987118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + A020878 (2 * n + 1)

end

end A216243.P6820959893442987118

namespace A216243

/-- `A033999(n)+A020878(2*n+1)` -/
def P6820959893442987118.Spec : Prop :=
  ∀ n, P6820959893442987118.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6820959893442987118.correct : P6820959893442987118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P6820959893442987118.a, A216243.P17518036523963729443.a] [A020878, A020878.P2717610554730428774.a, A033999, A033999.P17703899380244199787.a, A215602, A215602.P476152105316514316.a, A001350, A001350.P9806914175357381787.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P12594203143864049942

`A176040(n)+A068397(2*n+1)`
-/

namespace A216243.P12594203143864049942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176040 n + A068397 (2 * n + 1)

end

end A216243.P12594203143864049942

namespace A216243

/-- `A176040(n)+A068397(2*n+1)` -/
def P12594203143864049942.Spec : Prop :=
  ∀ n, P12594203143864049942.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12594203143864049942.correct : P12594203143864049942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P12594203143864049942.a, A216243.P17518036523963729443.a] [A068397, A068397.P9956232515537904965.a, A176040, A176040.P15364412585203840205.a, A215602, A215602.P476152105316514316.a, A000032, A000032.P8352177345629330861.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P3384488674095262321

`A295674(2*n)+A084101(2*n+1)`
-/

namespace A216243.P3384488674095262321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295674 (2 * n) + A084101 (2 * n + 1)

end

end A216243.P3384488674095262321

namespace A216243

/-- `A295674(2*n)+A084101(2*n+1)` -/
def P3384488674095262321.Spec : Prop :=
  ∀ n, P3384488674095262321.a n = A216243 n

end A216243

/-! ## A216243.P14982012291517546213

`A084101(2*n+1)+A000204(2*n+1)`
-/

namespace A216243.P14982012291517546213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084101 (2 * n + 1) + A000204 (2 * n + 1)

end

end A216243.P14982012291517546213

namespace A216243

/-- `A084101(2*n+1)+A000204(2*n+1)` -/
def P14982012291517546213.Spec : Prop :=
  ∀ n, P14982012291517546213.a n = A216243 n

end A216243

/-! ## A216243.P13478045249650172006

`A001906(n+1)+A010684(n+1)+A001906(n)`
-/

namespace A216243.P13478045249650172006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 1) + (A010684 (n + 1) + A001906 n)

end

end A216243.P13478045249650172006

namespace A216243

/-- `A001906(n+1)+A010684(n+1)+A001906(n)` -/
def P13478045249650172006.Spec : Prop :=
  ∀ n, P13478045249650172006.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13478045249650172006.correct : P13478045249650172006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P13478045249650172006.a, A216243.P17518036523963729443.a] [A001906, A001906.P15149022156944616941.a, A010684, A010684.P11440423886746696901.a, A215602, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P4206559342124495531

`A005248(n+1)+A010684(n+1)-A005248(n)`
-/

namespace A216243.P4206559342124495531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005248 (n + 1) + (A010684 (n + 1) - A005248 n)

end

end A216243.P4206559342124495531

namespace A216243

/-- `A005248(n+1)+A010684(n+1)-A005248(n)` -/
def P4206559342124495531.Spec : Prop :=
  ∀ n, P4206559342124495531.a n = A216243 n

end A216243

/-! ## A216243.P5149035366383296512

`abs(A075269(n))+2`
-/

namespace A216243.P5149035366383296512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A075269 n| + 2

end

end A216243.P5149035366383296512

namespace A216243

/-- `abs(A075269(n))+2` -/
def P5149035366383296512.Spec : Prop :=
  ∀ n, P5149035366383296512.a n = A216243 n

end A216243

/-! ## A216243.P11496645598434163088

`A162483(n+1)-A047946(n+1)`
-/

namespace A216243.P11496645598434163088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162483 (n + 1) - A047946 (n + 1)

end

end A216243.P11496645598434163088

namespace A216243

/-- `A162483(n+1)-A047946(n+1)` -/
def P11496645598434163088.Spec : Prop :=
  ∀ n, P11496645598434163088.a n = A216243 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P11496645598434163088.correct : P11496645598434163088.Spec := by
  sequence_tactic Tactics.window7_closers_references [A216243] [A216243.P11496645598434163088.a, A216243.P17518036523963729443.a] [A047946, A047946.P6202001518145174777.a, A162483, A162483.P3733548346826831576.a, A215602, A215602.P476152105316514316.a, A000045, A000045.P11838749114346432762.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-! ## A216243.P8240195384945962030

`A006499(2*n+1)+2-A006499(2*n)`
-/

namespace A216243.P8240195384945962030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006499 (2 * n + 1) + (2 - A006499 (2 * n))

end

end A216243.P8240195384945962030

namespace A216243

/-- `A006499(2*n+1)+2-A006499(2*n)` -/
def P8240195384945962030.Spec : Prop :=
  ∀ n, P8240195384945962030.a n = A216243 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8240195384945962030.correct : P8240195384945962030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216243] [A216243.P8240195384945962030.a, A216243.P17518036523963729443.a] [A006499, A006499.P10070524871460516135.a, A215602, A215602.P476152105316514316.a, A002878, A002878.P5799880328717481799.a]

end A216243

/-!
# A216244: a(n) = (prime(n)^2 - 1)/2 for n >= 2.

The programs for A216244, the canonical program `A216244.P11756277930264745226` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216244 has offset 2).

The definition of A216244 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216244.P11756277930264745226

`4*A061066(n+2)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A216244

/-- `4*A061066(n+2)` -/
def P11756277930264745226.Spec : Prop :=
  ∀ n, P11756277930264745226.a n = A216244 (n + 2)

theorem P11756277930264745226.correct : P11756277930264745226.Spec := by
  intro n
  simp only [A216244, Nat.add_sub_cancel]

end A216244

/-! ## A216244.P11244176708290724174

`A084921(n+2)`
-/

namespace A216244.P11244176708290724174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084921 (n + 2)

end

end A216244.P11244176708290724174

namespace A216244

/-- `A084921(n+2)` -/
def P11244176708290724174.Spec : Prop :=
  ∀ n, P11244176708290724174.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P18362620938716917997

`A084920(n+2)/2`
-/

namespace A216244.P18362620938716917997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084920 (n + 2) : ℚ) / 2

end

end A216244.P18362620938716917997

namespace A216244

/-- `A084920(n+2)/2` -/
def P18362620938716917997.Spec : Prop :=
  ∀ n, P18362620938716917997.a n = (A216244 (n + 2) : ℚ)

end A216244

/-! ## A216244.P9463449533796565731

`(A000040(n+2)²-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A216244.P9463449533796565731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 2) ^ 2 - 1 : ℚ) / 2

end

end A216244.P9463449533796565731

namespace A216244

/-- `(A000040(n+2)²-1)/2` -/
def P9463449533796565731.Spec : Prop :=
  ∀ n, P9463449533796565731.a n = (A216244 (n + 2) : ℚ)

end A216244

/-! ## A216244.P7746001428496676201

`lcm(A000040(n+2)+1, A000040(n+2)-1)`
-/

namespace A216244.P7746001428496676201
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000040 (n + 2) + 1) (A000040 (n + 2) - 1)

end

end A216244.P7746001428496676201

namespace A216244

/-- `lcm(A000040(n+2)+1, A000040(n+2)-1)` -/
def P7746001428496676201.Spec : Prop :=
  ∀ n, (P7746001428496676201.a n : ℤ) = A216244 (n + 2)

end A216244

/-! ## A216244.P10858596887234992370

`(A000040(n+2)-1)*(A000040(n+2)+1)/2`
-/

namespace A216244.P10858596887234992370
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000040 (n + 2) - 1) * (A000040 (n + 2) + 1) : ℚ) / 2

end

end A216244.P10858596887234992370

namespace A216244

/-- `(A000040(n+2)-1)*(A000040(n+2)+1)/2` -/
def P10858596887234992370.Spec : Prop :=
  ∀ n, P10858596887234992370.a n = (A216244 (n + 2) : ℚ)

end A216244

/-! ## A216244.P17701573712166705591

`floor(p?[2*n+1]²/2)`
-/

namespace A216244.P17701573712166705591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 : ℚ) / 2⌋

end

end A216244.P17701573712166705591

namespace A216244

/-- `floor(p?[2*n+1]²/2)` -/
def P17701573712166705591.Spec : Prop :=
  ∀ n, P17701573712166705591.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P16842236966595534735

`floor(cosh(log(p?[2*n+1]²)))`
-/

namespace A216244.P16842236966595534735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 : ℝ))⌋

end

end A216244.P16842236966595534735

namespace A216244

/-- `floor(cosh(log(p?[2*n+1]²)))` -/
def P16842236966595534735.Spec : Prop :=
  ∀ n, P16842236966595534735.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P14955785202464542152

`floor(sinh(log(p?[2*n+1]²)))`
-/

namespace A216244.P14955785202464542152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh (Real.log (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 : ℝ))⌋

end

end A216244.P14955785202464542152

namespace A216244

/-- `floor(sinh(log(p?[2*n+1]²)))` -/
def P14955785202464542152.Spec : Prop :=
  ∀ n, P14955785202464542152.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P15969008464553665147

`round(sinh(log(p?[2*n+1]²)))`
-/

namespace A216244.P15969008464553665147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh (Real.log (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 : ℝ)))

end

end A216244.P15969008464553665147

namespace A216244

/-- `round(sinh(log(p?[2*n+1]²)))` -/
def P15969008464553665147.Spec : Prop :=
  ∀ n, P15969008464553665147.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P12316170773209651156

`(p?[2*n+1]²-1)/2`
-/

namespace A216244.P12316170773209651156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2 : ℤ) - 1 : ℚ) / 2

end

end A216244.P12316170773209651156

namespace A216244

/-- `(p?[2*n+1]²-1)/2` -/
def P12316170773209651156.Spec : Prop :=
  ∀ n, P12316170773209651156.a n = (A216244 (n + 2) : ℚ)

end A216244

/-! ## A216244.P17392064941198292242

`(lcm(2, p?[a(n-1)+2]²)-2)/4` with `a(0)=1`
-/

namespace A216244.P17392064941198292242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm 2 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2) : ℤ) - 2 : ℚ) / 4

end

end A216244.P17392064941198292242

namespace A216244

/-- `(lcm(2, p?[a(n-1)+2]²)-2)/4` -/
def P17392064941198292242.Spec : Prop :=
  ∀ n, P17392064941198292242.a n = (A216244 (n + 2) : ℚ)

end A216244

/-! ## A216244.P17657754828561711579

`A243887(n+1)+1`
-/

namespace A216244.P17657754828561711579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243887 (n + 1) + 1

end

end A216244.P17657754828561711579

namespace A216244

/-- `A243887(n+1)+1` -/
def P17657754828561711579.Spec : Prop :=
  ∀ n, P17657754828561711579.a n = A216244 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P17657754828561711579.correct : P17657754828561711579.Spec := by
  intro n
  simp only [A216244, Nat.add_sub_cancel, A216244.P17657754828561711579.a, A216244.P11756277930264745226.a, A061066, A061066.P10749500264969965576.a, A243887, A243887.P5598863365777822828.a, A000217, A000217.P10269402890581615239.a, A005097, A005097.P2146150579650678334.a, A130290, A130290.P12006832031725450867.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A216244

/-! ## A216244.P8529325237554925351

`A066885(n+2)-1`
-/

namespace A216244.P8529325237554925351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066885 (n + 2) - 1

end

end A216244.P8529325237554925351

namespace A216244

/-- `A066885(n+2)-1` -/
def P8529325237554925351.Spec : Prop :=
  ∀ n, P8529325237554925351.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P6995961602947745636

`2*A024701(n+1)`
-/

namespace A216244.P6995961602947745636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A024701 (n + 1)

end

end A216244.P6995961602947745636

namespace A216244

/-- `2*A024701(n+1)` -/
def P6995961602947745636.Spec : Prop :=
  ∀ n, P6995961602947745636.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P1576750681937490503

`∑[A124434(n+1)]-1`
-/

namespace A216244.P1576750681937490503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124434 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A216244.P1576750681937490503

namespace A216244

/-- `∑[A124434(n+1)]-1` -/
def P1576750681937490503.Spec : Prop :=
  ∀ n, P1576750681937490503.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P15479716764933717090

`2*(A074367(n+1)+1)`
-/

namespace A216244.P15479716764933717090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A074367 (n + 1) + 1)

end

end A216244.P15479716764933717090

namespace A216244

/-- `2*(A074367(n+1)+1)` -/
def P15479716764933717090.Spec : Prop :=
  ∀ n, P15479716764933717090.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P4782974623988597589

`2*(A222963(n+2)+2)`
-/

namespace A216244.P4782974623988597589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A222963 (n + 2) + 2)

end

end A216244.P4782974623988597589

namespace A216244

/-- `2*(A222963(n+2)+2)` -/
def P4782974623988597589.Spec : Prop :=
  ∀ n, P4782974623988597589.a n = A216244 (n + 2)

end A216244

/-! ## A216244.P11067056065548483466

`(A143928(n+1)-2)/4`
-/

namespace A216244.P11067056065548483466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143928 (n + 1) - 2 : ℚ) / 4

end

end A216244.P11067056065548483466

namespace A216244

/-- `(A143928(n+1)-2)/4` -/
def P11067056065548483466.Spec : Prop :=
  ∀ n, P11067056065548483466.a n = (A216244 (n + 2) : ℚ)

end A216244

/-! ## A216244.P6876047052893858949

`floor(A065091(n+1)²/2)`
-/

namespace A216244.P6876047052893858949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A065091 (n + 1) ^ 2 : ℚ) / 2⌋

end

end A216244.P6876047052893858949

namespace A216244

/-- `floor(A065091(n+1)²/2)` -/
def P6876047052893858949.Spec : Prop :=
  ∀ n, P6876047052893858949.a n = A216244 (n + 2)

end A216244

/-!
# A216245: Sum of 1/a(n)^2 approaches sqrt(3) with partial sums staying below.

The programs for A216245, there is no canonical definition to state claims against.
-/

/-! ## A216245.P2681099311508759947

`A003056(A056428(n+1)+comp[n²])`
-/

namespace A216245.P2681099311508759947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A056428 (n + 1) + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)).toNat

end

end A216245.P2681099311508759947

/-! ## A216245.P8192004104979062677

`A208239(A275426(n))+A110654(n)`
-/

namespace A216245.P8192004104979062677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208239 (A275426 n).toNat + A110654 n

end

end A216245.P8192004104979062677

/-!
# A216246: O.g.f. satisfies: A(x) = Sum_{n>=0} n^n * x^n * A(n*x^2)^n/n! * exp(-n*x*A(n*x^2)).

The programs for A216246, there is no canonical definition to state claims against.
-/

/-! ## A216246.P6787456489453112867

`A181769(n)-A008651(A181770(n))`
-/

namespace A216246.P6787456489453112867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181769 n - A008651 (A181770 n).toNat

end

end A216246.P6787456489453112867

/-! ## A216246.P14029473912350244503

`A037203(A037170(n+1)+A001003(n))`
-/

namespace A216246.P14029473912350244503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037203 (A037170 (n + 1) + A001003 n).toNat

end

end A216246.P14029473912350244503

/-! ## A216246.P15565650387260713650

`A289494(A397147(n+1))-∑[A000389(n)]`
-/

namespace A216246.P15565650387260713650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289494 (A397147 (n + 1)).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216246.P15565650387260713650

/-!
# A216247: O.g.f. satisfies: A(x) = Sum_{n>=0} n^n * x^n * A(n^2*x^2)^n/n! * exp(-n*x*A(n^2*x^2)).

The programs for A216247, there is no canonical definition to state claims against.
-/

/-! ## A216247.P5340343090947130708

`A138183(A148035(n))-A164363(n+1)`
-/

namespace A216247.P5340343090947130708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138183 (A148035 n).toNat - A164363 (n + 1)

end

end A216247.P5340343090947130708

/-! ## A216247.P8841467593578239739

`xor(A128103(n), A217657(A100843(n+1)))`
-/

namespace A216247.P8841467593578239739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A128103 n) (A217657 (A100843 (n + 1)).toNat)

end

end A216247.P8841467593578239739

/-! ## A216247.P9729680298211724332

`A110266(A121138(n+1))-A066490(A320652(n))`
-/

namespace A216247.P9729680298211724332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110266 (A121138 (n + 1)).toNat - A066490 (A320652 n).toNat

end

end A216247.P9729680298211724332

/-!
# A216248: T(n,k)=((n+k)^2-4*k+3-(-1)^k-(n+k-2)*(-1)^(n+k))/2-1, if k=1 and (n mod 2)=1; T(n,k)=((n+k)^2-4*k+3-(-1)^k-(n+k-2)*(-1)^(n+k))/2, else. Table T(n,k) read by antidiagonals; n, k > 0.

The programs for A216248, there is no canonical definition to state claims against.
-/

/-! ## A216248.P16514734392266699484

`A211377(n+1)+A216250(n+1)-A216249(n+1)`
-/

namespace A216248.P16514734392266699484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211377 (n + 1) + (A216250 (n + 1) - A216249 (n + 1))

end

end A216248.P16514734392266699484

/-! ## A216248.P3639255682540873987

`A213171(A199855(A216249(A199855(A213205(n+1)))))`
-/

namespace A216248.P3639255682540873987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213171 (A199855 (A216249 (A199855 (A213205 (n + 1)).toNat).toNat).toNat).toNat

end

end A216248.P3639255682540873987

/-!
# A216249: T(n,k) = ((n+k)^2-4*k+3-2*(-1)^n+(-1)^k-(n+k-4)*(-1)^(n+k))/2-2, if k=1 and (n mod 2)=1; T(n,k)=((n+k)^2-4*k+3-2*(-1)^n+(-1)^k-(n+k-4)*(-1)^(n+k))/2, else. Table T(n,k) read by antidiagonals; n , k > 0.

The programs for A216249, there is no canonical definition to state claims against.
-/

/-! ## A216249.P16913147635931643748

`A211377(n+1)+A216250(n+1)-A216248(n+1)`
-/

namespace A216249.P16913147635931643748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211377 (n + 1) + (A216250 (n + 1) - A216248 (n + 1))

end

end A216249.P16913147635931643748

/-!
# A216250: T(n,k) = ((n+k)^2-4*k+3-2*(-1)^n-(-1)^k-(n+k-4)*(-1)^(n+k))/2-3, if k=1 and (n mod 2)=1; T(n,k) = ((n+k)^2-4*k+3-2*(-1)^n-(-1)^k-(n+k-4)*(-1)^(n+k))/2, else. Table T(n,k) read by antidiagonals; n, k > 0.

The programs for A216250, there is no canonical definition to state claims against.
-/

/-! ## A216250.P12148498067614733064

`A216248(n+1)+A216249(n+1)-A211377(n+1)`
-/

namespace A216250.P12148498067614733064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216248 (n + 1) + (A216249 (n + 1) - A211377 (n + 1))

end

end A216250.P12148498067614733064

/-! ## A216250.P8927564609195578939

`A213205(A213196(A216248(n+1)))`
-/

namespace A216250.P8927564609195578939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213205 (A213196 (A216248 (n + 1)).toNat).toNat

end

end A216250.P8927564609195578939

/-! ## A216250.P17872883484379483319

`A216249(A216248(A213196(n+1)))`
-/

namespace A216250.P17872883484379483319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216249 (A216248 (A213196 (n + 1)).toNat).toNat

end

end A216250.P17872883484379483319

/-!
# A216252: A213196 as table read layer by layer clockwise.

The programs for A216252, the canonical program `A216252.P9020383893108655604` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216252 has offset 1).

The definition of A216252 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216252.P9020383893108655604

`A213196(A064788(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A216252

/-- `A213196(A064788(n+1))` -/
def P9020383893108655604.Spec : Prop :=
  ∀ n, P9020383893108655604.a n = A216252 (n + 1)

theorem P9020383893108655604.correct : P9020383893108655604.Spec := by
  intro n
  simp only [A216252, Nat.add_sub_cancel]

end A216252

/-! ## A216252.P497685099327980237

`A216253(A060736(A211377(A216253(n+1))))`
-/

namespace A216252.P497685099327980237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216253 (A060736 (A211377 (A216253 (n + 1)).toNat).toNat).toNat

end

end A216252.P497685099327980237

namespace A216252

/-- `A216253(A060736(A211377(A216253(n+1))))` -/
def P497685099327980237.Spec : Prop :=
  ∀ n, P497685099327980237.a n = A216252 (n + 1)

end A216252

/-!
# A216253: A213196 as table read layer by layer - layer clockwise, layer counterclockwise and so on.

The programs for A216253, there is no canonical definition to state claims against.
-/

/-! ## A216253.P13326492677009677973

`A216252(A060734(A194280(n+1)))`
-/

namespace A216253.P13326492677009677973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216252 (A060734 (A194280 (n + 1)).toNat).toNat

end

end A216253.P13326492677009677973

/-! ## A216253.P13529272847372699357

`A213196(A329116(n)+A194280(n+1))`
-/

namespace A216253.P13529272847372699357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213196 (A329116 n + A194280 (n + 1)).toNat

end

end A216253.P13529272847372699357

/-!
# A216255: Triangle read by rows: T(n,k) is the number of labeled rooted trees of height at most 2 that have exactly k nodes at a distance 2 from the root; n>=1, 0<=k<=n-1.

The programs for A216255, the canonical program `A216255.P12735951631353562339` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216255 has offset 1).

The definition of A216255 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3374 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216255.P14438604682254394728

`∑[char[∑[n]]]*A059299(n)`
-/

namespace A216255.P14438604682254394728
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A059299 n

end

end A216255.P14438604682254394728

namespace A216255

/-- `∑[char[∑[n]]]*A059299(n)` -/
def P14438604682254394728.Spec : Prop :=
  ∀ n, P14438604682254394728.a n = A216255 (n + 1)

end A216255

/-! ## A216255.P12735951631353562339

`A003506(1+n)*A003992(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216255

/-- `A003506(1+n)*A003992(n)` -/
def P12735951631353562339.Spec : Prop :=
  ∀ n, P12735951631353562339.a n = A216255 (n + 1)

theorem P12735951631353562339.correct : P12735951631353562339.Spec := by
  intro n
  simp only [A216255, Nat.add_sub_cancel]

end A216255

/-! ## A216255.P3807952186473735705

`(row(n)+1)*A059297(A061579(n))`
-/

namespace A216255.P3807952186473735705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1 : ℤ) * A059297 (A061579 n).toNat

end

end A216255.P3807952186473735705

namespace A216255

/-- `(row(n)+1)*A059297(A061579(n))` -/
def P3807952186473735705.Spec : Prop :=
  ∀ n, P3807952186473735705.a n = A216255 (n + 1)

end A216255

/-! ## A216255.P1448719228096582546

`A002024(n+1)*A003992(n)*A007318(n)`
-/

namespace A216255.P1448719228096582546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) * A003992 n * A007318 n

end

end A216255.P1448719228096582546

namespace A216255

/-- `A002024(n+1)*A003992(n)*A007318(n)` -/
def P1448719228096582546.Spec : Prop :=
  ∀ n, P1448719228096582546.a n = A216255 (n + 1)

end A216255

/-! ## A216255.P11769239458997289903

`A059299(n)*A183110(n+1)`
-/

namespace A216255.P11769239458997289903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059299 n * A183110 (n + 1)

end

end A216255.P11769239458997289903

namespace A216255

/-- `A059299(n)*A183110(n+1)` -/
def P11769239458997289903.Spec : Prop :=
  ∀ n, P11769239458997289903.a n = A216255 (n + 1)

end A216255

/-! ## A216255.P5310630380914659614

`A059299(n)*A376239(n+1)`
-/

namespace A216255.P5310630380914659614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059299 n * A376239 (n + 1)

end

end A216255.P5310630380914659614

namespace A216255

/-- `A059299(n)*A376239(n+1)` -/
def P5310630380914659614.Spec : Prop :=
  ∀ n, P5310630380914659614.a n = A216255 (n + 1)

end A216255

/-!
# A216256: Minimum length of a longest unimodal subsequence of a permutation of n elements.

The programs for A216256, the canonical program `A216256.P2302839394625141920` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216256 has offset 1).

The definition of A216256 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216256.P2302839394625141920

`ceil(sqrt(3*(n+1)-3/4)-1/2)`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216256

/-- `ceil(sqrt(3*(n+1)-3/4)-1/2)` -/
def P2302839394625141920.Spec : Prop :=
  ∀ n, P2302839394625141920.a n = A216256 (n + 1)

theorem P2302839394625141920.correct : P2302839394625141920.Spec := by
  intro n
  simp only [A216256, Nat.add_sub_cancel]

end A216256

/-! ## A216256.P9876611321765539005

`round(sqrt(or(1, 3*n)))`
-/

namespace A216256.P9876611321765539005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (Nat.lor 1 (3 * n) : ℝ))

end

end A216256.P9876611321765539005

namespace A216256

/-- `round(sqrt(or(1, 3*n)))` -/
def P9876611321765539005.Spec : Prop :=
  ∀ n, P9876611321765539005.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P14516630278632512766

`fp[∑[2*n]/3]`
-/

namespace A216256.P14516630278632512766
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A216256.P14516630278632512766

namespace A216256

/-- `fp[∑[2*n]/3]` -/
def P14516630278632512766.Spec : Prop :=
  ∀ n, (P14516630278632512766.a n : ℤ) = A216256 (n + 1)

end A216256

/-! ## A216256.P10267312534900954297

`round(sqrt(∑[and(2, n)+2]))`
-/

namespace A216256.P10267312534900954297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))

end

end A216256.P10267312534900954297

namespace A216256

/-- `round(sqrt(∑[and(2, n)+2]))` -/
def P10267312534900954297.Spec : Prop :=
  ∀ n, P10267312534900954297.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P3502063953574117117

`round(sqrt(∑[4/gcd(2, n)]))`
-/

namespace A216256.P3502063953574117117
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℚ) : ℝ))

end

end A216256.P3502063953574117117

namespace A216256

/-- `round(sqrt(∑[4/gcd(2, n)]))` -/
def P3502063953574117117.Spec : Prop :=
  ∀ n, P3502063953574117117.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P12783916958490759598

`round(sqrt(∑[5^(n%2)]))`
-/

namespace A216256.P12783916958490759598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))

end

end A216256.P12783916958490759598

namespace A216256

/-- `round(sqrt(∑[5^(n%2)]))` -/
def P12783916958490759598.Spec : Prop :=
  ∀ n, P12783916958490759598.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P3776461753669635845

`round(sqrt(record[xor(1, n)]+n))`
-/

namespace A216256.P3776461753669635845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + n : ℝ))

end

end A216256.P3776461753669635845

namespace A216256

/-- `round(sqrt(record[xor(1, n)]+n))` -/
def P3776461753669635845.Spec : Prop :=
  ∀ n, P3776461753669635845.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P3055355118393908438

`round(sqrt(1+lcm(3*n, 3)))`
-/

namespace A216256.P3055355118393908438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (1 + Nat.lcm (3 * n) 3 : ℝ))

end

end A216256.P3055355118393908438

namespace A216256

/-- `round(sqrt(1+lcm(3*n, 3)))` -/
def P3055355118393908438.Spec : Prop :=
  ∀ n, P3055355118393908438.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P1781580762539673306

`round(sqrt(filter[2*n, gcd(3, #)]))`
-/

namespace A216256.P1781580762539673306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (f1 (SequenceMachineLib.nth (fun j => Nat.gcd 3 (f1 j) = 1) n) : ℝ))

end

end A216256.P1781580762539673306

namespace A216256

/-- `round(sqrt(filter[2*n, gcd(3, #)]))` -/
def P1781580762539673306.Spec : Prop :=
  ∀ n, P1781580762539673306.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P12264796940898554362

`fp[(n²-n)/3]-1`
-/

namespace A216256.P12264796940898554362
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 : ℤ) - 1

end

end A216256.P12264796940898554362

namespace A216256

/-- `fp[(n²-n)/3]-1` -/
def P12264796940898554362.Spec : Prop :=
  ∀ n, P12264796940898554362.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P3205567188631490174

`round(sqrt(Δ[C(n, 2)+n²]))`
-/

namespace A216256.P3205567188631490174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℝ))

end

end A216256.P3205567188631490174

namespace A216256

/-- `round(sqrt(Δ[C(n, 2)+n²]))` -/
def P3205567188631490174.Spec : Prop :=
  ∀ n, P3205567188631490174.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P3051451003945998202

`row(floor(3*n/2))+1`
-/

namespace A216256.P3051451003945998202
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ⌊3 * ((n : ℚ) / 2)⌋.toNat + 1

end

end A216256.P3051451003945998202

namespace A216256

/-- `row(floor(3*n/2))+1` -/
def P3051451003945998202.Spec : Prop :=
  ∀ n, (P3051451003945998202.a n : ℤ) = A216256 (n + 1)

end A216256

/-! ## A216256.P935339897128331089

`1+row(ceil(3*n/2))`
-/

namespace A216256.P935339897128331089
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triRow ⌈(3 * n : ℚ) / 2⌉.toNat

end

end A216256.P935339897128331089

namespace A216256

/-- `1+row(ceil(3*n/2))` -/
def P935339897128331089.Spec : Prop :=
  ∀ n, (P935339897128331089.a n : ℤ) = A216256 (n + 1)

end A216256

/-! ## A216256.P15330002668467392574

`round(sqrt(3*n+1))%(n+2)`
-/

namespace A216256.P15330002668467392574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (3 * n + 1 : ℝ))) (n + 2 : ℤ)

end

end A216256.P15330002668467392574

namespace A216256

/-- `round(sqrt(3*n+1))%(n+2)` -/
def P15330002668467392574.Spec : Prop :=
  ∀ n, P15330002668467392574.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P9503223409729782540

`comp[∑[∑[n²%3]]]-n-1`
-/

namespace A216256.P9503223409729782540
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) - 1

end

end A216256.P9503223409729782540

namespace A216256

/-- `comp[∑[∑[n²%3]]]-n-1` -/
def P9503223409729782540.Spec : Prop :=
  ∀ n, P9503223409729782540.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P5869897376139211576

`floor((a(n-1)+4)/(a(n-1)/n+1))` with `a(0)=1`
-/

namespace A216256.P5869897376139211576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) + 4 : ℚ) / ((a (n - 1) : ℚ) / (n : ℚ) + 1)⌋

end

end A216256.P5869897376139211576

namespace A216256

/-- `floor((a(n-1)+4)/(a(n-1)/n+1))` -/
def P5869897376139211576.Spec : Prop :=
  ∀ n, P5869897376139211576.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P4637749604942579407

`round(sqrt(A016777(n)))`
-/

namespace A216256.P4637749604942579407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A016777 n : ℝ))

end

end A216256.P4637749604942579407

namespace A216256

/-- `round(sqrt(A016777(n)))` -/
def P4637749604942579407.Spec : Prop :=
  ∀ n, P4637749604942579407.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P17032669544892613269

`round(sqrt(A016789(n)))`
-/

namespace A216256.P17032669544892613269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A016789 n : ℝ))

end

end A216256.P17032669544892613269

namespace A216256

/-- `round(sqrt(A016789(n)))` -/
def P17032669544892613269.Spec : Prop :=
  ∀ n, P17032669544892613269.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P17385126660776171324

`round(sqrt(A022441(n)))`
-/

namespace A216256.P17385126660776171324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A022441 n : ℝ))

end

end A216256.P17385126660776171324

namespace A216256

/-- `round(sqrt(A022441(n)))` -/
def P17385126660776171324.Spec : Prop :=
  ∀ n, P17385126660776171324.a n = A216256 (n + 1)

end A216256

/-! ## A216256.P1254304288616694428

`round(sqrt(A022442(n)))`
-/

namespace A216256.P1254304288616694428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A022442 n : ℝ))

end

end A216256.P1254304288616694428

namespace A216256

/-- `round(sqrt(A022442(n)))` -/
def P1254304288616694428.Spec : Prop :=
  ∀ n, P1254304288616694428.a n = A216256 (n + 1)

end A216256

/-!
# A216258: Numbers n such that 4n is a partition number.

The programs for A216258, there is no canonical definition to state claims against.
-/

/-! ## A216258.P14222575993548293323

`A225324(n+1)/4`
-/

namespace A216258.P14222575993548293323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A225324 (n + 1) : ℚ) / 4

end

end A216258.P14222575993548293323

/-! ## A216258.P8618238076943898756

`A000041(A237278(n+1))/4`
-/

namespace A216258.P8618238076943898756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (A237278 (n + 1)).toNat : ℚ) / 4

end

end A216258.P8618238076943898756

/-! ## A216258.P7582141347786460108

`A000041(lt[1, A278478(n)])/4`
-/

namespace A216258.P7582141347786460108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) : ℚ) / 4

end

end A216258.P7582141347786460108

/-! ## A216258.P17806402192864585906

`ceil(A000065(lt[1, A278478(n)])/4)`
-/

namespace A216258.P17806402192864585906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278478 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000065 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n) : ℚ) / 4⌉

end

end A216258.P17806402192864585906

/-! ## A216258.P13622308260161315134

`A000041(eq[0, A000041(n)%4])/4`
-/

namespace A216258.P13622308260161315134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 n) 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) : ℚ) / 4

end

end A216258.P13622308260161315134

/-!
# A216259: Numbers k that are not squarefree such that the difference between sigma(k) and usigma(k) is a square > 0.

The programs for A216259, there is no canonical definition to state claims against.
-/

/-! ## A216259.P3757809343932009786

`eq[1, A339431(A048146(n+1))%2]+1`
-/

namespace A216259.P3757809343932009786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A339431 (A048146 (n + 1)).toNat) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A216259.P3757809343932009786

/-!
# A216261: Smallest positive number using exactly n segments on a calculator display (when '6' and '7' are represented using 6 resp. 3 segments).

The programs for A216261, the canonical program `A216261.P18374488871311084814` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216261 has offset 2).

The definition of A216261 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216261.P18374488871311084814

`ogf((1+6x-3x^2-2x^3-2x^4+8x^5+2x^6-2x^7-56x^8+28x^9+28x^10+60x^11-60x^12-28x^15+28x^16)/(1-x-10x^7+10x^8))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216261

/-- `ogf((1+6x-3x^2-2x^3-2x^4+8x^5+2x^6-2x^7-56x^8+28x^9+28x^10+60x^11-60x^12-28x^15+28x^16)/(1-x-10x^7+10x^8))` -/
def P18374488871311084814.Spec : Prop :=
  ∀ n, P18374488871311084814.a n = A216261 (n + 2)

theorem P18374488871311084814.correct : P18374488871311084814.Spec := by
  intro n
  simp only [A216261, Nat.add_sub_cancel]

end A216261

/-! ## A216261.P258032175469706068

`fo[A277116(n)-2]`
-/

namespace A216261.P258032175469706068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277116 n - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A216261.P258032175469706068

namespace A216261

/-- `fo[A277116(n)-2]` -/
def P258032175469706068.Spec : Prop :=
  ∀ n, (P258032175469706068.a n : ℤ) = A216261 (n + 2)

end A216261

/-! ## A216261.P7569391595591190442

`fo[A006942(n)-2]`
-/

namespace A216261.P7569391595591190442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006942 n - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A216261.P7569391595591190442

namespace A216261

/-- `fo[A006942(n)-2]` -/
def P7569391595591190442.Spec : Prop :=
  ∀ n, (P7569391595591190442.a n : ℤ) = A216261 (n + 2)

end A216261

/-!
# A216263: Expansion of 1 / ((1-2*x)*(1-4*x+x^2)).

The programs for A216263, the canonical program `A216263.P718383590417838761` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216263 has offset 0).

The definition of A216263 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+9x^2-2x^3))` (program `A216263.P718383590417838761`, by `A216263.P718383590417838761.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216263.P718383590417838761

`ogf(1/(1-6x+9x^2-2x^3))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216263

/-- `ogf(1/(1-6x+9x^2-2x^3))` -/
def P718383590417838761.Spec : Prop :=
  ∀ n, P718383590417838761.a n = A216263 n

theorem P718383590417838761.correct : P718383590417838761.Spec := by
  intro n
  simp only [A216263]

end A216263

/-! ## A216263.P4102752315684042140

`6*a(n-1)-9*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=6, a(2)=27`
-/

namespace A216263.P4102752315684042140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 27] fun n a =>
  6 * a (n - 1) - 9 * a (n - 2) + 2 * a (n - 3)

end

end A216263.P4102752315684042140

namespace A216263

/-- `6*a(n-1)-9*a(n-2)+2*a(n-3)` -/
def P4102752315684042140.Spec : Prop :=
  ∀ n, P4102752315684042140.a n = A216263 n

/-- Found by the tactic `generating_function`. -/
theorem P4102752315684042140.correct : P4102752315684042140.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P4102752315684042140.a, A216263.P718383590417838761.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216263

/-! ## A216263.P13627459322066378140

`∑[A216271(n)]`
-/

namespace A216263.P13627459322066378140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216271 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P13627459322066378140

namespace A216263

/-- `∑[A216271(n)]` -/
def P13627459322066378140.Spec : Prop :=
  ∀ n, P13627459322066378140.a n = A216263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13627459322066378140.correct : P13627459322066378140.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P13627459322066378140.f1, A216263.P13627459322066378140.a, A216263.P718383590417838761.a, A216271, A216271.P5512590866456044048.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -6, 9, -2] [1, -1] [1, -7, 15, -11, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216263

/-! ## A216263.P9465422637263448783

`∑[∑[A216241(2*n)]]`
-/

namespace A216263.P9465422637263448783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216241 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P9465422637263448783

namespace A216263

/-- `∑[∑[A216241(2*n)]]` -/
def P9465422637263448783.Spec : Prop :=
  ∀ n, P9465422637263448783.a n = A216263 n

end A216263

/-! ## A216263.P11150818531685563394

`A087946(n+1)-2^(n+1)`
-/

namespace A216263.P11150818531685563394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087946 (n + 1) - (2 ^ (n + 1) : ℤ)

end

end A216263.P11150818531685563394

namespace A216263

/-- `A087946(n+1)-2^(n+1)` -/
def P11150818531685563394.Spec : Prop :=
  ∀ n, P11150818531685563394.a n = A216263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11150818531685563394.correct : P11150818531685563394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P11150818531685563394.a, A216263.P718383590417838761.a, A087946, A087946.P16651520507731107330.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216263

/-! ## A216263.P5735524303386239273

`A123020(n+3)-2^(n+2)`
-/

namespace A216263.P5735524303386239273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123020 (n + 3) - (2 ^ (n + 2) : ℤ)

end

end A216263.P5735524303386239273

namespace A216263

/-- `A123020(n+3)-2^(n+2)` -/
def P5735524303386239273.Spec : Prop :=
  ∀ n, P5735524303386239273.a n = A216263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5735524303386239273.correct : P5735524303386239273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P5735524303386239273.a, A216263.P718383590417838761.a, A123020, A123020.P93184283964784805.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -5, 5] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216263

/-! ## A216263.P11459587631840832533

`A099780(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A216263.P11459587631840832533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099780 n + 3 * a (n - 1)

end

end A216263.P11459587631840832533

namespace A216263

/-- `A099780(n)+3*a(n-1)` -/
def P11459587631840832533.Spec : Prop :=
  ∀ n, P11459587631840832533.a n = A216263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11459587631840832533.correct : P11459587631840832533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216263] [A216263.P11459587631840832533.a, A216263.P718383590417838761.a] [A099780, A099780.P3300022809467527779.a]

end A216263

/-! ## A216263.P8676406270710008223

`∑[A087944(n)+3*a(n-1)]` with `a(0)=1`
-/

namespace A216263.P8676406270710008223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A087944 n + 3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P8676406270710008223

namespace A216263

/-- `∑[A087944(n)+3*a(n-1)]` -/
def P8676406270710008223.Spec : Prop :=
  ∀ n, P8676406270710008223.a n = A216263 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8676406270710008223.correct : P8676406270710008223.Spec := by
  sequence_tactic Tactics.window7_closers_references [A216263] [A216263.P8676406270710008223.f1, A216263.P8676406270710008223.a, A216263.P718383590417838761.a] [A087944, A087944.P9480932538594951353.a]

end A216263

/-! ## A216263.P1434299414098052417

`A001353(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A216263.P1434299414098052417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001353 (n + 1) + 2 * a (n - 1)

end

end A216263.P1434299414098052417

namespace A216263

/-- `A001353(n+1)+2*a(n-1)` -/
def P1434299414098052417.Spec : Prop :=
  ∀ n, P1434299414098052417.a n = A216263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1434299414098052417.correct : P1434299414098052417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216263] [A216263.P1434299414098052417.a, A216263.P718383590417838761.a] [A001353, A001353.P13512861713370832559.a]

end A216263

/-! ## A216263.P6368095135732910013

`∑{#}[n+1, C(n+1, #)*A293005(#)]`
-/

namespace A216263.P6368095135732910013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A293005 k

end

end A216263.P6368095135732910013

namespace A216263

/-- `∑{#}[n+1, C(n+1, #)*A293005(#)]` -/
def P6368095135732910013.Spec : Prop :=
  ∀ n, P6368095135732910013.a n = A216263 n

end A216263

/-! ## A216263.P7993952179674548514

`Δ[A061278(n)]+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A216263.P7993952179674548514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + (a (n - 1) + a (n - 1))

end

end A216263.P7993952179674548514

namespace A216263

/-- `Δ[A061278(n)]+a(n-1)+a(n-1)` -/
def P7993952179674548514.Spec : Prop :=
  ∀ n, P7993952179674548514.a n = A216263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7993952179674548514.correct : P7993952179674548514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216263] [A216263.P7993952179674548514.f1, A216263.P7993952179674548514.a, A216263.P718383590417838761.a] [A061278, A061278.P11758963265108169364.a]

end A216263

/-! ## A216263.P11210613793027719092

`∑[A001835(n+1)+a(n-1)+a(n-1)]` with `a(0)=1`
-/

namespace A216263.P11210613793027719092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A001835 (n + 1) + (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P11210613793027719092

namespace A216263

/-- `∑[A001835(n+1)+a(n-1)+a(n-1)]` -/
def P11210613793027719092.Spec : Prop :=
  ∀ n, P11210613793027719092.a n = A216263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11210613793027719092.correct : P11210613793027719092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216263] [A216263.P11210613793027719092.f1, A216263.P11210613793027719092.a, A216263.P718383590417838761.a] [A001835, A001835.P17952656133348368422.a]

end A216263

/-! ## A216263.P16133088059548091945

`Δ[A101265(n+1)]+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A216263.P16133088059548091945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + (a (n - 1) + a (n - 1))

end

end A216263.P16133088059548091945

namespace A216263

/-- `Δ[A101265(n+1)]+a(n-1)+a(n-1)` -/
def P16133088059548091945.Spec : Prop :=
  ∀ n, P16133088059548091945.a n = A216263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16133088059548091945.correct : P16133088059548091945.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216263] [A216263.P16133088059548091945.f1, A216263.P16133088059548091945.a, A216263.P718383590417838761.a] [A101265, A101265.P10630159839354914086.a]

end A216263

/-! ## A216263.P17078137843090963976

`A120665(n+1)+A054485(n)`
-/

namespace A216263.P17078137843090963976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120665 (n + 1) + A054485 n

end

end A216263.P17078137843090963976

namespace A216263

/-- `A120665(n+1)+A054485(n)` -/
def P17078137843090963976.Spec : Prop :=
  ∀ n, P17078137843090963976.a n = A216263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17078137843090963976.correct : P17078137843090963976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P17078137843090963976.a, A216263.P718383590417838761.a, A054485, A054485.P7681277805820408975.a, A120665, A120665.P3957038750152057849.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, -4, 1] [1, -2] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216263

/-! ## A216263.P884418751329237142

`∑[∑[A144721(n)-A123020(n)]]`
-/

namespace A216263.P884418751329237142
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144721 n - A123020 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P884418751329237142

namespace A216263

/-- `∑[∑[A144721(n)-A123020(n)]]` -/
def P884418751329237142.Spec : Prop :=
  ∀ n, P884418751329237142.a n = A216263 n

end A216263

/-! ## A216263.P15256282763527946578

`∑[A052530(n+1)-A099780(n)]`
-/

namespace A216263.P15256282763527946578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 (n + 1) - A099780 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P15256282763527946578

namespace A216263

/-- `∑[A052530(n+1)-A099780(n)]` -/
def P15256282763527946578.Spec : Prop :=
  ∀ n, P15256282763527946578.a n = A216263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15256282763527946578.correct : P15256282763527946578.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P15256282763527946578.f1, A216263.P15256282763527946578.a, A216263.P718383590417838761.a, A052530, A052530.P4486985900610601816.a, A099780, A099780.P3300022809467527779.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -6, 9, -2] [1, -1] [1, -7, 15, -11, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216263

/-! ## A216263.P874767239938047077

`A006253(n+1)-A001045(n+2)`
-/

namespace A216263.P874767239938047077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006253 (n + 1) - A001045 (n + 2)

end

end A216263.P874767239938047077

namespace A216263

/-- `A006253(n+1)-A001045(n+2)` -/
def P874767239938047077.Spec : Prop :=
  ∀ n, P874767239938047077.a n = A216263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P874767239938047077.correct : P874767239938047077.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216263] [A216263.P874767239938047077.a, A216263.P718383590417838761.a] [A001045, A001045.P7867134490160464591.a, A006253, A006253.P17136310962896981150.a]

end A216263

/-! ## A216263.P11685173842311614156

`∑[A099780(n+1)-A000079(n+1)]`
-/

namespace A216263.P11685173842311614156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099780 (n + 1) - A000079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P11685173842311614156

namespace A216263

/-- `∑[A099780(n+1)-A000079(n+1)]` -/
def P11685173842311614156.Spec : Prop :=
  ∀ n, P11685173842311614156.a n = A216263 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11685173842311614156.correct : P11685173842311614156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216263] [A216263.P11685173842311614156.f1, A216263.P11685173842311614156.a, A216263.P718383590417838761.a] [A000079, A000079.P10855139691139572931.a, A099780, A099780.P3300022809467527779.a]

end A216263

/-! ## A216263.P2627272614929161656

`∑[A001075(n+1)-A123020(n+1)]`
-/

namespace A216263.P2627272614929161656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 (n + 1) - A123020 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P2627272614929161656

namespace A216263

/-- `∑[A001075(n+1)-A123020(n+1)]` -/
def P2627272614929161656.Spec : Prop :=
  ∀ n, P2627272614929161656.a n = A216263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2627272614929161656.correct : P2627272614929161656.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P2627272614929161656.f1, A216263.P2627272614929161656.a, A216263.P718383590417838761.a, A001075, A001075.P11337327749206570882.a, A123020, A123020.P93184283964784805.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -6, 9, -2] [1, -1] [1, -7, 15, -11, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -5, 5] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216263

/-! ## A216263.P2415032719948503831

`∑[A001835(n+2)-A087944(n+1)]`
-/

namespace A216263.P2415032719948503831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 (n + 2) - A087944 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216263.P2415032719948503831

namespace A216263

/-- `∑[A001835(n+2)-A087944(n+1)]` -/
def P2415032719948503831.Spec : Prop :=
  ∀ n, P2415032719948503831.a n = A216263 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2415032719948503831.correct : P2415032719948503831.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216263, Nat.add_sub_cancel, A216263.P2415032719948503831.f1, A216263.P2415032719948503831.a, A216263.P718383590417838761.a, A001835, A001835.P17952656133348368422.a, A087944, A087944.P9480932538594951353.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -6, 9, -2] [1, -1] [1, -7, 15, -11, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, 3] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216263

/-!
# A216264: Number of rich binary words of length n.

The programs for A216264, there is no canonical definition to state claims against.
-/

/-! ## A216264.P4384415121098135045

`2^n-A225681(n)`
-/

namespace A216264.P4384415121098135045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A225681 n

end

end A216264.P4384415121098135045

/-! ## A216264.P12133059215267014896

`A000051(n)-(A225681(n)+1)`
-/

namespace A216264.P12133059215267014896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (A225681 n + 1)

end

end A216264.P12133059215267014896

/-! ## A216264.P8794511015155708060

`A000225(n)-A225681(n)+1`
-/

namespace A216264.P8794511015155708060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - A225681 n + 1

end

end A216264.P8794511015155708060

/-! ## A216264.P6058415499004526311

`A000079(n)-A120417(A089408(n))`
-/

namespace A216264.P6058415499004526311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A120417 (A089408 n).toNat

end

end A216264.P6058415499004526311

/-! ## A216264.P10112821698665030654

`A175778(A060899(n+1))`
-/

namespace A216264.P10112821698665030654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175778 (A060899 (n + 1)).toNat

end

end A216264.P10112821698665030654

/-!
# A216265: Number of primes between n^3 - n and n^3.

The programs for A216265, there is no canonical definition to state claims against.
-/

/-! ## A216265.P9862351158822240721

`A188542(n+1)-A216266(n+1)`
-/

namespace A216265.P9862351158822240721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188542 (n + 1) - A216266 (n + 1)

end

end A216265.P9862351158822240721

/-! ## A216265.P6006501097551613754

`A038098(n+1)-A230980(∑[A028896(n)])`
-/

namespace A216265.P6006501097551613754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028896 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038098 (n + 1) - A230980 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A216265.P6006501097551613754

/-! ## A216265.P688920191350239600

`A001222(A083329(n))-char[A058764(n)]`
-/

namespace A216265.P688920191350239600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058764 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A083329 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A216265.P688920191350239600

/-! ## A216265.P245469168228160039

`A275806(A017996(n)+A002522(n))-A216266(n+1)`
-/

namespace A216265.P245469168228160039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A017996 n + A002522 n).toNat - A216266 (n + 1)

end

end A216265.P245469168228160039

/-! ## A216265.P1524592978062664088

`A257990(C(A328171(n+4), A003987(n)))`
-/

namespace A216265.P1524592978062664088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257990 (Nat.choose (A328171 (n + 4)).toNat (A003987 n).toNat)

end

end A216265.P1524592978062664088

/-!
# A216266: Number of primes between n^3 and n^3+n (inclusive).

The programs for A216266, the canonical program `A216266.P3752529895480230407` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216266 has offset 1).

The definition of A216266 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A216266.P3752529895480230407

`A000720((n+1)^3+n+1)-A000720((n+1)^3)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216266

/-- `A000720((n+1)^3+n+1)-A000720((n+1)^3)` -/
def P3752529895480230407.Spec : Prop :=
  ∀ n, P3752529895480230407.a n = A216266 (n + 1)

theorem P3752529895480230407.correct : P3752529895480230407.Spec := by
  intro n
  simp only [A216266, Nat.add_sub_cancel]

end A216266

/-! ## A216266.P13256606696789450638

`A188542(n+1)-A216265(n+1)`
-/

namespace A216266.P13256606696789450638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188542 (n + 1) - A216265 (n + 1)

end

end A216266.P13256606696789450638

namespace A216266

/-- `A188542(n+1)-A216265(n+1)` -/
def P13256606696789450638.Spec : Prop :=
  ∀ n, P13256606696789450638.a n = A216266 (n + 1)

end A216266

/-! ## A216266.P6999529964261456613

`A335294(A357813(n+3))`
-/

namespace A216266.P6999529964261456613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335294 (A357813 (n + 3)).toNat

end

end A216266.P6999529964261456613

namespace A216266

/-- `A335294(A357813(n+3))` -/
def P6999529964261456613.Spec : Prop :=
  ∀ n, P6999529964261456613.a n = A216266 (n + 1)

end A216266

/-! ## A216266.P16794812642683957663

`and(A020985(n), A202340(A163683(n)))`
-/

namespace A216266.P16794812642683957663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020985 n) (A202340 (A163683 n).toNat)

end

end A216266.P16794812642683957663

namespace A216266

/-- `and(A020985(n), A202340(A163683(n)))` -/
def P16794812642683957663.Spec : Prop :=
  ∀ n, P16794812642683957663.a n = A216266 (n + 1)

end A216266

/-! ## A216266.P7609746859756225961

`A096863(A133031(n+1)+A008758(n))`
-/

namespace A216266.P7609746859756225961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096863 (A133031 (n + 1) + A008758 n).toNat

end

end A216266.P7609746859756225961

namespace A216266

/-- `A096863(A133031(n+1)+A008758(n))` -/
def P7609746859756225961.Spec : Prop :=
  ∀ n, P7609746859756225961.a n = A216266 (n + 1)

end A216266

/-!
# A216267: Numbers that are both tetrahedral and pronic.

The programs for A216267, there is no canonical definition to state claims against.
-/

/-! ## A216267.P12275822402067696809

`∩[C(n+2, 3), n²+n]`
-/

namespace A216267.P12275822402067696809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = x) n

end

end A216267.P12275822402067696809

/-!
# A216268: Tetrahedral numbers of the form k^2 - 1.

The programs for A216268, there is no canonical definition to state claims against.
-/

/-! ## A216268.P10706918792188426118

`A216269(n+1)²-1`
-/

namespace A216268.P10706918792188426118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216269 (n + 1) ^ 2 - 1

end

end A216268.P10706918792188426118

/-! ## A216268.P15289661545440756581

`A172971(n)+A216269(n+1)²`
-/

namespace A216268.P15289661545440756581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172971 n + A216269 (n + 1) ^ 2

end

end A216268.P15289661545440756581

/-! ## A216268.P14675497158433705713

`A321800(n)+A216269(n+1)²`
-/

namespace A216268.P14675497158433705713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 n + A216269 (n + 1) ^ 2

end

end A216268.P14675497158433705713

/-!
# A216269: Numbers k such that k^2 - 1 is a tetrahedral number (A000292).

The programs for A216269, there is no canonical definition to state claims against.
-/

/-! ## A216269.P13177851151207067914

`sqrt(A216268(n+1)+1)`
-/

namespace A216269.P13177851151207067914
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A216268 (n + 1) + 1 : ℝ)

end

end A216269.P13177851151207067914

/-! ## A216269.P283802287769980766

`root(A216268(n+1)+1, p?[A263110(n+1)])`
-/

namespace A216269.P283802287769980766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263110 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A216268 (n + 1) + 1 : ℝ) ^ (1 / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ))

end

end A216269.P283802287769980766

/-! ## A216269.P17518285561244554309

`(A216268(n+1)+1)^2^A321804(A151934(n))`
-/

namespace A216269.P17518285561244554309
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A216268 (n + 1) + 1 : ℝ) ^ ((2 : ℚ) ^ (A321804 (A151934 n).toNat : ℤ) : ℝ)

end

end A216269.P17518285561244554309

/-!
# A216270: Numbers n such that n+(n+1), n^2+(n+1)^2, n+(n+1)^2, n^2+(n+1) are all prime.

The programs for A216270, there is no canonical definition to state claims against.
-/

/-! ## A216270.P3379821963680382380

`∩[A068501(n+1), A211181(n+1)]`
-/

namespace A216270.P3379821963680382380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068501 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211181 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216270.P3379821963680382380

/-!
# A216271: Expansion of (1-x)/((1-2x)(1-4x+x^2)).

The programs for A216271, the canonical program `A216271.P5512590866456044048` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216271 has offset 0).

The definition of A216271 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-6x+9x^2-2x^3))` (program `A216271.P5512590866456044048`, by `A216271.P5512590866456044048.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A216271.P5512590866456044048

`ogf((1-x)/(1-6x+9x^2-2x^3))`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216271

/-- `ogf((1-x)/(1-6x+9x^2-2x^3))` -/
def P5512590866456044048.Spec : Prop :=
  ∀ n, P5512590866456044048.a n = A216271 n

theorem P5512590866456044048.correct : P5512590866456044048.Spec := by
  intro n
  simp only [A216271]

end A216271

/-! ## A216271.P5119540753351067718

`6*a(n-1)-9*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=5, a(2)=21`
-/

namespace A216271.P5119540753351067718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 21] fun n a =>
  6 * a (n - 1) - 9 * a (n - 2) + 2 * a (n - 3)

end

end A216271.P5119540753351067718

namespace A216271

/-- `6*a(n-1)-9*a(n-2)+2*a(n-3)` -/
def P5119540753351067718.Spec : Prop :=
  ∀ n, P5119540753351067718.a n = A216271 n

/-- Found by the tactic `generating_function`. -/
theorem P5119540753351067718.correct : P5119540753351067718.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P5119540753351067718.a, A216271.P5512590866456044048.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A216271

/-! ## A216271.P13266202636790190080

`A001353(n+2)-A087946(n+1)`
-/

namespace A216271.P13266202636790190080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 (n + 2) - A087946 (n + 1)

end

end A216271.P13266202636790190080

namespace A216271

/-- `A001353(n+2)-A087946(n+1)` -/
def P13266202636790190080.Spec : Prop :=
  ∀ n, P13266202636790190080.a n = A216271 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13266202636790190080.correct : P13266202636790190080.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P13266202636790190080.a, A216271.P5512590866456044048.a, A001353, A001353.P13512861713370832559.a, A087946, A087946.P16651520507731107330.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216271

/-! ## A216271.P14307214021017618044

`∑[A216241(2*n)]`
-/

namespace A216271.P14307214021017618044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216241 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216271.P14307214021017618044

namespace A216271

/-- `∑[A216241(2*n)]` -/
def P14307214021017618044.Spec : Prop :=
  ∀ n, P14307214021017618044.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14307214021017618044.correct : P14307214021017618044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P14307214021017618044.f1, A216271.P14307214021017618044.a, A216271.P5512590866456044048.a] [A216241, A216241.P11630865342568682381.a]

end A216271

/-! ## A216271.P8191746662932028476

`Δ[A087946(n)-2^n]`
-/

namespace A216271.P8191746662932028476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087946 n - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216271.P8191746662932028476

namespace A216271

/-- `Δ[A087946(n)-2^n]` -/
def P8191746662932028476.Spec : Prop :=
  ∀ n, P8191746662932028476.a n = A216271 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8191746662932028476.correct : P8191746662932028476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P8191746662932028476.f1, A216271.P8191746662932028476.a, A216271.P5512590866456044048.a, A087946, A087946.P16651520507731107330.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, 1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3, 1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216271

/-! ## A216271.P3358970684585026163

`A099780(n+1)-2^(n+1)`
-/

namespace A216271.P3358970684585026163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099780 (n + 1) - (2 ^ (n + 1) : ℤ)

end

end A216271.P3358970684585026163

namespace A216271

/-- `A099780(n+1)-2^(n+1)` -/
def P3358970684585026163.Spec : Prop :=
  ∀ n, P3358970684585026163.a n = A216271 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3358970684585026163.correct : P3358970684585026163.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P3358970684585026163.a, A216271.P5512590866456044048.a, A099780, A099780.P3300022809467527779.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216271

/-! ## A216271.P11423851748380110994

`Δ[A001353(n)+2*a(n-1)]` with `a(0)=0`
-/

namespace A216271.P11423851748380110994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A001353 n + 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216271.P11423851748380110994

namespace A216271

/-- `Δ[A001353(n)+2*a(n-1)]` -/
def P11423851748380110994.Spec : Prop :=
  ∀ n, P11423851748380110994.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11423851748380110994.correct : P11423851748380110994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P11423851748380110994.f1, A216271.P11423851748380110994.a, A216271.P5512590866456044048.a] [A001353, A001353.P13512861713370832559.a]

end A216271

/-! ## A216271.P5977342543567749963

`2*(a(n-1)+A001835(n+1)/2)` with `a(0)=1`
-/

namespace A216271.P5977342543567749963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) + (A001835 (n + 1) : ℚ) / 2)

end

end A216271.P5977342543567749963

namespace A216271

/-- `2*(a(n-1)+A001835(n+1)/2)` -/
def P5977342543567749963.Spec : Prop :=
  ∀ n, P5977342543567749963.a n = (A216271 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5977342543567749963.correct : P5977342543567749963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P5977342543567749963.a, A216271.P5512590866456044048.a] [A001835, A001835.P17952656133348368422.a]

end A216271

/-! ## A216271.P18000782802486126738

`∑[A144721(n)-A123020(n)]`
-/

namespace A216271.P18000782802486126738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144721 n - A123020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216271.P18000782802486126738

namespace A216271

/-- `∑[A144721(n)-A123020(n)]` -/
def P18000782802486126738.Spec : Prop :=
  ∀ n, P18000782802486126738.a n = A216271 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18000782802486126738.correct : P18000782802486126738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P18000782802486126738.f1, A216271.P18000782802486126738.a, A216271.P5512590866456044048.a, A123020, A123020.P93184283964784805.a, A144721, A144721.P461849978553322276.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -6, 9, -2] [1, -1] [1, -7, 15, -11, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -5, 5] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216271

/-! ## A216271.P5747072091646644411

`Δ[A006253(n)]-A014113(n)`
-/

namespace A216271.P5747072091646644411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006253 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A014113 n

end

end A216271.P5747072091646644411

namespace A216271

/-- `Δ[A006253(n)]-A014113(n)` -/
def P5747072091646644411.Spec : Prop :=
  ∀ n, P5747072091646644411.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5747072091646644411.correct : P5747072091646644411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P5747072091646644411.f1, A216271.P5747072091646644411.a, A216271.P5512590866456044048.a] [A006253, A006253.P17136310962896981150.a, A014113, A014113.P15218329138423502317.a]

end A216271

/-! ## A216271.P12375579855062214006

`Δ[A006253(n)-A052953(n)]`
-/

namespace A216271.P12375579855062214006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006253 n - A052953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216271.P12375579855062214006

namespace A216271

/-- `Δ[A006253(n)-A052953(n)]` -/
def P12375579855062214006.Spec : Prop :=
  ∀ n, P12375579855062214006.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12375579855062214006.correct : P12375579855062214006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P12375579855062214006.f1, A216271.P12375579855062214006.a, A216271.P5512590866456044048.a] [A006253, A006253.P17136310962896981150.a, A052953, A052953.P2091872417134132649.a]

end A216271

/-! ## A216271.P5232774322040676539

`A052530(n+1)-A099780(n)`
-/

namespace A216271.P5232774322040676539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052530 (n + 1) - A099780 n

end

end A216271.P5232774322040676539

namespace A216271

/-- `A052530(n+1)-A099780(n)` -/
def P5232774322040676539.Spec : Prop :=
  ∀ n, P5232774322040676539.a n = A216271 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5232774322040676539.correct : P5232774322040676539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P5232774322040676539.a, A216271.P5512590866456044048.a, A052530, A052530.P4486985900610601816.a, A099780, A099780.P3300022809467527779.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216271

/-! ## A216271.P3425821863903780758

`A217233(n+1)-A014113(n)`
-/

namespace A216271.P3425821863903780758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217233 (n + 1) - A014113 n

end

end A216271.P3425821863903780758

namespace A216271

/-- `A217233(n+1)-A014113(n)` -/
def P3425821863903780758.Spec : Prop :=
  ∀ n, P3425821863903780758.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3425821863903780758.correct : P3425821863903780758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P3425821863903780758.a, A216271.P5512590866456044048.a] [A014113, A014113.P15218329138423502317.a, A217233, A217233.P16953981567978296025.a]

end A216271

/-! ## A216271.P10188753813855166462

`∑[Δ[A099780(n)]-A000079(n)]`
-/

namespace A216271.P10188753813855166462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099780 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A216271.P10188753813855166462

namespace A216271

/-- `∑[Δ[A099780(n)]-A000079(n)]` -/
def P10188753813855166462.Spec : Prop :=
  ∀ n, P10188753813855166462.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10188753813855166462.correct : P10188753813855166462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P10188753813855166462.f2, A216271.P10188753813855166462.f1, A216271.P10188753813855166462.a, A216271.P5512590866456044048.a] [A000079, A000079.P10855139691139572931.a, A099780, A099780.P3300022809467527779.a]

end A216271

/-! ## A216271.P8888337968186294262

`∑[A120893(n+1)]-A000975(n)`
-/

namespace A216271.P8888337968186294262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120893 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000975 n

end

end A216271.P8888337968186294262

namespace A216271

/-- `∑[A120893(n+1)]-A000975(n)` -/
def P8888337968186294262.Spec : Prop :=
  ∀ n, P8888337968186294262.a n = A216271 n

end A216271

/-! ## A216271.P9526231027917411466

`Δ[A006253(n)-A001045(n+1)]`
-/

namespace A216271.P9526231027917411466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006253 n - A001045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216271.P9526231027917411466

namespace A216271

/-- `Δ[A006253(n)-A001045(n+1)]` -/
def P9526231027917411466.Spec : Prop :=
  ∀ n, P9526231027917411466.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9526231027917411466.correct : P9526231027917411466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P9526231027917411466.f1, A216271.P9526231027917411466.a, A216271.P5512590866456044048.a] [A001045, A001045.P7867134490160464591.a, A006253, A006253.P17136310962896981150.a]

end A216271

/-! ## A216271.P1739607081476661048

`Δ[A001835(n+1)]-A099780(n)`
-/

namespace A216271.P1739607081476661048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A099780 n

end

end A216271.P1739607081476661048

namespace A216271

/-- `Δ[A001835(n+1)]-A099780(n)` -/
def P1739607081476661048.Spec : Prop :=
  ∀ n, P1739607081476661048.a n = A216271 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1739607081476661048.correct : P1739607081476661048.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P1739607081476661048.f1, A216271.P1739607081476661048.a, A216271.P5512590866456044048.a, A001835, A001835.P17952656133348368422.a, A099780, A099780.P3300022809467527779.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216271

/-! ## A216271.P3474678726068403452

`Δ[A006253(n)]-2*A001045(n)`
-/

namespace A216271.P3474678726068403452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006253 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A001045 n

end

end A216271.P3474678726068403452

namespace A216271

/-- `Δ[A006253(n)]-2*A001045(n)` -/
def P3474678726068403452.Spec : Prop :=
  ∀ n, P3474678726068403452.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3474678726068403452.correct : P3474678726068403452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P3474678726068403452.f1, A216271.P3474678726068403452.a, A216271.P5512590866456044048.a] [A001045, A001045.P7867134490160464591.a, A006253, A006253.P17136310962896981150.a]

end A216271

/-! ## A216271.P2991148338813724972

`Δ[A006253(n)-2*A005578(n)]`
-/

namespace A216271.P2991148338813724972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006253 n - 2 * A005578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A216271.P2991148338813724972

namespace A216271

/-- `Δ[A006253(n)-2*A005578(n)]` -/
def P2991148338813724972.Spec : Prop :=
  ∀ n, P2991148338813724972.a n = A216271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2991148338813724972.correct : P2991148338813724972.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216271] [A216271.P2991148338813724972.f1, A216271.P2991148338813724972.a, A216271.P5512590866456044048.a] [A005578, A005578.P2291364383458398663.a, A006253, A006253.P17136310962896981150.a]

end A216271

/-! ## A216271.P12987641681165958808

`A001075(n+1)-A123020(n+1)`
-/

namespace A216271.P12987641681165958808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 (n + 1) - A123020 (n + 1)

end

end A216271.P12987641681165958808

namespace A216271

/-- `A001075(n+1)-A123020(n+1)` -/
def P12987641681165958808.Spec : Prop :=
  ∀ n, P12987641681165958808.a n = A216271 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12987641681165958808.correct : P12987641681165958808.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A216271, Nat.add_sub_cancel, A216271.P12987641681165958808.a, A216271.P5512590866456044048.a, A001075, A001075.P11337327749206570882.a, A123020, A123020.P93184283964784805.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -5, 5] [1, -6, 9, -2] [1] [1, -6, 9, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A216271

/-!
# A216273: Triangle generated by Sum_{n>=1, k=1..n} T(n,k)*x^n*y^k/n = log(1 + Sum_{n>=1} y*x^(n^2)), where coefficients are read by rows.

The programs for A216273, there is no canonical definition to state claims against.
-/

/-! ## A216273.P12262727148517259931

`A158285(n)%A091387(A198261(n))`
-/

namespace A216273.P12262727148517259931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158285 n) (A091387 (A198261 n).toNat)

end

end A216273.P12262727148517259931

/-!
# A216274: Square array A(n,k) = maximal number of regions into which k-space can be divided by n hyperplanes (k >= 1, n >= 0), read by antidiagonals.

The programs for A216274, the canonical program `A216274.P16706916182645282524` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216274 has offset 0).

The definition of A216274 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216274.P1037822553449339966

`T(n-1,k-1)+round(sqrt(T(n-2,k-1)²+1))` with `a(0)=1`
-/

namespace A216274.P1037822553449339966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.roundAway (Real.sqrt (SequenceMachineLib.triUp2Left a n ^ 2 + 1 : ℝ))

end

end A216274.P1037822553449339966

namespace A216274

/-- `T(n-1,k-1)+round(sqrt(T(n-2,k-1)²+1))` -/
def P1037822553449339966.Spec : Prop :=
  ∀ n, P1037822553449339966.a n = A216274 n

end A216274

/-! ## A216274.P16706916182645282524

`A054124(n)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A216274

/-- `A054124(n)+T(n-1,k-1)` -/
def P16706916182645282524.Spec : Prop :=
  ∀ n, P16706916182645282524.a n = A216274 n

theorem P16706916182645282524.correct : P16706916182645282524.Spec := by
  intro n
  simp only [A216274]

end A216274

/-! ## A216274.P6744837097382323583

`A059214(1+n)/2`
-/

namespace A216274.P6744837097382323583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059214 (1 + n) : ℚ) / 2

end

end A216274.P6744837097382323583

namespace A216274

/-- `A059214(1+n)/2` -/
def P6744837097382323583.Spec : Prop :=
  ∀ n, P6744837097382323583.a n = (A216274 n : ℚ)

end A216274

/-! ## A216274.P7756623053084936735

`A103451(n)+T(n-1,k-1)+T(n-2,k-1)` with `a(0)=1`
-/

namespace A216274.P7756623053084936735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A103451 n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n)

end

end A216274.P7756623053084936735

namespace A216274

/-- `A103451(n)+T(n-1,k-1)+T(n-2,k-1)` -/
def P7756623053084936735.Spec : Prop :=
  ∀ n, P7756623053084936735.a n = A216274 n

end A216274

/-! ## A216274.P143657124519645977

`A004070(comp[∑[1+n]])`
-/

namespace A216274.P143657124519645977
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004070 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A216274.P143657124519645977

namespace A216274

/-- `A004070(comp[∑[1+n]])` -/
def P143657124519645977.Spec : Prop :=
  ∀ n, P143657124519645977.a n = A216274 n

end A216274

/-! ## A216274.P1913285766442540595

`ceil(A131248(comp[∑[n+1]])/2)`
-/

namespace A216274.P1913285766442540595
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A131248 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℚ) / 2⌉

end

end A216274.P1913285766442540595

namespace A216274

/-- `ceil(A131248(comp[∑[n+1]])/2)` -/
def P1913285766442540595.Spec : Prop :=
  ∀ n, P1913285766442540595.a n = A216274 n

end A216274

/-! ## A216274.P5059796300483019682

`A059250(comp[∑[n]]+1)/2`
-/

namespace A216274.P5059796300483019682
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059250 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1) : ℚ) / 2

end

end A216274.P5059796300483019682

namespace A216274

/-- `A059250(comp[∑[n]]+1)/2` -/
def P5059796300483019682.Spec : Prop :=
  ∀ n, P5059796300483019682.a n = (A216274 n : ℚ)

end A216274

/-! ## A216274.P17358759481405613429

`A054124(eq[0, A059778(n)])`
-/

namespace A216274.P17358759481405613429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059778 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A216274.P17358759481405613429

namespace A216274

/-- `A054124(eq[0, A059778(n)])` -/
def P17358759481405613429.Spec : Prop :=
  ∀ n, P17358759481405613429.a n = A216274 n

end A216274

/-! ## A216274.P5365306110432343957

`A054123((n-comp[∑[n]])²-n)`
-/

namespace A216274.P5365306110432343957
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 (((n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)) ^ 2 - (n : ℤ)).toNat

end

end A216274.P5365306110432343957

namespace A216274

/-- `A054123((n-comp[∑[n]])²-n)` -/
def P5365306110432343957.Spec : Prop :=
  ∀ n, P5365306110432343957.a n = A216274 n

end A216274

/-! ## A216274.P17776944396552182779

`A028310(T(n-2,k-1))+T(n-1,k-1)` with `a(0)=1`
-/

namespace A216274.P17776944396552182779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A028310 (SequenceMachineLib.triUp2Left a n).toNat + SequenceMachineLib.triUpLeft a n

end

end A216274.P17776944396552182779

namespace A216274

/-- `A028310(T(n-2,k-1))+T(n-1,k-1)` -/
def P17776944396552182779.Spec : Prop :=
  ∀ n, P17776944396552182779.a n = A216274 n

end A216274

/-! ## A216274.P1698666151687884104

`A001281(A059214(n+1))`
-/

namespace A216274.P1698666151687884104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A059214 (n + 1)).toNat

end

end A216274.P1698666151687884104

namespace A216274

/-- `A001281(A059214(n+1))` -/
def P1698666151687884104.Spec : Prop :=
  ∀ n, P1698666151687884104.a n = A216274 n

end A216274

/-!
# A216275: Fibonacci + Goldbach: a(1)=6, a(2)=8 and for n>=3, a(n)=g(a(n-1)) + g(a(n-2)), where for m>=3, g(2*m) is the maximal prime p < 2*m such that 2*m - p is prime.

The programs for A216275, there is no canonical definition to state claims against.
-/

/-! ## A216275.P15969845910142546701

`A227147(3^n)+5`
-/

namespace A216275.P15969845910142546701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227147 (3 ^ n) + 5

end

end A216275.P15969845910142546701

/-! ## A216275.P10263702583163191559

`or(1, A171826(n+1))+5`
-/

namespace A216275.P10263702583163191559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A171826 (n + 1)) + 5

end

end A216275.P10263702583163191559

/-! ## A216275.P11745600388468947465

`A196252(2*A157725(n))`
-/

namespace A216275.P11745600388468947465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196252 (2 * A157725 n).toNat

end

end A216275.P11745600388468947465

/-! ## A216275.P4065063453998403943

`A372792(2^A240079(n))`
-/

namespace A216275.P4065063453998403943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372792 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A240079 n : ℤ))).toNat

end

end A216275.P4065063453998403943

/-!
# A216277: Primes which cannot be written as x^2 + 5*y^2, where x >= 0, y >= 0.

The programs for A216277, the canonical program `A216277.P7008262675739024356` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216277 has offset 1).

The definition of A216277 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216277.P7008262675739024356

`∪[p?[4*n-1], p?[a(n-2)+5]]` with `a(0)=2, a(1)=3`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216277

/-- `∪[p?[4*n-1], p?[a(n-2)+5]]` -/
def P7008262675739024356.Spec : Prop :=
  ∀ n, (P7008262675739024356.a n : ℤ) = A216277 (n + 1)

theorem P7008262675739024356.correct : P7008262675739024356.Spec := by
  intro n
  simp only [A216277, Nat.add_sub_cancel]

end A216277

/-! ## A216277.P1620494025977103030

`∪[A002145(n+1), A003631(n+1)]`
-/

namespace A216277.P1620494025977103030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P1620494025977103030

namespace A216277

/-- `∪[A002145(n+1), A003631(n+1)]` -/
def P1620494025977103030.Spec : Prop :=
  ∀ n, (P1620494025977103030.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P10662785102388727432

`∪[A003626(n+1), A003631(n+1)]`
-/

namespace A216277.P10662785102388727432
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P10662785102388727432

namespace A216277

/-- `∪[A003626(n+1), A003631(n+1)]` -/
def P10662785102388727432.Spec : Prop :=
  ∀ n, (P10662785102388727432.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P12478305711653260109

`∪[A003626(n+1), A045326(n+1)]`
-/

namespace A216277.P12478305711653260109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P12478305711653260109

namespace A216277

/-- `∪[A003626(n+1), A045326(n+1)]` -/
def P12478305711653260109.Spec : Prop :=
  ∀ n, (P12478305711653260109.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P7754179289701627310

`∪[A003631(n+1), A045326(n+1)]`
-/

namespace A216277.P7754179289701627310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P7754179289701627310

namespace A216277

/-- `∪[A003631(n+1), A045326(n+1)]` -/
def P7754179289701627310.Spec : Prop :=
  ∀ n, (P7754179289701627310.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P855833307203988173

`∪[A003626(n+1), A106865(n+1)]`
-/

namespace A216277.P855833307203988173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106865 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P855833307203988173

namespace A216277

/-- `∪[A003626(n+1), A106865(n+1)]` -/
def P855833307203988173.Spec : Prop :=
  ∀ n, (P855833307203988173.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P9869726888380884611

`∪[A002145(n+1), A122487(n+1)]`
-/

namespace A216277.P9869726888380884611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P9869726888380884611

namespace A216277

/-- `∪[A002145(n+1), A122487(n+1)]` -/
def P9869726888380884611.Spec : Prop :=
  ∀ n, (P9869726888380884611.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P10972139688838848995

`∪[A003631(n+1), A122869(n+1)]`
-/

namespace A216277.P10972139688838848995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P10972139688838848995

namespace A216277

/-- `∪[A003631(n+1), A122869(n+1)]` -/
def P10972139688838848995.Spec : Prop :=
  ∀ n, (P10972139688838848995.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P16203990144751374752

`∪[A045326(n+1), A097957(n+1)]`
-/

namespace A216277.P16203990144751374752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097957 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P16203990144751374752

namespace A216277

/-- `∪[A045326(n+1), A097957(n+1)]` -/
def P16203990144751374752.Spec : Prop :=
  ∀ n, (P16203990144751374752.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P4869660942279473632

`∪[A045326(n+1), A122487(n+1)]`
-/

namespace A216277.P4869660942279473632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122487 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P4869660942279473632

namespace A216277

/-- `∪[A045326(n+1), A122487(n+1)]` -/
def P4869660942279473632.Spec : Prop :=
  ∀ n, (P4869660942279473632.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P7498838144888755052

`∪[A002145(n+1), A296923(n+1)]`
-/

namespace A216277.P7498838144888755052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296923 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P7498838144888755052

namespace A216277

/-- `∪[A002145(n+1), A296923(n+1)]` -/
def P7498838144888755052.Spec : Prop :=
  ∀ n, (P7498838144888755052.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P5974441210391408348

`∪[A003631(n+1), A296923(n+1)]`
-/

namespace A216277.P5974441210391408348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003631 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296923 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P5974441210391408348

namespace A216277

/-- `∪[A003631(n+1), A296923(n+1)]` -/
def P5974441210391408348.Spec : Prop :=
  ∀ n, (P5974441210391408348.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P6685535983407324776

`∪[A045326(n+1), A296923(n+1)]`
-/

namespace A216277.P6685535983407324776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296923 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P6685535983407324776

namespace A216277

/-- `∪[A045326(n+1), A296923(n+1)]` -/
def P6685535983407324776.Spec : Prop :=
  ∀ n, (P6685535983407324776.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P14003179998818151531

`∪[A097957(n+1), A296923(n+1)]`
-/

namespace A216277.P14003179998818151531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097957 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296923 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P14003179998818151531

namespace A216277

/-- `∪[A097957(n+1), A296923(n+1)]` -/
def P14003179998818151531.Spec : Prop :=
  ∀ n, (P14003179998818151531.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P2390560337516569221

`A216286(floor(3/acot(n))-comp[2*n+3])`
-/

namespace A216277.P2390560337516569221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (⌊3 / SequenceMachineLib.acot (n : ℝ)⌋ - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)).toNat

end

end A216277.P2390560337516569221

namespace A216277

/-- `A216286(floor(3/acot(n))-comp[2*n+3])` -/
def P2390560337516569221.Spec : Prop :=
  ∀ n, P2390560337516569221.a n = A216277 (n + 1)

end A216277

/-! ## A216277.P12944623723602763357

`∩[A045319(n+1), A216286(n+1)]`
-/

namespace A216277.P12944623723602763357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P12944623723602763357

namespace A216277

/-- `∩[A045319(n+1), A216286(n+1)]` -/
def P12944623723602763357.Spec : Prop :=
  ∀ n, (P12944623723602763357.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P11059781201234198171

`filter[A216286(n+1), A358847(#)]`
-/

namespace A216277.P11059781201234198171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358847 (f1 j).toNat = 1) n)

end

end A216277.P11059781201234198171

namespace A216277

/-- `filter[A216286(n+1), A358847(#)]` -/
def P11059781201234198171.Spec : Prop :=
  ∀ n, P11059781201234198171.a n = A216277 (n + 1)

end A216277

/-! ## A216277.P11606843965124597392

`∩[A086391(n+1), A216286(n+1)]`
-/

namespace A216277.P11606843965124597392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086391 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P11606843965124597392

namespace A216277

/-- `∩[A086391(n+1), A216286(n+1)]` -/
def P11606843965124597392.Spec : Prop :=
  ∀ n, (P11606843965124597392.a n : ℤ) = A216277 (n + 1)

end A216277

/-! ## A216277.P3656004390808748831

`filter[A216286(n+1), A011558(#)]`
-/

namespace A216277.P3656004390808748831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A216277.P3656004390808748831

namespace A216277

/-- `filter[A216286(n+1), A011558(#)]` -/
def P3656004390808748831.Spec : Prop :=
  ∀ n, P3656004390808748831.a n = A216277 (n + 1)

end A216277

/-! ## A216277.P150978048865207166

`∩[A216286(n+1), A279071(n+1)]`
-/

namespace A216277.P150978048865207166
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216286 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279071 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216277.P150978048865207166

namespace A216277

/-- `∩[A216286(n+1), A279071(n+1)]` -/
def P150978048865207166.Spec : Prop :=
  ∀ n, (P150978048865207166.a n : ℤ) = A216277 (n + 1)

end A216277

/-!
# A216278: Number of solutions to the equation x^2 + 2*y^2 = n with x and y > 0.

The programs for A216278, the canonical program `A216278.P3476082976460821022` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216278 has offset 0).

The definition of A216278 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216278.P9150874877510535622

`floor(A033715(n)/4)`
-/

namespace A216278.P9150874877510535622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A033715 n : ℚ) / 4⌋

end

end A216278.P9150874877510535622

namespace A216278

/-- `floor(A033715(n)/4)` -/
def P9150874877510535622.Spec : Prop :=
  ∀ n, P9150874877510535622.a n = A216278 n

end A216278

/-! ## A216278.P7519490886417937603

`floor(abs(A082564(n))/4)`
-/

namespace A216278.P7519490886417937603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(|A082564 n| : ℚ) / 4⌋

end

end A216278.P7519490886417937603

namespace A216278

/-- `floor(abs(A082564(n))/4)` -/
def P7519490886417937603.Spec : Prop :=
  ∀ n, P7519490886417937603.a n = A216278 n

end A216278

/-! ## A216278.P4232016073588255600

`floor(A002325(abs(n-1)+1)/2)`
-/

namespace A216278.P4232016073588255600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A002325 (|(n : ℤ) - 1| + 1).toNat : ℚ) / 2⌋

end

end A216278.P4232016073588255600

namespace A216278

/-- `floor(A002325(abs(n-1)+1)/2)` -/
def P4232016073588255600.Spec : Prop :=
  ∀ n, P4232016073588255600.a n = A216278 n

end A216278

/-! ## A216278.P3476082976460821022

`A002265(A033715(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A216278

/-- `A002265(A033715(n))` -/
def P3476082976460821022.Spec : Prop :=
  ∀ n, P3476082976460821022.a n = A216278 n

theorem P3476082976460821022.correct : P3476082976460821022.Spec := by
  intro n
  simp only [A216278]

end A216278

/-! ## A216278.P17805974751529366959

`A025427(n)-A025442(n)`
-/

namespace A216278.P17805974751529366959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025427 n - A025442 n

end

end A216278.P17805974751529366959

namespace A216278

/-- `A025427(n)-A025442(n)` -/
def P17805974751529366959.Spec : Prop :=
  ∀ n, P17805974751529366959.a n = A216278 n

end A216278

/-! ## A216278.P588083568817336599

`A122461(A033715(n))/A040000(n)`
-/

namespace A216278.P588083568817336599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122461 (A033715 n).toNat : ℚ) / (A040000 n : ℚ)

end

end A216278.P588083568817336599

namespace A216278

/-- `A122461(A033715(n))/A040000(n)` -/
def P588083568817336599.Spec : Prop :=
  ∀ n, P588083568817336599.a n = (A216278 n : ℚ)

end A216278

/-! ## A216278.P2999976605743694171

`A399211(4*n)`
-/

namespace A216278.P2999976605743694171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399211 (4 * n)

end

end A216278.P2999976605743694171

namespace A216278

/-- `A399211(4*n)` -/
def P2999976605743694171.Spec : Prop :=
  ∀ n, P2999976605743694171.a n = A216278 n

end A216278

/-! ## A216278.P3933022641623398391

`A274576(A028572(4*n))`
-/

namespace A216278.P3933022641623398391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274576 (A028572 (4 * n)).toNat

end

end A216278.P3933022641623398391

namespace A216278

/-- `A274576(A028572(4*n))` -/
def P3933022641623398391.Spec : Prop :=
  ∀ n, P3933022641623398391.a n = A216278 n

end A216278

/-!
# A216279: Number of solutions to the equation x^2+5y^2 = n with x and y > 0.

The programs for A216279, there is no canonical definition to state claims against.
-/

/-! ## A216279.P6026147234911594849

`floor(A033718(n+1)/4)`
-/

namespace A216279.P6026147234911594849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A033718 (n + 1) : ℚ) / 4⌋

end

end A216279.P6026147234911594849

/-! ## A216279.P13478259425434497787

`A002265(A033718(1+n))`
-/

namespace A216279.P13478259425434497787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A033718 (1 + n)).toNat

end

end A216279.P13478259425434497787

/-! ## A216279.P16871925663514882884

`A004526(A033718(n+1)/2)`
-/

namespace A216279.P16871925663514882884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (SequenceMachineLib.roundAway ((A033718 (n + 1) : ℚ) / 2)).toNat

end

end A216279.P16871925663514882884

/-! ## A216279.P8126117810137236443

`floor(A028586(2*(n+1))/4)`
-/

namespace A216279.P8126117810137236443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028586 (2 * (n + 1)) : ℚ) / 4⌋

end

end A216279.P8126117810137236443

/-! ## A216279.P5090942379559695030

`A026922(A028586(2*(n+1))+1)`
-/

namespace A216279.P5090942379559695030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026922 (A028586 (2 * (n + 1)) + 1).toNat

end

end A216279.P5090942379559695030

/-! ## A216279.P14626251142023616386

`A004525(A028586(2*(n+1)))-A216283(n+1)`
-/

namespace A216279.P14626251142023616386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A028586 (2 * (n + 1))).toNat - A216283 (n + 1)

end

end A216279.P14626251142023616386

/-! ## A216279.P4721995319280743215

`A004525(A028586(2*n+2))-A110655(A028586(2*(n+1)))`
-/

namespace A216279.P4721995319280743215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A028586 (2 * n + 2)).toNat - A110655 (A028586 (2 * (n + 1))).toNat

end

end A216279.P4721995319280743215

/-!
# A216280: Number of nonnegative solutions to the equation x^4 + y^4 = n.

The programs for A216280, there is no canonical definition to state claims against.
-/

/-! ## A216280.P14352997917124328533

`Δ[fp[A004831(n+1)]]`
-/

namespace A216280.P14352997917124328533
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004831 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A216280.P14352997917124328533

/-! ## A216280.P13740255192749733526

`round(1/A002377(1+n))`
-/

namespace A216280.P13740255192749733526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A002377 (1 + n) : ℚ))

end

end A216280.P13740255192749733526

/-! ## A216280.P17311810450313767875

`char[A004831(1+n)-1]`
-/

namespace A216280.P17311810450313767875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004831 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216280.P17311810450313767875

/-! ## A216280.P93207734048444931

`floor(sqrt(sqrt(A175372(1+n))))`
-/

namespace A216280.P93207734048444931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A175372 (1 + n) : ℝ))⌋

end

end A216280.P93207734048444931

/-! ## A216280.P17496404715711849752

`A019590(A002377(n+1))`
-/

namespace A216280.P17496404715711849752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (A002377 (n + 1)).toNat

end

end A216280.P17496404715711849752

/-! ## A216280.P3179240732909747094

`A000007(A351341(n+1))`
-/

namespace A216280.P3179240732909747094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A351341 (n + 1)).toNat

end

end A216280.P3179240732909747094

/-! ## A216280.P14918729170741112812

`A000045(C(2, A002377(n+1)))`
-/

namespace A216280.P14918729170741112812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (A002377 (n + 1)).toNat)

end

end A216280.P14918729170741112812

/-! ## A216280.P17113527047379709234

`A299195(round(sqrt(A002377(n+1))))`
-/

namespace A216280.P17113527047379709234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299195 (SequenceMachineLib.roundAway (Real.sqrt (A002377 (n + 1) : ℝ))).toNat

end

end A216280.P17113527047379709234

/-! ## A216280.P17541632964867910188

`1-A157928(A002377(n+1)-1)`
-/

namespace A216280.P17541632964867910188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A157928 (A002377 (n + 1) - 1).toNat

end

end A216280.P17541632964867910188

/-! ## A216280.P4935834632481838530

`and(1, A016116(A002377(n+1)-1))`
-/

namespace A216280.P4935834632481838530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A016116 (A002377 (n + 1) - 1).toNat)

end

end A216280.P4935834632481838530

/-! ## A216280.P14717987207763751474

`char[eq[0, A000332(A002377(n+1)+1)]]`
-/

namespace A216280.P14717987207763751474
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (A002377 (n + 1) + 1).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A216280.P14717987207763751474

/-! ## A216280.P3049456526673835250

`and(1, A000005(A002061(A002377(n+1)-1)))`
-/

namespace A216280.P3049456526673835250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000005 (A002061 (A002377 (n + 1) - 1).toNat).toNat)

end

end A216280.P3049456526673835250

/-! ## A216280.P8579232384994592330

`A216284(n+1)+Δ[A255270(n)]`
-/

namespace A216280.P8579232384994592330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216284 (n + 1) + (f1 (n + 1) - f1 n)

end

end A216280.P8579232384994592330

/-! ## A216280.P5332394662464513791

`A216284(n+1)+A255270(n+1)-A255270(n)`
-/

namespace A216280.P5332394662464513791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216284 (n + 1) + (A255270 (n + 1) - A255270 n)

end

end A216280.P5332394662464513791

/-! ## A216280.P16106620562677967896

`A123895(Δ[A175373(n)])`
-/

namespace A216280.P16106620562677967896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123895 (f1 (n + 1) - f1 n).toNat

end

end A216280.P16106620562677967896

/-! ## A216280.P17548561446782421205

`char[fp[A175373(n+1)]]`
-/

namespace A216280.P17548561446782421205
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175373 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A216280.P17548561446782421205

/-! ## A216280.P8876029322585848850

`char[A023443(∑{digits}[n, #²²])]`
-/

namespace A216280.P8876029322585848850
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => (x ^ 2) ^ 2).sum

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216280.P8876029322585848850

/-! ## A216280.P1817358692133326765

`A010057(n*A351341(n+1))`
-/

namespace A216280.P1817358692133326765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010057 ((n : ℤ) * A351341 (n + 1)).toNat

end

end A216280.P1817358692133326765

/-!
# A216282: Number of nonnegative solutions to the equation x^2 + 2*y^2 = n.

The programs for A216282, the canonical program `A216282.P5463168406655024554` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216282 has offset 1).

The definition of A216282 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216282.P2213627735213751352

`ceil(A002325(1+n)/2)`
-/

namespace A216282.P2213627735213751352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A002325 (1 + n) : ℚ) / 2⌉

end

end A216282.P2213627735213751352

namespace A216282

/-- `ceil(A002325(1+n)/2)` -/
def P2213627735213751352.Spec : Prop :=
  ∀ n, P2213627735213751352.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P1150756821003221017

`round(A002325(n+1)/2)`
-/

namespace A216282.P1150756821003221017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A002325 (n + 1) : ℚ) / 2)

end

end A216282.P1150756821003221017

namespace A216282

/-- `round(A002325(n+1)/2)` -/
def P1150756821003221017.Spec : Prop :=
  ∀ n, P1150756821003221017.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P2822945614524917680

`ceil(A033715(1+n)/4)`
-/

namespace A216282.P2822945614524917680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A033715 (1 + n) : ℚ) / 4⌉

end

end A216282.P2822945614524917680

namespace A216282

/-- `ceil(A033715(1+n)/4)` -/
def P2822945614524917680.Spec : Prop :=
  ∀ n, P2822945614524917680.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P9526839010755589960

`A110654(A002325(n+1))`
-/

namespace A216282.P9526839010755589960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A002325 (n + 1)).toNat

end

end A216282.P9526839010755589960

namespace A216282

/-- `A110654(A002325(n+1))` -/
def P9526839010755589960.Spec : Prop :=
  ∀ n, P9526839010755589960.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P17468743483283486378

`A110655(A033715(n+1))`
-/

namespace A216282.P17468743483283486378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A033715 (n + 1)).toNat

end

end A216282.P17468743483283486378

namespace A216282

/-- `A110655(A033715(n+1))` -/
def P17468743483283486378.Spec : Prop :=
  ∀ n, P17468743483283486378.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P15440617093121101791

`A004526(A002325(n+1)+1)`
-/

namespace A216282.P15440617093121101791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A002325 (n + 1) + 1).toNat

end

end A216282.P15440617093121101791

namespace A216282

/-- `A004526(A002325(n+1)+1)` -/
def P15440617093121101791.Spec : Prop :=
  ∀ n, P15440617093121101791.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P16583361410134527737

`A123108(A002325(n+1)+1)`
-/

namespace A216282.P16583361410134527737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A002325 (n + 1) + 1).toNat

end

end A216282.P16583361410134527737

namespace A216282

/-- `A123108(A002325(n+1)+1)` -/
def P16583361410134527737.Spec : Prop :=
  ∀ n, P16583361410134527737.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P18205629321652394783

`A002265(A033715(n+1)+2)`
-/

namespace A216282.P18205629321652394783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A033715 (n + 1) + 2).toNat

end

end A216282.P18205629321652394783

namespace A216282

/-- `A002265(A033715(n+1)+2)` -/
def P18205629321652394783.Spec : Prop :=
  ∀ n, P18205629321652394783.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P3425354577590906856

`A131508(A033715(n+1)+2)`
-/

namespace A216282.P3425354577590906856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131508 (A033715 (n + 1) + 2).toNat

end

end A216282.P3425354577590906856

namespace A216282

/-- `A131508(A033715(n+1)+2)` -/
def P3425354577590906856.Spec : Prop :=
  ∀ n, P3425354577590906856.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P14596263339743088962

`A140106(A002325(n+1)+3)`
-/

namespace A216282.P14596263339743088962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A002325 (n + 1) + 3).toNat

end

end A216282.P14596263339743088962

namespace A216282

/-- `A140106(A002325(n+1)+3)` -/
def P14596263339743088962.Spec : Prop :=
  ∀ n, P14596263339743088962.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P2396191847881596759

`A004524(or(1, A002325(n+1)+1))`
-/

namespace A216282.P2396191847881596759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (Int.lor 1 (A002325 (n + 1) + 1)).toNat

end

end A216282.P2396191847881596759

namespace A216282

/-- `A004524(or(1, A002325(n+1)+1))` -/
def P2396191847881596759.Spec : Prop :=
  ∀ n, P2396191847881596759.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P254764409520816997

`A000164(n+1)-A025436(n+1)`
-/

namespace A216282.P254764409520816997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 (n + 1) - A025436 (n + 1)

end

end A216282.P254764409520816997

namespace A216282

/-- `A000164(n+1)-A025436(n+1)` -/
def P254764409520816997.Spec : Prop :=
  ∀ n, P254764409520816997.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P5463168406655024554

`A363037(n+1)-A374061(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A216282

/-- `A363037(n+1)-A374061(n+1)` -/
def P5463168406655024554.Spec : Prop :=
  ∀ n, P5463168406655024554.a n = A216282 (n + 1)

theorem P5463168406655024554.correct : P5463168406655024554.Spec := by
  intro n
  simp only [A216282, Nat.add_sub_cancel]

end A216282

/-! ## A216282.P16949013664496468262

`round(A033715(2*(n+1))/4)`
-/

namespace A216282.P16949013664496468262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A033715 (2 * (n + 1)) : ℚ) / 4)

end

end A216282.P16949013664496468262

namespace A216282

/-- `round(A033715(2*(n+1))/4)` -/
def P16949013664496468262.Spec : Prop :=
  ∀ n, P16949013664496468262.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P3222425630896230985

`abs(floor(A133693(2*(n+1))/2))`
-/

namespace A216282.P3222425630896230985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(A133693 (2 * (n + 1)) : ℚ) / 2⌋|

end

end A216282.P3222425630896230985

namespace A216282

/-- `abs(floor(A133693(2*(n+1))/2))` -/
def P3222425630896230985.Spec : Prop :=
  ∀ n, P3222425630896230985.a n = A216282 (n + 1)

end A216282

/-! ## A216282.P2138654059169244715

`A399266(4*(n+1))`
-/

namespace A216282.P2138654059169244715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399266 (4 * (n + 1))

end

end A216282.P2138654059169244715

namespace A216282

/-- `A399266(4*(n+1))` -/
def P2138654059169244715.Spec : Prop :=
  ∀ n, P2138654059169244715.a n = A216282 (n + 1)

end A216282

/-!
# A216283: Number of nonnegative solutions to the equation x^2+5*y^2 = n.

The programs for A216283, there is no canonical definition to state claims against.
-/

/-! ## A216283.P10734478207768885532

`floor((A033718(n+1)/2+1)/2)`
-/

namespace A216283.P10734478207768885532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A033718 (n + 1) : ℚ) / 2 + 1) / 2⌋

end

end A216283.P10734478207768885532

/-! ## A216283.P4838493908254657530

`A110655(A033718(n+1))`
-/

namespace A216283.P4838493908254657530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A033718 (n + 1)).toNat

end

end A216283.P4838493908254657530

/-! ## A216283.P10140181679658795026

`A002265(A033718(1+n)+2)`
-/

namespace A216283.P10140181679658795026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A033718 (1 + n) + 2).toNat

end

end A216283.P10140181679658795026

/-! ## A216283.P14420232967474926597

`A004526(A033718(n+1)/2+1)`
-/

namespace A216283.P14420232967474926597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (SequenceMachineLib.roundAway ((A033718 (n + 1) : ℚ) / 2 + 1)).toNat

end

end A216283.P14420232967474926597

/-! ## A216283.P6201595012035851233

`(A004525(A033718(n+1)+3)-1)/2`
-/

namespace A216283.P6201595012035851233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004525 (A033718 (n + 1) + 3).toNat - 1 : ℚ) / 2

end

end A216283.P6201595012035851233

/-! ## A216283.P17147451337160880234

`A010874(A045848(n+1))`
-/

namespace A216283.P17147451337160880234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010874 (A045848 (n + 1)).toNat

end

end A216283.P17147451337160880234

/-! ## A216283.P3402468441538774419

`Δ[fp[A139546(n+1)]]`
-/

namespace A216283.P3402468441538774419
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139546 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A216283.P3402468441538774419

/-! ## A216283.P17688554840000467728

`A000700(A033718(n+1)+A000122(n²))`
-/

namespace A216283.P17688554840000467728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (A033718 (n + 1) + A000122 (n ^ 2)).toNat

end

end A216283.P17688554840000467728

/-!
# A216284: Number of solutions to the equation x^4+y^4 = n with x >= y > 0.

The programs for A216284, there is no canonical definition to state claims against.
-/

/-! ## A216284.P13902339726678013580

`char[A003336(1+n)-1]`
-/

namespace A216284.P13902339726678013580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003336 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216284.P13902339726678013580

/-! ## A216284.P17886633281579342222

`char[A344187(1+n)-1]`
-/

namespace A216284.P17886633281579342222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344187 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A216284.P17886633281579342222

/-! ## A216284.P10886403423991847469

`char[eq[2, A002377(1+n)]]`
-/

namespace A216284.P10886403423991847469
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002377 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A216284.P10886403423991847469

/-! ## A216284.P16326873734247817948

`A014053(A002377(n+1))`
-/

namespace A216284.P16326873734247817948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014053 (A002377 (n + 1)).toNat

end

end A216284.P16326873734247817948

/-! ## A216284.P5926193404029965458

`A240467(A002377(n+1)²)`
-/

namespace A216284.P5926193404029965458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240467 (A002377 (n + 1) ^ 2).toNat

end

end A216284.P5926193404029965458

/-! ## A216284.P13641034875555096977

`A002266(C(4, A002377(n+1)))`
-/

namespace A216284.P13641034875555096977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (Nat.choose 4 (A002377 (n + 1)).toNat)

end

end A216284.P13641034875555096977

/-! ## A216284.P9175395624934515938

`A049240(n+1)*A216280(n+1)`
-/

namespace A216284.P9175395624934515938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049240 (n + 1) * A216280 (n + 1)

end

end A216284.P9175395624934515938

/-! ## A216284.P6970134744407001959

`A060818(1-Δ[A216280(n+1)])-1`
-/

namespace A216284.P6970134744407001959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216280 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060818 (1 - (f1 (n + 1) - f1 n)).toNat - 1

end

end A216284.P6970134744407001959

/-! ## A216284.P3547308750552391133

`1-A216280(2-Δ[A216280(n+1)])`
-/

namespace A216284.P3547308750552391133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216280 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A216280 (2 - (f1 (n + 1) - f1 n)).toNat

end

end A216284.P3547308750552391133

/-! ## A216284.P1058814213286435741

`A216280(n+1)-A216280(A216280(n+1)+n+1)`
-/

namespace A216284.P1058814213286435741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216280 (n + 1) - A216280 (A216280 (n + 1) + (n : ℤ) + 1).toNat

end

end A216284.P1058814213286435741

/-! ## A216284.P15188146083742077236

`A216280(A175372(n+2)+n+1)`
-/

namespace A216284.P15188146083742077236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216280 (A175372 (n + 2) + (n + 1 : ℤ)).toNat

end

end A216284.P15188146083742077236

/-! ## A216284.P18090096052300851765

`A216280(n+1)+A255270(n)-A255270(n+1)`
-/

namespace A216284.P18090096052300851765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216280 (n + 1) + (A255270 n - A255270 (n + 1))

end

end A216284.P18090096052300851765

/-! ## A216284.P7228295133090752493

`(A351306(n)-A216280(n+2))*A216280(n+1)`
-/

namespace A216284.P7228295133090752493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A351306 n - A216280 (n + 2)) * A216280 (n + 1)

end

end A216284.P7228295133090752493

/-! ## A216284.P13873106119305671871

`and(A131935(n+1), A216280(n+1))`
-/

namespace A216284.P13873106119305671871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A131935 (n + 1)) (A216280 (n + 1))

end

end A216284.P13873106119305671871

/-! ## A216284.P12295178526885236204

`and(A216280(n+1), A232164(n))`
-/

namespace A216284.P12295178526885236204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A216280 (n + 1)) (A232164 n)

end

end A216284.P12295178526885236204

/-! ## A216284.P3592446884682052985

`and(A216280(n+1), A232165(n))`
-/

namespace A216284.P3592446884682052985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A216280 (n + 1)) (A232165 n)

end

end A216284.P3592446884682052985

/-! ## A216284.P17007332408336964542

`and(A216280(n+1), A232163(n))`
-/

namespace A216284.P17007332408336964542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A216280 (n + 1)) (A232163 n)

end

end A216284.P17007332408336964542

/-! ## A216284.P5374923203236617380

`and(A216280(n+1), A304298(n+1))`
-/

namespace A216284.P5374923203236617380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A216280 (n + 1)) (A304298 (n + 1))

end

end A216284.P5374923203236617380

/-! ## A216284.P8975320662221317899

`and(A041292(n), A216280(n+1))`
-/

namespace A216284.P8975320662221317899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A041292 n) (A216280 (n + 1))

end

end A216284.P8975320662221317899

/-! ## A216284.P7151313512463136827

`and(A042580(n), A216280(n+1))`
-/

namespace A216284.P7151313512463136827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A042580 n) (A216280 (n + 1))

end

end A216284.P7151313512463136827

/-!
# A216285: Primes which cannot be written as x^4+y^4.

The programs for A216285, there is no canonical definition to state claims against.
-/

/-! ## A216285.P6296345881625432578

`p?[and(n+1, A216284(n+1)-1)]`
-/

namespace A216285.P6296345881625432578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A216284 (n + 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216285.P6296345881625432578

/-! ## A216285.P16605804663309887660

`p?[(n+1)*A216280((n+1)*A216280(n+1)+1)]`
-/

namespace A216285.P16605804663309887660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A216280 ((n + 1 : ℤ) * A216280 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A216285.P16605804663309887660

/-! ## A216285.P13210630446663410044

`eq[A007920(n), A175372(n)]`
-/

namespace A216285.P13210630446663410044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P13210630446663410044

/-! ## A216285.P7958790147809182382

`eq[A068346(n), A175372(n)]`
-/

namespace A216285.P7958790147809182382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068346 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P7958790147809182382

/-! ## A216285.P8750649694646853450

`eq[A086134(n), A175372(n)]`
-/

namespace A216285.P8750649694646853450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086134 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P8750649694646853450

/-! ## A216285.P7977174192057910365

`eq[A175372(n), A277894(n)]`
-/

namespace A216285.P7977174192057910365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277894 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P7977174192057910365

/-! ## A216285.P9589404194218259250

`eq[A175372(n), A295520(n)]`
-/

namespace A216285.P9589404194218259250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295520 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P9589404194218259250

/-! ## A216285.P9846721226721037547

`eq[A175372(n), A325142(n)]`
-/

namespace A216285.P9846721226721037547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325142 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P9846721226721037547

/-! ## A216285.P8254646579195286958

`eq[A175372(n)², A051699(n)]`
-/

namespace A216285.P8254646579195286958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P8254646579195286958

/-! ## A216285.P2058241105297976508

`eq[A175372(n)², A237053(n)]`
-/

namespace A216285.P2058241105297976508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237053 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P2058241105297976508

/-! ## A216285.P3614753454439512241

`eq[A175372(n), A295335(n)]`
-/

namespace A216285.P3614753454439512241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295335 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P3614753454439512241

/-! ## A216285.P6202736025664354144

`eq[A175372(n)², A361902(n)]`
-/

namespace A216285.P6202736025664354144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361902 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P6202736025664354144

/-! ## A216285.P9183955465696102759

`eq[A175372(n)², A040081(n+1)]`
-/

namespace A216285.P9183955465696102759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040081 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P9183955465696102759

/-! ## A216285.P13333962634704383080

`eq[A175372(n), A341702(n)]`
-/

namespace A216285.P13333962634704383080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341702 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P13333962634704383080

/-! ## A216285.P3490811342292605726

`eq[A175372(n), A340732(n)]`
-/

namespace A216285.P3490811342292605726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340732 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P3490811342292605726

/-! ## A216285.P8556522906797248026

`eq[A175372(n), A386669(n)]`
-/

namespace A216285.P8556522906797248026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175372 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386669 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216285.P8556522906797248026

/-!
# A216286: Primes which cannot be written as x^2+5*y^2, where x > 0, y > 0.

The programs for A216286, the canonical program `A216286.P2790831436099536319` is in `Seq.B000.C035`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216286 has offset 1).

The definition of A216286 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216286.P2790831436099536319

`∪[p?[4*n-1], p?[a(n-2)+5]]` with `a(0)=2, a(1)=3, a(2)=5, a(3)=7, a(4)=8`

The canonical program, it is in `Seq.B000.C035`.
-/

namespace A216286

/-- `∪[p?[4*n-1], p?[a(n-2)+5]]` -/
def P2790831436099536319.Spec : Prop :=
  ∀ n, (P2790831436099536319.a n : ℤ) = A216286 (n + 1)

theorem P2790831436099536319.correct : P2790831436099536319.Spec := by
  intro n
  simp only [A216286, Nat.add_sub_cancel]

end A216286

/-! ## A216286.P328775969205683043

`∪[A057219(n), A216277(n+1)]`
-/

namespace A216286.P328775969205683043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057219 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P328775969205683043

namespace A216286

/-- `∪[A057219(n), A216277(n+1)]` -/
def P328775969205683043.Spec : Prop :=
  ∀ n, (P328775969205683043.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P4429737055081326424

`∪[A104082(n), A216277(n+1)]`
-/

namespace A216286.P4429737055081326424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104082 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P4429737055081326424

namespace A216286

/-- `∪[A104082(n), A216277(n+1)]` -/
def P4429737055081326424.Spec : Prop :=
  ∀ n, (P4429737055081326424.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P12122502306759982416

`∪[A155954(n), A216277(n+1)]`
-/

namespace A216286.P12122502306759982416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155954 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P12122502306759982416

namespace A216286

/-- `∪[A155954(n), A216277(n+1)]` -/
def P12122502306759982416.Spec : Prop :=
  ∀ n, (P12122502306759982416.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P15237545382731523063

`∪[A002145(n+1), A042993(n+1)]`
-/

namespace A216286.P15237545382731523063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P15237545382731523063

namespace A216286

/-- `∪[A002145(n+1), A042993(n+1)]` -/
def P15237545382731523063.Spec : Prop :=
  ∀ n, (P15237545382731523063.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P2234181693228498463

`∪[A003626(n+1), A042993(n+1)]`
-/

namespace A216286.P2234181693228498463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P2234181693228498463

namespace A216286

/-- `∪[A003626(n+1), A042993(n+1)]` -/
def P2234181693228498463.Spec : Prop :=
  ∀ n, (P2234181693228498463.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P3689211017587239952

`∪[A042993(n+1), A045326(n+1)]`
-/

namespace A216286.P3689211017587239952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P3689211017587239952

namespace A216286

/-- `∪[A042993(n+1), A045326(n+1)]` -/
def P3689211017587239952.Spec : Prop :=
  ∀ n, (P3689211017587239952.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P7066537345242281298

`∪[A042993(n+1), A122869(n+1)]`
-/

namespace A216286.P7066537345242281298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042993 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122869 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P7066537345242281298

namespace A216286

/-- `∪[A042993(n+1), A122869(n+1)]` -/
def P7066537345242281298.Spec : Prop :=
  ∀ n, (P7066537345242281298.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P1756390432574160724

`∪[A005385(n+1), A216277(n+1)]`
-/

namespace A216286.P1756390432574160724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P1756390432574160724

namespace A216286

/-- `∪[A005385(n+1), A216277(n+1)]` -/
def P1756390432574160724.Spec : Prop :=
  ∀ n, (P1756390432574160724.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P13945610664796915582

`∪[A020453(n+1), A216277(n+1)]`
-/

namespace A216286.P13945610664796915582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020453 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P13945610664796915582

namespace A216286

/-- `∪[A020453(n+1), A216277(n+1)]` -/
def P13945610664796915582.Spec : Prop :=
  ∀ n, (P13945610664796915582.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P18178133537145894326

`∪[A020462(n+1), A216277(n+1)]`
-/

namespace A216286.P18178133537145894326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P18178133537145894326

namespace A216286

/-- `∪[A020462(n+1), A216277(n+1)]` -/
def P18178133537145894326.Spec : Prop :=
  ∀ n, (P18178133537145894326.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P3455546156987470605

`∪[A023275(n+1), A216277(n+1)]`
-/

namespace A216286.P3455546156987470605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023275 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P3455546156987470605

namespace A216286

/-- `∪[A023275(n+1), A216277(n+1)]` -/
def P3455546156987470605.Spec : Prop :=
  ∀ n, (P3455546156987470605.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P5420564528785443125

`∪[A045336(n+1), A216277(n+1)]`
-/

namespace A216286.P5420564528785443125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045336 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P5420564528785443125

namespace A216286

/-- `∪[A045336(n+1), A216277(n+1)]` -/
def P5420564528785443125.Spec : Prop :=
  ∀ n, (P5420564528785443125.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P14536363273526380254

`∪[A045414(n+1), A216277(n+1)]`
-/

namespace A216286.P14536363273526380254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045414 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P14536363273526380254

namespace A216286

/-- `∪[A045414(n+1), A216277(n+1)]` -/
def P14536363273526380254.Spec : Prop :=
  ∀ n, (P14536363273526380254.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P7824049161804305640

`∪[A048399(n+1), A216277(n+1)]`
-/

namespace A216286.P7824049161804305640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048399 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216277 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216286.P7824049161804305640

namespace A216286

/-- `∪[A048399(n+1), A216277(n+1)]` -/
def P7824049161804305640.Spec : Prop :=
  ∀ n, (P7824049161804305640.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P16389600273464727401

`eq[A007920(n), A023921(n)]`
-/

namespace A216286.P16389600273464727401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023921 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216286.P16389600273464727401

namespace A216286

/-- `eq[A007920(n), A023921(n)]` -/
def P16389600273464727401.Spec : Prop :=
  ∀ n, (P16389600273464727401.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P7551457161122690910

`eq[A023921(n), A051699(n)]`
-/

namespace A216286.P7551457161122690910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023921 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216286.P7551457161122690910

namespace A216286

/-- `eq[A023921(n), A051699(n)]` -/
def P7551457161122690910.Spec : Prop :=
  ∀ n, (P7551457161122690910.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P9431071506771684082

`eq[A023921(n), A237053(n)]`
-/

namespace A216286.P9431071506771684082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023921 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237053 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216286.P9431071506771684082

namespace A216286

/-- `eq[A023921(n), A237053(n)]` -/
def P9431071506771684082.Spec : Prop :=
  ∀ n, (P9431071506771684082.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P16733795127028311650

`eq[A023921(n), A295335(n)]`
-/

namespace A216286.P16733795127028311650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023921 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295335 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216286.P16733795127028311650

namespace A216286

/-- `eq[A023921(n), A295335(n)]` -/
def P16733795127028311650.Spec : Prop :=
  ∀ n, (P16733795127028311650.a n : ℤ) = A216286 (n + 1)

end A216286

/-! ## A216286.P14338666937537061158

`eq[A023921(n), A295520(n)]`
-/

namespace A216286.P14338666937537061158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023921 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295520 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216286.P14338666937537061158

namespace A216286

/-- `eq[A023921(n), A295520(n)]` -/
def P14338666937537061158.Spec : Prop :=
  ∀ n, (P14338666937537061158.a n : ℤ) = A216286 (n + 1)

end A216286

/-!
# A216287: Decades whose prime pattern repeat in the next decade.

The programs for A216287, there is no canonical definition to state claims against.
-/

/-! ## A216287.P15923163073379910590

`A219999(n+1)-1`
-/

namespace A216287.P15923163073379910590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219999 (n + 1) - 1

end

end A216287.P15923163073379910590

/-! ## A216287.P13603650068528506576

`∪[A216288(1+n), A216329(n+1)]`
-/

namespace A216287.P13603650068528506576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216288 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216287.P13603650068528506576

/-! ## A216287.P16369518664886885876

`∪[A216288(n+1), A219997(n+1)-1]`
-/

namespace A216287.P16369518664886885876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216288 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219997 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A216287.P16369518664886885876

/-! ## A216287.P6838697589229934226

`∪[A219997(1+n), A219998(n+1)]-1`
-/

namespace A216287.P6838697589229934226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219997 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219998 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A216287.P6838697589229934226

/-! ## A216287.P7716539095370217006

`A023443(A219999(n+1))`
-/

namespace A216287.P7716539095370217006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A219999 (n + 1)).toNat

end

end A216287.P7716539095370217006

/-! ## A216287.P8873902211388263634

`A199969(A219999(n+1)%A033255(n+1))`
-/

namespace A216287.P8873902211388263634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199969 (Int.tmod (A219999 (n + 1)) (A033255 (n + 1))).toNat

end

end A216287.P8873902211388263634

/-!
# A216288: Prime-free decades such that the next decade is also prime-free.

The programs for A216288, there is no canonical definition to state claims against.
-/

/-! ## A216288.P3493158198880890612

`A219998(n+1)-1`
-/

namespace A216288.P3493158198880890612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219998 (n + 1) - 1

end

end A216288.P3493158198880890612

/-! ## A216288.P3202297694434938000

`∩[A032352(n+1), A216287(n+1)]`
-/

namespace A216288.P3202297694434938000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032352 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216287 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216288.P3202297694434938000

/-! ## A216288.P7887568727222863630

`∩[A032352(n+1), A219999(n+1)-1]`
-/

namespace A216288.P7887568727222863630
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032352 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219999 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216288.P7887568727222863630

/-! ## A216288.P3023365061528191724

`∩[A032352(n+2)-1, A032352(n+2)]`
-/

namespace A216288.P3023365061528191724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032352 (n + 2) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032352 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216288.P3023365061528191724

/-! ## A216288.P17481319654615757048

`A032352(eq[1, A032352(n+2)-A032352(n+1)]+1)`
-/

namespace A216288.P17481319654615757048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032352 (n + 2) - A032352 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032352 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A216288.P17481319654615757048

/-! ## A216288.P9006683445910461354

`A023443(A219998(n+1))`
-/

namespace A216288.P9006683445910461354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A219998 (n + 1)).toNat

end

end A216288.P9006683445910461354

/-! ## A216288.P11739561925844310005

`eq[A038800(n), A232129(n+1)]`
-/

namespace A216288.P11739561925844310005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232129 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216288.P11739561925844310005

/-! ## A216288.P4697818911807928035

`eq[A179816(n+1), A179816(n)]`
-/

namespace A216288.P4697818911807928035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216288.P4697818911807928035

/-!
# A216290: Values of k such that 100k+1, 100k+3, 100k+7, 100k+9, 100k+13, 100k+27 are consecutive primes.

The programs for A216290, there is no canonical definition to state claims against.
-/

/-! ## A216290.P17765926585386672761

`A216291(lt[A102388(n+1), A195151(2*(n+2))])`
-/

namespace A216290.P17765926585386672761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102388 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195151 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216291 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A216290.P17765926585386672761

/-!
# A216292: Values of k such that there is exactly one prime between 10k and 10k + 9.

The programs for A216292, the canonical program `A216292.P8549922877224519400` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216292 has offset 1).

The definition of A216292 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A078494, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A216292.P8549922877224519400

`floor(A078494(n+1)/10)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A216292

/-- `floor(A078494(n+1)/10)` -/
def P8549922877224519400.Spec : Prop :=
  ∀ n, P8549922877224519400.a n = A216292 (n + 1)

theorem P8549922877224519400.correct : P8549922877224519400.Spec := by
  intro n
  simp only [A216292, Nat.add_sub_cancel]

end A216292

/-! ## A216292.P14449385868457857568

`A078493(n)/10`
-/

namespace A216292.P14449385868457857568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078493 n : ℚ) / 10

end

end A216292.P14449385868457857568

namespace A216292

/-- `A078493(n)/10` -/
def P14449385868457857568.Spec : Prop :=
  ∀ n, P14449385868457857568.a n = (A216292 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14449385868457857568.correct : P14449385868457857568.Spec := by
  intro n
  simp only [A216292, Nat.add_sub_cancel, A216292.P14449385868457857568.a, A216292.P8549922877224519400.a, A078493, A078493.P1150517547966891059.a, A078494, A078494.P14448011269337969638.f1, A078494.P14448011269337969638.f2, A078494.P14448011269337969638.a, A038800, A038800.P14492955848077110763.f1, A038800.P14492955848077110763.a, A218255, A218255.P890284629792750492.a, A004273, A004273.P9524693812682207658.a, A099801, A099801.P5122847261811021280.a, A151800, A151800.P4570031678714564115.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A007918, A007918.P9623913995348804173.f2, A007918.P9623913995348804173.f1, A007918.P9623913995348804173.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A216292

/-! ## A216292.P752059223036173973

`eq[1, A038800(n)]`
-/

namespace A216292.P752059223036173973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P752059223036173973

namespace A216292

/-- `eq[1, A038800(n)]` -/
def P752059223036173973.Spec : Prop :=
  ∀ n, (P752059223036173973.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P12450340998796137471

`eq[1, A122072(n+1)/A218255(n)]`
-/

namespace A216292.P12450340998796137471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122072 (n + 1) : ℚ) / (A218255 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A216292.P12450340998796137471

namespace A216292

/-- `eq[1, A122072(n+1)/A218255(n)]` -/
def P12450340998796137471.Spec : Prop :=
  ∀ n, (P12450340998796137471.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P18430287027594546928

`lt[((A038800(n)-1)*A022342(n+1))², n]`
-/

namespace A216292.P18430287027594546928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((A038800 n - 1) * A022342 (n + 1)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216292.P18430287027594546928

namespace A216292

/-- `lt[((A038800(n)-1)*A022342(n+1))², n]` -/
def P18430287027594546928.Spec : Prop :=
  ∀ n, (P18430287027594546928.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P13236194673615677500

`eq[1, A192977(A065039(n))]`
-/

namespace A216292.P13236194673615677500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192977 (A065039 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P13236194673615677500

namespace A216292

/-- `eq[1, A192977(A065039(n))]` -/
def P13236194673615677500.Spec : Prop :=
  ∀ n, (P13236194673615677500.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P2867788358331506617

`eq[1, Δ[A000720(A008706(2*n))]]`
-/

namespace A216292.P2867788358331506617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A008706 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P2867788358331506617

namespace A216292

/-- `eq[1, Δ[A000720(A008706(2*n))]]` -/
def P2867788358331506617.Spec : Prop :=
  ∀ n, (P2867788358331506617.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P8579291497285125297

`eq[1, A209252(10*n)]`
-/

namespace A216292.P8579291497285125297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209252 (10 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P8579291497285125297

namespace A216292

/-- `eq[1, A209252(10*n)]` -/
def P8579291497285125297.Spec : Prop :=
  ∀ n, (P8579291497285125297.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P5790426247790474770

`eq[1, A048853(4+10*n)]`
-/

namespace A216292.P5790426247790474770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048853 (4 + 10 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P5790426247790474770

namespace A216292

/-- `eq[1, A048853(4+10*n)]` -/
def P5790426247790474770.Spec : Prop :=
  ∀ n, (P5790426247790474770.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P2879508672337132891

`A059995(A078493(n))`
-/

namespace A216292.P2879508672337132891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A078493 n).toNat

end

end A216292.P2879508672337132891

namespace A216292

/-- `A059995(A078493(n))` -/
def P2879508672337132891.Spec : Prop :=
  ∀ n, P2879508672337132891.a n = A216292 (n + 1)

end A216292

/-! ## A216292.P6948383122300824182

`eq[1, A000120(A105052(n))]`
-/

namespace A216292.P6948383122300824182
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A105052 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P6948383122300824182

namespace A216292

/-- `eq[1, A000120(A105052(n))]` -/
def P6948383122300824182.Spec : Prop :=
  ∀ n, (P6948383122300824182.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P5510839667024081329

`eq[1, A008687(A105052(n)²)]`
-/

namespace A216292.P5510839667024081329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008687 (A105052 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P5510839667024081329

namespace A216292

/-- `eq[1, A008687(A105052(n)²)]` -/
def P5510839667024081329.Spec : Prop :=
  ∀ n, (P5510839667024081329.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P14424312372856849332

`lt[A347523(A105052(n)²), 1]`
-/

namespace A216292.P14424312372856849332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 (A105052 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216292.P14424312372856849332

namespace A216292

/-- `lt[A347523(A105052(n)²), 1]` -/
def P14424312372856849332.Spec : Prop :=
  ∀ n, (P14424312372856849332.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P7491463606829718863

`eq[1, A008687(2*A105052(n))]`
-/

namespace A216292.P7491463606829718863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008687 (2 * A105052 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216292.P7491463606829718863

namespace A216292

/-- `eq[1, A008687(2*A105052(n))]` -/
def P7491463606829718863.Spec : Prop :=
  ∀ n, (P7491463606829718863.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P16401377567135456179

`lt[A347523(2*A105052(n)), 1]`
-/

namespace A216292.P16401377567135456179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 (2 * A105052 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216292.P16401377567135456179

namespace A216292

/-- `lt[A347523(2*A105052(n)), 1]` -/
def P16401377567135456179.Spec : Prop :=
  ∀ n, (P16401377567135456179.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P16090178892796008992

`lt[A209229(n), A209229(A105052(n))]`
-/

namespace A216292.P16090178892796008992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (A105052 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216292.P16090178892796008992

namespace A216292

/-- `lt[A209229(n), A209229(A105052(n))]` -/
def P16090178892796008992.Spec : Prop :=
  ∀ n, (P16090178892796008992.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P538091813800091842

`lt[A347523(A105052(n)), A347523(n)]`
-/

namespace A216292.P538091813800091842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 (A105052 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216292.P538091813800091842

namespace A216292

/-- `lt[A347523(A105052(n)), A347523(n)]` -/
def P538091813800091842.Spec : Prop :=
  ∀ n, (P538091813800091842.a n : ℤ) = A216292 (n + 1)

end A216292

/-! ## A216292.P2694836546440025411

`eq[A122072(n+1), A256481(n)]`
-/

namespace A216292.P2694836546440025411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122072 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256481 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216292.P2694836546440025411

namespace A216292

/-- `eq[A122072(n+1), A256481(n)]` -/
def P2694836546440025411.Spec : Prop :=
  ∀ n, (P2694836546440025411.a n : ℤ) = A216292 (n + 1)

end A216292

/-!
# A216293: Values of k such that there are exactly two primes between 10k and 10k + 9.

The programs for A216293, there is no canonical definition to state claims against.
-/

/-! ## A216293.P15307663401281926923

`A078499(n+1)/10`
-/

namespace A216293.P15307663401281926923
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078499 (n + 1) : ℚ) / 10

end

end A216293.P15307663401281926923

/-! ## A216293.P114130610511314002

`eq[2, A038800(n)]`
-/

namespace A216293.P114130610511314002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216293.P114130610511314002

/-! ## A216293.P8932348614112530725

`eq[2, A192977(A065039(n))]`
-/

namespace A216293.P8932348614112530725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192977 (A065039 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216293.P8932348614112530725

/-! ## A216293.P9137981605988712080

`eq[2, Δ[A000720(A008706(2*n))]]`
-/

namespace A216293.P9137981605988712080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A008706 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216293.P9137981605988712080

/-! ## A216293.P10078826781782482999

`eq[2, A209252(10*n)]`
-/

namespace A216293.P10078826781782482999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209252 (10 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216293.P10078826781782482999

/-! ## A216293.P1295890069753969880

`A076309(A078499(n+1))`
-/

namespace A216293.P1295890069753969880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076309 (A078499 (n + 1)).toNat

end

end A216293.P1295890069753969880

/-! ## A216293.P16063058791314193723

`eq[2, A048853(10*n+4)]`
-/

namespace A216293.P16063058791314193723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048853 (10 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216293.P16063058791314193723

/-! ## A216293.P14696980612640938851

`A059995(A078499(n+1))`
-/

namespace A216293.P14696980612640938851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A078499 (n + 1)).toNat

end

end A216293.P14696980612640938851

/-!
# A216295: Values of k such that 10k + 1 is the only prime between 10k and 10k + 9.

The programs for A216295, the canonical program `A216295.P7831639643943835768` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216295 has offset 1).

The definition of A216295 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216295.P4057784150248233065

`floor(A216309(n+1)/10)`
-/

namespace A216295.P4057784150248233065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A216309 (n + 1) : ℚ) / 10⌋

end

end A216295.P4057784150248233065

namespace A216295

/-- `floor(A216309(n+1)/10)` -/
def P4057784150248233065.Spec : Prop :=
  ∀ n, P4057784150248233065.a n = A216295 (n + 1)

end A216295

/-! ## A216295.P7831639643943835768

`(A216309(1+n)-1)/10`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A216295

/-- `(A216309(1+n)-1)/10` -/
def P7831639643943835768.Spec : Prop :=
  ∀ n, P7831639643943835768.a n = (A216295 (n + 1) : ℚ)

end A216295

/-! ## A216295.P5327282779553308571

`∩[A024912(n+1), A216292(n+1)]`
-/

namespace A216295.P5327282779553308571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024912 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216295.P5327282779553308571

namespace A216295

/-- `∩[A024912(n+1), A216292(n+1)]` -/
def P5327282779553308571.Spec : Prop :=
  ∀ n, (P5327282779553308571.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P1146646647850482691

`eq[A017281(n), A179816(n)]`
-/

namespace A216295.P1146646647850482691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216295.P1146646647850482691

namespace A216295

/-- `eq[A017281(n), A179816(n)]` -/
def P1146646647850482691.Spec : Prop :=
  ∀ n, (P1146646647850482691.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P10092914354164849688

`eq[A038800(n)², A091088(n)]`
-/

namespace A216295.P10092914354164849688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216295.P10092914354164849688

namespace A216295

/-- `eq[A038800(n)², A091088(n)]` -/
def P10092914354164849688.Spec : Prop :=
  ∀ n, (P10092914354164849688.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P9880883938103110396

`eq[A179816(n), A298008(n+1)]`
-/

namespace A216295.P9880883938103110396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298008 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216295.P9880883938103110396

namespace A216295

/-- `eq[A179816(n), A298008(n+1)]` -/
def P9880883938103110396.Spec : Prop :=
  ∀ n, (P9880883938103110396.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P15886591177946604860

`eq[A179816(n)+2, A017305(n)]`
-/

namespace A216295.P15886591177946604860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216295.P15886591177946604860

namespace A216295

/-- `eq[A179816(n)+2, A017305(n)]` -/
def P15886591177946604860.Spec : Prop :=
  ∀ n, (P15886591177946604860.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P6154313725221430554

`eq[A001844(A091088(n)-1), A038800(n)]`
-/

namespace A216295.P6154313725221430554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 (A091088 n - 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216295.P6154313725221430554

namespace A216295

/-- `eq[A001844(A091088(n)-1), A038800(n)]` -/
def P6154313725221430554.Spec : Prop :=
  ∀ n, (P6154313725221430554.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P17188817124031848506

`A130472(xor(1, A216309(n+1))/5)`
-/

namespace A216295.P17188817124031848506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130472 (SequenceMachineLib.roundAway ((Int.xor 1 (A216309 (n + 1)) : ℚ) / 5)).toNat

end

end A216295.P17188817124031848506

namespace A216295

/-- `A130472(xor(1, A216309(n+1))/5)` -/
def P17188817124031848506.Spec : Prop :=
  ∀ n, P17188817124031848506.a n = A216295 (n + 1)

end A216295

/-! ## A216295.P10328901358495361649

`eq[A038800(n), A091088(n*A038800(n))]`
-/

namespace A216295.P10328901358495361649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 ((n : ℤ) * A038800 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216295.P10328901358495361649

namespace A216295

/-- `eq[A038800(n), A091088(n*A038800(n))]` -/
def P10328901358495361649.Spec : Prop :=
  ∀ n, (P10328901358495361649.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P11368921121407590001

`eq[A122072(n+1), A268488(A122072(n+1)-n)]`
-/

namespace A216295.P11368921121407590001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122072 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268488 (A122072 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216295.P11368921121407590001

namespace A216295

/-- `eq[A122072(n+1), A268488(A122072(n+1)-n)]` -/
def P11368921121407590001.Spec : Prop :=
  ∀ n, (P11368921121407590001.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P820328912255264732

`eq[8, A105052(n)]`
-/

namespace A216295.P820328912255264732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105052 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216295.P820328912255264732

namespace A216295

/-- `eq[8, A105052(n)]` -/
def P820328912255264732.Spec : Prop :=
  ∀ n, (P820328912255264732.a n : ℤ) = A216295 (n + 1)

end A216295

/-! ## A216295.P7028618076293549301

`A008616(A216309(n+1))`
-/

namespace A216295.P7028618076293549301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A216309 (n + 1)).toNat

end

end A216295.P7028618076293549301

namespace A216295

/-- `A008616(A216309(n+1))` -/
def P7028618076293549301.Spec : Prop :=
  ∀ n, P7028618076293549301.a n = A216295 (n + 1)

end A216295

/-! ## A216295.P3237315056908819867

`A076309(A216309(n+1)-1)`
-/

namespace A216295.P3237315056908819867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076309 (A216309 (n + 1) - 1).toNat

end

end A216295.P3237315056908819867

namespace A216295

/-- `A076309(A216309(n+1)-1)` -/
def P3237315056908819867.Spec : Prop :=
  ∀ n, P3237315056908819867.a n = A216295 (n + 1)

end A216295

/-! ## A216295.P13437969747769383860

`A076312(A216309(n+1)-1)`
-/

namespace A216295.P13437969747769383860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076312 (A216309 (n + 1) - 1).toNat

end

end A216295.P13437969747769383860

namespace A216295

/-- `A076312(A216309(n+1)-1)` -/
def P13437969747769383860.Spec : Prop :=
  ∀ n, P13437969747769383860.a n = A216295 (n + 1)

end A216295

/-! ## A216295.P3103381529112364329

`A076313(A216309(n+1)-1)`
-/

namespace A216295.P3103381529112364329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076313 (A216309 (n + 1) - 1).toNat

end

end A216295.P3103381529112364329

namespace A216295

/-- `A076313(A216309(n+1)-1)` -/
def P3103381529112364329.Spec : Prop :=
  ∀ n, P3103381529112364329.a n = A216295 (n + 1)

end A216295

/-! ## A216295.P16917856996718811898

`lt[A192977(A105052(n)+2), 1]`
-/

namespace A216295.P16917856996718811898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192977 (A105052 n + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216295.P16917856996718811898

namespace A216295

/-- `lt[A192977(A105052(n)+2), 1]` -/
def P16917856996718811898.Spec : Prop :=
  ∀ n, (P16917856996718811898.a n : ℤ) = A216295 (n + 1)

end A216295

/-!
# A216296: Values of k such that 10k + 3 is the only prime between 10k and 10k + 9.

The programs for A216296, the canonical program `A216296.P2400433573157408077` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216296 has offset 1).

The definition of A216296 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216296.P2400433573157408077

`floor(A216310(1+n)/10)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A216296

/-- `floor(A216310(1+n)/10)` -/
def P2400433573157408077.Spec : Prop :=
  ∀ n, P2400433573157408077.a n = A216296 (n + 1)

theorem P2400433573157408077.correct : P2400433573157408077.Spec := by
  intro n
  simp only [A216296, Nat.add_sub_cancel]

end A216296

/-! ## A216296.P17487943404392446460

`round(A216310(n+1)/10)`
-/

namespace A216296.P17487943404392446460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A216310 (n + 1) : ℚ) / 10)

end

end A216296.P17487943404392446460

namespace A216296

/-- `round(A216310(n+1)/10)` -/
def P17487943404392446460.Spec : Prop :=
  ∀ n, P17487943404392446460.a n = A216296 (n + 1)

end A216296

/-! ## A216296.P17619790381889537068

`∩[A102338(n+1), A216292(n+1)]`
-/

namespace A216296.P17619790381889537068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216296.P17619790381889537068

namespace A216296

/-- `∩[A102338(n+1), A216292(n+1)]` -/
def P17619790381889537068.Spec : Prop :=
  ∀ n, (P17619790381889537068.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P3834309066795726838

`eq[A038800(n)+2, A091088(n)]`
-/

namespace A216296.P3834309066795726838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216296.P3834309066795726838

namespace A216296

/-- `eq[A038800(n)+2, A091088(n)]` -/
def P3834309066795726838.Spec : Prop :=
  ∀ n, (P3834309066795726838.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P12610511112148541306

`eq[A004524(A091088(n)), A038800(n)]`
-/

namespace A216296.P12610511112148541306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A091088 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216296.P12610511112148541306

namespace A216296

/-- `eq[A004524(A091088(n)), A038800(n)]` -/
def P12610511112148541306.Spec : Prop :=
  ∀ n, (P12610511112148541306.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P8212331148154764231

`eq[A017305(n), A179816(n)]`
-/

namespace A216296.P8212331148154764231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017305 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216296.P8212331148154764231

namespace A216296

/-- `eq[A017305(n), A179816(n)]` -/
def P8212331148154764231.Spec : Prop :=
  ∀ n, (P8212331148154764231.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P16315540481658285267

`eq[A017281(n)+2, A179816(n)]`
-/

namespace A216296.P16315540481658285267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216296.P16315540481658285267

namespace A216296

/-- `eq[A017281(n)+2, A179816(n)]` -/
def P16315540481658285267.Spec : Prop :=
  ∀ n, (P16315540481658285267.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P6499115999515801161

`eq[A298008(n+1)+2, A179816(n)]`
-/

namespace A216296.P6499115999515801161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298008 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216296.P6499115999515801161

namespace A216296

/-- `eq[A298008(n+1)+2, A179816(n)]` -/
def P6499115999515801161.Spec : Prop :=
  ∀ n, (P6499115999515801161.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P15734236147782496798

`eq[A122072(n+1)+A038800(n), A017317(n)]`
-/

namespace A216296.P15734236147782496798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122072 (n + 1) + A038800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017317 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216296.P15734236147782496798

namespace A216296

/-- `eq[A122072(n+1)+A038800(n), A017317(n)]` -/
def P15734236147782496798.Spec : Prop :=
  ∀ n, (P15734236147782496798.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P9181365218911587377

`eq[4, A105052(n)]`
-/

namespace A216296.P9181365218911587377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105052 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216296.P9181365218911587377

namespace A216296

/-- `eq[4, A105052(n)]` -/
def P9181365218911587377.Spec : Prop :=
  ∀ n, (P9181365218911587377.a n : ℤ) = A216296 (n + 1)

end A216296

/-! ## A216296.P15644065864125363358

`A008616(A216310(n+1))`
-/

namespace A216296.P15644065864125363358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A216310 (n + 1)).toNat

end

end A216296.P15644065864125363358

namespace A216296

/-- `A008616(A216310(n+1))` -/
def P15644065864125363358.Spec : Prop :=
  ∀ n, P15644065864125363358.a n = A216296 (n + 1)

end A216296

/-! ## A216296.P4695691069848228848

`A076309(A216310(n+1)-3)`
-/

namespace A216296.P4695691069848228848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076309 (A216310 (n + 1) - 3).toNat

end

end A216296.P4695691069848228848

namespace A216296

/-- `A076309(A216310(n+1)-3)` -/
def P4695691069848228848.Spec : Prop :=
  ∀ n, P4695691069848228848.a n = A216296 (n + 1)

end A216296

/-! ## A216296.P15513929410116010189

`eq[A007920(A017293(n)), A038800(n)]`
-/

namespace A216296.P15513929410116010189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007920 (A017293 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216296.P15513929410116010189

namespace A216296

/-- `eq[A007920(A017293(n)), A038800(n)]` -/
def P15513929410116010189.Spec : Prop :=
  ∀ n, (P15513929410116010189.a n : ℤ) = A216296 (n + 1)

end A216296

/-!
# A216297: Values of k such that 10k + 7 is the only prime between 10k and 10k + 9.

The programs for A216297, the canonical program `A216297.P12332866431093447405` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216297 has offset 1).

The definition of A216297 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216297.P12332866431093447405

`floor(A216311(1+n)/10)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A216297

/-- `floor(A216311(1+n)/10)` -/
def P12332866431093447405.Spec : Prop :=
  ∀ n, P12332866431093447405.a n = A216297 (n + 1)

theorem P12332866431093447405.correct : P12332866431093447405.Spec := by
  intro n
  simp only [A216297, Nat.add_sub_cancel]

end A216297

/-! ## A216297.P10775961483486872214

`A014682((A216311(n+1)-7)/5)`
-/

namespace A216297.P10775961483486872214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (SequenceMachineLib.roundAway ((A216311 (n + 1) - 7 : ℚ) / 5)).toNat

end

end A216297.P10775961483486872214

namespace A216297

/-- `A014682((A216311(n+1)-7)/5)` -/
def P10775961483486872214.Spec : Prop :=
  ∀ n, P10775961483486872214.a n = A216297 (n + 1)

end A216297

/-! ## A216297.P3066507950456331112

`∩[A102342(n+1), A216292(n+1)]`
-/

namespace A216297.P3066507950456331112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102342 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216297.P3066507950456331112

namespace A216297

/-- `∩[A102342(n+1), A216292(n+1)]` -/
def P3066507950456331112.Spec : Prop :=
  ∀ n, (P3066507950456331112.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P9107036785821461316

`eq[A017353(n), A179816(n)]`
-/

namespace A216297.P9107036785821461316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216297.P9107036785821461316

namespace A216297

/-- `eq[A017353(n), A179816(n)]` -/
def P9107036785821461316.Spec : Prop :=
  ∀ n, (P9107036785821461316.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P14896943656128230635

`eq[A179816(n)+2, A017377(n)]`
-/

namespace A216297.P14896943656128230635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216297.P14896943656128230635

namespace A216297

/-- `eq[A179816(n)+2, A017377(n)]` -/
def P14896943656128230635.Spec : Prop :=
  ∀ n, (P14896943656128230635.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P9248067328249477220

`eq[8, A091088(n)+A038800(n)]`
-/

namespace A216297.P9248067328249477220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 n + A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216297.P9248067328249477220

namespace A216297

/-- `eq[8, A091088(n)+A038800(n)]` -/
def P9248067328249477220.Spec : Prop :=
  ∀ n, (P9248067328249477220.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P8596715158407125861

`A023443(ceil(A216311(n+1)/10))`
-/

namespace A216297.P8596715158407125861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 ⌈(A216311 (n + 1) : ℚ) / 10⌉.toNat

end

end A216297.P8596715158407125861

namespace A216297

/-- `A023443(ceil(A216311(n+1)/10))` -/
def P8596715158407125861.Spec : Prop :=
  ∀ n, P8596715158407125861.a n = A216297 (n + 1)

end A216297

/-! ## A216297.P9398665796713320910

`eq[2, A105052(n)]`
-/

namespace A216297.P9398665796713320910
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105052 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216297.P9398665796713320910

namespace A216297

/-- `eq[2, A105052(n)]` -/
def P9398665796713320910.Spec : Prop :=
  ∀ n, (P9398665796713320910.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P15531634532517088229

`A059995(A216311(n+1))`
-/

namespace A216297.P15531634532517088229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A216311 (n + 1)).toNat

end

end A216297.P15531634532517088229

namespace A216297

/-- `A059995(A216311(n+1))` -/
def P15531634532517088229.Spec : Prop :=
  ∀ n, P15531634532517088229.a n = A216297 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15531634532517088229.correct : P15531634532517088229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216297] [A216297.P15531634532517088229.a, A216297.P12332866431093447405.a] [A059995, A059995.P135539884652528526.a, A216311, A216311.P1626925230596813176.f1, A216311.P1626925230596813176.f2, A216311.P1626925230596813176.a, A078494, A078494.P14448011269337969638.f1, A078494.P14448011269337969638.f2, A078494.P14448011269337969638.a, A038800, A038800.P14492955848077110763.f1, A038800.P14492955848077110763.a, A218255, A218255.P890284629792750492.a, A004273, A004273.P9524693812682207658.a, A099801, A099801.P5122847261811021280.a, A151800, A151800.P4570031678714564115.a]

end A216297

/-! ## A216297.P9169320262211921303

`A008616(A216311(n+1)-4)`
-/

namespace A216297.P9169320262211921303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A216311 (n + 1) - 4).toNat

end

end A216297.P9169320262211921303

namespace A216297

/-- `A008616(A216311(n+1)-4)` -/
def P9169320262211921303.Spec : Prop :=
  ∀ n, P9169320262211921303.a n = A216297 (n + 1)

end A216297

/-! ## A216297.P13337890534731084061

`A076309(A216311(n+1)-7)`
-/

namespace A216297.P13337890534731084061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076309 (A216311 (n + 1) - 7).toNat

end

end A216297.P13337890534731084061

namespace A216297

/-- `A076309(A216311(n+1)-7)` -/
def P13337890534731084061.Spec : Prop :=
  ∀ n, P13337890534731084061.a n = A216297 (n + 1)

end A216297

/-! ## A216297.P8450112802738420793

`lt[A090856(xor(2, A105052(n))), 2]`
-/

namespace A216297.P8450112802738420793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090856 (Int.xor 2 (A105052 n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216297.P8450112802738420793

namespace A216297

/-- `lt[A090856(xor(2, A105052(n))), 2]` -/
def P8450112802738420793.Spec : Prop :=
  ∀ n, (P8450112802738420793.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P7863568964464808131

`lt[A090857(xor(2, A105052(n))), 2]`
-/

namespace A216297.P7863568964464808131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090857 (Int.xor 2 (A105052 n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216297.P7863568964464808131

namespace A216297

/-- `lt[A090857(xor(2, A105052(n))), 2]` -/
def P7863568964464808131.Spec : Prop :=
  ∀ n, (P7863568964464808131.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P1741271002598941420

`lt[(2-A105052(n))², A347523(n)]`
-/

namespace A216297.P1741271002598941420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A105052 n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216297.P1741271002598941420

namespace A216297

/-- `lt[(2-A105052(n))², A347523(n)]` -/
def P1741271002598941420.Spec : Prop :=
  ∀ n, (P1741271002598941420.a n : ℤ) = A216297 (n + 1)

end A216297

/-! ## A216297.P1100034659501714208

`eq[A032742(A017353(n)), A038800(n)]`
-/

namespace A216297.P1100034659501714208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A017353 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216297.P1100034659501714208

namespace A216297

/-- `eq[A032742(A017353(n)), A038800(n)]` -/
def P1100034659501714208.Spec : Prop :=
  ∀ n, (P1100034659501714208.a n : ℤ) = A216297 (n + 1)

end A216297

/-!
# A216298: Values of k such that 10k + 9 is the only prime between 10k and 10k + 9.

The programs for A216298, the canonical program `A216298.P887773775022381822` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216298 has offset 1).

The definition of A216298 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216298.P887773775022381822

`floor(A216312(1+n)/10)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A216298

/-- `floor(A216312(1+n)/10)` -/
def P887773775022381822.Spec : Prop :=
  ∀ n, P887773775022381822.a n = A216298 (n + 1)

theorem P887773775022381822.correct : P887773775022381822.Spec := by
  intro n
  simp only [A216298, Nat.add_sub_cancel]

end A216298

/-! ## A216298.P1194067839287095836

`∩[A102700(n+1), A216292(n+1)]`
-/

namespace A216298.P1194067839287095836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216298.P1194067839287095836

namespace A216298

/-- `∩[A102700(n+1), A216292(n+1)]` -/
def P1194067839287095836.Spec : Prop :=
  ∀ n, (P1194067839287095836.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P3163934107561725825

`eq[9, A091088(n)]`
-/

namespace A216298.P3163934107561725825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216298.P3163934107561725825

namespace A216298

/-- `eq[9, A091088(n)]` -/
def P3163934107561725825.Spec : Prop :=
  ∀ n, (P3163934107561725825.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P15109358488155880068

`eq[9, A068695(A028310(n))]`
-/

namespace A216298.P15109358488155880068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216298.P15109358488155880068

namespace A216298

/-- `eq[9, A068695(A028310(n))]` -/
def P15109358488155880068.Spec : Prop :=
  ∀ n, (P15109358488155880068.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P4984265273280637537

`eq[A017377(n), A179816(n)]`
-/

namespace A216298.P4984265273280637537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216298.P4984265273280637537

namespace A216298

/-- `eq[A017377(n), A179816(n)]` -/
def P4984265273280637537.Spec : Prop :=
  ∀ n, (P4984265273280637537.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P12725396134065566015

`A020725(eq[9, A068695(n+1)])`
-/

namespace A216298.P12725396134065566015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068695 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A216298.P12725396134065566015

namespace A216298

/-- `A020725(eq[9, A068695(n+1)])` -/
def P12725396134065566015.Spec : Prop :=
  ∀ n, P12725396134065566015.a n = A216298 (n + 1)

end A216298

/-! ## A216298.P18074948839067348472

`eq[A218255(n), A268488(n+1)]`
-/

namespace A216298.P18074948839067348472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218255 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268488 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216298.P18074948839067348472

namespace A216298

/-- `eq[A218255(n), A268488(n+1)]` -/
def P18074948839067348472.Spec : Prop :=
  ∀ n, (P18074948839067348472.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P14228013230496285511

`eq[A017353(n)+2, A179816(n)]`
-/

namespace A216298.P14228013230496285511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216298.P14228013230496285511

namespace A216298

/-- `eq[A017353(n)+2, A179816(n)]` -/
def P14228013230496285511.Spec : Prop :=
  ∀ n, (P14228013230496285511.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P5358385032942032437

`eq[1, A017377(n)/A218255(n)]`
-/

namespace A216298.P5358385032942032437
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017377 n : ℚ) / (A218255 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A216298.P5358385032942032437

namespace A216298

/-- `eq[1, A017377(n)/A218255(n)]` -/
def P5358385032942032437.Spec : Prop :=
  ∀ n, (P5358385032942032437.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P8647235583241699732

`eq[A017377(n), A030665(A028310(n))]`
-/

namespace A216298.P8647235583241699732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030665 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216298.P8647235583241699732

namespace A216298

/-- `eq[A017377(n), A030665(A028310(n))]` -/
def P8647235583241699732.Spec : Prop :=
  ∀ n, (P8647235583241699732.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P2941315772975500863

`eq[A030665(A028310(n)), A268488(n+1)]`
-/

namespace A216298.P2941315772975500863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030665 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268488 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216298.P2941315772975500863

namespace A216298

/-- `eq[A030665(A028310(n)), A268488(n+1)]` -/
def P2941315772975500863.Spec : Prop :=
  ∀ n, (P2941315772975500863.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P2437586470482039072

`eq[9, A060266(A008706(n))]`
-/

namespace A216298.P2437586470482039072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060266 (A008706 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216298.P2437586470482039072

namespace A216298

/-- `eq[9, A060266(A008706(n))]` -/
def P2437586470482039072.Spec : Prop :=
  ∀ n, (P2437586470482039072.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P3186983986142897086

`eq[1, A105052(n)]`
-/

namespace A216298.P3186983986142897086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105052 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216298.P3186983986142897086

namespace A216298

/-- `eq[1, A105052(n)]` -/
def P3186983986142897086.Spec : Prop :=
  ∀ n, (P3186983986142897086.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P7282585002822299918

`A059995(A216312(n+1))`
-/

namespace A216298.P7282585002822299918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A216312 (n + 1)).toNat

end

end A216298.P7282585002822299918

namespace A216298

/-- `A059995(A216312(n+1))` -/
def P7282585002822299918.Spec : Prop :=
  ∀ n, P7282585002822299918.a n = A216298 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7282585002822299918.correct : P7282585002822299918.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A216298] [A216298.P7282585002822299918.a, A216298.P887773775022381822.a] [A059995, A059995.P135539884652528526.a, A216312, A216312.P9687480174034920457.f1, A216312.P9687480174034920457.f2, A216312.P9687480174034920457.a, A030433, A030433.P5160408850318071491.a, A078494, A078494.P14448011269337969638.f1, A078494.P14448011269337969638.f2, A078494.P14448011269337969638.a, A038800, A038800.P14492955848077110763.f1, A038800.P14492955848077110763.a, A102700, A102700.P373409811137575195.a, A218255, A218255.P890284629792750492.a, A004273, A004273.P9524693812682207658.a, A099801, A099801.P5122847261811021280.a, A105042, A105042.P10666840312701966561.f1, A105042.P10666840312701966561.a, A151800, A151800.P4570031678714564115.a]

end A216298

/-! ## A216298.P8475798524448559977

`A076309(A216312(n+1)-9)`
-/

namespace A216298.P8475798524448559977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076309 (A216312 (n + 1) - 9).toNat

end

end A216298.P8475798524448559977

namespace A216298

/-- `A076309(A216312(n+1)-9)` -/
def P8475798524448559977.Spec : Prop :=
  ∀ n, P8475798524448559977.a n = A216298 (n + 1)

end A216298

/-! ## A216298.P5477046628599935224

`lt[A090856(xor(1, A105052(n))), 2]`
-/

namespace A216298.P5477046628599935224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090856 (Int.xor 1 (A105052 n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216298.P5477046628599935224

namespace A216298

/-- `lt[A090856(xor(1, A105052(n))), 2]` -/
def P5477046628599935224.Spec : Prop :=
  ∀ n, (P5477046628599935224.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P15194720124838673060

`lt[A090857(xor(1, A105052(n))), 2]`
-/

namespace A216298.P15194720124838673060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090857 (Int.xor 1 (A105052 n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A216298.P15194720124838673060

namespace A216298

/-- `lt[A090857(xor(1, A105052(n))), 2]` -/
def P15194720124838673060.Spec : Prop :=
  ∀ n, (P15194720124838673060.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P14849589114745158833

`lt[(1-A105052(n))², A347523(n)]`
-/

namespace A216298.P14849589114745158833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A105052 n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347523 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A216298.P14849589114745158833

namespace A216298

/-- `lt[(1-A105052(n))², A347523(n)]` -/
def P14849589114745158833.Spec : Prop :=
  ∀ n, (P14849589114745158833.a n : ℤ) = A216298 (n + 1)

end A216298

/-! ## A216298.P5748060554162053864

`eq[A032742(A017353(n)+2), A038800(n)]`
-/

namespace A216298.P5748060554162053864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A017353 n + 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216298.P5748060554162053864

namespace A216298

/-- `eq[A032742(A017353(n)+2), A038800(n)]` -/
def P5748060554162053864.Spec : Prop :=
  ∀ n, (P5748060554162053864.a n : ℤ) = A216298 (n + 1)

end A216298

/-!
# A216299: Numbers k such that 10k+1 is composite but 10k+3, 10k+7, 10k+9 are all prime.

The programs for A216299, the canonical program `A216299.P2316561811494309320` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A216299 has offset 1).

The definition of A216299 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A216299.P2215305097403761251

`∩[A008470(n+1), A153275(n+1)]`
-/

namespace A216299.P2215305097403761251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008470 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153275 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A216299.P2215305097403761251

namespace A216299

/-- `∩[A008470(n+1), A153275(n+1)]` -/
def P2215305097403761251.Spec : Prop :=
  ∀ n, (P2215305097403761251.a n : ℤ) = A216299 (n + 1)

end A216299

/-! ## A216299.P2316561811494309320

`∩[A008471(n+1), A153275(n+1)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A216299

/-- `∩[A008471(n+1), A153275(n+1)]` -/
def P2316561811494309320.Spec : Prop :=
  ∀ n, (P2316561811494309320.a n : ℤ) = A216299 (n + 1)

theorem P2316561811494309320.correct : P2316561811494309320.Spec := by
  intro n
  simp only [A216299, Nat.add_sub_cancel]

end A216299

/-! ## A216299.P9440522811939097899

`eq[A156376(n), A179816(n)]`
-/

namespace A216299.P9440522811939097899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216299.P9440522811939097899

namespace A216299

/-- `eq[A156376(n), A179816(n)]` -/
def P9440522811939097899.Spec : Prop :=
  ∀ n, (P9440522811939097899.a n : ℤ) = A216299 (n + 1)

end A216299

/-! ## A216299.P12334581344958605725

`eq[A008472(A091088(n)), A038800(n)]`
-/

namespace A216299.P12334581344958605725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A091088 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216299.P12334581344958605725

namespace A216299

/-- `eq[A008472(A091088(n)), A038800(n)]` -/
def P12334581344958605725.Spec : Prop :=
  ∀ n, (P12334581344958605725.a n : ℤ) = A216299 (n + 1)

end A216299

/-! ## A216299.P3834210366470920031

`eq[6, (A091088(n)+A038800(n))%A001844(n)]`
-/

namespace A216299.P3834210366470920031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091088 n + A038800 n) (A001844 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A216299.P3834210366470920031

namespace A216299

/-- `eq[6, (A091088(n)+A038800(n))%A001844(n)]` -/
def P3834210366470920031.Spec : Prop :=
  ∀ n, (P3834210366470920031.a n : ℤ) = A216299 (n + 1)

end A216299

/-! ## A216299.P17336989429413668045

`eq[A091088(n)+A038800(n), 6%A000203(n+1)]`
-/

namespace A216299.P17336989429413668045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091088 n + A038800 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 6 (A000203 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A216299.P17336989429413668045

namespace A216299

/-- `eq[A091088(n)+A038800(n), 6%A000203(n+1)]` -/
def P17336989429413668045.Spec : Prop :=
  ∀ n, (P17336989429413668045.a n : ℤ) = A216299 (n + 1)

end A216299

