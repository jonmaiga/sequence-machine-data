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
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C047
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.Opaque.C000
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
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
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
# A156511: Number of n X n arrays of squares of integers, symmetric about both diagonal and antidiagonal, with all rows summing to 49.

The programs for A156511, there is no canonical definition to state claims against.
-/

/-! ## A156511.P14796001540957730429

`A157654(A166216(n))`
-/

namespace A156511.P14796001540957730429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157654 (A166216 n).toNat

end

end A156511.P14796001540957730429

/-!
# A156519: Number of n X n arrays of squares of integers, symmetric about main diagonal, with all rows summing to 64.

The programs for A156519, there is no canonical definition to state claims against.
-/

/-! ## A156519.P4757553308348261936

`∑[A090563(A102896(floor((n/2)²)))]`
-/

namespace A156519.P4757553308348261936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090563 (A102896 ⌊((n : ℚ) / 2) ^ 2⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156519.P4757553308348261936

/-!
# A156521: Number of n X n arrays of squares of integers, symmetric under 90 degree rotation, with all rows summing to 64.

The programs for A156521, there is no canonical definition to state claims against.
-/

/-! ## A156521.P722060297103213201

`A246023(a(n-1))` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A156521.P722060297103213201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A246023 (a (n - 1)).toNat

end

end A156521.P722060297103213201

/-! ## A156521.P15224051396264168799

`A110734(a(n-1)+n)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A156521.P15224051396264168799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A110734 (a (n - 1) + (n : ℤ)).toNat

end

end A156521.P15224051396264168799

/-!
# A156526: Number of n X n arrays of squares of integers, symmetric about both diagonal and antidiagonal, with all rows summing to 81.

The programs for A156526, there is no canonical definition to state claims against.
-/

/-! ## A156526.P3427331880300605222

`A154443(A084600(n)*A088500(n))`
-/

namespace A156526.P3427331880300605222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154443 (A084600 n * A088500 n).toNat

end

end A156526.P3427331880300605222

/-!
# A156529: Triangle, T(n, k) = A008517(n+1, k+1)*A008517(n+1, n-k+1), read by rows.

The programs for A156529, the canonical program `A156529.P8878848246650607074` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156529 has offset 0).

The definition of A156529 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A156529.P8878848246650607074

`A008517(C(row(n)+1, 2)+col(n)+1)*A008517(C(row(n)+1, 2)+row(n)-col(n)+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156529

/-- `A008517(C(row(n)+1, 2)+col(n)+1)*A008517(C(row(n)+1, 2)+row(n)-col(n)+1)` -/
def P8878848246650607074.Spec : Prop :=
  ∀ n, P8878848246650607074.a n = A156529 n

theorem P8878848246650607074.correct : P8878848246650607074.Spec := by
  intro n
  simp only [A156529]

end A156529

/-! ## A156529.P12930663061629587884

`A008517(1+n)*A112007(n)`
-/

namespace A156529.P12930663061629587884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008517 (1 + n) * A112007 n

end

end A156529.P12930663061629587884

namespace A156529

/-- `A008517(1+n)*A112007(n)` -/
def P12930663061629587884.Spec : Prop :=
  ∀ n, P12930663061629587884.a n = A156529 n

end A156529

/-! ## A156529.P3109865575011810830

`A112007(n)*A340556(comp[∑[n]])`
-/

namespace A156529.P3109865575011810830
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112007 n * A340556 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A156529.P3109865575011810830

namespace A156529

/-- `A112007(n)*A340556(comp[∑[n]])` -/
def P3109865575011810830.Spec : Prop :=
  ∀ n, P3109865575011810830.a n = A156529 n

end A156529

/-! ## A156529.P4766477568044086562

`A008517(n+1)*A288874(comp[∑[n]])`
-/

namespace A156529.P4766477568044086562
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008517 (n + 1) * A288874 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A156529.P4766477568044086562

namespace A156529

/-- `A008517(n+1)*A288874(comp[∑[n]])` -/
def P4766477568044086562.Spec : Prop :=
  ∀ n, P4766477568044086562.a n = A156529 n

end A156529

/-! ## A156529.P14585063400439533132

`A112007(n)*A201637(comp[∑[n-1]])`
-/

namespace A156529.P14585063400439533132
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112007 n * A201637 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A156529.P14585063400439533132

namespace A156529

/-- `A112007(n)*A201637(comp[∑[n-1]])` -/
def P14585063400439533132.Spec : Prop :=
  ∀ n, P14585063400439533132.a n = A156529 n

end A156529

/-! ## A156529.P9998554084380346583

`A112007(A061579(n))*A112007(n)`
-/

namespace A156529.P9998554084380346583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112007 (A061579 n).toNat * A112007 n

end

end A156529.P9998554084380346583

namespace A156529

/-- `A112007(A061579(n))*A112007(n)` -/
def P9998554084380346583.Spec : Prop :=
  ∀ n, P9998554084380346583.a n = A156529 n

end A156529

/-! ## A156529.P15519077836277464120

`A008517(n+1)*A008517(A038722(n+1))`
-/

namespace A156529.P15519077836277464120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008517 (n + 1) * A008517 (A038722 (n + 1)).toNat

end

end A156529.P15519077836277464120

namespace A156529

/-- `A008517(n+1)*A008517(A038722(n+1))` -/
def P15519077836277464120.Spec : Prop :=
  ∀ n, P15519077836277464120.a n = A156529 n

end A156529

/-! ## A156529.P17963899821558861484

`A008517(n+1)*A008517(A061579(n)+1)`
-/

namespace A156529.P17963899821558861484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008517 (n + 1) * A008517 (A061579 n + 1).toNat

end

end A156529.P17963899821558861484

namespace A156529

/-- `A008517(n+1)*A008517(A061579(n)+1)` -/
def P17963899821558861484.Spec : Prop :=
  ∀ n, P17963899821558861484.a n = A156529 n

end A156529

/-! ## A156529.P11889028993353774156

`A008517(n+1)*A163936(A014132(n+1))`
-/

namespace A156529.P11889028993353774156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008517 (n + 1) * A163936 (A014132 (n + 1)).toNat

end

end A156529.P11889028993353774156

namespace A156529

/-- `A008517(n+1)*A163936(A014132(n+1))` -/
def P11889028993353774156.Spec : Prop :=
  ∀ n, P11889028993353774156.a n = A156529 n

end A156529

/-!
# A156531: Denominator of Euler(n, 1/17).

The programs for A156531, there is no canonical definition to state claims against.
-/

/-! ## A156531.P16986198077742548004

`2^val(n+1, 2)*17^n`
-/

namespace A156531.P16986198077742548004
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2 * 17 ^ n

end

end A156531.P16986198077742548004

/-! ## A156531.P7614437415739949125

`17^n*A006519(n+1)`
-/

namespace A156531.P7614437415739949125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (17 ^ n : ℤ) * A006519 (n + 1)

end

end A156531.P7614437415739949125

/-! ## A156531.P12433723811837724896

`(8/9+1)^n*A156218(n)`
-/

namespace A156531.P12433723811837724896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 : ℚ) / 9 + 1) ^ n * (A156218 n : ℚ)

end

end A156531.P12433723811837724896

/-! ## A156531.P18440784987404359598

`lcm(2^val(n+1, 2), A001026(n))`
-/

namespace A156531.P18440784987404359598
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℤ) (A001026 n)

end

end A156531.P18440784987404359598

/-! ## A156531.P4315843174858563142

`lcm(Δ[A003188(n)], A001026(n))`
-/

namespace A156531.P4315843174858563142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (f1 (n + 1) - f1 n) (A001026 n)

end

end A156531.P4315843174858563142

/-! ## A156531.P14679504142191930902

`A006519(n+1)*A001026(n)`
-/

namespace A156531.P14679504142191930902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n + 1) * A001026 n

end

end A156531.P14679504142191930902

/-! ## A156531.P6326078803802250772

`A001026(n)*A003188(A038712(n+1))`
-/

namespace A156531.P6326078803802250772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001026 n * A003188 (A038712 (n + 1)).toNat

end

end A156531.P6326078803802250772

/-! ## A156531.P14444283207427899815

`gcd(A000079(n), A005126(n))*A001026(n)`
-/

namespace A156531.P14444283207427899815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000079 n) (A005126 n) : ℤ) * A001026 n

end

end A156531.P14444283207427899815

/-! ## A156531.P13619125977680914416

`(n+1)*17^n/A000265(n+1)`
-/

namespace A156531.P13619125977680914416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * 17 ^ n : ℚ) / (A000265 (n + 1) : ℚ)

end

end A156531.P13619125977680914416

/-!
# A156534: A triangular recursion sequence: A(n,k,m)= (m* n - m*k + 1)*A(n - 1, k - 1, m) + (m*k - (m - 1))*A(n - 1, k, m); t(n,k)=2*A(n, k, 1)*A(n + 1, k + 1, 0)/(n - k + 1) - A(n, k, 0)*A(n, k, 1).

The programs for A156534, there is no canonical definition to state claims against.
-/

/-! ## A156534.P11575746513447674700

`2*A155467(n)-A141686(n+1)`
-/

namespace A156534.P11575746513447674700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A155467 n - A141686 (n + 1)

end

end A156534.P11575746513447674700

/-! ## A156534.P16845862382502220209

`A004277(A155467(n))-A141686(n+1)`
-/

namespace A156534.P16845862382502220209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A155467 n).toNat - A141686 (n + 1)

end

end A156534.P16845862382502220209

/-! ## A156534.P1819149406715395754

`A111610(A008292(n+1))`
-/

namespace A156534.P1819149406715395754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111610 (A008292 (n + 1)).toNat

end

end A156534.P1819149406715395754

/-! ## A156534.P6348165929666487060

`A289234(A157221(n))%97`
-/

namespace A156534.P6348165929666487060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289234 (A157221 n).toNat) 97

end

end A156534.P6348165929666487060

/-! ## A156534.P9210831417319907829

`A309892(A000040(n+1)*A285357(n+1))`
-/

namespace A156534.P9210831417319907829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309892 (A000040 (n + 1) * A285357 (n + 1)).toNat

end

end A156534.P9210831417319907829

/-!
# A156536: Period 12: repeat 7,5,-1,1,-5,-7,-7,-5,1,-1,5,7.

The programs for A156536, the canonical program `A156536.P2061659556384448435` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156536 has offset 0).

The definition of A156536 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A156536.anchor (n : ℕ) : A156536 n = [7, 5, -1, 1, -5, -7, -7, -5, 1, -1, 5, 7].getD (n % 12) 0` in `Proof.A156.A156536`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156536.P2061659556384448435

`-a(n-6)` with `a(0)=7, a(1)=5, a(2)=-1, a(3)=1, a(4)=-5, a(5)=-7`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156536

/-- `-a(n-6)` -/
def P2061659556384448435.Spec : Prop :=
  ∀ n, P2061659556384448435.a n = A156536 n

theorem P2061659556384448435.correct : P2061659556384448435.Spec := by
  intro n
  simp only [A156536]

end A156536

/-!
# A156537: a(n), a(n+1), a(n+2), for n=2,5,8,11,... are respectively the numbers of representations of the integers 2^k-2, 2^k, 2^k+2, where k=(n+4)/3, by unordered sums of two numbers of A156284.

The programs for A156537, there is no canonical definition to state claims against.
-/

/-! ## A156537.P9461183715213909643

`A003056(A053994(n)%A028310(n))`
-/

namespace A156537.P9461183715213909643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Int.tmod (A053994 n) (A028310 n)).toNat

end

end A156537.P9461183715213909643

/-! ## A156537.P5418981490666241496

`A193759(A193765(2*(n+3))%A193718(n))`
-/

namespace A156537.P5418981490666241496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193759 (Int.tmod (A193765 (2 * (n + 3))) (A193718 n)).toNat

end

end A156537.P5418981490666241496

/-! ## A156537.P3565493262838604907

`lcm(A001221(A055019(2*n+1)), A010892(n+1))`
-/

namespace A156537.P3565493262838604907
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001221 (A055019 (2 * n + 1)).toNat) (A010892 (n + 1))

end

end A156537.P3565493262838604907

/-! ## A156537.P3963046209684413717

`lcm(A001222(A318287(2*n+1)), A318291(2*n+1))`
-/

namespace A156537.P3963046209684413717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001222 (A318287 (2 * n + 1)).toNat) (A318291 (2 * n + 1))

end

end A156537.P3963046209684413717

/-! ## A156537.P13596686529149191412

`A000035(A024495(n))*A119704(A105114(n))`
-/

namespace A156537.P13596686529149191412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A024495 n).toNat * A119704 (A105114 n).toNat

end

end A156537.P13596686529149191412

/-!
# A156539: Triangle T(n, k, q) = e(n, k, q), where e(n, k, q) = ((1 - (-q)^(n+k-1))/(1 + q))*e(n-1, k, q) + (-q)^(n+k-2)*e(n-1, k-1, q), e(n, 0, q) = e(n, n, q) = 1, and q = 2, read by rows.

The programs for A156539, there is no canonical definition to state claims against.
-/

/-! ## A156539.P13362874110111351066

`A053714(A228902(n)²)`
-/

namespace A156539.P13362874110111351066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053714 (A228902 n ^ 2).toNat

end

end A156539.P13362874110111351066

/-! ## A156539.P12016455052853710977

`A000034(A000984(n))-A008423(n)`
-/

namespace A156539.P12016455052853710977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A000984 n).toNat - A008423 n

end

end A156539.P12016455052853710977

/-! ## A156539.P10001791247205626947

`A000629(A008436(n))-A008423(n)`
-/

namespace A156539.P10001791247205626947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000629 (A008436 n).toNat - A008423 n

end

end A156539.P10001791247205626947

/-! ## A156539.P10062779834887419733

`A000629(A353882(n))-A008423(n)`
-/

namespace A156539.P10062779834887419733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000629 (A353882 n).toNat - A008423 n

end

end A156539.P10062779834887419733

/-!
# A156540: Array A(n, k) = Product_{j=1..n} ( (k+1)^j - 1 ) with A(n, 0) = n!, read by antidiagonals.

The programs for A156540, there is no canonical definition to state claims against.
-/

/-! ## A156540.P16822444857846228945

`A069777(A099375(n)+1+n)`
-/

namespace A156540.P16822444857846228945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069777 (A099375 n + 1 + (n : ℤ)).toNat

end

end A156540.P16822444857846228945

/-!
# A156541: Multiplicative closure of Sophie Germain primes (A005384).

The programs for A156541, the canonical program `A156541.P16873240760664581881` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156541 has offset 1).

The definition of A156541 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1680 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156541.P16873240760664581881

`eq[1, ∏{p}[n+1, A101264(#)]]+1`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A156541

/-- `eq[1, ∏{p}[n+1, A101264(#)]]+1` -/
def P16873240760664581881.Spec : Prop :=
  ∀ n, (P16873240760664581881.a n : ℤ) = A156541 (n + 1)

theorem P16873240760664581881.correct : P16873240760664581881.Spec := by
  intro n
  simp only [A156541, Nat.add_sub_cancel]

end A156541

/-! ## A156541.P150151590129161993

`eq[1, ∏{p}[n+1, A306440(#)]]+1`
-/

namespace A156541.P150151590129161993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), A306440 p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A156541.P150151590129161993

namespace A156541

/-- `eq[1, ∏{p}[n+1, A306440(#)]]+1` -/
def P150151590129161993.Spec : Prop :=
  ∀ n, (P150151590129161993.a n : ℤ) = A156541 (n + 1)

end A156541

/-! ## A156541.P6671251607417230597

`eq[A001221(n+1), A156542(n+1)]+1`
-/

namespace A156541.P6671251607417230597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156542 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A156541.P6671251607417230597

namespace A156541

/-- `eq[A001221(n+1), A156542(n+1)]+1` -/
def P6671251607417230597.Spec : Prop :=
  ∀ n, (P6671251607417230597.a n : ℤ) = A156541 (n + 1)

end A156541

/-! ## A156541.P9744476296020001108

`eq[log2(A034444(n+1)), A156542(n+1)]+1`
-/

namespace A156541.P9744476296020001108
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A034444 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156542 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n + 1

end

end A156541.P9744476296020001108

namespace A156541

/-- `eq[log2(A034444(n+1)), A156542(n+1)]+1` -/
def P9744476296020001108.Spec : Prop :=
  ∀ n, (P9744476296020001108.a n : ℤ) = A156541 (n + 1)

end A156541

/-! ## A156541.P12556974515038773006

`eq[A099812(n+1), A156542(2*(n+1))]+1`
-/

namespace A156541.P12556974515038773006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156542 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A156541.P12556974515038773006

namespace A156541

/-- `eq[A099812(n+1), A156542(2*(n+1))]+1` -/
def P12556974515038773006.Spec : Prop :=
  ∀ n, (P12556974515038773006.a n : ℤ) = A156541 (n + 1)

end A156541

/-! ## A156541.P3642607483156528011

`A000463(eq[A099812(n+1), A156542(n+1)])`
-/

namespace A156541.P3642607483156528011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A156541.P3642607483156528011

namespace A156541

/-- `A000463(eq[A099812(n+1), A156542(n+1)])` -/
def P3642607483156528011.Spec : Prop :=
  ∀ n, P3642607483156528011.a n = A156541 (n + 1)

end A156541

/-! ## A156541.P1211582203495253385

`A008619(eq[A099812(n+1), A156542(n+1)])`
-/

namespace A156541.P1211582203495253385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099812 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A156541.P1211582203495253385

namespace A156541

/-- `A008619(eq[A099812(n+1), A156542(n+1)])` -/
def P1211582203495253385.Spec : Prop :=
  ∀ n, P1211582203495253385.a n = A156541 (n + 1)

end A156541

/-!
# A156542: Number of distinct Sophie Germain prime factors of n.

The programs for A156542, the canonical program `A156542.P6738080021665822657` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156542 has offset 1).

The definition of A156542 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A156542.P6738080021665822657

`∑{p}[n+1, A101264(#)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A156542

/-- `∑{p}[n+1, A101264(#)]` -/
def P6738080021665822657.Spec : Prop :=
  ∀ n, P6738080021665822657.a n = A156542 (n + 1)

theorem P6738080021665822657.correct : P6738080021665822657.Spec := by
  intro n
  simp only [A156542, Nat.add_sub_cancel]

end A156542

/-! ## A156542.P11676115117929638900

`∑{d}[1+n, A156660(#)]`
-/

namespace A156542.P11676115117929638900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A156660 d

end

end A156542.P11676115117929638900

namespace A156542

/-- `∑{d}[1+n, A156660(#)]` -/
def P11676115117929638900.Spec : Prop :=
  ∀ n, P11676115117929638900.a n = A156542 (n + 1)

end A156542

/-! ## A156542.P10297419155794255397

`∑{p}[1+n, A101808(#)]`
-/

namespace A156542.P10297419155794255397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A101808 p

end

end A156542.P10297419155794255397

namespace A156542

/-- `∑{p}[1+n, A101808(#)]` -/
def P10297419155794255397.Spec : Prop :=
  ∀ n, P10297419155794255397.a n = A156542 (n + 1)

end A156542

/-! ## A156542.P5494459092057250331

`∑{p}[1+n, A306440(#)]`
-/

namespace A156542.P5494459092057250331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A306440 p

end

end A156542.P5494459092057250331

namespace A156542

/-- `∑{p}[1+n, A306440(#)]` -/
def P5494459092057250331.Spec : Prop :=
  ∀ n, P5494459092057250331.a n = A156542 (n + 1)

end A156542

/-! ## A156542.P15497061680695779646

`∑{p}[n+1, A112448(#)²]`
-/

namespace A156542.P15497061680695779646
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A112448 p ^ 2

end

end A156542.P15497061680695779646

namespace A156542

/-- `∑{p}[n+1, A112448(#)²]` -/
def P15497061680695779646.Spec : Prop :=
  ∀ n, P15497061680695779646.a n = A156542 (n + 1)

end A156542

/-! ## A156542.P1180712950863507673

`∑{p}[n+1, A156707(#)²]`
-/

namespace A156542.P1180712950863507673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A156707 p ^ 2

end

end A156542.P1180712950863507673

namespace A156542

/-- `∑{p}[n+1, A156707(#)²]` -/
def P1180712950863507673.Spec : Prop :=
  ∀ n, P1180712950863507673.a n = A156542 (n + 1)

end A156542

/-! ## A156542.P4255542317387610977

`∑{p}[n+1, A010051(2*#+1)]`
-/

namespace A156542.P4255542317387610977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), A010051 (2 * p + 1)

end

end A156542.P4255542317387610977

namespace A156542

/-- `∑{p}[n+1, A010051(2*#+1)]` -/
def P4255542317387610977.Spec : Prop :=
  ∀ n, P4255542317387610977.a n = A156542 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4255542317387610977.correct : P4255542317387610977.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156542] [A156542.P4255542317387610977.f1, A156542.P4255542317387610977.a, A156542.P6738080021665822657.f1, A156542.P6738080021665822657.a] [A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A101264, A101264.P9977125953316836564.a]

end A156542

/-!
# A156543: Multiplicative closure of primes that are not Sophie Germain primes (A053176).

The programs for A156543, the canonical program `A156543.P5898804048182279516` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156543 has offset 1).

The definition of A156543 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1777 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156543.P5898804048182279516

`eq[0, A156542(n+1)]+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A156543

/-- `eq[0, A156542(n+1)]+1` -/
def P5898804048182279516.Spec : Prop :=
  ∀ n, (P5898804048182279516.a n : ℤ) = A156543 (n + 1)

theorem P5898804048182279516.correct : P5898804048182279516.Spec := by
  intro n
  simp only [A156543, Nat.add_sub_cancel]

end A156543

/-! ## A156543.P4275436147770689786

`eq[3, 3*a(A156542(n))]` with `a(0)=1`
-/

namespace A156543.P4275436147770689786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  3 * f2 (A156542 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A156543.P4275436147770689786

namespace A156543

/-- `eq[3, 3*a(A156542(n))]` -/
def P4275436147770689786.Spec : Prop :=
  ∀ n, (P4275436147770689786.a n : ℤ) = A156543 (n + 1)

end A156543

/-! ## A156543.P3827953528961857811

`record[n-A156542(1+n)*A301269(n)]+1`
-/

namespace A156543.P3827953528961857811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A156542 (1 + n) * A301269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A156543.P3827953528961857811

namespace A156543

/-- `record[n-A156542(1+n)*A301269(n)]+1` -/
def P3827953528961857811.Spec : Prop :=
  ∀ n, P3827953528961857811.a n = A156543 (n + 1)

end A156543

/-! ## A156543.P7634187886217103433

`record[n+1-A081543(n+1)*A156542(n+1)]`
-/

namespace A156543.P7634187886217103433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A081543 (n + 1) * A156542 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156543.P7634187886217103433

namespace A156543

/-- `record[n+1-A081543(n+1)*A156542(n+1)]` -/
def P7634187886217103433.Spec : Prop :=
  ∀ n, P7634187886217103433.a n = A156543 (n + 1)

end A156543

/-! ## A156543.P3324860775578521912

`record[n+1-A156542(n+1)*A166631(n+1)]`
-/

namespace A156543.P3324860775578521912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A156542 (n + 1) * A166631 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156543.P3324860775578521912

namespace A156543

/-- `record[n+1-A156542(n+1)*A166631(n+1)]` -/
def P3324860775578521912.Spec : Prop :=
  ∀ n, P3324860775578521912.a n = A156543 (n + 1)

end A156543

/-! ## A156543.P16080927510441230128

`record[n+1-A156542(n+1)*A228056(n+1)]`
-/

namespace A156543.P16080927510441230128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A156542 (n + 1) * A228056 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156543.P16080927510441230128

namespace A156543

/-- `record[n+1-A156542(n+1)*A228056(n+1)]` -/
def P16080927510441230128.Spec : Prop :=
  ∀ n, P16080927510441230128.a n = A156543 (n + 1)

end A156543

/-! ## A156543.P1047211747800208204

`record[n+1-A156542(n+1)*A183011(n)]`
-/

namespace A156543.P1047211747800208204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A156542 (n + 1) * A183011 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156543.P1047211747800208204

namespace A156543

/-- `record[n+1-A156542(n+1)*A183011(n)]` -/
def P1047211747800208204.Spec : Prop :=
  ∀ n, P1047211747800208204.a n = A156543 (n + 1)

end A156543

/-! ## A156543.P463589480077328226

`∪[A045979(n+1), A350704(n+1)]`
-/

namespace A156543.P463589480077328226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045979 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350704 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A156543.P463589480077328226

namespace A156543

/-- `∪[A045979(n+1), A350704(n+1)]` -/
def P463589480077328226.Spec : Prop :=
  ∀ n, (P463589480077328226.a n : ℤ) = A156543 (n + 1)

end A156543

/-! ## A156543.P3259596724648203983

`record[(n+1)/A301269(n*A156542(n+1))]`
-/

namespace A156543.P3259596724648203983
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A301269 ((n : ℤ) * A156542 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156543.P3259596724648203983

namespace A156543

/-- `record[(n+1)/A301269(n*A156542(n+1))]` -/
def P3259596724648203983.Spec : Prop :=
  ∀ n, P3259596724648203983.a n = (A156543 (n + 1) : ℚ)

end A156543

/-!
# A156549: Race between primes having an odd/even number of zeros in their binary representation.

The programs for A156549, the canonical program `A156549.P10591158611208747863` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156549 has offset 1).

The definition of A156549 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156549.P10591158611208747863

`∑[and(2, A002522(A035103(1+n)))-1]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A156549

/-- `∑[and(2, A002522(A035103(1+n)))-1]` -/
def P10591158611208747863.Spec : Prop :=
  ∀ n, P10591158611208747863.a n = A156549 (n + 1)

theorem P10591158611208747863.correct : P10591158611208747863.Spec := by
  intro n
  simp only [A156549, Nat.add_sub_cancel]

end A156549

/-! ## A156549.P5982401023285898404

`∑[A242179(A000040(1+n)-2)]`
-/

namespace A156549.P5982401023285898404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242179 (A000040 (1 + n) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156549.P5982401023285898404

namespace A156549

/-- `∑[A242179(A000040(1+n)-2)]` -/
def P5982401023285898404.Spec : Prop :=
  ∀ n, P5982401023285898404.a n = A156549 (n + 1)

end A156549

/-! ## A156549.P13579356270172404785

`∑[A242179(eq[1, A001222(n+2)])]`
-/

namespace A156549.P13579356270172404785
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242179 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156549.P13579356270172404785

namespace A156549

/-- `∑[A242179(eq[1, A001222(n+2)])]` -/
def P13579356270172404785.Spec : Prop :=
  ∀ n, P13579356270172404785.a n = A156549 (n + 1)

end A156549

/-! ## A156549.P4836077807154065526

`∑[A242179(record[n/A001222(n+2)])]`
-/

namespace A156549.P4836077807154065526
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A001222 (n + 2) : ℚ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242179 (SequenceMachineLib.roundAway (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156549.P4836077807154065526

namespace A156549

/-- `∑[A242179(record[n/A001222(n+2)])]` -/
def P4836077807154065526.Spec : Prop :=
  ∀ n, P4836077807154065526.a n = A156549 (n + 1)

end A156549

/-! ## A156549.P16256021993234776062

`∑[-A242179(2*A000040(n+1))]`
-/

namespace A156549.P16256021993234776062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A242179 (2 * A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156549.P16256021993234776062

namespace A156549

/-- `∑[-A242179(2*A000040(n+1))]` -/
def P16256021993234776062.Spec : Prop :=
  ∀ n, P16256021993234776062.a n = A156549 (n + 1)

end A156549

/-! ## A156549.P7556067295895287294

`∑[A242179(4*A000040(n+1))]`
-/

namespace A156549.P7556067295895287294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242179 (4 * A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156549.P7556067295895287294

namespace A156549

/-- `∑[A242179(4*A000040(n+1))]` -/
def P7556067295895287294.Spec : Prop :=
  ∀ n, P7556067295895287294.a n = A156549 (n + 1)

end A156549

/-!
# A156550: a(n) = 5*(-1)^n*A078008(n).

The programs for A156550, the canonical program `A156550.P8922869852312838463` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156550 has offset 0).

The definition of A156550 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*(-1)^n*A078008(n)` (program `A156550.P8922869852312838463`, by `A156550.P8922869852312838463.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156550.P5248210036488144078

`ogf((5+5x)/(1+x-2x^2))`
-/

namespace A156550.P5248210036488144078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 5] [1, 1, -2] n

end

end A156550.P5248210036488144078

namespace A156550

/-- `ogf((5+5x)/(1+x-2x^2))` -/
def P5248210036488144078.Spec : Prop :=
  ∀ n, P5248210036488144078.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5248210036488144078.correct : P5248210036488144078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P5248210036488144078.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a]

end A156550

/-! ## A156550.P3745795620616551379

`5*(2+(-2)^n)/3`
-/

namespace A156550.P3745795620616551379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * (2 + (-2) ^ n) : ℚ) / 3

end

end A156550.P3745795620616551379

namespace A156550

/-- `5*(2+(-2)^n)/3` -/
def P3745795620616551379.Spec : Prop :=
  ∀ n, P3745795620616551379.a n = (A156550 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3745795620616551379.correct : P3745795620616551379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P3745795620616551379.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a]

end A156550

/-! ## A156550.P8922869852312838463

`5*(-1)^n*A078008(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156550

/-- `5*(-1)^n*A078008(n)` -/
def P8922869852312838463.Spec : Prop :=
  ∀ n, P8922869852312838463.a n = A156550 n

theorem P8922869852312838463.correct : P8922869852312838463.Spec := by
  intro n
  simp only [A156550]

end A156550

/-! ## A156550.P12269697505292561012

`A140966(n)+A140966(n+2)`
-/

namespace A156550.P12269697505292561012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140966 n + A140966 (n + 2)

end

end A156550.P12269697505292561012

namespace A156550

/-- `A140966(n)+A140966(n+2)` -/
def P12269697505292561012.Spec : Prop :=
  ∀ n, P12269697505292561012.a n = A156550 n

end A156550

/-! ## A156550.P8114017537625669575

`∑[ogf((5+5x)/(1+2x))]`
-/

namespace A156550.P8114017537625669575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 5] [1, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156550.P8114017537625669575

namespace A156550

/-- `∑[ogf((5+5x)/(1+2x))]` -/
def P8114017537625669575.Spec : Prop :=
  ∀ n, P8114017537625669575.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8114017537625669575.correct : P8114017537625669575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P8114017537625669575.f1, A156550.P8114017537625669575.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a]

end A156550

/-! ## A156550.P8563768284546595415

`2*(5-a(n-1))` with `a(0)=5`
-/

namespace A156550.P8563768284546595415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  2 * (5 - a (n - 1))

end

end A156550.P8563768284546595415

namespace A156550

/-- `2*(5-a(n-1))` -/
def P8563768284546595415.Spec : Prop :=
  ∀ n, P8563768284546595415.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8563768284546595415.correct : P8563768284546595415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P8563768284546595415.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a]

end A156550

/-! ## A156550.P16247952146995744359

`10-(a(n-1)+a(n-1))` with `a(0)=5`
-/

namespace A156550.P16247952146995744359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  10 - (a (n - 1) + a (n - 1))

end

end A156550.P16247952146995744359

namespace A156550

/-- `10-(a(n-1)+a(n-1))` -/
def P16247952146995744359.Spec : Prop :=
  ∀ n, P16247952146995744359.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16247952146995744359.correct : P16247952146995744359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P16247952146995744359.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a]

end A156550

/-! ## A156550.P11219562418614352935

`10-a(n-1)-a(n-1)` with `a(0)=5`
-/

namespace A156550.P11219562418614352935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  10 - a (n - 1) - a (n - 1)

end

end A156550.P11219562418614352935

namespace A156550

/-- `10-a(n-1)-a(n-1)` -/
def P11219562418614352935.Spec : Prop :=
  ∀ n, P11219562418614352935.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11219562418614352935.correct : P11219562418614352935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P11219562418614352935.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a]

end A156550

/-! ## A156550.P14307811605406819136

`6-A083581(n)`
-/

namespace A156550.P14307811605406819136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - A083581 n

end

end A156550.P14307811605406819136

namespace A156550

/-- `6-A083581(n)` -/
def P14307811605406819136.Spec : Prop :=
  ∀ n, P14307811605406819136.a n = A156550 n

end A156550

/-! ## A156550.P9981046197953716474

`5*A151575(n)`
-/

namespace A156550.P9981046197953716474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A151575 n

end

end A156550.P9981046197953716474

namespace A156550

/-- `5*A151575(n)` -/
def P9981046197953716474.Spec : Prop :=
  ∀ n, P9981046197953716474.a n = A156550 n

/-- Found by the tactic `unfold_references`. -/
theorem P9981046197953716474.correct : P9981046197953716474.Spec := by
  intro n
  simp only [A156550, Nat.add_sub_cancel, A156550.P9981046197953716474.a, A156550.P8922869852312838463.a, A078008, A078008.P1209086084566211837.a, A151575, A151575.P12730425805375642226.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156550

/-! ## A156550.P13163402980669335350

`5-A140360(n+1)`
-/

namespace A156550.P13163402980669335350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - A140360 (n + 1)

end

end A156550.P13163402980669335350

namespace A156550

/-- `5-A140360(n+1)` -/
def P13163402980669335350.Spec : Prop :=
  ∀ n, P13163402980669335350.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13163402980669335350.correct : P13163402980669335350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P13163402980669335350.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a, A140360, A140360.P2514951082004527429.a]

end A156550

/-! ## A156550.P1662793448733000204

`5*(A140966(n)-1)`
-/

namespace A156550.P1662793448733000204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A140966 n - 1)

end

end A156550.P1662793448733000204

namespace A156550

/-- `5*(A140966(n)-1)` -/
def P1662793448733000204.Spec : Prop :=
  ∀ n, P1662793448733000204.a n = A156550 n

end A156550

/-! ## A156550.P1318185830641884053

`5*(2-A084247(n))`
-/

namespace A156550.P1318185830641884053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (2 - A084247 n)

end

end A156550.P1318185830641884053

namespace A156550

/-- `5*(2-A084247(n))` -/
def P1318185830641884053.Spec : Prop :=
  ∀ n, P1318185830641884053.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1318185830641884053.correct : P1318185830641884053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P1318185830641884053.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a, A084247, A084247.P3128533902584007237.a]

end A156550

/-! ## A156550.P11284730092246657929

`5*A078052(2*n)`
-/

namespace A156550.P11284730092246657929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A078052 (2 * n)

end

end A156550.P11284730092246657929

namespace A156550

/-- `5*A078052(2*n)` -/
def P11284730092246657929.Spec : Prop :=
  ∀ n, P11284730092246657929.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11284730092246657929.correct : P11284730092246657929.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P11284730092246657929.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a, A078052, A078052.P14146460986155352914.a]

end A156550

/-! ## A156550.P13352969628102904647

`5*(5-A268741(n))`
-/

namespace A156550.P13352969628102904647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (5 - A268741 n)

end

end A156550.P13352969628102904647

namespace A156550

/-- `5*(5-A268741(n))` -/
def P13352969628102904647.Spec : Prop :=
  ∀ n, P13352969628102904647.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13352969628102904647.correct : P13352969628102904647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P13352969628102904647.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a, A268741, A268741.P17593506076934876424.a]

end A156550

/-! ## A156550.P5990259387843875890

`∑[∑[5*A110164(n)]]`
-/

namespace A156550.P5990259387843875890
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A110164 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156550.P5990259387843875890

namespace A156550

/-- `∑[∑[5*A110164(n)]]` -/
def P5990259387843875890.Spec : Prop :=
  ∀ n, P5990259387843875890.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5990259387843875890.correct : P5990259387843875890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P5990259387843875890.f2, A156550.P5990259387843875890.f1, A156550.P5990259387843875890.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a, A110164, A110164.P17648169991732480712.a]

end A156550

/-! ## A156550.P16297057369290220390

`∑[A166577(n+1)]+1`
-/

namespace A156550.P16297057369290220390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166577 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A156550.P16297057369290220390

namespace A156550

/-- `∑[A166577(n+1)]+1` -/
def P16297057369290220390.Spec : Prop :=
  ∀ n, P16297057369290220390.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16297057369290220390.correct : P16297057369290220390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P16297057369290220390.f1, A156550.P16297057369290220390.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a, A166577, A166577.P9230009597429344105.a]

end A156550

/-! ## A156550.P17909238798283622756

`A083581(n+1)/2+2`
-/

namespace A156550.P17909238798283622756
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083581 (n + 1) : ℚ) / 2 + 2

end

end A156550.P17909238798283622756

namespace A156550

/-- `A083581(n+1)/2+2` -/
def P17909238798283622756.Spec : Prop :=
  ∀ n, P17909238798283622756.a n = (A156550 n : ℚ)

end A156550

/-! ## A156550.P6658777631101848454

`(-2)^n+A077925(n)+3`
-/

namespace A156550.P6658777631101848454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n + (A077925 n + 3)

end

end A156550.P6658777631101848454

namespace A156550

/-- `(-2)^n+A077925(n)+3` -/
def P6658777631101848454.Spec : Prop :=
  ∀ n, P6658777631101848454.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6658777631101848454.correct : P6658777631101848454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P6658777631101848454.a, A156550.P8922869852312838463.a] [A077925, A077925.P10800266129172453191.a, A078008, A078008.P1209086084566211837.a]

end A156550

/-! ## A156550.P4427401331795937798

`5-(a(n-1)-A140360(n))` with `a(0)=5`
-/

namespace A156550.P4427401331795937798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  5 - (a (n - 1) - A140360 n)

end

end A156550.P4427401331795937798

namespace A156550

/-- `5-(a(n-1)-A140360(n))` -/
def P4427401331795937798.Spec : Prop :=
  ∀ n, P4427401331795937798.a n = A156550 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4427401331795937798.correct : P4427401331795937798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156550] [A156550.P4427401331795937798.a, A156550.P8922869852312838463.a] [A078008, A078008.P1209086084566211837.a, A140360, A140360.P2514951082004527429.a]

end A156550

/-!
# A156551: Period 10: repeat [8, 6, 0, 4, 2, 2, 4, 0, 6, 8].

The programs for A156551, the canonical program `A156551.P1471451820357849379` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156551 has offset 0).

The definition of A156551 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A156551.anchor (n : ℕ) : A156551 n = [8, 6, 0, 4, 2, 2, 4, 0, 6, 8].getD (n % 10) 0` in `Proof.A156.A156551`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156551.P1471451820357849379

`ogf((8-2x+2x^2+2x^3+2x^5+2x^6-2x^7+8x^8)/(1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156551

/-- `ogf((8-2x+2x^2+2x^3+2x^5+2x^6-2x^7+8x^8)/(1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^8-x^9))` -/
def P1471451820357849379.Spec : Prop :=
  ∀ n, P1471451820357849379.a n = A156551 n

theorem P1471451820357849379.correct : P1471451820357849379.Spec := by
  intro n
  simp only [A156551]

end A156551

/-!
# A156552: Unary-encoded compressed factorization of natural numbers.

The programs for A156552, the canonical program `A156552.P8999755264744801691` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156552 has offset 1).

The definition of A156552 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A156552.P4268073137713085227

`A005941(n+1)-1`
-/

namespace A156552.P4268073137713085227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005941 (n + 1) - 1

end

end A156552.P4268073137713085227

namespace A156552

/-- `A005941(n+1)-1` -/
def P4268073137713085227.Spec : Prop :=
  ∀ n, P4268073137713085227.a n = A156552 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4268073137713085227.correct : P4268073137713085227.Spec := by
  intro n
  simp only [A156552, Nat.add_sub_cancel, A156552.P4268073137713085227.a, A156552.P8999755264744801691.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A005941, A005941.P17275936780034543328.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A049084, A049084.P10934933317972537770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A156552

/-! ## A156552.P12865286815621377733

`A048675(n+1)+A323905(n+1)`
-/

namespace A156552.P12865286815621377733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048675 (n + 1) + A323905 (n + 1)

end

end A156552.P12865286815621377733

namespace A156552

/-- `A048675(n+1)+A323905(n+1)` -/
def P12865286815621377733.Spec : Prop :=
  ∀ n, P12865286815621377733.a n = A156552 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12865286815621377733.correct : P12865286815621377733.Spec := by
  intro n
  simp only [A156552, Nat.add_sub_cancel, A156552.P12865286815621377733.a, A156552.P8999755264744801691.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A048675, A048675.P14660327672949980217.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A323905, A323905.P339970777162455812.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A032742, A032742.P14489579072839730134.a, A055396, A055396.P17826085050628259744.a, A087207, A087207.P11502774318173954539.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A049084, A049084.P10934933317972537770.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A156552

/-! ## A156552.P8999755264744801691

`A000079(A001222(n+1)+A061395(n+1)-2)+a(A052126(n+1)-1)` with `a(0)=0`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A156552

/-- `A000079(A001222(n+1)+A061395(n+1)-2)+a(A052126(n+1)-1)` -/
def P8999755264744801691.Spec : Prop :=
  ∀ n, P8999755264744801691.a n = A156552 (n + 1)

theorem P8999755264744801691.correct : P8999755264744801691.Spec := by
  intro n
  simp only [A156552, Nat.add_sub_cancel]

end A156552

/-! ## A156552.P14881012306267257267

`A003188(A243354(n+1))`
-/

namespace A156552.P14881012306267257267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003188 (A243354 (n + 1)).toNat

end

end A156552.P14881012306267257267

namespace A156552

/-- `A003188(A243354(n+1))` -/
def P14881012306267257267.Spec : Prop :=
  ∀ n, P14881012306267257267.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P341949941346897231

`A364559(1+n)+n`
-/

namespace A156552.P341949941346897231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364559 (1 + n) + (n : ℤ)

end

end A156552.P341949941346897231

namespace A156552

/-- `A364559(1+n)+n` -/
def P341949941346897231.Spec : Prop :=
  ∀ n, P341949941346897231.a n = A156552 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P341949941346897231.correct : P341949941346897231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156552] [A156552.P341949941346897231.a, A156552.P8999755264744801691.a] [A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A364559, A364559.P17766999660544483635.a, A005941, A005941.P17275936780034543328.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A049084, A049084.P10934933317972537770.a]

end A156552

/-! ## A156552.P15404511479946620122

`∑{d}[n+1, A297112(#)]`
-/

namespace A156552.P15404511479946620122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A297112 d

end

end A156552.P15404511479946620122

namespace A156552

/-- `∑{d}[n+1, A297112(#)]` -/
def P15404511479946620122.Spec : Prop :=
  ∀ n, P15404511479946620122.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P13763172705343920976

`A297168(n+1)+A297112(n+1)`
-/

namespace A156552.P13763172705343920976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297168 (n + 1) + A297112 (n + 1)

end

end A156552.P13763172705343920976

namespace A156552

/-- `A297168(n+1)+A297112(n+1)` -/
def P13763172705343920976.Spec : Prop :=
  ∀ n, P13763172705343920976.a n = A156552 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13763172705343920976.correct : P13763172705343920976.Spec := by
  intro n
  simp only [A156552, Nat.add_sub_cancel, A156552.P13763172705343920976.a, A156552.P8999755264744801691.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A297112, A297112.P11559940049491738029.f1, A297112.P11559940049491738029.a, A297168, A297168.P17205494295370266601.a, A006530, A006530.P7497384957521200611.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A049084, A049084.P10934933317972537770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A156552

/-! ## A156552.P2337726281775628956

`A324865(n+1)+A323244(n+1)`
-/

namespace A156552.P2337726281775628956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324865 (n + 1) + A323244 (n + 1)

end

end A156552.P2337726281775628956

namespace A156552

/-- `A324865(n+1)+A323244(n+1)` -/
def P2337726281775628956.Spec : Prop :=
  ∀ n, P2337726281775628956.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P18334096352099626796

`xor(A005941(n+1), A038712(n+1))`
-/

namespace A156552.P18334096352099626796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A005941 (n + 1)) (A038712 (n + 1))

end

end A156552.P18334096352099626796

namespace A156552

/-- `xor(A005941(n+1), A038712(n+1))` -/
def P18334096352099626796.Spec : Prop :=
  ∀ n, P18334096352099626796.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P17883988123376696038

`A323905(2*(n+1))-A323905(n+1)`
-/

namespace A156552.P17883988123376696038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323905 (2 * (n + 1)) - A323905 (n + 1)

end

end A156552.P17883988123376696038

namespace A156552

/-- `A323905(2*(n+1))-A323905(n+1)` -/
def P17883988123376696038.Spec : Prop :=
  ∀ n, P17883988123376696038.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P2446186192230301972

`2*A324104(n+1)-A324103(n+1)`
-/

namespace A156552.P2446186192230301972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A324104 (n + 1) - A324103 (n + 1)

end

end A156552.P2446186192230301972

namespace A156552

/-- `2*A324104(n+1)-A324103(n+1)` -/
def P2446186192230301972.Spec : Prop :=
  ∀ n, P2446186192230301972.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P612844187949391097

`∑{d}[n+1, A055615(#)*A329372((n+1)/#)]`
-/

namespace A156552.P612844187949391097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A329372 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A156552.P612844187949391097

namespace A156552

/-- `∑{d}[n+1, A055615(#)*A329372((n+1)/#)]` -/
def P612844187949391097.Spec : Prop :=
  ∀ n, P612844187949391097.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P9209719124123060836

`(A322993(2*(n+1))-1)/2`
-/

namespace A156552.P9209719124123060836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322993 (2 * (n + 1)) - 1 : ℚ) / 2

end

end A156552.P9209719124123060836

namespace A156552

/-- `(A322993(2*(n+1))-1)/2` -/
def P9209719124123060836.Spec : Prop :=
  ∀ n, P9209719124123060836.a n = (A156552 (n + 1) : ℚ)

end A156552

/-! ## A156552.P17090638817832807474

`A323243(n+1)-A324865(n+1)`
-/

namespace A156552.P17090638817832807474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323243 (n + 1) - A324865 (n + 1)

end

end A156552.P17090638817832807474

namespace A156552

/-- `A323243(n+1)-A324865(n+1)` -/
def P17090638817832807474.Spec : Prop :=
  ∀ n, P17090638817832807474.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P7442367073690157523

`xor(A324865(n+1), A324867(n+1))`
-/

namespace A156552.P7442367073690157523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A324865 (n + 1)) (A324867 (n + 1))

end

end A156552.P7442367073690157523

namespace A156552

/-- `xor(A324865(n+1), A324867(n+1))` -/
def P7442367073690157523.Spec : Prop :=
  ∀ n, P7442367073690157523.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P17719128513822155418

`(A323244(n+1)+A323243(n+1))/2`
-/

namespace A156552.P17719128513822155418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A323244 (n + 1) + A323243 (n + 1) : ℚ) / 2

end

end A156552.P17719128513822155418

namespace A156552

/-- `(A323244(n+1)+A323243(n+1))/2` -/
def P17719128513822155418.Spec : Prop :=
  ∀ n, P17719128513822155418.a n = (A156552 (n + 1) : ℚ)

end A156552

/-! ## A156552.P12605509201132733452

`(A324815(n+1)+A324716(n+1))/2`
-/

namespace A156552.P12605509201132733452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A324815 (n + 1) + A324716 (n + 1) : ℚ) / 2

end

end A156552.P12605509201132733452

namespace A156552

/-- `(A324815(n+1)+A324716(n+1))/2` -/
def P12605509201132733452.Spec : Prop :=
  ∀ n, P12605509201132733452.a n = (A156552 (n + 1) : ℚ)

end A156552

/-! ## A156552.P10534827992686417195

`A324398(n+1)+A324866(n+1)-A324865(n+1)`
-/

namespace A156552.P10534827992686417195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324398 (n + 1) + (A324866 (n + 1) - A324865 (n + 1))

end

end A156552.P10534827992686417195

namespace A156552

/-- `A324398(n+1)+A324866(n+1)-A324865(n+1)` -/
def P10534827992686417195.Spec : Prop :=
  ∀ n, P10534827992686417195.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P5783321307506468447

`A292382(n+1)+A292380(n+1)`
-/

namespace A156552.P5783321307506468447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292382 (n + 1) + A292380 (n + 1)

end

end A156552.P5783321307506468447

namespace A156552

/-- `A292382(n+1)+A292380(n+1)` -/
def P5783321307506468447.Spec : Prop :=
  ∀ n, P5783321307506468447.a n = A156552 (n + 1)

end A156552

/-! ## A156552.P7761762645163468326

`A305418(A091202(n+1))`
-/

namespace A156552.P7761762645163468326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305418 (A091202 (n + 1)).toNat

end

end A156552.P7761762645163468326

namespace A156552

/-- `A305418(A091202(n+1))` -/
def P7761762645163468326.Spec : Prop :=
  ∀ n, P7761762645163468326.a n = A156552 (n + 1)

end A156552

/-!
# A156553: Primes where the first digit is not a prime but all the other digits are primes.

The programs for A156553, there is no canonical definition to state claims against.
-/

/-! ## A156553.P10664194383427357197

`∩[A077390(n+1), A125524(n+2)]`
-/

namespace A156553.P10664194383427357197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125524 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156553.P10664194383427357197

/-! ## A156553.P18079203839060198655

`∩[A092626(n+1), A125524(n+2)]`
-/

namespace A156553.P18079203839060198655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125524 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156553.P18079203839060198655

/-! ## A156553.P345120502508051457

`∩[A125524(n+2), p?[n*A276729(n)]]`
-/

namespace A156553.P345120502508051457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125524 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A276729 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156553.P345120502508051457

/-! ## A156553.P14195570081103908577

`∩[A092626(n+1), A167415(n+1)]`
-/

namespace A156553.P14195570081103908577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167415 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156553.P14195570081103908577

/-! ## A156553.P15412223449369806440

`∩[A092626(n+1), A262210(n+1)]`
-/

namespace A156553.P15412223449369806440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092626 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262210 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156553.P15412223449369806440

/-!
# A156554: The number of integer sequences of length d = 2n+1 such that the sum of the terms is 0 and the sum of the absolute values of the terms is d-1.

The programs for A156554, there is no canonical definition to state claims against.
-/

/-! ## A156554.P14907804643784556457

`A103881(A276819(n))`
-/

namespace A156554.P14907804643784556457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103881 (A276819 n).toNat

end

end A156554.P14907804643784556457

/-!
# A156555: Primes of the form 3^k - 4.

The programs for A156555, there is no canonical definition to state claims against.
-/

/-! ## A156555.P12616296804408168121

`3^A058959(n+1)-4`
-/

namespace A156555.P12616296804408168121
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A058959 (n + 1) : ℤ) - 4

end

end A156555.P12616296804408168121

/-! ## A156555.P13808767906049545946

`A058481(A058959(n+1))-2`
-/

namespace A156555.P13808767906049545946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058481 (A058959 (n + 1)).toNat - 2

end

end A156555.P13808767906049545946

/-! ## A156555.P10628677006551328995

`∩[A168611(n), A363998(n+1)]`
-/

namespace A156555.P10628677006551328995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168611 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363998 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156555.P10628677006551328995

/-!
# A156556: a(n) = Sum_{k=1..n} (n^k mod (n+k)).

The programs for A156556, the canonical program `A156556.P5571663960046990727` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156556 has offset 0).

The definition of A156556 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, (n^(#+1))%(n+#+1)]` (program `A156556.P5571663960046990727`, by `A156556.P5571663960046990727.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156556.P5571663960046990727

`∑{#}[n-1, (n^(#+1))%(n+#+1)]`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156556

/-- `∑{#}[n-1, (n^(#+1))%(n+#+1)]` -/
def P5571663960046990727.Spec : Prop :=
  ∀ n, (P5571663960046990727.a n : ℤ) = A156556 n

theorem P5571663960046990727.correct : P5571663960046990727.Spec := by
  intro n
  simp only [A156556]

end A156556

/-!
# A156557: Primes of the form Sum_{k=1..m} (m^k mod (m+k)).

The programs for A156557, there is no canonical definition to state claims against.
-/

/-! ## A156557.P8577364885954732889

`filter[A156556(n+2), A080339(#)]`
-/

namespace A156557.P8577364885954732889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156556 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A156557.P8577364885954732889

/-! ## A156557.P16247591001877368083

`filter[A156556(n+2), A192280(#)]`
-/

namespace A156557.P16247591001877368083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156556 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A192280 (f1 j).toNat = 1) n)

end

end A156557.P16247591001877368083

/-!
# A156558: a(n) = Sum_{k=1..n} (n^k mod (n-k+1)).

The programs for A156558, the canonical program `A156558.P12226381028432636544` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156558 has offset 0).

The definition of A156558 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, (n^(#+1))%(n-#)]` (program `A156558.P12226381028432636544`, by `A156558.P12226381028432636544.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156558.P12226381028432636544

`∑{#}[n-1, (n^(#+1))%(n-#)]`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156558

/-- `∑{#}[n-1, (n^(#+1))%(n-#)]` -/
def P12226381028432636544.Spec : Prop :=
  ∀ n, P12226381028432636544.a n = A156558 n

theorem P12226381028432636544.correct : P12226381028432636544.Spec := by
  intro n
  simp only [A156558]

end A156558

/-! ## A156558.P18036123710838527254

`∑{#}[n-1, (n^(#+1))%(n-(#+1)+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A156558.P18036123710838527254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Int.tmod (n ^ (k + 1) : ℤ) ((n : ℤ) - (k + 1 : ℤ) + 1)

end

end A156558.P18036123710838527254

namespace A156558

/-- `∑{#}[n-1, (n^(#+1))%(n-(#+1)+1)]` -/
def P18036123710838527254.Spec : Prop :=
  ∀ n, P18036123710838527254.a n = A156558 n

/-- Found by the tactic `unfold_ring`. -/
theorem P18036123710838527254.correct : P18036123710838527254.Spec := by
  intro n
  simp only [A156558, Nat.add_sub_cancel, A156558.P18036123710838527254.f1, A156558.P18036123710838527254.a, A156558.P12226381028432636544.f1, A156558.P12226381028432636544.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A156558

/-!
# A156560: Primes of the form 2^n-5.

The programs for A156560, there is no canonical definition to state claims against.
-/

/-! ## A156560.P10850470696940671742

`2^A059608(n+1)-5`
-/

namespace A156560.P10850470696940671742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A059608 (n + 1) : ℤ) - 5

end

end A156560.P10850470696940671742

/-! ## A156560.P10348771111075185662

`A168616(A059608(n+1))`
-/

namespace A156560.P10348771111075185662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168616 (A059608 (n + 1)).toNat

end

end A156560.P10348771111075185662

/-! ## A156560.P3620719161722630937

`∩[A165255(n+1), A168616(n)]`
-/

namespace A156560.P3620719161722630937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165255 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168616 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156560.P3620719161722630937

/-! ## A156560.P15373125017993907223

`∩[A181741(n+1), A168616(n)]`
-/

namespace A156560.P15373125017993907223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181741 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168616 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156560.P15373125017993907223

/-! ## A156560.P11610460682889124226

`∩[A181741(n+1), A185647(n)+1]`
-/

namespace A156560.P11610460682889124226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181741 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185647 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156560.P11610460682889124226

/-!
# A156561: Floor(Fibonacci(2n+1)/9).

The programs for A156561, the canonical program `A156561.P4009573447569582777` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156561 has offset 0).

The definition of A156561 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(A000045(2*n+1)/9)` (program `A156561.P4009573447569582777`, by `A156561.P4009573447569582777.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156561.P6186296288781561187

`floor(A122367(n)/9)`
-/

namespace A156561.P6186296288781561187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A122367 n : ℚ) / 9⌋

end

end A156561.P6186296288781561187

namespace A156561

/-- `floor(A122367(n)/9)` -/
def P6186296288781561187.Spec : Prop :=
  ∀ n, P6186296288781561187.a n = A156561 n

end A156561

/-! ## A156561.P4626522105623177338

`floor(A001519(n+1)/9)`
-/

namespace A156561.P4626522105623177338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001519 (n + 1) : ℚ) / 9⌋

end

end A156561.P4626522105623177338

namespace A156561

/-- `floor(A001519(n+1)/9)` -/
def P4626522105623177338.Spec : Prop :=
  ∀ n, P4626522105623177338.a n = A156561 n

end A156561

/-! ## A156561.P4009573447569582777

`floor(A000045(2*n+1)/9)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156561

/-- `floor(A000045(2*n+1)/9)` -/
def P4009573447569582777.Spec : Prop :=
  ∀ n, P4009573447569582777.a n = A156561 n

theorem P4009573447569582777.correct : P4009573447569582777.Spec := by
  intro n
  simp only [A156561]

end A156561

/-! ## A156561.P12681166652873325028

`(A000045(2*n+1)-A154811(n))/9`
-/

namespace A156561.P12681166652873325028
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (2 * n + 1) - A154811 n : ℚ) / 9

end

end A156561.P12681166652873325028

namespace A156561

/-- `(A000045(2*n+1)-A154811(n))/9` -/
def P12681166652873325028.Spec : Prop :=
  ∀ n, P12681166652873325028.a n = (A156561 n : ℚ)

end A156561

/-! ## A156561.P3811134040188144474

`∑[round(round(A001611(2*n)/3)/3)]`
-/

namespace A156561.P3811134040188144474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.roundAway ((A001611 (2 * n) : ℚ) / 3) : ℚ) / 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156561.P3811134040188144474

namespace A156561

/-- `∑[round(round(A001611(2*n)/3)/3)]` -/
def P3811134040188144474.Spec : Prop :=
  ∀ n, P3811134040188144474.a n = A156561 n

end A156561

/-! ## A156561.P6837908494972677907

`floor(record[a(n-2)-a(n-1)]/9)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A156561.P6837908494972677907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 9⌋

end

end A156561.P6837908494972677907

namespace A156561

/-- `floor(record[a(n-2)-a(n-1)]/9)` -/
def P6837908494972677907.Spec : Prop :=
  ∀ n, P6837908494972677907.a n = A156561 n

end A156561

/-! ## A156561.P12788159746348457410

`floor(A027941(n)/9)`
-/

namespace A156561.P12788159746348457410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A027941 n : ℚ) / 9⌋

end

end A156561.P12788159746348457410

namespace A156561

/-- `floor(A027941(n)/9)` -/
def P12788159746348457410.Spec : Prop :=
  ∀ n, P12788159746348457410.a n = A156561 n

end A156561

/-! ## A156561.P14703121899604557013

`floor(Δ[A001906(n)/9])`
-/

namespace A156561.P14703121899604557013
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001906 n : ℚ) / 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A156561.P14703121899604557013

namespace A156561

/-- `floor(Δ[A001906(n)/9])` -/
def P14703121899604557013.Spec : Prop :=
  ∀ n, P14703121899604557013.a n = A156561 n

end A156561

/-! ## A156561.P10614760935967124779

`floor(Δ[A055588(n)/9])`
-/

namespace A156561.P10614760935967124779
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055588 n : ℚ) / 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A156561.P10614760935967124779

namespace A156561

/-- `floor(Δ[A055588(n)/9])` -/
def P10614760935967124779.Spec : Prop :=
  ∀ n, P10614760935967124779.a n = A156561 n

end A156561

/-! ## A156561.P13139470403416237294

`floor(∑[A000045(2*n)]/9)`
-/

namespace A156561.P13139470403416237294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 9⌋

end

end A156561.P13139470403416237294

namespace A156561

/-- `floor(∑[A000045(2*n)]/9)` -/
def P13139470403416237294.Spec : Prop :=
  ∀ n, P13139470403416237294.a n = A156561 n

end A156561

/-! ## A156561.P2178619383742597237

`floor(A000071(2*n+1)/9)`
-/

namespace A156561.P2178619383742597237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000071 (2 * n + 1) : ℚ) / 9⌋

end

end A156561.P2178619383742597237

namespace A156561

/-- `floor(A000071(2*n+1)/9)` -/
def P2178619383742597237.Spec : Prop :=
  ∀ n, P2178619383742597237.a n = A156561 n

end A156561

/-! ## A156561.P284243660647256891

`floor(A005247(2*n+1)/9)`
-/

namespace A156561.P284243660647256891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005247 (2 * n + 1) : ℚ) / 9⌋

end

end A156561.P284243660647256891

namespace A156561

/-- `floor(A005247(2*n+1)/9)` -/
def P284243660647256891.Spec : Prop :=
  ∀ n, P284243660647256891.a n = A156561 n

end A156561

/-! ## A156561.P462301671490694384

`floor(A097896(2*n+1)/9)`
-/

namespace A156561.P462301671490694384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A097896 (2 * n + 1) : ℚ) / 9⌋

end

end A156561.P462301671490694384

namespace A156561

/-- `floor(A097896(2*n+1)/9)` -/
def P462301671490694384.Spec : Prop :=
  ∀ n, P462301671490694384.a n = A156561 n

end A156561

/-! ## A156561.P13561711805071610224

`floor(A167816(2*n+1)/9)`
-/

namespace A156561.P13561711805071610224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A167816 (2 * n + 1) : ℚ) / 9⌋

end

end A156561.P13561711805071610224

namespace A156561

/-- `floor(A167816(2*n+1)/9)` -/
def P13561711805071610224.Spec : Prop :=
  ∀ n, P13561711805071610224.a n = A156561 n

end A156561

/-! ## A156561.P5475405903773939364

`floor(record[A000045(xor(1, n))-1]/9)`
-/

namespace A156561.P5475405903773939364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.xor 1 n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 9⌋

end

end A156561.P5475405903773939364

namespace A156561

/-- `floor(record[A000045(xor(1, n))-1]/9)` -/
def P5475405903773939364.Spec : Prop :=
  ∀ n, P5475405903773939364.a n = A156561 n

end A156561

/-! ## A156561.P3574997531792076682

`floor(xor(-1, -A000045(n+1+n))/9)`
-/

namespace A156561.P3574997531792076682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.xor (-1) (-A000045 (n + 1 + n)) : ℚ) / 9⌋

end

end A156561.P3574997531792076682

namespace A156561

/-- `floor(xor(-1, -A000045(n+1+n))/9)` -/
def P3574997531792076682.Spec : Prop :=
  ∀ n, P3574997531792076682.a n = A156561 n

end A156561

/-! ## A156561.P15608136378134933832

`floor(floor(A000045(A005408(n))/3)/3)`
-/

namespace A156561.P15608136378134933832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A000045 (A005408 n).toNat : ℚ) / 3⌋ : ℚ) / 3⌋

end

end A156561.P15608136378134933832

namespace A156561

/-- `floor(floor(A000045(A005408(n))/3)/3)` -/
def P15608136378134933832.Spec : Prop :=
  ∀ n, P15608136378134933832.a n = A156561 n

end A156561

/-! ## A156561.P16293120380615888762

`floor(A006355(2*(n+1))/18)`
-/

namespace A156561.P16293120380615888762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A006355 (2 * (n + 1)) : ℚ) / 18⌋

end

end A156561.P16293120380615888762

namespace A156561

/-- `floor(A006355(2*(n+1))/18)` -/
def P16293120380615888762.Spec : Prop :=
  ∀ n, P16293120380615888762.a n = A156561 n

end A156561

/-!
# A156562: a(n) = (-1)^n*Sum_{k=1..n} A054353(k)*(-1)^k.

The programs for A156562, the canonical program `A156562.P3592564537652149873` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156562 has offset 1).

The definition of A156562 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156562.P14057091825678381329

`runs[a(n-gcd(2, a(a(n-2))))+1]+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A156562.P14057091825678381329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - Nat.gcd 2 (f1 (f1 (n - 2)))) + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + a (n - 2)

end

end A156562.P14057091825678381329

namespace A156562

/-- `runs[a(n-gcd(2, a(a(n-2))))+1]+a(n-2)` -/
def P14057091825678381329.Spec : Prop :=
  ∀ n, (P14057091825678381329.a n : ℤ) = A156562 (n + 1)

end A156562

/-! ## A156562.P8939106049777762771

`A006928(n)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A156562.P8939106049777762771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A006928 n + a (n - 2)

end

end A156562.P8939106049777762771

namespace A156562

/-- `A006928(n)+a(n-2)` -/
def P8939106049777762771.Spec : Prop :=
  ∀ n, P8939106049777762771.a n = A156562 (n + 1)

end A156562

/-! ## A156562.P4681003121055028524

`A078880(n)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A156562.P4681003121055028524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A078880 n + a (n - 2)

end

end A156562.P4681003121055028524

namespace A156562

/-- `A078880(n)+a(n-2)` -/
def P4681003121055028524.Spec : Prop :=
  ∀ n, P4681003121055028524.a n = A156562 (n + 1)

end A156562

/-! ## A156562.P13761276420677417793

`∑[(-1)^n*A074272(n+1)]`
-/

namespace A156562.P13761276420677417793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A074272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156562.P13761276420677417793

namespace A156562

/-- `∑[(-1)^n*A074272(n+1)]` -/
def P13761276420677417793.Spec : Prop :=
  ∀ n, P13761276420677417793.a n = A156562 (n + 1)

end A156562

/-! ## A156562.P2800310892168188866

`A054353(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A156562.P2800310892168188866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A054353 (n + 1) - a (n - 1)

end

end A156562.P2800310892168188866

namespace A156562

/-- `A054353(n+1)-a(n-1)` -/
def P2800310892168188866.Spec : Prop :=
  ∀ n, P2800310892168188866.a n = A156562 (n + 1)

end A156562

/-! ## A156562.P17991812878983862068

`A000002(n+1)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A156562.P17991812878983862068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A000002 (n + 1) + a (n - 2)

end

end A156562.P17991812878983862068

namespace A156562

/-- `A000002(n+1)+a(n-2)` -/
def P17991812878983862068.Spec : Prop :=
  ∀ n, P17991812878983862068.a n = A156562 (n + 1)

end A156562

/-! ## A156562.P3592564537652149873

`a(n-2)+a(A156351(n)%2)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156562

/-- `a(n-2)+a(A156351(n)%2)` -/
def P3592564537652149873.Spec : Prop :=
  ∀ n, (P3592564537652149873.a n : ℤ) = A156562 (n + 1)

theorem P3592564537652149873.correct : P3592564537652149873.Spec := by
  intro n
  simp only [A156562, Nat.add_sub_cancel]

end A156562

/-! ## A156562.P7679089388010932728

`a(n-2)+gcd(2, A156253(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A156562.P7679089388010932728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + Int.gcd 2 (A156253 (n + 1))

end

end A156562.P7679089388010932728

namespace A156562

/-- `a(n-2)+gcd(2, A156253(n+1))` -/
def P7679089388010932728.Spec : Prop :=
  ∀ n, (P7679089388010932728.a n : ℤ) = A156562 (n + 1)

end A156562

/-! ## A156562.P13648633024562977810

`a(n-2)+2-A078650(n+1)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A156562.P13648633024562977810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 2) + (2 - A078650 (n + 1))

end

end A156562.P13648633024562977810

namespace A156562

/-- `a(n-2)+2-A078650(n+1)` -/
def P13648633024562977810.Spec : Prop :=
  ∀ n, P13648633024562977810.a n = A156562 (n + 1)

end A156562

/-! ## A156562.P17411669676729182995

`a(n-2)+char[A013948(n+1)-1]+1` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A156562.P17411669676729182995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013948 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 2) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1)

end

end A156562.P17411669676729182995

namespace A156562

/-- `a(n-2)+char[A013948(n+1)-1]+1` -/
def P17411669676729182995.Spec : Prop :=
  ∀ n, (P17411669676729182995.a n : ℤ) = A156562 (n + 1)

end A156562

/-! ## A156562.P16812502566250017577

`a(n-2)+A123594(n+3)+1` with `a(0)=1, a(1)=2`
-/

namespace A156562.P16812502566250017577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (A123594 (n + 3) + 1)

end

end A156562.P16812502566250017577

namespace A156562

/-- `a(n-2)+A123594(n+3)+1` -/
def P16812502566250017577.Spec : Prop :=
  ∀ n, P16812502566250017577.a n = A156562 (n + 1)

end A156562

/-!
# A156563: a(n) = (-1)^n*Sum_{k=1..n} A078649(k)*(-1)^k.

The programs for A156563, the canonical program `A156563.P15747032255580645587` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156563 has offset 1).

The definition of A156563 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156563.P9189927565296275526

`A078649(1+n)-a(n-1)` with `a(0)=2`
-/

namespace A156563.P9189927565296275526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A078649 (1 + n) - a (n - 1)

end

end A156563.P9189927565296275526

namespace A156563

/-- `A078649(1+n)-a(n-1)` -/
def P9189927565296275526.Spec : Prop :=
  ∀ n, P9189927565296275526.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P9003344993825742263

`A013948(1+n)+n-a(n-1)` with `a(0)=2`
-/

namespace A156563.P9003344993825742263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A013948 (1 + n) + (n : ℤ) - a (n - 1)

end

end A156563.P9003344993825742263

namespace A156563

/-- `A013948(1+n)+n-a(n-1)` -/
def P9003344993825742263.Spec : Prop :=
  ∀ n, P9003344993825742263.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P8980568042332751403

`runs[abs(A074290(n+1))]+a(n-2)` with `a(0)=2, a(1)=2`
-/

namespace A156563.P8980568042332751403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074290 (n + 1)|

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + a (n - 2)

end

end A156563.P8980568042332751403

namespace A156563

/-- `runs[abs(A074290(n+1))]+a(n-2)` -/
def P8980568042332751403.Spec : Prop :=
  ∀ n, (P8980568042332751403.a n : ℤ) = A156563 (n + 1)

end A156563

/-! ## A156563.P1308354958069435564

`abs(a(n-1)-A078649(Δ[n²]-n))` with `a(0)=2`
-/

namespace A156563.P1308354958069435564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  |a (n - 1) - A078649 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat|

end

end A156563.P1308354958069435564

namespace A156563

/-- `abs(a(n-1)-A078649(Δ[n²]-n))` -/
def P1308354958069435564.Spec : Prop :=
  ∀ n, P1308354958069435564.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P10836895914449782901

`∑[runs[A074286(n+1)]+1]-a(n-1)` with `a(0)=2`
-/

namespace A156563.P10836895914449782901
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1)

end

end A156563.P10836895914449782901

namespace A156563

/-- `∑[runs[A074286(n+1)]+1]-a(n-1)` -/
def P10836895914449782901.Spec : Prop :=
  ∀ n, P10836895914449782901.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P1945721277809835604

`comp[A054353(n+1)-1]+1-a(n-1)` with `a(0)=2`
-/

namespace A156563.P1945721277809835604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054353 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1 : ℤ) - a (n - 1)

end

end A156563.P1945721277809835604

namespace A156563

/-- `comp[A054353(n+1)-1]+1-a(n-1)` -/
def P1945721277809835604.Spec : Prop :=
  ∀ n, P1945721277809835604.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P13856895423717741405

`comp[(n+1)*A156728(n+1)]-a(n-1)` with `a(0)=2`
-/

namespace A156563.P13856895423717741405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A156728 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - a (n - 1)

end

end A156563.P13856895423717741405

namespace A156563

/-- `comp[(n+1)*A156728(n+1)]-a(n-1)` -/
def P13856895423717741405.Spec : Prop :=
  ∀ n, P13856895423717741405.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P15747032255580645587

`eq[1, A049705(n+1)]+1+n-a(n-1)` with `a(0)=2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156563

/-- `eq[1, A049705(n+1)]+1+n-a(n-1)` -/
def P15747032255580645587.Spec : Prop :=
  ∀ n, P15747032255580645587.a n = A156563 (n + 1)

theorem P15747032255580645587.correct : P15747032255580645587.Spec := by
  intro n
  simp only [A156563, Nat.add_sub_cancel]

end A156563

/-! ## A156563.P4905856667633368294

`abs(∑[A033999(n)*A078649(n+1)])`
-/

namespace A156563.P4905856667633368294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A078649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A156563.P4905856667633368294

namespace A156563

/-- `abs(∑[A033999(n)*A078649(n+1)])` -/
def P4905856667633368294.Spec : Prop :=
  ∀ n, P4905856667633368294.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P16313308306201856497

`A216345(A013948(n+1))-a(n-1)` with `a(0)=2`
-/

namespace A156563.P16313308306201856497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A216345 (A013948 (n + 1)).toNat - a (n - 1)

end

end A156563.P16313308306201856497

namespace A156563

/-- `A216345(A013948(n+1))-a(n-1)` -/
def P16313308306201856497.Spec : Prop :=
  ∀ n, P16313308306201856497.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P14601357405043932366

`record[A216345(n+2)/A088569(n+1)]-a(n-1)` with `a(0)=2`
-/

namespace A156563.P14601357405043932366
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216345 (n + 2) : ℚ) / (A088569 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A156563.P14601357405043932366

namespace A156563

/-- `record[A216345(n+2)/A088569(n+1)]-a(n-1)` -/
def P14601357405043932366.Spec : Prop :=
  ∀ n, P14601357405043932366.a n = (A156563 (n + 1) : ℚ)

end A156563

/-! ## A156563.P5948009052025497344

`∑[A033999(n)*A078649(n+1)]*A010892(3*n)`
-/

namespace A156563.P5948009052025497344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A078649 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A010892 (3 * n)

end

end A156563.P5948009052025497344

namespace A156563

/-- `∑[A033999(n)*A078649(n+1)]*A010892(3*n)` -/
def P5948009052025497344.Spec : Prop :=
  ∀ n, P5948009052025497344.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P12435875669752659100

`A054353(n+1)+A054353(n+1)-A156268(n+1)-a(n-1)` with `a(0)=2`
-/

namespace A156563.P12435875669752659100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A054353 (n + 1) + (A054353 (n + 1) - A156268 (n + 1)) - a (n - 1)

end

end A156563.P12435875669752659100

namespace A156563

/-- `A054353(n+1)+A054353(n+1)-A156268(n+1)-a(n-1)` -/
def P12435875669752659100.Spec : Prop :=
  ∀ n, P12435875669752659100.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P5117979158471154453

`A306229(A013947(n+1))+n-a(n-1)` with `a(0)=2`
-/

namespace A156563.P5117979158471154453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A306229 (A013947 (n + 1)).toNat + (n : ℤ) - a (n - 1)

end

end A156563.P5117979158471154453

namespace A156563

/-- `A306229(A013947(n+1))+n-a(n-1)` -/
def P5117979158471154453.Spec : Prop :=
  ∀ n, P5117979158471154453.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P8607317841480711951

`A306229(eq[0, A123594(n+2)])+n-a(n-1)` with `a(0)=2`
-/

namespace A156563.P8607317841480711951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123594 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A306229 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) + (n : ℤ) - a (n - 1)

end

end A156563.P8607317841480711951

namespace A156563

/-- `A306229(eq[0, A123594(n+2)])+n-a(n-1)` -/
def P8607317841480711951.Spec : Prop :=
  ∀ n, P8607317841480711951.a n = A156563 (n + 1)

end A156563

/-! ## A156563.P11132093470918434490

`A306323(n+1)+a(n-2)` with `a(0)=2, a(1)=2`
-/

namespace A156563.P11132093470918434490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  A306323 (n + 1) + a (n - 2)

end

end A156563.P11132093470918434490

namespace A156563

/-- `A306323(n+1)+a(n-2)` -/
def P11132093470918434490.Spec : Prop :=
  ∀ n, P11132093470918434490.a n = A156563 (n + 1)

end A156563

/-!
# A156564: Triangle: see Mathematica code.

The programs for A156564, there is no canonical definition to state claims against.
-/

/-! ## A156564.P13752534496816386738

`lcm(A156565(n), A156586(A156576(n)))`
-/

namespace A156564.P13752534496816386738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A156565 n) (A156586 (A156576 n).toNat)

end

end A156564.P13752534496816386738

/-!
# A156566: a(2n+2) = 9*a(2n+1), a(2n+1) = 9*a(2n) - 8^n*A000108(n), a(0)=1.

The programs for A156566, the canonical program `A156566.P13728251298092092283` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156566 has offset 0).

The definition of A156566 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A120730, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A156566.P13728251298092092283

`∑{#}[n, A120730(C(n+1, 2)+#)*8^#]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A156566

/-- `∑{#}[n, A120730(C(n+1, 2)+#)*8^#]` -/
def P13728251298092092283.Spec : Prop :=
  ∀ n, P13728251298092092283.a n = A156566 n

theorem P13728251298092092283.correct : P13728251298092092283.Spec := by
  intro n
  simp only [A156566]

end A156566

/-! ## A156566.P6711313345964987970

`A000267(A229135(n))*A081294(n)`
-/

namespace A156566.P6711313345964987970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A229135 n).toNat * A081294 n

end

end A156566.P6711313345964987970

namespace A156566

/-- `A000267(A229135(n))*A081294(n)` -/
def P6711313345964987970.Spec : Prop :=
  ∀ n, P6711313345964987970.a n = A156566 n

end A156566

/-!
# A156567: Positive numbers y such that y^2 is of the form x^2+(x+23)^2 with integer x.

The programs for A156567, the canonical program `A156567.P17483281973035869437` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156567 has offset 1).

The definition of A156567 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A156567.P17483281973035869437

`6*a(n-3)-a(n-6)` with `a(0)=17, a(1)=23, a(2)=37, a(3)=65, a(4)=115, a(5)=205`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156567

/-- `6*a(n-3)-a(n-6)` -/
def P17483281973035869437.Spec : Prop :=
  ∀ n, P17483281973035869437.a n = A156567 (n + 1)

theorem P17483281973035869437.correct : P17483281973035869437.Spec := by
  intro n
  simp only [A156567, Nat.add_sub_cancel]

end A156567

/-! ## A156567.P17643920582937155986

`ogf((17+23x+37x^2-37x^3-23x^4-17x^5)/(1-6x^3+x^6))`
-/

namespace A156567.P17643920582937155986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [17, 23, 37, -37, -23, -17] [1, 0, 0, -6, 0, 0, 1] n

end

end A156567.P17643920582937155986

namespace A156567

/-- `ogf((17+23x+37x^2-37x^3-23x^4-17x^5)/(1-6x^3+x^6))` -/
def P17643920582937155986.Spec : Prop :=
  ∀ n, P17643920582937155986.a n = A156567 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17643920582937155986.correct : P17643920582937155986.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156567, Nat.add_sub_cancel, A156567.P17643920582937155986.a, A156567.P17483281973035869437.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A156567

/-! ## A156567.P3278000043403555436

`sqrt(A156572(n+1))`
-/

namespace A156567.P3278000043403555436
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A156572 (n + 1) : ℝ)

end

end A156567.P3278000043403555436

namespace A156567

/-- `sqrt(A156572(n+1))` -/
def P3278000043403555436.Spec : Prop :=
  ∀ n, P3278000043403555436.a n = (A156567 (n + 1) : ℝ)

end A156567

/-!
# A156568: a(n) = 6*a(n-1)-a(n-2) for n > 2; a(1)=23, a(2)=115.

The programs for A156568, the canonical program `A156568.P4560471731237928690` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156568 has offset 1).

The definition of A156568 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A156568.P4560471731237928690`, by `A156568.P4560471731237928690.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156568.P13482496922439275901

`ogf((23-23x)/(1-6x+x^2))`
-/

namespace A156568.P13482496922439275901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [23, -23] [1, -6, 1] n

end

end A156568.P13482496922439275901

namespace A156568

/-- `ogf((23-23x)/(1-6x+x^2))` -/
def P13482496922439275901.Spec : Prop :=
  ∀ n, P13482496922439275901.a n = A156568 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13482496922439275901.correct : P13482496922439275901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156568, Nat.add_sub_cancel, A156568.P13482496922439275901.a, A156568.P4560471731237928690.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A156568

/-! ## A156568.P4560471731237928690

`6*a(n-1)-a(n-2)` with `a(0)=23, a(1)=115`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156568

/-- `6*a(n-1)-a(n-2)` -/
def P4560471731237928690.Spec : Prop :=
  ∀ n, P4560471731237928690.a n = A156568 (n + 1)

theorem P4560471731237928690.correct : P4560471731237928690.Spec := by
  intro n
  simp only [A156568, Nat.add_sub_cancel]

end A156568

/-! ## A156568.P10036558654575619088

`Δ[23*A001109(n)]`
-/

namespace A156568.P10036558654575619088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A001109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156568.P10036558654575619088

namespace A156568

/-- `Δ[23*A001109(n)]` -/
def P10036558654575619088.Spec : Prop :=
  ∀ n, P10036558654575619088.a n = A156568 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10036558654575619088.correct : P10036558654575619088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156568] [A156568.P10036558654575619088.f1, A156568.P10036558654575619088.a, A156568.P4560471731237928690.a] [A001109, A001109.P14455961844001046772.a]

end A156568

/-! ## A156568.P9550443028659978483

`record[23*A077985(n)]`
-/

namespace A156568.P9550443028659978483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A077985 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156568.P9550443028659978483

namespace A156568

/-- `record[23*A077985(n)]` -/
def P9550443028659978483.Spec : Prop :=
  ∀ n, P9550443028659978483.a n = A156568 (n + 1)

end A156568

/-! ## A156568.P10359786959927571119

`A156567(2+3*n)`
-/

namespace A156568.P10359786959927571119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (2 + 3 * n)

end

end A156568.P10359786959927571119

namespace A156568

/-- `A156567(2+3*n)` -/
def P10359786959927571119.Spec : Prop :=
  ∀ n, P10359786959927571119.a n = A156568 (n + 1)

end A156568

/-! ## A156568.P2703640416814853995

`23*A001653(n+1)`
-/

namespace A156568.P2703640416814853995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A001653 (n + 1)

end

end A156568.P2703640416814853995

namespace A156568

/-- `23*A001653(n+1)` -/
def P2703640416814853995.Spec : Prop :=
  ∀ n, P2703640416814853995.a n = A156568 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2703640416814853995.correct : P2703640416814853995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156568] [A156568.P2703640416814853995.a, A156568.P4560471731237928690.a] [A001653, A001653.P8010489916102110827.a]

end A156568

/-! ## A156568.P3668866339955633566

`23*A077985(2*n)`
-/

namespace A156568.P3668866339955633566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A077985 (2 * n)

end

end A156568.P3668866339955633566

namespace A156568

/-- `23*A077985(2*n)` -/
def P3668866339955633566.Spec : Prop :=
  ∀ n, P3668866339955633566.a n = A156568 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3668866339955633566.correct : P3668866339955633566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156568] [A156568.P3668866339955633566.a, A156568.P4560471731237928690.a] [A077985, A077985.P12460087906222444728.a]

end A156568

/-! ## A156568.P16333971238351947788

`23*A000129(2*n+1)`
-/

namespace A156568.P16333971238351947788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A000129 (2 * n + 1)

end

end A156568.P16333971238351947788

namespace A156568

/-- `23*A000129(2*n+1)` -/
def P16333971238351947788.Spec : Prop :=
  ∀ n, P16333971238351947788.a n = A156568 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16333971238351947788.correct : P16333971238351947788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156568] [A156568.P16333971238351947788.a, A156568.P4560471731237928690.a] [A000129, A000129.P3563729298025900801.a]

end A156568

/-! ## A156568.P2441079631038020539

`((10/2)²-2)*A041011(2*n)`
-/

namespace A156568.P2441079631038020539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((10 : ℚ) / 2) ^ 2 - 2) * (A041011 (2 * n) : ℚ)

end

end A156568.P2441079631038020539

namespace A156568

/-- `((10/2)²-2)*A041011(2*n)` -/
def P2441079631038020539.Spec : Prop :=
  ∀ n, P2441079631038020539.a n = (A156568 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2441079631038020539.correct : P2441079631038020539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156568] [A156568.P2441079631038020539.a, A156568.P4560471731237928690.a] [A041011, A041011.P18331514441097382032.a]

end A156568

/-! ## A156568.P10941656458188234154

`A001653(n+2)+A275793(n)+A275793(n)`
-/

namespace A156568.P10941656458188234154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001653 (n + 2) + (A275793 n + A275793 n)

end

end A156568.P10941656458188234154

namespace A156568

/-- `A001653(n+2)+A275793(n)+A275793(n)` -/
def P10941656458188234154.Spec : Prop :=
  ∀ n, P10941656458188234154.a n = A156568 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10941656458188234154.correct : P10941656458188234154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156568] [A156568.P10941656458188234154.a, A156568.P4560471731237928690.a] [A001653, A001653.P8010489916102110827.a, A275793, A275793.P5134178716369053600.a]

end A156568

/-!
# A156569: a(n) = 6*a(n-1)-a(n-2) for n > 2; a(1)=37, a(2)=205.

The programs for A156569, the canonical program `A156569.P10413463075571351268` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156569 has offset 1).

The definition of A156569 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A156569.P10413463075571351268`, by `A156569.P10413463075571351268.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156569.P7002911750440278738

`ogf((37-17x)/(1-6x+x^2))`
-/

namespace A156569.P7002911750440278738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [37, -17] [1, -6, 1] n

end

end A156569.P7002911750440278738

namespace A156569

/-- `ogf((37-17x)/(1-6x+x^2))` -/
def P7002911750440278738.Spec : Prop :=
  ∀ n, P7002911750440278738.a n = A156569 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7002911750440278738.correct : P7002911750440278738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156569, Nat.add_sub_cancel, A156569.P7002911750440278738.a, A156569.P10413463075571351268.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A156569

/-! ## A156569.P10413463075571351268

`6*a(n-1)-a(n-2)` with `a(0)=37, a(1)=205`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156569

/-- `6*a(n-1)-a(n-2)` -/
def P10413463075571351268.Spec : Prop :=
  ∀ n, P10413463075571351268.a n = A156569 (n + 1)

theorem P10413463075571351268.correct : P10413463075571351268.Spec := by
  intro n
  simp only [A156569, Nat.add_sub_cancel]

end A156569

/-! ## A156569.P4645811263499915081

`A117475(Δ[n²])`
-/

namespace A156569.P4645811263499915081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117475 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A156569.P4645811263499915081

namespace A156569

/-- `A117475(Δ[n²])` -/
def P4645811263499915081.Spec : Prop :=
  ∀ n, P4645811263499915081.a n = A156569 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4645811263499915081.correct : P4645811263499915081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156569] [A156569.P4645811263499915081.f1, A156569.P4645811263499915081.a, A156569.P10413463075571351268.a] [A117475, A117475.P3167060117234665097.a]

end A156569

/-! ## A156569.P10205895704988889269

`A156567(3*(n+1))`
-/

namespace A156569.P10205895704988889269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (3 * (n + 1))

end

end A156569.P10205895704988889269

namespace A156569

/-- `A156567(3*(n+1))` -/
def P10205895704988889269.Spec : Prop :=
  ∀ n, P10205895704988889269.a n = A156569 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10205895704988889269.correct : P10205895704988889269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156569] [A156569.P10205895704988889269.a, A156569.P10413463075571351268.a] [A156567, A156567.P17483281973035869437.a]

end A156569

/-! ## A156569.P5563829244866145477

`record[A117475(n+1)/2^val(n+1, 2)]`
-/

namespace A156569.P5563829244866145477
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117475 (n + 1) : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156569.P5563829244866145477

namespace A156569

/-- `record[A117475(n+1)/2^val(n+1, 2)]` -/
def P5563829244866145477.Spec : Prop :=
  ∀ n, P5563829244866145477.a n = (A156569 (n + 1) : ℚ)

end A156569

/-! ## A156569.P5932802726812709088

`record[A117475(A000265(n+1))]`
-/

namespace A156569.P5932802726812709088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117475 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156569.P5932802726812709088

namespace A156569

/-- `record[A117475(A000265(n+1))]` -/
def P5932802726812709088.Spec : Prop :=
  ∀ n, P5932802726812709088.a n = A156569 (n + 1)

end A156569

/-! ## A156569.P14487213518474165314

`Δ[A048693(n)*A162268(n)]`
-/

namespace A156569.P14487213518474165314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048693 n * A162268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156569.P14487213518474165314

namespace A156569

/-- `Δ[A048693(n)*A162268(n)]` -/
def P14487213518474165314.Spec : Prop :=
  ∀ n, P14487213518474165314.a n = A156569 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14487213518474165314.correct : P14487213518474165314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156569] [A156569.P14487213518474165314.f1, A156569.P14487213518474165314.a, A156569.P10413463075571351268.a] [A048693, A048693.P4696771100022917895.a, A162268, A162268.P1063532603326040866.a]

end A156569

/-! ## A156569.P16794029935242472502

`Δ[A154149(2*n+1)+A053141(n+1)]`
-/

namespace A156569.P16794029935242472502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154149 (2 * n + 1) + A053141 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156569.P16794029935242472502

namespace A156569

/-- `Δ[A154149(2*n+1)+A053141(n+1)]` -/
def P16794029935242472502.Spec : Prop :=
  ∀ n, P16794029935242472502.a n = A156569 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P16794029935242472502.correct : P16794029935242472502.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A156569] [A156569.P16794029935242472502.f1, A156569.P16794029935242472502.a, A156569.P10413463075571351268.a] [A053141, A053141.P8046980471257932056.a, A154149, A154149.P10016728120442053166.a]

end A156569

/-! ## A156569.P7898035581690048021

`A001542(n+2)+Δ[A154149(2*n+1)]`
-/

namespace A156569.P7898035581690048021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154149 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001542 (n + 2) + (f1 (n + 1) - f1 n)

end

end A156569.P7898035581690048021

namespace A156569

/-- `A001542(n+2)+Δ[A154149(2*n+1)]` -/
def P7898035581690048021.Spec : Prop :=
  ∀ n, P7898035581690048021.a n = A156569 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7898035581690048021.correct : P7898035581690048021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156569] [A156569.P7898035581690048021.f1, A156569.P7898035581690048021.a, A156569.P10413463075571351268.a] [A001542, A001542.P12377176778292333708.a, A154149, A154149.P10016728120442053166.a]

end A156569

/-! ## A156569.P4105296440374087979

`Δ[A048696(2*n+1)]-A048697(2*n)`
-/

namespace A156569.P4105296440374087979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048696 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A048697 (2 * n)

end

end A156569.P4105296440374087979

namespace A156569

/-- `Δ[A048696(2*n+1)]-A048697(2*n)` -/
def P4105296440374087979.Spec : Prop :=
  ∀ n, P4105296440374087979.a n = A156569 (n + 1)

end A156569

/-!
# A156570: a(n) = 6*a(n-1)-a(n-2) for n > 2; a(1)=17, a(2)=65.

The programs for A156570, the canonical program `A156570.P9640394396227916992` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156570 has offset 1).

The definition of A156570 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-a(n-2)` (program `A156570.P9640394396227916992`, by `A156570.P9640394396227916992.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156570.P15521387655000985696

`ogf((17-37x)/(1-6x+x^2))`
-/

namespace A156570.P15521387655000985696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [17, -37] [1, -6, 1] n

end

end A156570.P15521387655000985696

namespace A156570

/-- `ogf((17-37x)/(1-6x+x^2))` -/
def P15521387655000985696.Spec : Prop :=
  ∀ n, P15521387655000985696.a n = A156570 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15521387655000985696.correct : P15521387655000985696.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156570, Nat.add_sub_cancel, A156570.P15521387655000985696.a, A156570.P9640394396227916992.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A156570

/-! ## A156570.P9640394396227916992

`6*a(n-1)-a(n-2)` with `a(0)=17, a(1)=65`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156570

/-- `6*a(n-1)-a(n-2)` -/
def P9640394396227916992.Spec : Prop :=
  ∀ n, P9640394396227916992.a n = A156570 (n + 1)

theorem P9640394396227916992.correct : P9640394396227916992.Spec := by
  intro n
  simp only [A156570, Nat.add_sub_cancel]

end A156570

/-! ## A156570.P17550880886750870631

`A156567(1+3*n)`
-/

namespace A156570.P17550880886750870631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (1 + 3 * n)

end

end A156570.P17550880886750870631

namespace A156570

/-- `A156567(1+3*n)` -/
def P17550880886750870631.Spec : Prop :=
  ∀ n, P17550880886750870631.a n = A156570 (n + 1)

end A156570

/-! ## A156570.P3152910275572799327

`A078343(2*n+1)+3*A162268(2*n)`
-/

namespace A156570.P3152910275572799327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078343 (2 * n + 1) + 3 * A162268 (2 * n)

end

end A156570.P3152910275572799327

namespace A156570

/-- `A078343(2*n+1)+3*A162268(2*n)` -/
def P3152910275572799327.Spec : Prop :=
  ∀ n, P3152910275572799327.a n = A156570 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3152910275572799327.correct : P3152910275572799327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156570] [A156570.P3152910275572799327.a, A156570.P9640394396227916992.a] [A078343, A078343.P1646667795740139049.a, A162268, A162268.P1063532603326040866.a]

end A156570

/-! ## A156570.P17260643327567702197

`A048696(2*n+1)+A164303(2*n)-A221175(2*n)`
-/

namespace A156570.P17260643327567702197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048696 (2 * n + 1) + (A164303 (2 * n) - A221175 (2 * n))

end

end A156570.P17260643327567702197

namespace A156570

/-- `A048696(2*n+1)+A164303(2*n)-A221175(2*n)` -/
def P17260643327567702197.Spec : Prop :=
  ∀ n, P17260643327567702197.a n = A156570 (n + 1)

end A156570

/-! ## A156570.P9234564291144592455

`A000129(2*(n+2))+A000129(2*n)-A221175(2*n)`
-/

namespace A156570.P9234564291144592455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (2 * (n + 2)) + (A000129 (2 * n) - A221175 (2 * n))

end

end A156570.P9234564291144592455

namespace A156570

/-- `A000129(2*(n+2))+A000129(2*n)-A221175(2*n)` -/
def P9234564291144592455.Spec : Prop :=
  ∀ n, P9234564291144592455.a n = A156570 (n + 1)

end A156570

/-! ## A156570.P9244411123214495790

`sqrt(A156575(n+1))`
-/

namespace A156570.P9244411123214495790
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A156575 (n + 1) : ℝ)

end

end A156570.P9244411123214495790

namespace A156570

/-- `sqrt(A156575(n+1))` -/
def P9244411123214495790.Spec : Prop :=
  ∀ n, P9244411123214495790.a n = (A156570 (n + 1) : ℝ)

end A156570

/-!
# A156572: Squares of the form k^2+(k+23)^2 with integer k.

The programs for A156572, the canonical program `A156572.P308074895079523884` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156572 has offset 1).

The definition of A156572 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A156572.P308074895079523884

`A156567(n+1)²`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156572

/-- `A156567(n+1)²` -/
def P308074895079523884.Spec : Prop :=
  ∀ n, P308074895079523884.a n = A156572 (n + 1)

theorem P308074895079523884.correct : P308074895079523884.Spec := by
  intro n
  simp only [A156572, Nat.add_sub_cancel]

end A156572

/-! ## A156572.P4589134812751508551

`record[A156567(A286622(n))²]`
-/

namespace A156572.P4589134812751508551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (A286622 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156572.P4589134812751508551

namespace A156572

/-- `record[A156567(A286622(n))²]` -/
def P4589134812751508551.Spec : Prop :=
  ∀ n, P4589134812751508551.a n = A156572 (n + 1)

end A156572

/-! ## A156572.P1106148417813396264

`record[A156567(A331303(n))²]`
-/

namespace A156572.P1106148417813396264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (A331303 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156572.P1106148417813396264

namespace A156572

/-- `record[A156567(A331303(n))²]` -/
def P1106148417813396264.Spec : Prop :=
  ∀ n, P1106148417813396264.a n = A156572 (n + 1)

end A156572

/-! ## A156572.P16460089780959130267

`A156567(A000027(1+n))^2`
-/

namespace A156572.P16460089780959130267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (A000027 (1 + n)).toNat ^ 2

end

end A156572.P16460089780959130267

namespace A156572

/-- `A156567(A000027(1+n))^2` -/
def P16460089780959130267.Spec : Prop :=
  ∀ n, P16460089780959130267.a n = A156572 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16460089780959130267.correct : P16460089780959130267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156572] [A156572.P16460089780959130267.a, A156572.P308074895079523884.a] [A000027, A000027.P10331202704469894836.a, A156567, A156567.P17483281973035869437.a]

end A156572

/-! ## A156572.P17633165897608381360

`record[A156567(A331303(n))]*A156567(n+1)`
-/

namespace A156572.P17633165897608381360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (A331303 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A156567 (n + 1)

end

end A156572.P17633165897608381360

namespace A156572

/-- `record[A156567(A331303(n))]*A156567(n+1)` -/
def P17633165897608381360.Spec : Prop :=
  ∀ n, P17633165897608381360.a n = A156572 (n + 1)

end A156572

/-! ## A156572.P3543178500964656495

`A156567(A000027(n+1))*A156567(n+1)`
-/

namespace A156572.P3543178500964656495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (A000027 (n + 1)).toNat * A156567 (n + 1)

end

end A156572.P3543178500964656495

namespace A156572

/-- `A156567(A000027(n+1))*A156567(n+1)` -/
def P3543178500964656495.Spec : Prop :=
  ∀ n, P3543178500964656495.a n = A156572 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3543178500964656495.correct : P3543178500964656495.Spec := by
  sequence_tactic Tactics.window7_closers_references [A156572] [A156572.P3543178500964656495.a, A156572.P308074895079523884.a] [A000027, A000027.P10331202704469894836.a, A156567, A156567.P17483281973035869437.a]

end A156572

/-! ## A156572.P2228702668179651443

`A156567(A008619(2*n+1))*A156567(n+1)`
-/

namespace A156572.P2228702668179651443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (A008619 (2 * n + 1)).toNat * A156567 (n + 1)

end

end A156572.P2228702668179651443

namespace A156572

/-- `A156567(A008619(2*n+1))*A156567(n+1)` -/
def P2228702668179651443.Spec : Prop :=
  ∀ n, P2228702668179651443.a n = A156572 (n + 1)

end A156572

/-!
# A156573: a(n) = 34*a(n-1) - a(n-2) - 4232 for n > 2; a(1)=529, a(2)=13225.

The programs for A156573, the canonical program `A156573.P3368904626161036951` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156573 has offset 1).

The definition of A156573 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A156573.P3368904626161036951

`529*A008844(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156573

/-- `529*A008844(n)` -/
def P3368904626161036951.Spec : Prop :=
  ∀ n, P3368904626161036951.a n = A156573 (n + 1)

theorem P3368904626161036951.correct : P3368904626161036951.Spec := by
  intro n
  simp only [A156573, Nat.add_sub_cancel]

end A156573

/-! ## A156573.P11325891948752030954

`A156568(1+n)²`
-/

namespace A156573.P11325891948752030954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156568 (1 + n) ^ 2

end

end A156573.P11325891948752030954

namespace A156573

/-- `A156568(1+n)²` -/
def P11325891948752030954.Spec : Prop :=
  ∀ n, P11325891948752030954.a n = A156573 (n + 1)

end A156573

/-! ## A156573.P12087320806998569275

`A156572(3*n+2)`
-/

namespace A156573.P12087320806998569275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156572 (3 * n + 2)

end

end A156573.P12087320806998569275

namespace A156573

/-- `A156572(3*n+2)` -/
def P12087320806998569275.Spec : Prop :=
  ∀ n, P12087320806998569275.a n = A156573 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12087320806998569275.correct : P12087320806998569275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156573] [A156573.P12087320806998569275.a, A156573.P3368904626161036951.a] [A008844, A008844.P17120387419384741438.a, A156572, A156572.P308074895079523884.a, A156567, A156567.P17483281973035869437.a]

end A156573

/-! ## A156573.P14623859502902299650

`A156568(n+1)^2`
-/

namespace A156573.P14623859502902299650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156568 (n + 1) ^ 2

end

end A156573.P14623859502902299650

namespace A156573

/-- `A156568(n+1)^2` -/
def P14623859502902299650.Spec : Prop :=
  ∀ n, P14623859502902299650.a n = A156573 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14623859502902299650.correct : P14623859502902299650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156573] [A156573.P14623859502902299650.a, A156573.P3368904626161036951.a] [A008844, A008844.P17120387419384741438.a, A156568, A156568.P4560471731237928690.a]

end A156573

/-! ## A156573.P10356890142143229988

`Δ[23*A001109(n)]²`
-/

namespace A156573.P10356890142143229988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  23 * A001109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A156573.P10356890142143229988

namespace A156573

/-- `Δ[23*A001109(n)]²` -/
def P10356890142143229988.Spec : Prop :=
  ∀ n, P10356890142143229988.a n = A156573 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10356890142143229988.correct : P10356890142143229988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156573] [A156573.P10356890142143229988.f1, A156573.P10356890142143229988.a, A156573.P3368904626161036951.a] [A001109, A001109.P14455961844001046772.a, A008844, A008844.P17120387419384741438.a]

end A156573

/-! ## A156573.P9133750933174969496

`A156567(3*n+2)²`
-/

namespace A156573.P9133750933174969496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (3 * n + 2) ^ 2

end

end A156573.P9133750933174969496

namespace A156573

/-- `A156567(3*n+2)²` -/
def P9133750933174969496.Spec : Prop :=
  ∀ n, P9133750933174969496.a n = A156573 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9133750933174969496.correct : P9133750933174969496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156573] [A156573.P9133750933174969496.a, A156573.P3368904626161036951.a] [A008844, A008844.P17120387419384741438.a, A156567, A156567.P17483281973035869437.a]

end A156573

/-! ## A156573.P12786380087895958698

`(23*A001653(n+1))²`
-/

namespace A156573.P12786380087895958698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (23 * A001653 (n + 1)) ^ 2

end

end A156573.P12786380087895958698

namespace A156573

/-- `(23*A001653(n+1))²` -/
def P12786380087895958698.Spec : Prop :=
  ∀ n, P12786380087895958698.a n = A156573 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12786380087895958698.correct : P12786380087895958698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156573] [A156573.P12786380087895958698.a, A156573.P3368904626161036951.a] [A001653, A001653.P8010489916102110827.a, A008844, A008844.P17120387419384741438.a]

end A156573

/-!
# A156574: a(n) = 34*a(n-1) - a(n-2) - 4232 for n > 2; a(1)=1369, a(2)=42025.

The programs for A156574, there is no canonical definition to state claims against.
-/

/-! ## A156574.P194711905478637735

`A156569(1+n)²`
-/

namespace A156574.P194711905478637735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156569 (1 + n) ^ 2

end

end A156574.P194711905478637735

/-! ## A156574.P5286331256119201369

`A117475(Δ[n²])²`
-/

namespace A156574.P5286331256119201369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117475 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat ^ 2

end

end A156574.P5286331256119201369

/-! ## A156574.P3270979170882510343

`A156572(3*(1+n))`
-/

namespace A156574.P3270979170882510343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156572 (3 * (1 + n))

end

end A156574.P3270979170882510343

/-! ## A156574.P13655395733842255515

`A156569(n+1)^2`
-/

namespace A156574.P13655395733842255515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156569 (n + 1) ^ 2

end

end A156574.P13655395733842255515

/-! ## A156574.P14361120102825246610

`A156567(3*(n+1))²`
-/

namespace A156574.P14361120102825246610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (3 * (n + 1)) ^ 2

end

end A156574.P14361120102825246610

/-! ## A156574.P1188531153357164777

`record[A117475(n+1)/2^val(n+1, 2)]^2`
-/

namespace A156574.P1188531153357164777
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117475 (n + 1) : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A156574.P1188531153357164777

/-! ## A156574.P16098686096423808255

`record[A156569(A331303(n))²]`
-/

namespace A156574.P16098686096423808255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156569 (A331303 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156574.P16098686096423808255

/-! ## A156574.P3089632341265937234

`record[A117475(A000265(n+1))²]`
-/

namespace A156574.P3089632341265937234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117475 (A000265 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156574.P3089632341265937234

/-! ## A156574.P1790435233113589554

`Δ[A048693(n)*A162268(n)]²`
-/

namespace A156574.P1790435233113589554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048693 n * A162268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A156574.P1790435233113589554

/-! ## A156574.P8255878216237758750

`A117475(2*n+1)*A117475(2*n+1)`
-/

namespace A156574.P8255878216237758750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117475 (2 * n + 1) * A117475 (2 * n + 1)

end

end A156574.P8255878216237758750

/-!
# A156575: a(n) = 34*a(n-1)-a(n-2)-4232 for n > 2; a(1)=289, a(2)=4225.

The programs for A156575, there is no canonical definition to state claims against.
-/

/-! ## A156575.P592780861152337074

`record[a(n-2)-a(n-1)-a(n-1)]²` with `a(0)=17, a(1)=10, a(2)=17`
-/

namespace A156575.P592780861152337074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [17, 10, 17] fun n f1 =>
  f1 (n - 2) - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A156575.P592780861152337074

/-! ## A156575.P18106424581223646702

`A156570(1+n)²`
-/

namespace A156575.P18106424581223646702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156570 (1 + n) ^ 2

end

end A156575.P18106424581223646702

/-! ## A156575.P15382985021061533580

`A156572(1+3*n)`
-/

namespace A156575.P15382985021061533580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156572 (1 + 3 * n)

end

end A156575.P15382985021061533580

/-! ## A156575.P3444579484899195350

`A156567(1+3*n)²`
-/

namespace A156575.P3444579484899195350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156567 (1 + 3 * n) ^ 2

end

end A156575.P3444579484899195350

/-! ## A156575.P3214791499120468837

`record[A156570(A193739(n))²]`
-/

namespace A156575.P3214791499120468837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156570 (A193739 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156575.P3214791499120468837

/-! ## A156575.P14888495789437671265

`A156570(n+1)*A156570(n+1)`
-/

namespace A156575.P14888495789437671265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156570 (n + 1) * A156570 (n + 1)

end

end A156575.P14888495789437671265

/-!
# A156577: a(2*n+2) = 10*a(2*n+1), a(2*n+1) = 10*a(2*n) - 9^n*A000108(n), a(0) = 1.

The programs for A156577, the canonical program `A156577.P17319229356294751408` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156577 has offset 0).

The definition of A156577 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A120730, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A156577.P17319229356294751408

`∑{#}[n, A120730(C(n+1, 2)+#)*9^#]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A156577

/-- `∑{#}[n, A120730(C(n+1, 2)+#)*9^#]` -/
def P17319229356294751408.Spec : Prop :=
  ∀ n, P17319229356294751408.a n = A156577 n

theorem P17319229356294751408.correct : P17319229356294751408.Spec := by
  intro n
  simp only [A156577]

end A156577

/-! ## A156577.P10244984748318526684

`3^n*A126931(n)`
-/

namespace A156577.P10244984748318526684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A126931 n

end

end A156577.P10244984748318526684

namespace A156577

/-- `3^n*A126931(n)` -/
def P10244984748318526684.Spec : Prop :=
  ∀ n, P10244984748318526684.a n = A156577 n

end A156577

/-! ## A156577.P2401101271427017053

`3^(n-1)*A102898(n+1)`
-/

namespace A156577.P2401101271427017053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A102898 (n + 1) : ℚ)

end

end A156577.P2401101271427017053

namespace A156577

/-- `3^(n-1)*A102898(n+1)` -/
def P2401101271427017053.Spec : Prop :=
  ∀ n, P2401101271427017053.a n = (A156577 n : ℚ)

end A156577

/-! ## A156577.P5873910684027507977

`record[A126953(n)]*A000244(n)`
-/

namespace A156577.P5873910684027507977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A000244 n

end

end A156577.P5873910684027507977

namespace A156577

/-- `record[A126953(n)]*A000244(n)` -/
def P5873910684027507977.Spec : Prop :=
  ∀ n, P5873910684027507977.a n = A156577 n

end A156577

/-! ## A156577.P12769085281078028483

`record[A098355(n)*A126953(n)]`
-/

namespace A156577.P12769085281078028483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098355 n * A126953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156577.P12769085281078028483

namespace A156577

/-- `record[A098355(n)*A126953(n)]` -/
def P12769085281078028483.Spec : Prop :=
  ∀ n, P12769085281078028483.a n = A156577 n

end A156577

/-! ## A156577.P17261265074907108876

`record[A120027(n)*A126953(n)]`
-/

namespace A156577.P17261265074907108876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120027 n * A126953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156577.P17261265074907108876

namespace A156577

/-- `record[A120027(n)*A126953(n)]` -/
def P17261265074907108876.Spec : Prop :=
  ∀ n, P17261265074907108876.a n = A156577 n

end A156577

/-! ## A156577.P988757740744851940

`Δ[A003462(n)]*record[A126953(n)]`
-/

namespace A156577.P988757740744851940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A156577.P988757740744851940

namespace A156577

/-- `Δ[A003462(n)]*record[A126953(n)]` -/
def P988757740744851940.Spec : Prop :=
  ∀ n, P988757740744851940.a n = A156577 n

end A156577

/-! ## A156577.P7219464717679981760

`record[A125824(n)]*record[A126953(n)]`
-/

namespace A156577.P7219464717679981760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125824 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

end

end A156577.P7219464717679981760

namespace A156577

/-- `record[A125824(n)]*record[A126953(n)]` -/
def P7219464717679981760.Spec : Prop :=
  ∀ n, P7219464717679981760.a n = A156577 n

end A156577

/-! ## A156577.P7566226893436512224

`record[A126953(n)]*A027465(A000217(n))`
-/

namespace A156577.P7566226893436512224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126953 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A027465 (A000217 n).toNat

end

end A156577.P7566226893436512224

namespace A156577

/-- `record[A126953(n)]*A027465(A000217(n))` -/
def P7566226893436512224.Spec : Prop :=
  ∀ n, P7566226893436512224.a n = A156577 n

end A156577

/-!
# A156578: Triangle of coefficients of 1 - (n+1)*x^n + n*x^(n+1), read by rows.

The programs for A156578, the canonical program `A156578.P7003096911805393896` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156578 has offset 0).

The definition of A156578 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1376 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156578.P7003096911805393896

`Δ[-A128229(2+n)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156578

/-- `Δ[-A128229(2+n)]` -/
def P7003096911805393896.Spec : Prop :=
  ∀ n, P7003096911805393896.a n = A156578 n

theorem P7003096911805393896.correct : P7003096911805393896.Spec := by
  intro n
  simp only [A156578]

end A156578

/-! ## A156578.P1411539123626899655

`Δ[-A145677(2+n)]`
-/

namespace A156578.P1411539123626899655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A145677 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P1411539123626899655

namespace A156578

/-- `Δ[-A145677(2+n)]` -/
def P1411539123626899655.Spec : Prop :=
  ∀ n, P1411539123626899655.a n = A156578 n

end A156578

/-! ## A156578.P16416890667799990791

`Δ[Δ[A128227(n+1)]]`
-/

namespace A156578.P16416890667799990791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P16416890667799990791

namespace A156578

/-- `Δ[Δ[A128227(n+1)]]` -/
def P16416890667799990791.Spec : Prop :=
  ∀ n, P16416890667799990791.a n = A156578 n

end A156578

/-! ## A156578.P11329352979121933604

`Δ[Δ[A134868(n+3)]]`
-/

namespace A156578.P11329352979121933604
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134868 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P11329352979121933604

namespace A156578

/-- `Δ[Δ[A134868(n+3)]]` -/
def P11329352979121933604.Spec : Prop :=
  ∀ n, P11329352979121933604.a n = A156578 n

end A156578

/-! ## A156578.P4164701165733285265

`Δ[Δ[A144328(3+n)]]`
-/

namespace A156578.P4164701165733285265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144328 (3 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P4164701165733285265

namespace A156578

/-- `Δ[Δ[A144328(3+n)]]` -/
def P4164701165733285265.Spec : Prop :=
  ∀ n, P4164701165733285265.a n = A156578 n

end A156578

/-! ## A156578.P14659898423118203139

`Δ[-A026741(A134082(n+1))]`
-/

namespace A156578.P14659898423118203139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A026741 (A134082 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P14659898423118203139

namespace A156578

/-- `Δ[-A026741(A134082(n+1))]` -/
def P14659898423118203139.Spec : Prop :=
  ∀ n, P14659898423118203139.a n = A156578 n

end A156578

/-! ## A156578.P14049868465333646606

`Δ[Δ[A055087(A056537(n+1))]]`
-/

namespace A156578.P14049868465333646606
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055087 (A056537 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P14049868465333646606

namespace A156578

/-- `Δ[Δ[A055087(A056537(n+1))]]` -/
def P14049868465333646606.Spec : Prop :=
  ∀ n, P14049868465333646606.a n = A156578 n

end A156578

/-! ## A156578.P8740488830135818476

`Δ[Δ[A028310(A002262(n+2))]]`
-/

namespace A156578.P8740488830135818476
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A002262 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P8740488830135818476

namespace A156578

/-- `Δ[Δ[A028310(A002262(n+2))]]` -/
def P8740488830135818476.Spec : Prop :=
  ∀ n, P8740488830135818476.a n = A156578 n

end A156578

/-! ## A156578.P4849915996989636512

`A128229(n+2)-A128229(n+3)`
-/

namespace A156578.P4849915996989636512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128229 (n + 2) - A128229 (n + 3)

end

end A156578.P4849915996989636512

namespace A156578

/-- `A128229(n+2)-A128229(n+3)` -/
def P4849915996989636512.Spec : Prop :=
  ∀ n, P4849915996989636512.a n = A156578 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4849915996989636512.correct : P4849915996989636512.Spec := by
  intro n
  simp only [A156578, Nat.add_sub_cancel, A156578.P4849915996989636512.a, A156578.P7003096911805393896.f1, A156578.P7003096911805393896.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A156578

/-! ## A156578.P10299038515011458295

`A145677(n+2)-A145677(n+3)`
-/

namespace A156578.P10299038515011458295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145677 (n + 2) - A145677 (n + 3)

end

end A156578.P10299038515011458295

namespace A156578

/-- `A145677(n+2)-A145677(n+3)` -/
def P10299038515011458295.Spec : Prop :=
  ∀ n, P10299038515011458295.a n = A156578 n

end A156578

/-! ## A156578.P7364426855043689452

`Δ[Δ[A002262(n+1)*A023532(n+1)]]`
-/

namespace A156578.P7364426855043689452
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (n + 1) * A023532 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P7364426855043689452

namespace A156578

/-- `Δ[Δ[A002262(n+1)*A023532(n+1)]]` -/
def P7364426855043689452.Spec : Prop :=
  ∀ n, P7364426855043689452.a n = A156578 n

end A156578

/-! ## A156578.P5066733338881617425

`Δ[Δ[A002260(n+2)-A051340(n+1)]]`
-/

namespace A156578.P5066733338881617425
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 2) - A051340 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156578.P5066733338881617425

namespace A156578

/-- `Δ[Δ[A002260(n+2)-A051340(n+1)]]` -/
def P5066733338881617425.Spec : Prop :=
  ∀ n, P5066733338881617425.a n = A156578 n

end A156578

/-!
# A156580: Triangle T(n, k) = binomial(n-1, k-1) for n < 4, 2*(n + k - 4) + (-1)^n if k = (n+1)/2, 2*(n + k - 4) if k < floor(n/2) + 1, otherwise 2*(2*n - k - 3), with T(n, 0) = T(n, n) = 1, read by rows.

The programs for A156580, there is no canonical definition to state claims against.
-/

/-! ## A156580.P2655939324082051758

`A098388(A316686(n+1)+A174126(n))`
-/

namespace A156580.P2655939324082051758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098388 (A316686 (n + 1) + A174126 n).toNat

end

end A156580.P2655939324082051758

/-! ## A156580.P17156737381573157308

`A061555(A152613(n))`
-/

namespace A156580.P17156737381573157308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061555 (A152613 n).toNat

end

end A156580.P17156737381573157308

/-! ## A156580.P1849873170391442829

`A029837(A128596(n))+1`
-/

namespace A156580.P1849873170391442829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A128596 n).toNat + 1

end

end A156580.P1849873170391442829

/-! ## A156580.P13315354909000845007

`A029837(2*A128596(n))`
-/

namespace A156580.P13315354909000845007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (2 * A128596 n).toNat

end

end A156580.P13315354909000845007

/-! ## A156580.P11611203379035811228

`A087233(A157154(n))`
-/

namespace A156580.P11611203379035811228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087233 (A157154 n).toNat

end

end A156580.P11611203379035811228

/-!
# A156581: Triangle T(n, k, m) = (m+2)^(k*(n-k)) with m = 15, read by rows.

The programs for A156581, the canonical program `A156581.P6595588303505645397` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156581 has offset 0).

The definition of A156581 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156581.P9191871668062933754

`17^(col(n)*(row(n)-col(n)))`
-/

namespace A156581.P9191871668062933754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (17 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) : ℤ)

end

end A156581.P9191871668062933754

namespace A156581

/-- `17^(col(n)*(row(n)-col(n)))` -/
def P9191871668062933754.Spec : Prop :=
  ∀ n, P9191871668062933754.a n = (A156581 n : ℚ)

end A156581

/-! ## A156581.P16626219298728093072

`(17^col(n))^(row(n)-col(n))`
-/

namespace A156581.P16626219298728093072
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (17 ^ SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A156581.P16626219298728093072

namespace A156581

/-- `(17^col(n))^(row(n)-col(n))` -/
def P16626219298728093072.Spec : Prop :=
  ∀ n, P16626219298728093072.a n = (A156581 n : ℚ)

end A156581

/-! ## A156581.P12339567741826866956

`17^A004247(n)`
-/

namespace A156581.P12339567741826866956
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (17 : ℚ) ^ (A004247 n : ℤ)

end

end A156581.P12339567741826866956

namespace A156581

/-- `17^A004247(n)` -/
def P12339567741826866956.Spec : Prop :=
  ∀ n, P12339567741826866956.a n = (A156581 n : ℚ)

end A156581

/-! ## A156581.P14273188692574281087

`17^log2(A117401(n))`
-/

namespace A156581.P14273188692574281087
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (17 : ℝ) ^ (Real.logb 2 (A117401 n : ℝ))

end

end A156581.P14273188692574281087

namespace A156581

/-- `17^log2(A117401(n))` -/
def P14273188692574281087.Spec : Prop :=
  ∀ n, P14273188692574281087.a n = (A156581 n : ℝ)

end A156581

/-! ## A156581.P2209745191233329355

`17^(1-A176270(n))`
-/

namespace A156581.P2209745191233329355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (17 : ℚ) ^ (1 - A176270 n : ℤ)

end

end A156581.P2209745191233329355

namespace A156581

/-- `17^(1-A176270(n))` -/
def P2209745191233329355.Spec : Prop :=
  ∀ n, P2209745191233329355.a n = (A156581 n : ℚ)

end A156581

/-! ## A156581.P2533450945245850033

`A018024(3*col(n)*(row(n)-col(n)))`
-/

namespace A156581.P2533450945245850033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018024 (3 * ((SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)))).toNat

end

end A156581.P2533450945245850033

namespace A156581

/-- `A018024(3*col(n)*(row(n)-col(n)))` -/
def P2533450945245850033.Spec : Prop :=
  ∀ n, P2533450945245850033.a n = A156581 n

end A156581

/-! ## A156581.P8968570033586770016

`A073221(A285192(n))`
-/

namespace A156581.P8968570033586770016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073221 (A285192 n).toNat

end

end A156581.P8968570033586770016

namespace A156581

/-- `A073221(A285192(n))` -/
def P8968570033586770016.Spec : Prop :=
  ∀ n, P8968570033586770016.a n = A156581 n

end A156581

/-! ## A156581.P6595588303505645397

`A001026(A077028(n)-1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A156581

/-- `A001026(A077028(n)-1)` -/
def P6595588303505645397.Spec : Prop :=
  ∀ n, P6595588303505645397.a n = A156581 n

theorem P6595588303505645397.correct : P6595588303505645397.Spec := by
  intro n
  simp only [A156581]

end A156581

/-! ## A156581.P13746109631318048568

`A017955(2*A004247(n))`
-/

namespace A156581.P13746109631318048568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017955 (2 * A004247 n).toNat

end

end A156581.P13746109631318048568

namespace A156581

/-- `A017955(2*A004247(n))` -/
def P13746109631318048568.Spec : Prop :=
  ∀ n, P13746109631318048568.a n = A156581 n

end A156581

/-! ## A156581.P11160925907595981583

`17^(A002262(n)*A025581(n))`
-/

namespace A156581.P11160925907595981583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (17 : ℚ) ^ (A002262 n * A025581 n : ℤ)

end

end A156581.P11160925907595981583

namespace A156581

/-- `17^(A002262(n)*A025581(n))` -/
def P11160925907595981583.Spec : Prop :=
  ∀ n, P11160925907595981583.a n = (A156581 n : ℚ)

end A156581

/-!
# A156582: Square array T(n, k) = (k+2)^binomial(n, 2) with T(n, 0) = n!, read by antidiagonals.

The programs for A156582, there is no canonical definition to state claims against.
-/

/-! ## A156582.P8384965015771896009

`A156953(n)%A073131(A156953(n))`
-/

namespace A156582.P8384965015771896009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A156953 n) (A073131 (A156953 n).toNat)

end

end A156582.P8384965015771896009

/-! ## A156582.P2584655836081498392

`A005940(A156953(n))%A215366(3*n+2)`
-/

namespace A156582.P2584655836081498392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A005940 (A156953 n).toNat) (A215366 (3 * n + 2))

end

end A156582.P2584655836081498392

/-! ## A156582.P481464363282274807

`A349864(A156953(n))`
-/

namespace A156582.P481464363282274807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349864 (A156953 n).toNat

end

end A156582.P481464363282274807

/-! ## A156582.P3453505872857581676

`A089867(A156953(n))%A005818(n+1)`
-/

namespace A156582.P3453505872857581676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A089867 (A156953 n).toNat) (A005818 (n + 1))

end

end A156582.P3453505872857581676

/-!
# A156583: The subsequence of even digits in A119505.

The programs for A156583, the canonical program `A156583.P9591001356614490137` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156583 has offset 1).

The definition of A156583 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1440 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156583.P9591001356614490137

`A119505(eq[2, gcd(2, A119505(n+1))]+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A156583

/-- `A119505(eq[2, gcd(2, A119505(n+1))]+1)` -/
def P9591001356614490137.Spec : Prop :=
  ∀ n, P9591001356614490137.a n = A156583 (n + 1)

theorem P9591001356614490137.correct : P9591001356614490137.Spec := by
  intro n
  simp only [A156583, Nat.add_sub_cancel]

end A156583

/-! ## A156583.P8421681232419320588

`A007400(A283701(n)+A064989(n+2))`
-/

namespace A156583.P8421681232419320588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007400 (A283701 n + A064989 (n + 2)).toNat

end

end A156583.P8421681232419320588

namespace A156583

/-- `A007400(A283701(n)+A064989(n+2))` -/
def P8421681232419320588.Spec : Prop :=
  ∀ n, P8421681232419320588.a n = A156583 (n + 1)

end A156583

/-! ## A156583.P15260743441041451051

`A000005(A323353(n+1)*A323355(n+5))`
-/

namespace A156583.P15260743441041451051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A323353 (n + 1) * A323355 (n + 5)).toNat

end

end A156583.P15260743441041451051

namespace A156583

/-- `A000005(A323353(n+1)*A323355(n+5))` -/
def P15260743441041451051.Spec : Prop :=
  ∀ n, P15260743441041451051.a n = A156583 (n + 1)

end A156583

/-! ## A156583.P15104949060339418589

`and(A278481(A278448(n+1)), A278487(3*n+5))`
-/

namespace A156583.P15104949060339418589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A278481 (A278448 (n + 1)).toNat) (A278487 (3 * n + 5))

end

end A156583.P15104949060339418589

namespace A156583

/-- `and(A278481(A278448(n+1)), A278487(3*n+5))` -/
def P15104949060339418589.Spec : Prop :=
  ∀ n, P15104949060339418589.a n = A156583 (n + 1)

end A156583

/-!
# A156584: Triangle T(n,k) = SF(n+1)/(SF(n-k+1)*SF(k+1)) where SF(n) is the superfactorial A000178(n), read by rows.

The programs for A156584, the canonical program `A156584.P14054517684748472643` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156584 has offset 0).

The definition of A156584 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 218 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156584.P14054517684748472643

`A001263(n+1)/A007318(n)*A009963(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A156584

/-- `A001263(n+1)/A007318(n)*A009963(n)` -/
def P14054517684748472643.Spec : Prop :=
  ∀ n, P14054517684748472643.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P9550063269270436679

`A001263(n+1)/A157638(n)*A156765(n)`
-/

namespace A156584.P9550063269270436679
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001263 (n + 1) : ℚ) / (A157638 n : ℚ) * (A156765 n : ℚ)

end

end A156584.P9550063269270436679

namespace A156584

/-- `A001263(n+1)/A157638(n)*A156765(n)` -/
def P9550063269270436679.Spec : Prop :=
  ∀ n, P9550063269270436679.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P3090393033460885890

`A046792(n+1)/A060854(n+1)`
-/

namespace A156584.P3090393033460885890
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A060854 (n + 1) : ℚ)

end

end A156584.P3090393033460885890

namespace A156584

/-- `A046792(n+1)/A060854(n+1)` -/
def P3090393033460885890.Spec : Prop :=
  ∀ n, P3090393033460885890.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P5175647804071296836

`A000178(row(n)+1)/(A000178(col(n)+1)*A000178(row(n)+1-col(n)))`
-/

namespace A156584.P5175647804071296836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000178 (SequenceMachineLib.triRow n + 1) : ℚ) / (A000178 (SequenceMachineLib.triCol n + 1) * A000178 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n) : ℚ)

end

end A156584.P5175647804071296836

namespace A156584

/-- `A000178(row(n)+1)/(A000178(col(n)+1)*A000178(row(n)+1-col(n)))` -/
def P5175647804071296836.Spec : Prop :=
  ∀ n, P5175647804071296836.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P5345918449640450737

`A046792(n+1)/A290252(A089633(n)+1)`
-/

namespace A156584.P5345918449640450737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A290252 (A089633 n + 1).toNat : ℚ)

end

end A156584.P5345918449640450737

namespace A156584

/-- `A046792(n+1)/A290252(A089633(n)+1)` -/
def P5345918449640450737.Spec : Prop :=
  ∀ n, P5345918449640450737.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P3080876807817122849

`A046792(n+1)/A290252(A023758(n+2))`
-/

namespace A156584.P3080876807817122849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A290252 (A023758 (n + 2)).toNat : ℚ)

end

end A156584.P3080876807817122849

namespace A156584

/-- `A046792(n+1)/A290252(A023758(n+2))` -/
def P3080876807817122849.Spec : Prop :=
  ∀ n, P3080876807817122849.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P8253461194161420912

`A046792(n+1)/A290252(A043569(n+1)/2)`
-/

namespace A156584.P8253461194161420912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A290252 (SequenceMachineLib.roundAway ((A043569 (n + 1) : ℚ) / 2)).toNat : ℚ)

end

end A156584.P8253461194161420912

namespace A156584

/-- `A046792(n+1)/A290252(A043569(n+1)/2)` -/
def P8253461194161420912.Spec : Prop :=
  ∀ n, P8253461194161420912.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P5228075272383390297

`A046792(n+1)/A290252((A081118(n+1)+1)/2)`
-/

namespace A156584.P5228075272383390297
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A290252 (SequenceMachineLib.roundAway ((A081118 (n + 1) + 1 : ℚ) / 2)).toNat : ℚ)

end

end A156584.P5228075272383390297

namespace A156584

/-- `A046792(n+1)/A290252((A081118(n+1)+1)/2)` -/
def P5228075272383390297.Spec : Prop :=
  ∀ n, P5228075272383390297.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P655175328011101812

`A046792(n+1)/A290252(A130328(n))`
-/

namespace A156584.P655175328011101812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A290252 (A130328 n).toNat : ℚ)

end

end A156584.P655175328011101812

namespace A156584

/-- `A046792(n+1)/A290252(A130328(n))` -/
def P655175328011101812.Spec : Prop :=
  ∀ n, P655175328011101812.a n = (A156584 n : ℚ)

end A156584

/-! ## A156584.P14602455979604993706

`A046792(n+1)/A004065(A115216(n))`
-/

namespace A156584.P14602455979604993706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A004065 (A115216 n).toNat : ℚ)

end

end A156584.P14602455979604993706

namespace A156584

/-- `A046792(n+1)/A004065(A115216(n))` -/
def P14602455979604993706.Spec : Prop :=
  ∀ n, P14602455979604993706.a n = (A156584 n : ℚ)

end A156584

/-!
# A156586: A new q-combination type general triangle sequence based on Stirling first polynomials: here q=4: m=3: t(n,k)=If[m == 0, n!, Product[Sum[(-1)^(i + k)*StirlingS1[k - 1, i]*(m + 1)^i, {i, 0, k - 1}], {k, 1, n}]]; b(n,k,m)=If[n == 0, 1, t[n, m]/(t[k, m]*t[n - k, m])].

The programs for A156586, there is no canonical definition to state claims against.
-/

/-! ## A156586.P6959239096839619077

`A056939(n)*A090441(n)`
-/

namespace A156586.P6959239096839619077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056939 n * A090441 n

end

end A156586.P6959239096839619077

/-! ## A156586.P10930657980324100822

`A090441(n)*A359363(comp[∑[n]])`
-/

namespace A156586.P10930657980324100822
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090441 n * A359363 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A156586.P10930657980324100822

/-! ## A156586.P10227775448737977562

`A009963(n)/A156584(n)*A156764(n)`
-/

namespace A156586.P10227775448737977562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009963 n : ℚ) / (A156584 n : ℚ) * (A156764 n : ℚ)

end

end A156586.P10227775448737977562

/-! ## A156586.P14856428806073906101

`A056939(n)*A156767(n)/A157641(n)`
-/

namespace A156586.P14856428806073906101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056939 n * A156767 n : ℚ) / (A157641 n : ℚ)

end

end A156586.P14856428806073906101

/-! ## A156586.P12484690315330432000

`A002260(n+1)/A074909(n)*A156764(n)`
-/

namespace A156586.P12484690315330432000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) : ℚ) / (A074909 n : ℚ) * (A156764 n : ℚ)

end

end A156586.P12484690315330432000

/-!
# A156587: A new q-combination type general triangle sequence based on Stirling first polynomials: here q=5: m=4: t(n,k)=If[m == 0, n!, Product[Sum[(-1)^(i + k)*StirlingS1[k - 1, i]*(m + 1)^i, {i, 0, k - 1}], {k, 1, n}]]; b(n,k,m)=If[n == 0, 1, t[n, m]/(t[k, m]*t[n - k, m])].

The programs for A156587, there is no canonical definition to state claims against.
-/

/-! ## A156587.P4789280669102943485

`A056940(n)*A090441(n)`
-/

namespace A156587.P4789280669102943485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056940 n * A090441 n

end

end A156587.P4789280669102943485

/-! ## A156587.P9733860041374255175

`A071852(A091378(n))`
-/

namespace A156587.P9733860041374255175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071852 (A091378 n).toNat

end

end A156587.P9733860041374255175

/-! ## A156587.P12668695774279117528

`A089046(A081581(n))`
-/

namespace A156587.P12668695774279117528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089046 (A081581 n).toNat

end

end A156587.P12668695774279117528

/-! ## A156587.P10279158178298764043

`A158292(A152654(n))`
-/

namespace A156587.P10279158178298764043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158292 (A152654 n).toNat

end

end A156587.P10279158178298764043

/-! ## A156587.P7047493389919445330

`A157385(A157243(n))`
-/

namespace A156587.P7047493389919445330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157385 (A157243 n).toNat

end

end A156587.P7047493389919445330

/-!
# A156589: a(n) = 4^n - 2^n - 1.

The programs for A156589, the canonical program `A156589.P6108127963412924824` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156589 has offset 0).

The definition of A156589 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n-2^n-1` (program `A156589.P6108127963412924824`, by `A156589.P6108127963412924824.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A156589.P6108127963412924824

`4^n-2^n-1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156589

/-- `4^n-2^n-1` -/
def P6108127963412924824.Spec : Prop :=
  ∀ n, P6108127963412924824.a n = A156589 n

theorem P6108127963412924824.correct : P6108127963412924824.Spec := by
  intro n
  simp only [A156589]

end A156589

/-! ## A156589.P3077074913089768997

`ogf((-1+8x-10x^2)/(1-7x+14x^2-8x^3))`
-/

namespace A156589.P3077074913089768997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 8, -10] [1, -7, 14, -8] n

end

end A156589.P3077074913089768997

namespace A156589

/-- `ogf((-1+8x-10x^2)/(1-7x+14x^2-8x^3))` -/
def P3077074913089768997.Spec : Prop :=
  ∀ n, P3077074913089768997.a n = A156589 n

/-- Found by the tactic `generating_function`. -/
theorem P3077074913089768997.correct : P3077074913089768997.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156589, Nat.add_sub_cancel, A156589.P3077074913089768997.a, A156589.P6108127963412924824.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A156589

/-! ## A156589.P10111918579438226313

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=-1, a(1)=1, a(2)=11`
-/

namespace A156589.P10111918579438226313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, 1, 11] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A156589.P10111918579438226313

namespace A156589

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P10111918579438226313.Spec : Prop :=
  ∀ n, P10111918579438226313.a n = A156589 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10111918579438226313.correct : P10111918579438226313.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A156589, Nat.add_sub_cancel, A156589.P10111918579438226313.a, A156589.P6108127963412924824.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A156589, Nat.add_sub_cancel, A156589.P10111918579438226313.a, A156589.P6108127963412924824.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A156589

/-! ## A156589.P13042726779904886732

`∑[ogf((-1+8x-10x^2)/(1-6x+8x^2))]`
-/

namespace A156589.P13042726779904886732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 8, -10] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A156589.P13042726779904886732

namespace A156589

/-- `∑[ogf((-1+8x-10x^2)/(1-6x+8x^2))]` -/
def P13042726779904886732.Spec : Prop :=
  ∀ n, P13042726779904886732.a n = A156589 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13042726779904886732.correct : P13042726779904886732.Spec := by
  sequence_tactic Tactics.keepers_merged [A156589] [A156589.P13042726779904886732.f1, A156589.P13042726779904886732.a, A156589.P6108127963412924824.a] []

end A156589

/-! ## A156589.P2912834036471326448

`record[or(1, A279879(n)-2)]`
-/

namespace A156589.P2912834036471326448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A279879 n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156589.P2912834036471326448

namespace A156589

/-- `record[or(1, A279879(n)-2)]` -/
def P2912834036471326448.Spec : Prop :=
  ∀ n, P2912834036471326448.a n = A156589 n

end A156589

/-! ## A156589.P15268735819458450043

`ceil(A020522(n)-ratio[n+3])`
-/

namespace A156589.P15268735819458450043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A020522 n : ℚ) - (f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉

end

end A156589.P15268735819458450043

namespace A156589

/-- `ceil(A020522(n)-ratio[n+3])` -/
def P15268735819458450043.Spec : Prop :=
  ∀ n, P15268735819458450043.a n = A156589 n

end A156589

/-! ## A156589.P10001771824628727659

`xor(A024036(n), A171449(n))`
-/

namespace A156589.P10001771824628727659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A024036 n) (A171449 n)

end

end A156589.P10001771824628727659

namespace A156589

/-- `xor(A024036(n), A171449(n))` -/
def P10001771824628727659.Spec : Prop :=
  ∀ n, P10001771824628727659.a n = A156589 n

end A156589

/-! ## A156589.P17617461855091684731

`record[A122803(n)-A052552(n)]`
-/

namespace A156589.P17617461855091684731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n - A052552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156589.P17617461855091684731

namespace A156589

/-- `record[A122803(n)-A052552(n)]` -/
def P17617461855091684731.Spec : Prop :=
  ∀ n, P17617461855091684731.a n = A156589 n

end A156589

/-! ## A156589.P4481692641934149550

`2*C(2^n, 2)-1`
-/

namespace A156589.P4481692641934149550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (2 ^ n) 2 : ℤ) - 1

end

end A156589.P4481692641934149550

namespace A156589

/-- `2*C(2^n, 2)-1` -/
def P4481692641934149550.Spec : Prop :=
  ∀ n, P4481692641934149550.a n = A156589 n

end A156589

/-! ## A156589.P4463956609038428842

`(∑[2*a(n-1)]²-5)/4` with `a(0)=1`
-/

namespace A156589.P4463956609038428842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 5 : ℚ) / 4

end

end A156589.P4463956609038428842

namespace A156589

/-- `(∑[2*a(n-1)]²-5)/4` -/
def P4463956609038428842.Spec : Prop :=
  ∀ n, P4463956609038428842.a n = (A156589 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4463956609038428842.correct : P4463956609038428842.Spec := by
  sequence_tactic Tactics.offset_window_closers [A156589] [A156589.P4463956609038428842.f1, A156589.P4463956609038428842.a, A156589.P6108127963412924824.a] []

end A156589

/-! ## A156589.P16592035726378131023

`(A092440(n)-3)/2`
-/

namespace A156589.P16592035726378131023
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092440 n - 3 : ℚ) / 2

end

end A156589.P16592035726378131023

namespace A156589

/-- `(A092440(n)-3)/2` -/
def P16592035726378131023.Spec : Prop :=
  ∀ n, P16592035726378131023.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16592035726378131023.correct : P16592035726378131023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P16592035726378131023.a, A156589.P6108127963412924824.a] [A092440, A092440.P9739041573880748262.a]

end A156589

/-! ## A156589.P9288719245701353108

`(A169726(n)-4)/3`
-/

namespace A156589.P9288719245701353108
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169726 n - 4 : ℚ) / 3

end

end A156589.P9288719245701353108

namespace A156589

/-- `(A169726(n)-4)/3` -/
def P9288719245701353108.Spec : Prop :=
  ∀ n, P9288719245701353108.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9288719245701353108.correct : P9288719245701353108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P9288719245701353108.a, A156589.P6108127963412924824.a] [A169726, A169726.P11086986432710171647.a]

end A156589

/-! ## A156589.P3497521959154645292

`(A093112(n+1)-3)/4`
-/

namespace A156589.P3497521959154645292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093112 (n + 1) - 3 : ℚ) / 4

end

end A156589.P3497521959154645292

namespace A156589

/-- `(A093112(n+1)-3)/4` -/
def P3497521959154645292.Spec : Prop :=
  ∀ n, P3497521959154645292.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3497521959154645292.correct : P3497521959154645292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P3497521959154645292.a, A156589.P6108127963412924824.a] [A093112, A093112.P7388753159867486684.a]

end A156589

/-! ## A156589.P8280255441926494747

`(A060867(n+1)-5)/4`
-/

namespace A156589.P8280255441926494747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060867 (n + 1) - 5 : ℚ) / 4

end

end A156589.P8280255441926494747

namespace A156589

/-- `(A060867(n+1)-5)/4` -/
def P8280255441926494747.Spec : Prop :=
  ∀ n, P8280255441926494747.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8280255441926494747.correct : P8280255441926494747.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P8280255441926494747.a, A156589.P6108127963412924824.a] [A060867, A060867.P13595053921376631971.a]

end A156589

/-! ## A156589.P8453903689864520425

`(A096045(n)-A242985(n))/2`
-/

namespace A156589.P8453903689864520425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A096045 n - A242985 n : ℚ) / 2

end

end A156589.P8453903689864520425

namespace A156589

/-- `(A096045(n)-A242985(n))/2` -/
def P8453903689864520425.Spec : Prop :=
  ∀ n, P8453903689864520425.a n = (A156589 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8453903689864520425.correct : P8453903689864520425.Spec := by
  intro n
  simp only [A156589, Nat.add_sub_cancel, A156589.P8453903689864520425.a, A156589.P6108127963412924824.a, A096045, A096045.P15010219694620711667.a, A242985, A242985.P924288704119484347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156589

/-! ## A156589.P4368894975383332989

`(A103454(n+1)-A343175(n+1))/2`
-/

namespace A156589.P4368894975383332989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103454 (n + 1) - A343175 (n + 1) : ℚ) / 2

end

end A156589.P4368894975383332989

namespace A156589

/-- `(A103454(n+1)-A343175(n+1))/2` -/
def P4368894975383332989.Spec : Prop :=
  ∀ n, P4368894975383332989.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4368894975383332989.correct : P4368894975383332989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P4368894975383332989.a, A156589.P6108127963412924824.a] [A103454, A103454.P9944020970169822377.a, A343175, A343175.P10641088784924267401.a]

end A156589

/-! ## A156589.P5764698445088530120

`(2*A000079(n)²-A052548(n+1))/2`
-/

namespace A156589.P5764698445088530120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000079 n ^ 2 - A052548 (n + 1) : ℚ) / 2

end

end A156589.P5764698445088530120

namespace A156589

/-- `(2*A000079(n)²-A052548(n+1))/2` -/
def P5764698445088530120.Spec : Prop :=
  ∀ n, P5764698445088530120.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5764698445088530120.correct : P5764698445088530120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P5764698445088530120.a, A156589.P6108127963412924824.a] [A000079, A000079.P10855139691139572931.a, A052548, A052548.P18180923888402085992.a]

end A156589

/-! ## A156589.P10351162001745836051

`(A000225(2*n+1)-A000051(n+1))/2`
-/

namespace A156589.P10351162001745836051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000225 (2 * n + 1) - A000051 (n + 1) : ℚ) / 2

end

end A156589.P10351162001745836051

namespace A156589

/-- `(A000225(2*n+1)-A000051(n+1))/2` -/
def P10351162001745836051.Spec : Prop :=
  ∀ n, P10351162001745836051.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10351162001745836051.correct : P10351162001745836051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P10351162001745836051.a, A156589.P6108127963412924824.a] [A000051, A000051.P14067217022188782580.a, A000225, A000225.P6535533121115206393.a]

end A156589

/-! ## A156589.P11443878203127156982

`(A000918(2*n+1)-A000079(n+1))/2`
-/

namespace A156589.P11443878203127156982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000918 (2 * n + 1) - A000079 (n + 1) : ℚ) / 2

end

end A156589.P11443878203127156982

namespace A156589

/-- `(A000918(2*n+1)-A000079(n+1))/2` -/
def P11443878203127156982.Spec : Prop :=
  ∀ n, P11443878203127156982.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11443878203127156982.correct : P11443878203127156982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P11443878203127156982.a, A156589.P6108127963412924824.a] [A000079, A000079.P10855139691139572931.a, A000918, A000918.P14329454465793069288.a]

end A156589

/-! ## A156589.P3465485610551945757

`(A000079(2*n+1)-A052548(n+1))/2`
-/

namespace A156589.P3465485610551945757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n + 1) - A052548 (n + 1) : ℚ) / 2

end

end A156589.P3465485610551945757

namespace A156589

/-- `(A000079(2*n+1)-A052548(n+1))/2` -/
def P3465485610551945757.Spec : Prop :=
  ∀ n, P3465485610551945757.a n = (A156589 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3465485610551945757.correct : P3465485610551945757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156589] [A156589.P3465485610551945757.a, A156589.P6108127963412924824.a] [A000079, A000079.P10855139691139572931.a, A052548, A052548.P18180923888402085992.a]

end A156589

/-!
# A156591: First differences of A154570.

The programs for A156591, the canonical program `A156591.P11625793606938678271` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156591 has offset 0).

The definition of A156591 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A156591.P11625793606938678271

`ogf((2-9x+9x^2)/(1-x-2x^2))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A156591

/-- `ogf((2-9x+9x^2)/(1-x-2x^2))` -/
def P11625793606938678271.Spec : Prop :=
  ∀ n, P11625793606938678271.a n = A156591 n

theorem P11625793606938678271.correct : P11625793606938678271.Spec := by
  intro n
  simp only [A156591]

end A156591

/-! ## A156591.P2543215242432826086

`a(n-1)+2*a(n-2)` with `a(0)=2, a(1)=-7, a(2)=6`
-/

namespace A156591.P2543215242432826086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, -7, 6] fun n a =>
  a (n - 1) + 2 * a (n - 2)

end

end A156591.P2543215242432826086

namespace A156591

/-- `a(n-1)+2*a(n-2)` -/
def P2543215242432826086.Spec : Prop :=
  ∀ n, P2543215242432826086.a n = A156591 n

/-- Found by the tactic `generating_function`. -/
theorem P2543215242432826086.correct : P2543215242432826086.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156591, Nat.add_sub_cancel, A156591.P2543215242432826086.a, A156591.P11625793606938678271.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A156591

/-! ## A156591.P18385633658958880755

`a(n-1)+a(n-2)+a(n-2)` with `a(0)=2, a(1)=-7, a(2)=6`
-/

namespace A156591.P18385633658958880755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, -7, 6] fun n a =>
  a (n - 1) + (a (n - 2) + a (n - 2))

end

end A156591.P18385633658958880755

namespace A156591

/-- `a(n-1)+a(n-2)+a(n-2)` -/
def P18385633658958880755.Spec : Prop :=
  ∀ n, P18385633658958880755.a n = A156591 n

/-- Found by the tactic `generating_function`. -/
theorem P18385633658958880755.correct : P18385633658958880755.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156591, Nat.add_sub_cancel, A156591.P18385633658958880755.a, A156591.P11625793606938678271.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A156591

/-! ## A156591.P12243526318247523164

`A157823(n-1)-a(n-1)` with `a(0)=2`
-/

namespace A156591.P12243526318247523164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A157823 (n - 1) - a (n - 1)

end

end A156591.P12243526318247523164

namespace A156591

/-- `A157823(n-1)-a(n-1)` -/
def P12243526318247523164.Spec : Prop :=
  ∀ n, P12243526318247523164.a n = A156591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12243526318247523164.correct : P12243526318247523164.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156591] [A156591.P12243526318247523164.a, A156591.P11625793606938678271.a] [A157823, A157823.P16460972436249083955.a]

end A156591

/-! ## A156591.P4400960385772397726

`Δ[-(a(n-1)+2^(n-2))]` with `a(0)=1, a(1)=3`
-/

namespace A156591.P4400960385772397726
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  -(f1 (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156591.P4400960385772397726

namespace A156591

/-- `Δ[-(a(n-1)+2^(n-2))]` -/
def P4400960385772397726.Spec : Prop :=
  ∀ n, P4400960385772397726.a n = (A156591 n : ℚ)

end A156591

/-! ## A156591.P15407513722422486209

`Δ[A156067(n)+A001045(n)]`
-/

namespace A156591.P15407513722422486209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156067 n + A001045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156591.P15407513722422486209

namespace A156591

/-- `Δ[A156067(n)+A001045(n)]` -/
def P15407513722422486209.Spec : Prop :=
  ∀ n, P15407513722422486209.a n = A156591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15407513722422486209.correct : P15407513722422486209.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156591] [A156591.P15407513722422486209.f1, A156591.P15407513722422486209.a, A156591.P11625793606938678271.a] [A001045, A001045.P7867134490160464591.a, A156067, A156067.P9490065004063913372.a]

end A156591

/-! ## A156591.P17624199977198764066

`A078008(n)+Δ[A156067(n)]`
-/

namespace A156591.P17624199977198764066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156067 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078008 n + (f1 (n + 1) - f1 n)

end

end A156591.P17624199977198764066

namespace A156591

/-- `A078008(n)+Δ[A156067(n)]` -/
def P17624199977198764066.Spec : Prop :=
  ∀ n, P17624199977198764066.a n = A156591 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17624199977198764066.correct : P17624199977198764066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156591, Nat.add_sub_cancel, A156591.P17624199977198764066.f1, A156591.P17624199977198764066.a, A156591.P11625793606938678271.a, A078008, A078008.P1209086084566211837.a, A156067, A156067.P9490065004063913372.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -9, 9] [1, -1, -2] [1] [1, -1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -1, -2] [1] [1, -1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A156591

/-! ## A156591.P6450351579565154078

`Δ[A156067(n)+A128209(n)]`
-/

namespace A156591.P6450351579565154078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156067 n + A128209 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156591.P6450351579565154078

namespace A156591

/-- `Δ[A156067(n)+A128209(n)]` -/
def P6450351579565154078.Spec : Prop :=
  ∀ n, P6450351579565154078.a n = A156591 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6450351579565154078.correct : P6450351579565154078.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156591, Nat.add_sub_cancel, A156591.P6450351579565154078.f1, A156591.P6450351579565154078.a, A156591.P11625793606938678271.a, A128209, A128209.P17254602738778112197.a, A156067, A156067.P9490065004063913372.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, -9, 9] [1, -1, -2] [1, -2, -1, 2] [1, -3, -1, 7, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -3] [1, -2, -1, 2] [1, -1, -2] [1, -3, -1, 7, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 0, -3] [1, -2, -1, 2] [1, -1, -2] [1, -3, -1, 7, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A156591

/-! ## A156591.P16187781940022448990

`Δ[A156067(n)+A153643(n)]`
-/

namespace A156591.P16187781940022448990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156067 n + A153643 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156591.P16187781940022448990

namespace A156591

/-- `Δ[A156067(n)+A153643(n)]` -/
def P16187781940022448990.Spec : Prop :=
  ∀ n, P16187781940022448990.a n = A156591 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16187781940022448990.correct : P16187781940022448990.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156591, Nat.add_sub_cancel, A156591.P16187781940022448990.f1, A156591.P16187781940022448990.a, A156591.P11625793606938678271.a, A153643, A153643.P14203287351863856257.a, A156067, A156067.P9490065004063913372.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, -9, 9] [1, -1, -2] [1, -2, -1, 2] [1, -3, -1, 7, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A156591

/-! ## A156591.P10485089081805660814

`A154589(n)-2*A154570(n)`
-/

namespace A156591.P10485089081805660814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154589 n - 2 * A154570 n

end

end A156591.P10485089081805660814

namespace A156591

/-- `A154589(n)-2*A154570(n)` -/
def P10485089081805660814.Spec : Prop :=
  ∀ n, P10485089081805660814.a n = A156591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10485089081805660814.correct : P10485089081805660814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156591] [A156591.P10485089081805660814.a, A156591.P11625793606938678271.a] [A154570, A154570.P14382788854987615955.a, A154589, A154589.P3879680968054244063.a]

end A156591

/-! ## A156591.P17637737241156473506

`Δ[A154570(n)]`
-/

namespace A156591.P17637737241156473506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156591.P17637737241156473506

namespace A156591

/-- `Δ[A154570(n)]` -/
def P17637737241156473506.Spec : Prop :=
  ∀ n, P17637737241156473506.a n = A156591 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17637737241156473506.correct : P17637737241156473506.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156591, Nat.add_sub_cancel, A156591.P17637737241156473506.f1, A156591.P17637737241156473506.a, A156591.P11625793606938678271.a, A154570, A154570.P14382788854987615955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -9, 9] [1, -1, -2] [1] [1, -1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A156591

/-! ## A156591.P17526218921432723300

`Δ[A115341(n)-A084214(n)]`
-/

namespace A156591.P17526218921432723300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115341 n - A084214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156591.P17526218921432723300

namespace A156591

/-- `Δ[A115341(n)-A084214(n)]` -/
def P17526218921432723300.Spec : Prop :=
  ∀ n, P17526218921432723300.a n = A156591 n

end A156591

/-! ## A156591.P9535513241751418180

`A154570(n+1)-A154570(n)`
-/

namespace A156591.P9535513241751418180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154570 (n + 1) - A154570 n

end

end A156591.P9535513241751418180

namespace A156591

/-- `A154570(n+1)-A154570(n)` -/
def P9535513241751418180.Spec : Prop :=
  ∀ n, P9535513241751418180.a n = A156591 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9535513241751418180.correct : P9535513241751418180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A156591, Nat.add_sub_cancel, A156591.P9535513241751418180.a, A156591.P11625793606938678271.a, A154570, A154570.P14382788854987615955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -9, 9] [1, -1, -2] [1] [1, -1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A156591

/-! ## A156591.P14870408328525425280

`Δ[A144472(n+2)-(A144472(n+1)+A000079(n+1))]`
-/

namespace A156591.P14870408328525425280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144472 (n + 2) - (A144472 (n + 1) + A000079 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A156591.P14870408328525425280

namespace A156591

/-- `Δ[A144472(n+2)-(A144472(n+1)+A000079(n+1))]` -/
def P14870408328525425280.Spec : Prop :=
  ∀ n, P14870408328525425280.a n = A156591 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14870408328525425280.correct : P14870408328525425280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A156591] [A156591.P14870408328525425280.f1, A156591.P14870408328525425280.a, A156591.P11625793606938678271.a] [A000079, A000079.P10855139691139572931.a, A144472, A144472.P12511744179752286426.a]

end A156591

/-!
# A156592: Product p*q of two primes with q = 2*p + 1.

The programs for A156592, the canonical program `A156592.P11546580422876167646` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156592 has offset 1).

The definition of A156592 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A005384, A005385, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A156592.P11546580422876167646

`A005384(n+1)*A005385(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A156592

/-- `A005384(n+1)*A005385(n+1)` -/
def P11546580422876167646.Spec : Prop :=
  ∀ n, P11546580422876167646.a n = A156592 (n + 1)

theorem P11546580422876167646.correct : P11546580422876167646.Spec := by
  intro n
  simp only [A156592, Nat.add_sub_cancel]

end A156592

/-! ## A156592.P6035838950825657159

`C(A005385(1+n), 2)`
-/

namespace A156592.P6035838950825657159
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A005385 (1 + n)).toNat 2

end

end A156592.P6035838950825657159

namespace A156592

/-- `C(A005385(1+n), 2)` -/
def P6035838950825657159.Spec : Prop :=
  ∀ n, (P6035838950825657159.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P10163834853055295746

`(A077065(n+1)+1)*A005384(n+1)`
-/

namespace A156592.P10163834853055295746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A077065 (n + 1) + 1) * A005384 (n + 1)

end

end A156592.P10163834853055295746

namespace A156592

/-- `(A077065(n+1)+1)*A005384(n+1)` -/
def P10163834853055295746.Spec : Prop :=
  ∀ n, P10163834853055295746.a n = A156592 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10163834853055295746.correct : P10163834853055295746.Spec := by
  intro n
  simp only [A156592, Nat.add_sub_cancel, A156592.P10163834853055295746.a, A156592.P11546580422876167646.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A077065, A077065.P3431251406781570749.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156592

/-! ## A156592.P4865765872553141242

`(A176045(n+1)-1)*A005385(n+1)`
-/

namespace A156592.P4865765872553141242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A176045 (n + 1) - 1) * A005385 (n + 1)

end

end A156592.P4865765872553141242

namespace A156592

/-- `(A176045(n+1)-1)*A005385(n+1)` -/
def P4865765872553141242.Spec : Prop :=
  ∀ n, P4865765872553141242.a n = A156592 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4865765872553141242.correct : P4865765872553141242.Spec := by
  intro n
  simp only [A156592, Nat.add_sub_cancel, A156592.P4865765872553141242.a, A156592.P11546580422876167646.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A176045, A176045.P10228396740254184789.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156592

/-! ## A156592.P16274808309749633682

`A005385(n+1)/2*A077065(n+1)`
-/

namespace A156592.P16274808309749633682
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005385 (n + 1) : ℚ) / 2 * (A077065 (n + 1) : ℚ)

end

end A156592.P16274808309749633682

namespace A156592

/-- `A005385(n+1)/2*A077065(n+1)` -/
def P16274808309749633682.Spec : Prop :=
  ∀ n, P16274808309749633682.a n = (A156592 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16274808309749633682.correct : P16274808309749633682.Spec := by
  intro n
  simp only [A156592, Nat.add_sub_cancel, A156592.P16274808309749633682.a, A156592.P11546580422876167646.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A077065, A077065.P3431251406781570749.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156592

/-! ## A156592.P17695043607250021710

`C(A175666(n+1)-A005384(n+1), 2)`
-/

namespace A156592.P17695043607250021710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A175666 (n + 1) - A005384 (n + 1)).toNat 2

end

end A156592.P17695043607250021710

namespace A156592

/-- `C(A175666(n+1)-A005384(n+1), 2)` -/
def P17695043607250021710.Spec : Prop :=
  ∀ n, (P17695043607250021710.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P6123968505727865703

`(A176045(n+1)+A005384(n+1))*A005384(n+1)`
-/

namespace A156592.P6123968505727865703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A176045 (n + 1) + A005384 (n + 1)) * A005384 (n + 1)

end

end A156592.P6123968505727865703

namespace A156592

/-- `(A176045(n+1)+A005384(n+1))*A005384(n+1)` -/
def P6123968505727865703.Spec : Prop :=
  ∀ n, P6123968505727865703.a n = A156592 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6123968505727865703.correct : P6123968505727865703.Spec := by
  intro n
  simp only [A156592, Nat.add_sub_cancel, A156592.P6123968505727865703.a, A156592.P11546580422876167646.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A176045, A176045.P10228396740254184789.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156592

/-! ## A156592.P9604628829456548568

`(A175666(n+1)-A005385(n+1))*A005385(n+1)`
-/

namespace A156592.P9604628829456548568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A175666 (n + 1) - A005385 (n + 1)) * A005385 (n + 1)

end

end A156592.P9604628829456548568

namespace A156592

/-- `(A175666(n+1)-A005385(n+1))*A005385(n+1)` -/
def P9604628829456548568.Spec : Prop :=
  ∀ n, P9604628829456548568.a n = A156592 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9604628829456548568.correct : P9604628829456548568.Spec := by
  intro n
  simp only [A156592, Nat.add_sub_cancel, A156592.P9604628829456548568.a, A156592.P11546580422876167646.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A175666, A175666.P11802829545752177848.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156592

/-! ## A156592.P10448118831973735729

`C(A079148(n+3), 2)`
-/

namespace A156592.P10448118831973735729
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A079148 (n + 3)).toNat 2

end

end A156592.P10448118831973735729

namespace A156592

/-- `C(A079148(n+3), 2)` -/
def P10448118831973735729.Spec : Prop :=
  ∀ n, (P10448118831973735729.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P12305548537807255894

`A005384(n+1)*A079148(n+3)`
-/

namespace A156592.P12305548537807255894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1) * A079148 (n + 3)

end

end A156592.P12305548537807255894

namespace A156592

/-- `A005384(n+1)*A079148(n+3)` -/
def P12305548537807255894.Spec : Prop :=
  ∀ n, P12305548537807255894.a n = A156592 (n + 1)

end A156592

/-! ## A156592.P13480734309734174441

`p?[A348511(n+1)]*A005385(n+1)`
-/

namespace A156592.P13480734309734174441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348511 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A005385 (n + 1)

end

end A156592.P13480734309734174441

namespace A156592

/-- `p?[A348511(n+1)]*A005385(n+1)` -/
def P13480734309734174441.Spec : Prop :=
  ∀ n, P13480734309734174441.a n = A156592 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13480734309734174441.correct : P13480734309734174441.Spec := by
  sequence_tactic Tactics.offset_window_closers [A156592] [A156592.P13480734309734174441.f1, A156592.P13480734309734174441.a, A156592.P11546580422876167646.a] []

end A156592

/-! ## A156592.P10558186406858725400

`∩[A124000(n+1), A231966(n+1)]`
-/

namespace A156592.P10558186406858725400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124000 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156592.P10558186406858725400

namespace A156592

/-- `∩[A124000(n+1), A231966(n+1)]` -/
def P10558186406858725400.Spec : Prop :=
  ∀ n, (P10558186406858725400.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P7976653957804620058

`∩[A068443(n+1), A231966(n+1)]`
-/

namespace A156592.P7976653957804620058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068443 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A156592.P7976653957804620058

namespace A156592

/-- `∩[A068443(n+1), A231966(n+1)]` -/
def P7976653957804620058.Spec : Prop :=
  ∀ n, (P7976653957804620058.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P7152532766744625784

`C(p?[A164977(n+1)+1], 2)`
-/

namespace A156592.P7152532766744625784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164977 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 2

end

end A156592.P7152532766744625784

namespace A156592

/-- `C(p?[A164977(n+1)+1], 2)` -/
def P7152532766744625784.Spec : Prop :=
  ∀ n, (P7152532766744625784.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P17988317079601481546

`record[C(A023590(n+1), 2)]`
-/

namespace A156592.P17988317079601481546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A023590 (n + 1)).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A156592.P17988317079601481546

namespace A156592

/-- `record[C(A023590(n+1), 2)]` -/
def P17988317079601481546.Spec : Prop :=
  ∀ n, (P17988317079601481546.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P4327637709362571691

`C(record[A023592(1+n)], 2)`
-/

namespace A156592.P4327637709362571691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023592 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat 2

end

end A156592.P4327637709362571691

namespace A156592

/-- `C(record[A023592(1+n)], 2)` -/
def P4327637709362571691.Spec : Prop :=
  ∀ n, (P4327637709362571691.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P3829410392682256104

`C(p?[A072055(n+1)], 2)`
-/

namespace A156592.P3829410392682256104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 2

end

end A156592.P3829410392682256104

namespace A156592

/-- `C(p?[A072055(n+1)], 2)` -/
def P3829410392682256104.Spec : Prop :=
  ∀ n, (P3829410392682256104.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P5126793552034770323

`C(p?[2*A000040(n+1)+1], 2)`
-/

namespace A156592.P5126793552034770323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000040 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat 2

end

end A156592.P5126793552034770323

namespace A156592

/-- `C(p?[2*A000040(n+1)+1], 2)` -/
def P5126793552034770323.Spec : Prop :=
  ∀ n, (P5126793552034770323.a n : ℤ) = A156592 (n + 1)

end A156592

/-! ## A156592.P16428858946382707679

`A367573(A072192(n+1))-A005384(n+1)`
-/

namespace A156592.P16428858946382707679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367573 (A072192 (n + 1)).toNat - A005384 (n + 1)

end

end A156592.P16428858946382707679

namespace A156592

/-- `A367573(A072192(n+1))-A005384(n+1)` -/
def P16428858946382707679.Spec : Prop :=
  ∀ n, P16428858946382707679.a n = A156592 (n + 1)

end A156592

/-! ## A156592.P10069722067232312882

`A000040(A072192(n+1))*A005385(n+1)`
-/

namespace A156592.P10069722067232312882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A072192 (n + 1)).toNat * A005385 (n + 1)

end

end A156592.P10069722067232312882

namespace A156592

/-- `A000040(A072192(n+1))*A005385(n+1)` -/
def P10069722067232312882.Spec : Prop :=
  ∀ n, P10069722067232312882.a n = A156592 (n + 1)

end A156592

/-!
# A156593: Triangle: q=2; m=1; t(n,k) = If[m == 0, n!, Product[Sum[(-1)^i*StirlingS2[ k - 1, i]*(m + 1)^i, {i, 0, k - 1}], {k, 1, n}]]; b(n,k,m) = If[n == 0, 1, t[n, m]/(t[k, m]*t[n - k, m])].

The programs for A156593, there is no canonical definition to state claims against.
-/

/-! ## A156593.P5295378178871569388

`A133692(A341773(A152655(n))²)`
-/

namespace A156593.P5295378178871569388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133692 (A341773 (A152655 n).toNat ^ 2).toNat

end

end A156593.P5295378178871569388

/-! ## A156593.P5692197173862074870

`A138951(A052331(A001263(n+1))²)`
-/

namespace A156593.P5692197173862074870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138951 (A052331 (A001263 (n + 1)).toNat ^ 2).toNat

end

end A156593.P5692197173862074870

/-!
# A156594: Triangle: q=3; m=2; t(n,k)=If[m == 0, n!, Product[Sum[(-1)^i*StirlingS2[ k - 1, i]*(m + 1)^i, {i, 0, k - 1}], {k, 1, n}]]; b(n,k,m)=If[n == 0, 1, t[n, m]/(t[k, m]*t[n - k, m])].

The programs for A156594, there is no canonical definition to state claims against.
-/

/-! ## A156594.P15228009737504924476

`A339702(A157151(n))`
-/

namespace A156594.P15228009737504924476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339702 (A157151 n).toNat

end

end A156594.P15228009737504924476

/-!
# A156595: Fixed point of the morphism 0->011, 1->010.

The programs for A156595, the canonical program `A156595.P4549591963331449160` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156595 has offset 0).

The definition of A156595 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156595.P2129318500925058264

`char[A278997(1+n)]`
-/

namespace A156595.P2129318500925058264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278997 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A156595.P2129318500925058264

namespace A156595

/-- `char[A278997(1+n)]` -/
def P2129318500925058264.Spec : Prop :=
  ∀ n, (P2129318500925058264.a n : ℤ) = A156595 n

end A156595

/-! ## A156595.P1469181876947622814

`Δ[A256184(n)]%2`
-/

namespace A156595.P1469181876947622814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256184 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2

end

end A156595.P1469181876947622814

namespace A156595

/-- `Δ[A256184(n)]%2` -/
def P1469181876947622814.Spec : Prop :=
  ∀ n, P1469181876947622814.a n = A156595 n

end A156595

/-! ## A156595.P3800494106501473248

`and(1, Δ[A004488(n)])`
-/

namespace A156595.P3800494106501473248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004488 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (n + 1) - f1 n)

end

end A156595.P3800494106501473248

namespace A156595

/-- `and(1, Δ[A004488(n)])` -/
def P3800494106501473248.Spec : Prop :=
  ∀ n, P3800494106501473248.a n = A156595 n

end A156595

/-! ## A156595.P4549591963331449160

`and(1, Δ[A081603(n)])`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A156595

/-- `and(1, Δ[A081603(n)])` -/
def P4549591963331449160.Spec : Prop :=
  ∀ n, P4549591963331449160.a n = A156595 n

theorem P4549591963331449160.correct : P4549591963331449160.Spec := by
  intro n
  simp only [A156595]

end A156595

/-! ## A156595.P4364092394419079488

`floor(cos(Δ[A189718(n)]))`
-/

namespace A156595.P4364092394419079488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189718 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cos (f1 (n + 1) - f1 n : ℝ)⌋

end

end A156595.P4364092394419079488

namespace A156595

/-- `floor(cos(Δ[A189718(n)]))` -/
def P4364092394419079488.Spec : Prop :=
  ∀ n, P4364092394419079488.a n = A156595 n

end A156595

/-! ## A156595.P17663934223630202263

`ceil(sin(ratio[A117942(n)]))`
-/

namespace A156595.P17663934223630202263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin ((f1 (n + 1) : ℚ) / (f1 n : ℚ) : ℝ)⌉

end

end A156595.P17663934223630202263

namespace A156595

/-- `ceil(sin(ratio[A117942(n)]))` -/
def P17663934223630202263.Spec : Prop :=
  ∀ n, P17663934223630202263.a n = A156595 n

end A156595

/-! ## A156595.P2518029929981065407

`Δ[A117592(n)%3]²`
-/

namespace A156595.P2518029929981065407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117592 n) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A156595.P2518029929981065407

namespace A156595

/-- `Δ[A117592(n)%3]²` -/
def P2518029929981065407.Spec : Prop :=
  ∀ n, P2518029929981065407.a n = A156595 n

end A156595

/-! ## A156595.P8635173610025344750

`char[comp[A278996(n+1)]]`
-/

namespace A156595.P8635173610025344750
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278996 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A156595.P8635173610025344750

namespace A156595

/-- `char[comp[A278996(n+1)]]` -/
def P8635173610025344750.Spec : Prop :=
  ∀ n, (P8635173610025344750.a n : ℤ) = A156595 n

end A156595

/-! ## A156595.P3893801370939570765

`Δ[fp[A189716(n+1)]]`
-/

namespace A156595.P3893801370939570765
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189716 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A156595.P3893801370939570765

namespace A156595

/-- `Δ[fp[A189716(n+1)]]` -/
def P3893801370939570765.Spec : Prop :=
  ∀ n, P3893801370939570765.a n = A156595 n

end A156595

/-! ## A156595.P12133114224207364661

`and(1, Δ[A061436(n+1)])`
-/

namespace A156595.P12133114224207364661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061436 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (n + 1) - f1 n)

end

end A156595.P12133114224207364661

namespace A156595

/-- `and(1, Δ[A061436(n+1)])` -/
def P12133114224207364661.Spec : Prop :=
  ∀ n, P12133114224207364661.a n = A156595 n

end A156595

/-! ## A156595.P4460287830534201047

`and(1, Δ[A117966(n)]+1)`
-/

namespace A156595.P4460287830534201047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (f1 (n + 1) - f1 n + 1)

end

end A156595.P4460287830534201047

namespace A156595

/-- `and(1, Δ[A117966(n)]+1)` -/
def P4460287830534201047.Spec : Prop :=
  ∀ n, P4460287830534201047.a n = A156595 n

end A156595

/-! ## A156595.P5693063946836584352

`abs(floor(acot(A113421(n+1))))`
-/

namespace A156595.P5693063946836584352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊SequenceMachineLib.acot (A113421 (n + 1) : ℝ)⌋|

end

end A156595.P5693063946836584352

namespace A156595

/-- `abs(floor(acot(A113421(n+1))))` -/
def P5693063946836584352.Spec : Prop :=
  ∀ n, P5693063946836584352.a n = A156595 n

end A156595

/-! ## A156595.P13868794208889032624

`A189718((Δ[A189718(n)]+1)²)`
-/

namespace A156595.P13868794208889032624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189718 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189718 ((f1 (n + 1) - f1 n + 1) ^ 2).toNat

end

end A156595.P13868794208889032624

namespace A156595

/-- `A189718((Δ[A189718(n)]+1)²)` -/
def P13868794208889032624.Spec : Prop :=
  ∀ n, P13868794208889032624.a n = A156595 n

end A156595

/-! ## A156595.P6195701086494470086

`xor(A080846(n+1), A182581(n+1))`
-/

namespace A156595.P6195701086494470086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A080846 (n + 1)) (A182581 (n + 1))

end

end A156595.P6195701086494470086

namespace A156595

/-- `xor(A080846(n+1), A182581(n+1))` -/
def P6195701086494470086.Spec : Prop :=
  ∀ n, P6195701086494470086.a n = A156595 n

end A156595

/-! ## A156595.P6255692564386265591

`∑{d}[n+1, A011655(#-1)*A154271((n+1)/#)]`
-/

namespace A156595.P6255692564386265591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011655 (d - 1) * A154271 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A156595.P6255692564386265591

namespace A156595

/-- `∑{d}[n+1, A011655(#-1)*A154271((n+1)/#)]` -/
def P6255692564386265591.Spec : Prop :=
  ∀ n, P6255692564386265591.a n = A156595 n

end A156595

/-! ## A156595.P262874060034447596

`abs(Δ[A064990(n)])`
-/

namespace A156595.P262874060034447596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A156595.P262874060034447596

namespace A156595

/-- `abs(Δ[A064990(n)])` -/
def P262874060034447596.Spec : Prop :=
  ∀ n, P262874060034447596.a n = A156595 n

end A156595

/-! ## A156595.P2047643001169100360

`A182581(A002517(n+1))`
-/

namespace A156595.P2047643001169100360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182581 (A002517 (n + 1)).toNat

end

end A156595.P2047643001169100360

namespace A156595

/-- `A182581(A002517(n+1))` -/
def P2047643001169100360.Spec : Prop :=
  ∀ n, P2047643001169100360.a n = A156595 n

end A156595

/-! ## A156595.P2564756941266044830

`(A064990(n+1)-A064990(n))²`
-/

namespace A156595.P2564756941266044830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A064990 (n + 1) - A064990 n) ^ 2

end

end A156595.P2564756941266044830

namespace A156595

/-- `(A064990(n+1)-A064990(n))²` -/
def P2564756941266044830.Spec : Prop :=
  ∀ n, P2564756941266044830.a n = A156595 n

end A156595

/-! ## A156595.P6884211564453961249

`char[fp[A189717(n+1)]]`
-/

namespace A156595.P6884211564453961249
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189717 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A156595.P6884211564453961249

namespace A156595

/-- `char[fp[A189717(n+1)]]` -/
def P6884211564453961249.Spec : Prop :=
  ∀ n, (P6884211564453961249.a n : ℤ) = A156595 n

end A156595

/-!
# A156596: Infinite Fibonacci word fractal sequence.

The programs for A156596, the canonical program `A156596.P16517224717250966737` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A156596 has offset 1).

The definition of A156596 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A156596.P8855672341190463646

`gcd(2, n+1)*Δ[floor((n+1)/ϕ)]`
-/

namespace A156596.P8855672341190463646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (n + 1) : ℤ) * (f1 (n + 1) - f1 n)

end

end A156596.P8855672341190463646

namespace A156596

/-- `gcd(2, n+1)*Δ[floor((n+1)/ϕ)]` -/
def P8855672341190463646.Spec : Prop :=
  ∀ n, P8855672341190463646.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P8121168719799428683

`log2(gcd(4, runs[floor((n+2)/ϕ)]+2*n))`
-/

namespace A156596.P8121168719799428683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 2 : ℝ) / Real.goldenRatio⌋

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 4 (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n + 2 * n) : ℝ)

end

end A156596.P8121168719799428683

namespace A156596

/-- `log2(gcd(4, runs[floor((n+2)/ϕ)]+2*n))` -/
def P8121168719799428683.Spec : Prop :=
  ∀ n, P8121168719799428683.a n = (A156596 (n + 1) : ℝ)

end A156596

/-! ## A156596.P14535375005674894855

`(1+n%2)*char[floor((n+1)*ϕ)-1]`
-/

namespace A156596.P14535375005674894855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) * Real.goldenRatio⌋ - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n % 2) * (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A156596.P14535375005674894855

namespace A156596

/-- `(1+n%2)*char[floor((n+1)*ϕ)-1]` -/
def P14535375005674894855.Spec : Prop :=
  ∀ n, (P14535375005674894855.a n : ℤ) = A156596 (n + 1)

end A156596

/-! ## A156596.P2099903871725690374

`col(7-A143668(n+1))`
-/

namespace A156596.P2099903871725690374
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (7 - A143668 (n + 1)).toNat

end

end A156596.P2099903871725690374

namespace A156596

/-- `col(7-A143668(n+1))` -/
def P2099903871725690374.Spec : Prop :=
  ∀ n, (P2099903871725690374.a n : ℤ) = A156596 (n + 1)

end A156596

/-! ## A156596.P16517224717250966737

`(n%2+1)*A005614(n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A156596

/-- `(n%2+1)*A005614(n)` -/
def P16517224717250966737.Spec : Prop :=
  ∀ n, P16517224717250966737.a n = A156596 (n + 1)

theorem P16517224717250966737.correct : P16517224717250966737.Spec := by
  intro n
  simp only [A156596, Nat.add_sub_cancel]

end A156596

/-! ## A156596.P3651312546457181704

`log2(gcd(4, A014675(n)+2*n))`
-/

namespace A156596.P3651312546457181704
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 4 (A014675 n + (2 * n : ℤ)) : ℝ)

end

end A156596.P3651312546457181704

namespace A156596

/-- `log2(gcd(4, A014675(n)+2*n))` -/
def P3651312546457181704.Spec : Prop :=
  ∀ n, P3651312546457181704.a n = (A156596 (n + 1) : ℝ)

end A156596

/-! ## A156596.P2363678458472497402

`char[floor(ϕ*(n+1))-1]*A000034(n)`
-/

namespace A156596.P2363678458472497402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋ - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A000034 n

end

end A156596.P2363678458472497402

namespace A156596

/-- `char[floor(ϕ*(n+1))-1]*A000034(n)` -/
def P2363678458472497402.Spec : Prop :=
  ∀ n, P2363678458472497402.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P16299227460283177110

`val(A244586(Δ[floor((n+1)/ϕ)+n²]), 2)`
-/

namespace A156596.P16299227460283177110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋ + (n ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A244586 (f1 (n + 1) - f1 n).toNat).toNat 2

end

end A156596.P16299227460283177110

namespace A156596

/-- `val(A244586(Δ[floor((n+1)/ϕ)+n²]), 2)` -/
def P16299227460283177110.Spec : Prop :=
  ∀ n, (P16299227460283177110.a n : ℤ) = A156596 (n + 1)

end A156596

/-! ## A156596.P14006119217047547908

`log2(Δ[floor(ϕ*(n+1))])*A236398(2*n+1)`
-/

namespace A156596.P14006119217047547908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ) * (A236398 (2 * n + 1) : ℝ)

end

end A156596.P14006119217047547908

namespace A156596

/-- `log2(Δ[floor(ϕ*(n+1))])*A236398(2*n+1)` -/
def P14006119217047547908.Spec : Prop :=
  ∀ n, P14006119217047547908.a n = (A156596 (n + 1) : ℝ)

end A156596

/-! ## A156596.P4798420076414186311

`A000032(and(2*n+1, Δ[floor(ϕ*(n+1))]))-1`
-/

namespace A156596.P4798420076414186311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Int.land (2 * n + 1 : ℤ) (f1 (n + 1) - f1 n)).toNat - 1

end

end A156596.P4798420076414186311

namespace A156596

/-- `A000032(and(2*n+1, Δ[floor(ϕ*(n+1))]))-1` -/
def P4798420076414186311.Spec : Prop :=
  ∀ n, P4798420076414186311.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P15101687374977199844

`A088689(A287803(n+1))`
-/

namespace A156596.P15101687374977199844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088689 (A287803 (n + 1)).toNat

end

end A156596.P15101687374977199844

namespace A156596

/-- `A088689(A287803(n+1))` -/
def P15101687374977199844.Spec : Prop :=
  ∀ n, P15101687374977199844.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P4307859473178463726

`A131743(A287658(n+1))`
-/

namespace A156596.P4307859473178463726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131743 (A287658 (n + 1)).toNat

end

end A156596.P4307859473178463726

namespace A156596

/-- `A131743(A287658(n+1))` -/
def P4307859473178463726.Spec : Prop :=
  ∀ n, P4307859473178463726.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P9915946583642221793

`A000034(n)*A005614(n)`
-/

namespace A156596.P9915946583642221793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A005614 n

end

end A156596.P9915946583642221793

namespace A156596

/-- `A000034(n)*A005614(n)` -/
def P9915946583642221793.Spec : Prop :=
  ∀ n, P9915946583642221793.a n = A156596 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9915946583642221793.correct : P9915946583642221793.Spec := by
  intro n
  simp only [A156596, Nat.add_sub_cancel, A156596.P9915946583642221793.a, A156596.P16517224717250966737.a, A000034, A000034.P10773112074177680709.a, A005614, A005614.P5927283876123815402.a, A005206, A005206.P7910201692454662432.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156596

/-! ## A156596.P5810293935200480222

`A005614(n)*A084642(n)`
-/

namespace A156596.P5810293935200480222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 n * A084642 n

end

end A156596.P5810293935200480222

namespace A156596

/-- `A005614(n)*A084642(n)` -/
def P5810293935200480222.Spec : Prop :=
  ∀ n, P5810293935200480222.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P3346867165980315937

`(A000035(n)+1)*A005614(n)`
-/

namespace A156596.P3346867165980315937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n + 1) * A005614 n

end

end A156596.P3346867165980315937

namespace A156596

/-- `(A000035(n)+1)*A005614(n)` -/
def P3346867165980315937.Spec : Prop :=
  ∀ n, P3346867165980315937.a n = A156596 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3346867165980315937.correct : P3346867165980315937.Spec := by
  intro n
  simp only [A156596, Nat.add_sub_cancel, A156596.P3346867165980315937.a, A156596.P16517224717250966737.a, A000035, A000035.P2023072528413494694.a, A005614, A005614.P5927283876123815402.a, A005206, A005206.P7910201692454662432.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A156596

/-! ## A156596.P7867765091634042308

`A000034(n)*A096270(n+1)`
-/

namespace A156596.P7867765091634042308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A096270 (n + 1)

end

end A156596.P7867765091634042308

namespace A156596

/-- `A000034(n)*A096270(n+1)` -/
def P7867765091634042308.Spec : Prop :=
  ∀ n, P7867765091634042308.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P3000727275891399382

`A005614(n)*A176895(2*n)`
-/

namespace A156596.P3000727275891399382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 n * A176895 (2 * n)

end

end A156596.P3000727275891399382

namespace A156596

/-- `A005614(n)*A176895(2*n)` -/
def P3000727275891399382.Spec : Prop :=
  ∀ n, P3000727275891399382.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P5059510665803806494

`A000034(n)%A050141(n+1)`
-/

namespace A156596.P5059510665803806494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000034 n) (A050141 (n + 1))

end

end A156596.P5059510665803806494

namespace A156596

/-- `A000034(n)%A050141(n+1)` -/
def P5059510665803806494.Spec : Prop :=
  ∀ n, P5059510665803806494.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P16528190397447676912

`A001370(n)%A050141(n+1)`
-/

namespace A156596.P16528190397447676912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001370 n) (A050141 (n + 1))

end

end A156596.P16528190397447676912

namespace A156596

/-- `A001370(n)%A050141(n+1)` -/
def P16528190397447676912.Spec : Prop :=
  ∀ n, P16528190397447676912.a n = A156596 (n + 1)

end A156596

/-! ## A156596.P6255065322542386063

`A010065(n)%A050141(n+1)`
-/

namespace A156596.P6255065322542386063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A010065 n) (A050141 (n + 1))

end

end A156596.P6255065322542386063

namespace A156596

/-- `A010065(n)%A050141(n+1)` -/
def P6255065322542386063.Spec : Prop :=
  ∀ n, P6255065322542386063.a n = A156596 (n + 1)

end A156596

/-!
# A156599: Triangle T(n, k, m) = t(n, m)/(t(k, m)*t(n-k, m)), where t(n, k) = Product_{j=1..n} p(j, k+1), p(n, x) = Sum_{j=0..n} (-1)^j*A053122(n, j)*x^j, and m = 5, read by rows.

The programs for A156599, there is no canonical definition to state claims against.
-/

/-! ## A156599.P17127302022522872172

`A329116(A173585(n))`
-/

namespace A156599.P17127302022522872172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329116 (A173585 n).toNat

end

end A156599.P17127302022522872172

/-! ## A156599.P2011030754493665803

`A137396(4*A098568(n))`
-/

namespace A156599.P2011030754493665803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137396 (4 * A098568 n).toNat

end

end A156599.P2011030754493665803

/-! ## A156599.P12589583659776803618

`A363779(2*(A007318(n)+1)²)`
-/

namespace A156599.P12589583659776803618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363779 (2 * (A007318 n + 1) ^ 2).toNat

end

end A156599.P12589583659776803618

/-! ## A156599.P4943727442597050304

`A116469(n+1)*A117162(A116469(n+1))`
-/

namespace A156599.P4943727442597050304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116469 (n + 1) * A117162 (A116469 (n + 1)).toNat

end

end A156599.P4943727442597050304

/-! ## A156599.P13736930996934060562

`A067856(A172302(n+1))*A116469(n+1)`
-/

namespace A156599.P13736930996934060562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067856 (A172302 (n + 1)).toNat * A116469 (n + 1)

end

end A156599.P13736930996934060562

