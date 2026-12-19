import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C001
import Seq.B008.C000
import Seq.B008.C001
import Seq.B010.C000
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
# A390500: a(n) = Sum_{k=0..n} (-1)^k * (3*k+1) * binomial(4*n-k+1,n-k)/(4*n-k+1).

The programs for A390500, the canonical program `A390500.P2690763661996857251` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390500 has offset 0).

The definition of A390500 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390500.P2690763661996857251

`∑{#}[n, (-1)^#*(3*#+1)*C(4*n-#+1, n-#)/(4*n-#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390500

/-- `∑{#}[n, (-1)^#*(3*#+1)*C(4*n-#+1, n-#)/(4*n-#+1)]` -/
def P2690763661996857251.Spec : Prop :=
  ∀ n, P2690763661996857251.a n = (A390500 n : ℚ)

end A390500

/-! ## A390500.P10249461775087139988

`A054899(A006509(10*a(n-1)))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A390500.P10249461775087139988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  A054899 (A006509 (10 * a (n - 1)).toNat).toNat

end

end A390500.P10249461775087139988

namespace A390500

/-- `A054899(A006509(10*a(n-1)))` -/
def P10249461775087139988.Spec : Prop :=
  ∀ n, P10249461775087139988.a n = A390500 n

end A390500

/-!
# A390501: a(n) = floor((4^n - 3^n - n + 2)/2).

The programs for A390501, the canonical program `A390501.P11829287581223766444` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390501 has offset 1).

The definition of A390501 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((4^(n+1)-3^(n+1)-(n+1)+2)/2)` (program `A390501.P11829287581223766444`, by `A390501.P11829287581223766444.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390501.P602156828736820051

`ogf((1-5x+12x^2-8x^3-6x^4)/(1-8x+18x^2-4x^3-19x^4+12x^5))`
-/

namespace A390501.P602156828736820051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 12, -8, -6] [1, -8, 18, -4, -19, 12] n

end

end A390501.P602156828736820051

namespace A390501

/-- `ogf((1-5x+12x^2-8x^3-6x^4)/(1-8x+18x^2-4x^3-19x^4+12x^5))` -/
def P602156828736820051.Spec : Prop :=
  ∀ n, P602156828736820051.a n = A390501 (n + 1)

end A390501

/-! ## A390501.P11829287581223766444

`floor((4^(n+1)-3^(n+1)-(n+1)+2)/2)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390501

/-- `floor((4^(n+1)-3^(n+1)-(n+1)+2)/2)` -/
def P11829287581223766444.Spec : Prop :=
  ∀ n, P11829287581223766444.a n = A390501 (n + 1)

theorem P11829287581223766444.correct : P11829287581223766444.Spec := by
  intro n
  simp only [A390501, Nat.add_sub_cancel]

end A390501

/-! ## A390501.P18240785796849532156

`A084174(n)+A036239(n+1)`
-/

namespace A390501.P18240785796849532156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084174 n + A036239 (n + 1)

end

end A390501.P18240785796849532156

namespace A390501

/-- `A084174(n)+A036239(n+1)` -/
def P18240785796849532156.Spec : Prop :=
  ∀ n, P18240785796849532156.a n = A390501 (n + 1)

end A390501

/-! ## A390501.P8661559067874423476

`A084174(n)+A085350(n)-A094374(n)`
-/

namespace A390501.P8661559067874423476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084174 n + (A085350 n - A094374 n)

end

end A390501.P8661559067874423476

namespace A390501

/-- `A084174(n)+A085350(n)-A094374(n)` -/
def P8661559067874423476.Spec : Prop :=
  ∀ n, P8661559067874423476.a n = A390501 (n + 1)

end A390501

/-! ## A390501.P1258818769061924839

`A084174(n)+A390529(n)-A126646(n)`
-/

namespace A390501.P1258818769061924839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084174 n + (A390529 n - A126646 n)

end

end A390501.P1258818769061924839

namespace A390501

/-- `A084174(n)+A390529(n)-A126646(n)` -/
def P1258818769061924839.Spec : Prop :=
  ∀ n, P1258818769061924839.a n = A390501 (n + 1)

end A390501

/-! ## A390501.P1690453638294655575

`A084174(n)+A129868(n)-A029858(n+1)`
-/

namespace A390501.P1690453638294655575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084174 n + (A129868 n - A029858 (n + 1))

end

end A390501.P1690453638294655575

namespace A390501

/-- `A084174(n)+A129868(n)-A029858(n+1)` -/
def P1690453638294655575.Spec : Prop :=
  ∀ n, P1690453638294655575.a n = A390501 (n + 1)

end A390501

/-! ## A390501.P17617308856605449830

`A084174(n)+A390529(n)-A000225(n+1)`
-/

namespace A390501.P17617308856605449830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084174 n + (A390529 n - A000225 (n + 1))

end

end A390501.P17617308856605449830

namespace A390501

/-- `A084174(n)+A390529(n)-A000225(n+1)` -/
def P17617308856605449830.Spec : Prop :=
  ∀ n, P17617308856605449830.a n = A390501 (n + 1)

end A390501

/-!
# A390502: Irregular triangle read by rows in which row n lists the number of cells under the Dyck paths of semilength n in the first quadrant of the square grid in nondecreasing order, n >= 0.

The programs for A390502, there is no canonical definition to state claims against.
-/

/-! ## A390502.P5595789797717361966

`A029837(1+A051912(n)*row(A357135(n+3))!)`
-/

namespace A390502.P5595789797717361966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (1 + A051912 n * (Nat.factorial (SequenceMachineLib.triRow (A357135 (n + 3)).toNat) : ℤ)).toNat

end

end A390502.P5595789797717361966

/-! ## A390502.P16572609138064759428

`A217032(A094387(n+1)-A111856(n+1))`
-/

namespace A390502.P16572609138064759428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217032 (A094387 (n + 1) - A111856 (n + 1)).toNat

end

end A390502.P16572609138064759428

/-!
# A390505: a(n) = AN-run sequence of the n-th 01-word, where all 01-words are lexicographically ordered as in A076478; see Comments.

The programs for A390505, there is no canonical definition to state claims against.
-/

/-! ## A390505.P6117718382905486964

`record[A004053(A032982(n+1)+1)]`
-/

namespace A390505.P6117718382905486964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004053 (A032982 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390505.P6117718382905486964

/-!
# A390506: a(n) = length of A390505(n).

The programs for A390506, there is no canonical definition to state claims against.
-/

/-! ## A390506.P13908677303445226142

`∑{digits}[A390505(n+1), A000108(#)]`
-/

namespace A390506.P13908677303445226142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000108 x).sum

end

end A390506.P13908677303445226142

/-! ## A390506.P8274312339341511911

`∑{digits}[A390505(n+1), A000367(#)]`
-/

namespace A390506.P8274312339341511911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000367 x).sum

end

end A390506.P8274312339341511911

/-! ## A390506.P16213497404591780948

`∑{digits}[A390505(n+1), A002033(#)]`
-/

namespace A390506.P16213497404591780948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A002033 x).sum

end

end A390506.P16213497404591780948

/-! ## A390506.P12075551366198073393

`∑{digits}[A390505(n+1), A003108(#)]`
-/

namespace A390506.P12075551366198073393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A003108 x).sum

end

end A390506.P12075551366198073393

/-! ## A390506.P7560336575659701510

`∑{digits}[A390505(n+1), A006252(#)]`
-/

namespace A390506.P7560336575659701510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A006252 x).sum

end

end A390506.P7560336575659701510

/-! ## A390506.P2108236288005592381

`∑{digits}[A390505(n+1), A008805(#)]`
-/

namespace A390506.P2108236288005592381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A008805 x).sum

end

end A390506.P2108236288005592381

/-! ## A390506.P4260121464359566217

`∑{digits}[A390505(1+n), A053250(#)]`
-/

namespace A390506.P4260121464359566217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A053250 x).sum

end

end A390506.P4260121464359566217

/-! ## A390506.P12671718696689122305

`∑{digits}[A390505(n+1), A055887(#)]`
-/

namespace A390506.P12671718696689122305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A055887 x).sum

end

end A390506.P12671718696689122305

/-! ## A390506.P14911620567989015854

`∑{digits}[A390505(n+1), A215703(#)]`
-/

namespace A390506.P14911620567989015854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A215703 x).sum

end

end A390506.P14911620567989015854

/-! ## A390506.P14517396390290763954

`∑{digits}[A390505(n+1), A390476(#)]`
-/

namespace A390506.P14517396390290763954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A390476 x).sum

end

end A390506.P14517396390290763954

/-! ## A390506.P3474895197639797366

`∑{digits}[A390505(n+1), A390477(#)]`
-/

namespace A390506.P3474895197639797366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A390477 x).sum

end

end A390506.P3474895197639797366

/-! ## A390506.P16197807244836924703

`floor(log2(A390508(n+1)))`
-/

namespace A390506.P16197807244836924703
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A390508 (n + 1)).toNat

end

end A390506.P16197807244836924703

/-! ## A390506.P16432068815486398691

`A070939(floor(A390508(n+1)/2))`
-/

namespace A390506.P16432068815486398691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 ⌊(A390508 (n + 1) : ℚ) / 2⌋.toNat

end

end A390506.P16432068815486398691

/-! ## A390506.P6446051061397394874

`A000523(A390508(n+1))`
-/

namespace A390506.P6446051061397394874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A390508 (n + 1)).toNat

end

end A390506.P6446051061397394874

/-!
# A390507: a(n) = number of 1's in A390505(n).

The programs for A390507, there is no canonical definition to state claims against.
-/

/-! ## A390507.P12089890679796387083

`∑{digits}[A390505(1+n), #]`
-/

namespace A390507.P12089890679796387083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390505 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A390507.P12089890679796387083

/-! ## A390507.P10471149486656878109

`A048881(A390508(n+1))`
-/

namespace A390507.P10471149486656878109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (A390508 (n + 1)).toNat

end

end A390507.P10471149486656878109

/-! ## A390507.P3760630018532164265

`A358550(A374997(n+1)+A334704(n+1))`
-/

namespace A390507.P3760630018532164265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358550 (A374997 (n + 1) + A334704 (n + 1)).toNat

end

end A390507.P3760630018532164265

/-!
# A390511: a(n) = prime(A391807(n)).

The programs for A390511, there is no canonical definition to state claims against.
-/

/-! ## A390511.P9082471421541761613

`A000040(A391807(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A390511.P9082471421541761613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A391807 (n + 1)).toNat

end

end A390511.P9082471421541761613

/-! ## A390511.P13369333262720355109

`A008578(A391807(n+1)+1)`
-/

namespace A390511.P13369333262720355109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A391807 (n + 1) + 1).toNat

end

end A390511.P13369333262720355109

/-! ## A390511.P4088560896752453606

`A182986(A391807(n+1)+1)`
-/

namespace A390511.P4088560896752453606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A391807 (n + 1) + 1).toNat

end

end A390511.P4088560896752453606

/-!
# A390513: Rectangular array, (U(n,k)), read by descending antidiagonals. Let S be the sequence of all 01 words in lexicographic order. Then U(n,k) is the position in A390512 of the index of the word 0^(k-1)w(n), where w(n) is the n-th word in S that is 0 or has first letter 1.

The programs for A390513, there is no canonical definition to state claims against.
-/

/-! ## A390513.P1649344486528728647

`A153151(A345254(1+n))`
-/

namespace A390513.P1649344486528728647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153151 (A345254 (1 + n)).toNat

end

end A390513.P1649344486528728647

/-!
# A390514: Triangle read by rows: T(n,k) is the number of points missed by the longest non-intersecting loop starting at (0,0) on the n X k torus consisting of steps up and to the right, 1 <= k <= n.

The programs for A390514, there is no canonical definition to state claims against.
-/

/-! ## A390514.P4039828065662389328

`(row(n)+1)*(col(n)+1)-A306779(C(row(n)+1, 2)+col(n)+1)`
-/

namespace A390514.P4039828065662389328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n + 1) * (SequenceMachineLib.triCol n + 1) : ℤ) - A306779 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + (SequenceMachineLib.triCol n + 1))

end

end A390514.P4039828065662389328

/-! ## A390514.P8079393393077410768

`A075362(1+n)-A306779(n+1)`
-/

namespace A390514.P8079393393077410768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075362 (1 + n) - A306779 (n + 1)

end

end A390514.P8079393393077410768

/-! ## A390514.P16938961022384022168

`A075362(n+1)%A306779(n+1)`
-/

namespace A390514.P16938961022384022168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A075362 (n + 1)) (A306779 (n + 1))

end

end A390514.P16938961022384022168

/-! ## A390514.P6469765513987245138

`A031653(n+1)%A111604(n+1)`
-/

namespace A390514.P6469765513987245138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031653 (n + 1)) (A111604 (n + 1))

end

end A390514.P6469765513987245138

/-! ## A390514.P8924004734634656188

`A363373(n)%A097847(n+1)`
-/

namespace A390514.P8924004734634656188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A363373 n) (A097847 (n + 1))

end

end A390514.P8924004734634656188

/-!
# A390515: Number of free polyforms made of T-pipes connected end-to-end (not perpendicular).

The programs for A390515, there is no canonical definition to state claims against.
-/

/-! ## A390515.P11785452424197600679

`A195151(A193675(n))+A193661(n)`
-/

namespace A390515.P11785452424197600679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195151 (A193675 n).toNat + A193661 n

end

end A390515.P11785452424197600679

/-!
# A390516: a(n) is the number of occurrences of n^2 in A390375.

The programs for A390516, there is no canonical definition to state claims against.
-/

/-! ## A390516.P1969755194211396142

`A267825(A267825(n)+A221847(n+1))`
-/

namespace A390516.P1969755194211396142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267825 (A267825 n + A221847 (n + 1)).toNat

end

end A390516.P1969755194211396142

/-! ## A390516.P13513069849926605233

`abs(abs(2-A091661(A248869(n+2)))-2)`
-/

namespace A390516.P13513069849926605233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(|2 - A091661 (A248869 (n + 2)).toNat| - 2)|

end

end A390516.P13513069849926605233

/-! ## A390516.P8920901796797814137

`A319702(A010551(n))-A113306(n+1)`
-/

namespace A390516.P8920901796797814137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (A010551 n).toNat - A113306 (n + 1)

end

end A390516.P8920901796797814137

/-! ## A390516.P3670128388710575129

`A333381(∑[A124767(n)*A275892(2*n+5)])`
-/

namespace A390516.P3670128388710575129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124767 n * A275892 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333381 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A390516.P3670128388710575129

/-!
# A390517: a(n) = Sum_{k=0..floor(n/3)} (-1)^k * (4*k+1) * binomial(3*n-5*k+1,n-3*k)/(3*n-5*k+1).

The programs for A390517, there is no canonical definition to state claims against.
-/

/-! ## A390517.P14764612649262392355

`A317141(∏[∑[n!/floor(n/2)!²]])`
-/

namespace A390517.P14764612649262392355
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (Nat.factorial ⌊(n : ℚ) / 2⌋.toNat ^ 2 : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317141 (SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A390517.P14764612649262392355

/-! ## A390517.P3589689618645695841

`A076885(∑[A391296(n)])`
-/

namespace A390517.P3589689618645695841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391296 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076885 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A390517.P3589689618645695841

/-!
# A390518: a(n) = Sum_{k=0..floor(n/4)} (-1)^k * (5*k+1) * binomial(3*n-7*k+1,n-4*k)/(3*n-7*k+1).

The programs for A390518, there is no canonical definition to state claims against.
-/

/-! ## A390518.P5099611997803470669

`3*A361233(a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A390518.P5099611997803470669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  3 * A361233 (a (n - 1)).toNat

end

end A390518.P5099611997803470669

/-! ## A390518.P15004758767435095631

`A214701(A001764(n))`
-/

namespace A390518.P15004758767435095631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214701 (A001764 n).toNat

end

end A390518.P15004758767435095631

/-!
# A390519: a(n) = Sum_{k=0..n} (4*k+1) * binomial(3*n+k+1,n-k)/(3*n+k+1).

The programs for A390519, the canonical program `A390519.P18323353594682062509` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390519 has offset 0).

The definition of A390519 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390519.P18323353594682062509

`∑{#}[n, (4*#+1)*C(3*n+#+1, n-#)/(3*n+#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390519

/-- `∑{#}[n, (4*#+1)*C(3*n+#+1, n-#)/(3*n+#+1)]` -/
def P18323353594682062509.Spec : Prop :=
  ∀ n, P18323353594682062509.a n = (A390519 n : ℚ)

end A390519

/-! ## A390519.P5222244177658511595

`A138164(2*n)`
-/

namespace A390519.P5222244177658511595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138164 (2 * n)

end

end A390519.P5222244177658511595

namespace A390519

/-- `A138164(2*n)` -/
def P5222244177658511595.Spec : Prop :=
  ∀ n, P5222244177658511595.a n = A390519 n

end A390519

/-! ## A390519.P14432272695700563580

`A191321(4*n)`
-/

namespace A390519.P14432272695700563580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191321 (4 * n)

end

end A390519.P14432272695700563580

namespace A390519

/-- `A191321(4*n)` -/
def P14432272695700563580.Spec : Prop :=
  ∀ n, P14432272695700563580.a n = A390519 n

end A390519

/-!
# A390520: a(n) = Sum_{k=0..n} (5*k+1) * binomial(3*n+2*k+1,n-k)/(3*n+2*k+1).

The programs for A390520, the canonical program `A390520.P17295142435797317077` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390520 has offset 0).

The definition of A390520 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390520.P17295142435797317077

`∑{#}[n, (5*#+1)*C(3*n+2*#+1, n-#)/(3*n+2*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390520

/-- `∑{#}[n, (5*#+1)*C(3*n+2*#+1, n-#)/(3*n+2*#+1)]` -/
def P17295142435797317077.Spec : Prop :=
  ∀ n, P17295142435797317077.a n = (A390520 n : ℚ)

end A390520

/-!
# A390521: a(n) = limiting prime of the recurrence x(k) = 1 + (phi(x(k-1)) + phi(x(k-2))) / 2 started at x(0) = x(1) = n.

The programs for A390521, there is no canonical definition to state claims against.
-/

/-! ## A390521.P14567937085153022061

`A058977(A000010(n+1)%A353847(2*(n+1)))`
-/

namespace A390521.P14567937085153022061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058977 (Int.tmod (A000010 (n + 1)) (A353847 (2 * (n + 1)))).toNat

end

end A390521.P14567937085153022061

/-! ## A390521.P1437239491884876788

`A058977(A000010(n+1)%A036744(n+1))`
-/

namespace A390521.P1437239491884876788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058977 (Int.tmod (A000010 (n + 1)) (A036744 (n + 1))).toNat

end

end A390521.P1437239491884876788

/-! ## A390521.P12300138823915230974

`A007947(((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1)%A324702(2*(n+1)))`
-/

namespace A390521.P12300138823915230974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)) (A324702 (2 * (n + 1)))).toNat

end

end A390521.P12300138823915230974

/-!
# A390524: Array read by ascending antidiagonals: A(n, k) = k * Fibonacci(n).

The programs for A390524, the canonical program `A390524.P3325490279493668610` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390524 has offset 0).

The definition of A390524 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)*A000045(row(n)-col(n))` (program `A390524.P3325490279493668610`, by `A390524.P3325490279493668610.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390524.P3325490279493668610

`col(n)*A000045(row(n)-col(n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A390524

/-- `col(n)*A000045(row(n)-col(n))` -/
def P3325490279493668610.Spec : Prop :=
  ∀ n, P3325490279493668610.a n = A390524 n

theorem P3325490279493668610.correct : P3325490279493668610.Spec := by
  intro n
  simp only [A390524]

end A390524

/-! ## A390524.P11351783749168313567

`col(n)*A212804(row(n)+1-col(n))`
-/

namespace A390524.P11351783749168313567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) * A212804 (SequenceMachineLib.triRow n + 1 - SequenceMachineLib.triCol n)

end

end A390524.P11351783749168313567

namespace A390524

/-- `col(n)*A212804(row(n)+1-col(n))` -/
def P11351783749168313567.Spec : Prop :=
  ∀ n, P11351783749168313567.a n = A390524 n

end A390524

/-! ## A390524.P18280833951892568974

`col(n)*A000045(A025581(n))`
-/

namespace A390524.P18280833951892568974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) * A000045 (A025581 n).toNat

end

end A390524.P18280833951892568974

namespace A390524

/-- `col(n)*A000045(A025581(n))` -/
def P18280833951892568974.Spec : Prop :=
  ∀ n, P18280833951892568974.a n = A390524 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P18280833951892568974.correct : P18280833951892568974.Spec := by
  sequence_tactic Tactics.window7_closers_references [A390524] [A390524.P18280833951892568974.a, A390524.P3325490279493668610.a] [A000045, A000045.P11838749114346432762.a, A025581, A025581.P16112744757063613497.a]

end A390524

/-! ## A390524.P4208289888099407328

`col(n)*A000045(A144257(n+1))`
-/

namespace A390524.P4208289888099407328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) * A000045 (A144257 (n + 1)).toNat

end

end A390524.P4208289888099407328

namespace A390524

/-- `col(n)*A000045(A144257(n+1))` -/
def P4208289888099407328.Spec : Prop :=
  ∀ n, P4208289888099407328.a n = A390524 n

end A390524

/-! ## A390524.P13267915328766864917

`col(n)*A000045(A004736(n+1)-1)`
-/

namespace A390524.P13267915328766864917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) * A000045 (A004736 (n + 1) - 1).toNat

end

end A390524.P13267915328766864917

namespace A390524

/-- `col(n)*A000045(A004736(n+1)-1)` -/
def P13267915328766864917.Spec : Prop :=
  ∀ n, P13267915328766864917.a n = A390524 n

end A390524

/-! ## A390524.P6174133227094776359

`A000045(A025581(n))*A002262(n)`
-/

namespace A390524.P6174133227094776359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A025581 n).toNat * A002262 n

end

end A390524.P6174133227094776359

namespace A390524

/-- `A000045(A025581(n))*A002262(n)` -/
def P6174133227094776359.Spec : Prop :=
  ∀ n, P6174133227094776359.a n = A390524 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6174133227094776359.correct : P6174133227094776359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390524] [A390524.P6174133227094776359.a, A390524.P3325490279493668610.a] [A000045, A000045.P11838749114346432762.a, A002262, A002262.P17823619022233514403.a, A025581, A025581.P16112744757063613497.a]

end A390524

/-! ## A390524.P10175784478295994792

`A002262(n)*A103609(A099375(n))`
-/

namespace A390524.P10175784478295994792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n * A103609 (A099375 n).toNat

end

end A390524.P10175784478295994792

namespace A390524

/-- `A002262(n)*A103609(A099375(n))` -/
def P10175784478295994792.Spec : Prop :=
  ∀ n, P10175784478295994792.a n = A390524 n

end A390524

/-! ## A390524.P9180101705106604801

`val(A055237(n), 5)*A000045(A025581(n))`
-/

namespace A390524.P9180101705106604801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A055237 n).toNat 5 : ℤ) * A000045 (A025581 n).toNat

end

end A390524.P9180101705106604801

namespace A390524

/-- `val(A055237(n), 5)*A000045(A025581(n))` -/
def P9180101705106604801.Spec : Prop :=
  ∀ n, P9180101705106604801.a n = A390524 n

end A390524

/-!
# A390525: a(n) = A000217(n)*A000045(n).

The programs for A390525, the canonical program `A390525.P327141548468234781` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390525 has offset 0).

The definition of A390525 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000217(n)*A000045(n)` (program `A390525.P327141548468234781`, by `A390525.P327141548468234781.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390525.P7883156917132393975

`∑{#}[n, #*A000045(n)]`
-/

namespace A390525.P7883156917132393975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k : ℤ) * A000045 n

end

end A390525.P7883156917132393975

namespace A390525

/-- `∑{#}[n, #*A000045(n)]` -/
def P7883156917132393975.Spec : Prop :=
  ∀ n, P7883156917132393975.a n = A390525 n

end A390525

/-! ## A390525.P2190020798145157226

`n*(n+1)/2*A000045(n)`
-/

namespace A390525.P2190020798145157226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) : ℚ) / 2 * (A000045 n : ℚ)

end

end A390525.P2190020798145157226

namespace A390525

/-- `n*(n+1)/2*A000045(n)` -/
def P2190020798145157226.Spec : Prop :=
  ∀ n, P2190020798145157226.a n = (A390525 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2190020798145157226.correct : P2190020798145157226.Spec := by
  intro n
  simp only [A390525, Nat.add_sub_cancel, A390525.P2190020798145157226.a, A390525.P327141548468234781.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390525

/-! ## A390525.P327141548468234781

`A000217(n)*A000045(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A390525

/-- `A000217(n)*A000045(n)` -/
def P327141548468234781.Spec : Prop :=
  ∀ n, P327141548468234781.a n = A390525 n

theorem P327141548468234781.correct : P327141548468234781.Spec := by
  intro n
  simp only [A390525]

end A390525

/-! ## A390525.P4937114886200556700

`ogf((x+3x^3-x^4)/(1-3x+5x^3-3x^5-x^6))`
-/

namespace A390525.P4937114886200556700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 3, -1] [1, -3, 0, 5, 0, -3, -1] n

end

end A390525.P4937114886200556700

namespace A390525

/-- `ogf((x+3x^3-x^4)/(1-3x+5x^3-3x^5-x^6))` -/
def P4937114886200556700.Spec : Prop :=
  ∀ n, P4937114886200556700.a n = A390525 n

end A390525

/-! ## A390525.P18115080539351951200

`3*a(n-1)-5*a(n-3)+3*a(n-5)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=12, a(4)=30, a(5)=75`
-/

namespace A390525.P18115080539351951200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 12, 30, 75] fun n a =>
  3 * a (n - 1) - 5 * a (n - 3) + 3 * a (n - 5) + a (n - 6)

end

end A390525.P18115080539351951200

namespace A390525

/-- `3*a(n-1)-5*a(n-3)+3*a(n-5)+a(n-6)` -/
def P18115080539351951200.Spec : Prop :=
  ∀ n, P18115080539351951200.a n = A390525 n

end A390525

/-! ## A390525.P17036020391898505238

`∑[a(n-1)+a(n-2)]*∑[n]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A390525.P17036020391898505238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A390525.P17036020391898505238

namespace A390525

/-- `∑[a(n-1)+a(n-2)]*∑[n]` -/
def P17036020391898505238.Spec : Prop :=
  ∀ n, (P17036020391898505238.a n : ℤ) = A390525 n

end A390525

/-! ## A390525.P766632397423297373

`n/2*A099920(n)`
-/

namespace A390525.P766632397423297373
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A099920 n : ℚ)

end

end A390525.P766632397423297373

namespace A390525

/-- `n/2*A099920(n)` -/
def P766632397423297373.Spec : Prop :=
  ∀ n, P766632397423297373.a n = (A390525 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P766632397423297373.correct : P766632397423297373.Spec := by
  intro n
  simp only [A390525, Nat.add_sub_cancel, A390525.P766632397423297373.a, A390525.P327141548468234781.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A099920, A099920.P14828643535484264746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390525

/-! ## A390525.P3836515843523389285

`∑[n]*A212804(n+1)`
-/

namespace A390525.P3836515843523389285
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A212804 (n + 1)

end

end A390525.P3836515843523389285

namespace A390525

/-- `∑[n]*A212804(n+1)` -/
def P3836515843523389285.Spec : Prop :=
  ∀ n, P3836515843523389285.a n = A390525 n

end A390525

/-! ## A390525.P6637246525086515398

`∑[n]*A324969(n+1)`
-/

namespace A390525.P6637246525086515398
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A324969 (n + 1)

end

end A390525.P6637246525086515398

namespace A390525

/-- `∑[n]*A324969(n+1)` -/
def P6637246525086515398.Spec : Prop :=
  ∀ n, P6637246525086515398.a n = A390525 n

end A390525

/-! ## A390525.P11651387608849167073

`(n+1)/2*A045925(n)`
-/

namespace A390525.P11651387608849167073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A045925 n : ℚ)

end

end A390525.P11651387608849167073

namespace A390525

/-- `(n+1)/2*A045925(n)` -/
def P11651387608849167073.Spec : Prop :=
  ∀ n, P11651387608849167073.a n = (A390525 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11651387608849167073.correct : P11651387608849167073.Spec := by
  intro n
  simp only [A390525, Nat.add_sub_cancel, A390525.P11651387608849167073.a, A390525.P327141548468234781.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A045925, A045925.P2609971174242523106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390525

/-! ## A390525.P13026566639038613068

`A086926(n)+A045925(n)`
-/

namespace A390525.P13026566639038613068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086926 n + A045925 n

end

end A390525.P13026566639038613068

namespace A390525

/-- `A086926(n)+A045925(n)` -/
def P13026566639038613068.Spec : Prop :=
  ∀ n, P13026566639038613068.a n = A390525 n

end A390525

/-! ## A390525.P4510825501343573363

`A000045(n)*A161680(n+1)`
-/

namespace A390525.P4510825501343573363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A161680 (n + 1)

end

end A390525.P4510825501343573363

namespace A390525

/-- `A000045(n)*A161680(n+1)` -/
def P4510825501343573363.Spec : Prop :=
  ∀ n, P4510825501343573363.a n = A390525 n

/-- Found by the tactic `unfold_references`. -/
theorem P4510825501343573363.correct : P4510825501343573363.Spec := by
  intro n
  simp only [A390525, Nat.add_sub_cancel, A390525.P4510825501343573363.a, A390525.P327141548468234781.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A161680, A161680.P17206074215489759881.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390525

/-! ## A390525.P2328029373459733821

`A000045(n)*A179865(n+1)`
-/

namespace A390525.P2328029373459733821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A179865 (n + 1)

end

end A390525.P2328029373459733821

namespace A390525

/-- `A000045(n)*A179865(n+1)` -/
def P2328029373459733821.Spec : Prop :=
  ∀ n, P2328029373459733821.a n = A390525 n

end A390525

/-! ## A390525.P13750337113351705214

`A000045(n)*A160791(2*n)`
-/

namespace A390525.P13750337113351705214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A160791 (2 * n)

end

end A390525.P13750337113351705214

namespace A390525

/-- `A000045(n)*A160791(2*n)` -/
def P13750337113351705214.Spec : Prop :=
  ∀ n, P13750337113351705214.a n = A390525 n

end A390525

/-! ## A390525.P9053523838844299187

`A000045(n)*A000124(n)-A000045(n)`
-/

namespace A390525.P9053523838844299187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A000124 n - A000045 n

end

end A390525.P9053523838844299187

namespace A390525

/-- `A000045(n)*A000124(n)-A000045(n)` -/
def P9053523838844299187.Spec : Prop :=
  ∀ n, P9053523838844299187.a n = A390525 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9053523838844299187.correct : P9053523838844299187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390525] [A390525.P9053523838844299187.a, A390525.P327141548468234781.a] [A000045, A000045.P11838749114346432762.a, A000124, A000124.P675563980313077261.a, A000217, A000217.P10269402890581615239.a]

end A390525

/-! ## A390525.P8290024153982080270

`A000217(n)*A001611(n)-A000217(n)`
-/

namespace A390525.P8290024153982080270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n * A001611 n - A000217 n

end

end A390525.P8290024153982080270

namespace A390525

/-- `A000217(n)*A001611(n)-A000217(n)` -/
def P8290024153982080270.Spec : Prop :=
  ∀ n, P8290024153982080270.a n = A390525 n

/-- Found by the tactic `unfold_references`. -/
theorem P8290024153982080270.correct : P8290024153982080270.Spec := by
  intro n
  simp only [A390525, Nat.add_sub_cancel, A390525.P8290024153982080270.a, A390525.P327141548468234781.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390525

/-! ## A390525.P1916381062133356990

`A000045(n)-A000045(n)*A080956(n+1)`
-/

namespace A390525.P1916381062133356990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - A000045 n * A080956 (n + 1)

end

end A390525.P1916381062133356990

namespace A390525

/-- `A000045(n)-A000045(n)*A080956(n+1)` -/
def P1916381062133356990.Spec : Prop :=
  ∀ n, P1916381062133356990.a n = A390525 n

/-- Found by the tactic `unfold_references`. -/
theorem P1916381062133356990.correct : P1916381062133356990.Spec := by
  intro n
  simp only [A390525, Nat.add_sub_cancel, A390525.P1916381062133356990.a, A390525.P327141548468234781.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A080956, A080956.P12689175688767201437.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390525

/-! ## A390525.P4630669737916407747

`A000045(n)*A152947(n+2)-A000045(n)`
-/

namespace A390525.P4630669737916407747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A152947 (n + 2) - A000045 n

end

end A390525.P4630669737916407747

namespace A390525

/-- `A000045(n)*A152947(n+2)-A000045(n)` -/
def P4630669737916407747.Spec : Prop :=
  ∀ n, P4630669737916407747.a n = A390525 n

/-- Found by the tactic `unfold_references`. -/
theorem P4630669737916407747.correct : P4630669737916407747.Spec := by
  intro n
  simp only [A390525, Nat.add_sub_cancel, A390525.P4630669737916407747.a, A390525.P327141548468234781.a, A000045, A000045.P11838749114346432762.a, A000217, A000217.P10269402890581615239.a, A152947, A152947.P16367813442806996368.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390525

/-! ## A390525.P6542875384038429174

`(A000071(n+2)-A000071(n+1))*A000217(n)`
-/

namespace A390525.P6542875384038429174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000071 (n + 2) - A000071 (n + 1)) * A000217 n

end

end A390525.P6542875384038429174

namespace A390525

/-- `(A000071(n+2)-A000071(n+1))*A000217(n)` -/
def P6542875384038429174.Spec : Prop :=
  ∀ n, P6542875384038429174.a n = A390525 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6542875384038429174.correct : P6542875384038429174.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390525] [A390525.P6542875384038429174.a, A390525.P327141548468234781.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A000217, A000217.P10269402890581615239.a]

end A390525

/-! ## A390525.P471655585415900515

`A259451(n)-A086926(n)`
-/

namespace A390525.P471655585415900515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259451 n - A086926 n

end

end A390525.P471655585415900515

namespace A390525

/-- `A259451(n)-A086926(n)` -/
def P471655585415900515.Spec : Prop :=
  ∀ n, P471655585415900515.a n = A390525 n

end A390525

/-!
# A390526: Norms of irreducible elements of Z[sqrt(10)].

The programs for A390526, there is no canonical definition to state claims against.
-/

/-! ## A390526.P9788509613022440746

`lt[1, (A391362(n+1)+1)²]+1`
-/

namespace A390526.P9788509613022440746
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A391362 (n + 1) + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A390526.P9788509613022440746

/-! ## A390526.P15309786553954637154

`lt[A214263(n), A391362(n+1)]+1`
-/

namespace A390526.P15309786553954637154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214263 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391362 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A390526.P15309786553954637154

/-! ## A390526.P17129104745093797320

`lt[A010051(n+1), A391362(n+1)]+1`
-/

namespace A390526.P17129104745093797320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391362 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A390526.P17129104745093797320

/-! ## A390526.P8546713731788731739

`lt[A391362(n+5), A391362(n+1)]+1`
-/

namespace A390526.P8546713731788731739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391362 (n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391362 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A390526.P8546713731788731739

/-! ## A390526.P13618577081550863511

`filter[A242664(n+2), A101040(#)]`
-/

namespace A390526.P13618577081550863511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242664 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A390526.P13618577081550863511

/-!
# A390527: a(n) = Sum_{k=0..n} (4*k+1) * binomial(2*n+2*k+1,n-k)/(2*n+2*k+1).

The programs for A390527, the canonical program `A390527.P2594141474114129464` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390527 has offset 0).

The definition of A390527 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390527.P2594141474114129464

`∑{#}[n, (4*#+1)*C(2*n+2*#+1, n-#)/(2*n+2*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390527

/-- `∑{#}[n, (4*#+1)*C(2*n+2*#+1, n-#)/(2*n+2*#+1)]` -/
def P2594141474114129464.Spec : Prop :=
  ∀ n, P2594141474114129464.a n = (A390527 n : ℚ)

end A390527

/-! ## A390527.P586190088385292787

`A274112(4*n)`
-/

namespace A390527.P586190088385292787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274112 (4 * n)

end

end A390527.P586190088385292787

namespace A390527

/-- `A274112(4*n)` -/
def P586190088385292787.Spec : Prop :=
  ∀ n, P586190088385292787.a n = A390527 n

end A390527

/-! ## A390527.P2045256184797348309

`A274115(Δ[n²])`
-/

namespace A390527.P2045256184797348309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274115 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A390527.P2045256184797348309

namespace A390527

/-- `A274115(Δ[n²])` -/
def P2045256184797348309.Spec : Prop :=
  ∀ n, P2045256184797348309.a n = A390527 n

end A390527

/-! ## A390527.P4687735507355139706

`record[A274115(lcm(2, n)/2)]`
-/

namespace A390527.P4687735507355139706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274115 (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390527.P4687735507355139706

namespace A390527

/-- `record[A274115(lcm(2, n)/2)]` -/
def P4687735507355139706.Spec : Prop :=
  ∀ n, P4687735507355139706.a n = A390527 n

end A390527

/-! ## A390527.P13395989364577305710

`record[A274115(A106609(n))]`
-/

namespace A390527.P13395989364577305710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274115 (A106609 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390527.P13395989364577305710

namespace A390527

/-- `record[A274115(A106609(n))]` -/
def P13395989364577305710.Spec : Prop :=
  ∀ n, P13395989364577305710.a n = A390527 n

end A390527

/-! ## A390527.P6347774791893049039

`A224747(2*n+1)+A125187(n)`
-/

namespace A390527.P6347774791893049039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224747 (2 * n + 1) + A125187 n

end

end A390527.P6347774791893049039

namespace A390527

/-- `A224747(2*n+1)+A125187(n)` -/
def P6347774791893049039.Spec : Prop :=
  ∀ n, P6347774791893049039.a n = A390527 n

end A390527

/-! ## A390527.P16111599382548850958

`A224747(2*n+1)+A224747(2*n)`
-/

namespace A390527.P16111599382548850958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224747 (2 * n + 1) + A224747 (2 * n)

end

end A390527.P16111599382548850958

namespace A390527

/-- `A224747(2*n+1)+A224747(2*n)` -/
def P16111599382548850958.Spec : Prop :=
  ∀ n, P16111599382548850958.a n = A390527 n

end A390527

/-! ## A390527.P927555996872078941

`A360143(n)+A360143(n)-A390267(n)`
-/

namespace A390527.P927555996872078941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360143 n + (A360143 n - A390267 n)

end

end A390527.P927555996872078941

namespace A390527

/-- `A360143(n)+A360143(n)-A390267(n)` -/
def P927555996872078941.Spec : Prop :=
  ∀ n, P927555996872078941.a n = A390527 n

end A390527

/-!
# A390528: a(n) = Sum_{k=0..n} (5*k+1) * binomial(2*n+3*k+1,n-k)/(2*n+3*k+1).

The programs for A390528, the canonical program `A390528.P2918262179521547621` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390528 has offset 0).

The definition of A390528 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390528.P2918262179521547621

`∑{#}[n, (5*#+1)*C(2*n+3*#+1, n-#)/(2*n+3*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390528

/-- `∑{#}[n, (5*#+1)*C(2*n+3*#+1, n-#)/(2*n+3*#+1)]` -/
def P2918262179521547621.Spec : Prop :=
  ∀ n, P2918262179521547621.a n = (A390528 n : ℚ)

end A390528

/-! ## A390528.P14597108595968770050

`A054861(10*a(n-1)+1)` with `a(0)=1, a(1)=2`
-/

namespace A390528.P14597108595968770050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A054861 (10 * a (n - 1) + 1).toNat

end

end A390528.P14597108595968770050

namespace A390528

/-- `A054861(10*a(n-1)+1)` -/
def P14597108595968770050.Spec : Prop :=
  ∀ n, P14597108595968770050.a n = A390528 n

end A390528

/-!
# A390529: Weighted count of equivalence classes of words w of length n+1 over {a, b, c, d, A, *} having exactly n letters, exactly one *, an even number of lowercase a's, and weight (-1)^(A(w)), where A(w) is the number of uppercase letters A.

The programs for A390529, the canonical program `A390529.P4856335645180459990` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390529 has offset 0).

The definition of A390529 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390529.P5102562868068074245

`2^n*(1+2^(n+1))-(3^(n+1)+1)/2`
-/

namespace A390529.P5102562868068074245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n * (1 + 2 ^ (n + 1)) : ℚ) - (3 ^ (n + 1) + 1 : ℚ) / 2

end

end A390529.P5102562868068074245

namespace A390529

/-- `2^n*(1+2^(n+1))-(3^(n+1)+1)/2` -/
def P5102562868068074245.Spec : Prop :=
  ∀ n, P5102562868068074245.a n = (A390529 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5102562868068074245.correct : P5102562868068074245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390529, Nat.add_sub_cancel, A390529.P5102562868068074245.a, A390529.P4856335645180459990.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A390529

/-! ## A390529.P4856335645180459990

`ogf((1-5x+7x^2)/(1-10x+35x^2-50x^3+24x^4))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390529

/-- `ogf((1-5x+7x^2)/(1-10x+35x^2-50x^3+24x^4))` -/
def P4856335645180459990.Spec : Prop :=
  ∀ n, P4856335645180459990.a n = A390529 n

theorem P4856335645180459990.correct : P4856335645180459990.Spec := by
  intro n
  simp only [A390529]

end A390529

/-! ## A390529.P17294441646684523038

`∑[A083330(n)]`
-/

namespace A390529.P17294441646684523038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390529.P17294441646684523038

namespace A390529

/-- `∑[A083330(n)]` -/
def P17294441646684523038.Spec : Prop :=
  ∀ n, P17294441646684523038.a n = A390529 n

end A390529

/-! ## A390529.P14588823280941748353

`A053154(1+n)`
-/

namespace A390529.P14588823280941748353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053154 (1 + n)

end

end A390529.P14588823280941748353

namespace A390529

/-- `A053154(1+n)` -/
def P14588823280941748353.Spec : Prop :=
  ∀ n, P14588823280941748353.a n = A390529 n

end A390529

/-! ## A390529.P1546704811328753202

`∑[abs(Δ[A134064(n)])]`
-/

namespace A390529.P1546704811328753202
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134064 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390529.P1546704811328753202

namespace A390529

/-- `∑[abs(Δ[A134064(n)])]` -/
def P1546704811328753202.Spec : Prop :=
  ∀ n, P1546704811328753202.a n = A390529 n

end A390529

/-! ## A390529.P337723650974051895

`record[A053154(abs(1-n))]`
-/

namespace A390529.P337723650974051895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053154 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390529.P337723650974051895

namespace A390529

/-- `record[A053154(abs(1-n))]` -/
def P337723650974051895.Spec : Prop :=
  ∀ n, P337723650974051895.a n = A390529 n

end A390529

/-! ## A390529.P6075299066713350314

`(A083324(n+1)-1)/2`
-/

namespace A390529.P6075299066713350314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083324 (n + 1) - 1 : ℚ) / 2

end

end A390529.P6075299066713350314

namespace A390529

/-- `(A083324(n+1)-1)/2` -/
def P6075299066713350314.Spec : Prop :=
  ∀ n, P6075299066713350314.a n = (A390529 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6075299066713350314.correct : P6075299066713350314.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390529, Nat.add_sub_cancel, A390529.P6075299066713350314.a, A390529.P4856335645180459990.a, A083324, A083324.P712014390410923406.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -5, 7] [1, -10, 35, -50, 24] [1] [1, -10, 35, -50, 24] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A390529

/-! ## A390529.P5824458858701690247

`xor(A053152(n+1), A083420(n))`
-/

namespace A390529.P5824458858701690247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A053152 (n + 1)) (A083420 n)

end

end A390529.P5824458858701690247

namespace A390529

/-- `xor(A053152(n+1), A083420(n))` -/
def P5824458858701690247.Spec : Prop :=
  ∀ n, P5824458858701690247.a n = A390529 n

end A390529

/-! ## A390529.P13194229302506069912

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A083327(#)]`
-/

namespace A390529.P13194229302506069912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A083327 k : ℚ)

end

end A390529.P13194229302506069912

namespace A390529

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A083327(#)]` -/
def P13194229302506069912.Spec : Prop :=
  ∀ n, P13194229302506069912.a n = (A390529 n : ℚ)

end A390529

/-!
# A390532: Sequences A001477 and A000079 interlaced.

The programs for A390532, the canonical program `A390532.P391432938433456668` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390532 has offset 0).

The definition of A390532 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390532.P9330799763923851783

`n/2+(2^((n-1)/2)-n/2)*n%2`
-/

namespace A390532.P9330799763923851783
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2 : ℝ) + ((2 : ℝ) ^ (((n : ℤ) - 1 : ℚ) / 2 : ℝ) - ((n : ℚ) / 2 : ℝ)) * ((n % 2 : ℕ) : ℝ)

end

end A390532.P9330799763923851783

namespace A390532

/-- `n/2+(2^((n-1)/2)-n/2)*n%2` -/
def P9330799763923851783.Spec : Prop :=
  ∀ n, P9330799763923851783.a n = (A390532 n : ℝ)

end A390532

/-! ## A390532.P15774199164942504890

`ogf((x+x^2-2x^3-2x^4+x^5)/(1-4x^2+5x^4-2x^6))`
-/

namespace A390532.P15774199164942504890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, -2, -2, 1] [1, 0, -4, 0, 5, 0, -2] n

end

end A390532.P15774199164942504890

namespace A390532

/-- `ogf((x+x^2-2x^3-2x^4+x^5)/(1-4x^2+5x^4-2x^6))` -/
def P15774199164942504890.Spec : Prop :=
  ∀ n, P15774199164942504890.a n = A390532 n

/-- Found by the tactic `generating_function`. -/
theorem P15774199164942504890.correct : P15774199164942504890.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390532, Nat.add_sub_cancel, A390532.P15774199164942504890.a, A390532.P391432938433456668.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A390532

/-! ## A390532.P391432938433456668

`4*a(n-2)-5*a(n-4)+2*a(n-6)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=2, a(5)=4`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390532

/-- `4*a(n-2)-5*a(n-4)+2*a(n-6)` -/
def P391432938433456668.Spec : Prop :=
  ∀ n, P391432938433456668.a n = A390532 n

theorem P391432938433456668.correct : P391432938433456668.Spec := by
  intro n
  simp only [A390532]

end A390532

/-! ## A390532.P11166513777341242930

`A138219(n)/2`
-/

namespace A390532.P11166513777341242930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138219 n : ℚ) / 2

end

end A390532.P11166513777341242930

namespace A390532

/-- `A138219(n)/2` -/
def P11166513777341242930.Spec : Prop :=
  ∀ n, P11166513777341242930.a n = (A390532 n : ℚ)

end A390532

/-! ## A390532.P11390639816470833059

`a(n-2)+gcd((n+1)%2, a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A390532.P11390639816470833059
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + Nat.gcd ((n + 1) % 2) (a (n - 2))

end

end A390532.P11390639816470833059

namespace A390532

/-- `a(n-2)+gcd((n+1)%2, a(n-2))` -/
def P11390639816470833059.Spec : Prop :=
  ∀ n, (P11390639816470833059.a n : ℤ) = A390532 n

end A390532

/-! ## A390532.P8225602492841187586

`A242971(n)-A059841(n)`
-/

namespace A390532.P8225602492841187586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242971 n - A059841 n

end

end A390532.P8225602492841187586

namespace A390532

/-- `A242971(n)-A059841(n)` -/
def P8225602492841187586.Spec : Prop :=
  ∀ n, P8225602492841187586.a n = A390532 n

end A390532

/-! ## A390532.P9716190518491924340

`A132344(n)%A097110(n)`
-/

namespace A390532.P9716190518491924340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A132344 n) (A097110 n)

end

end A390532.P9716190518491924340

namespace A390532

/-- `A132344(n)%A097110(n)` -/
def P9716190518491924340.Spec : Prop :=
  ∀ n, P9716190518491924340.a n = A390532 n

end A390532

/-! ## A390532.P8033561022179981780

`A242971(n)-A198631(A006519(n+1))`
-/

namespace A390532.P8033561022179981780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242971 n - A198631 (A006519 (n + 1)).toNat

end

end A390532.P8033561022179981780

namespace A390532

/-- `A242971(n)-A198631(A006519(n+1))` -/
def P8033561022179981780.Spec : Prop :=
  ∀ n, P8033561022179981780.a n = A390532 n

end A390532

/-!
# A390534: Index of first occurrence of n in A390514.

The programs for A390534, there is no canonical definition to state claims against.
-/

/-! ## A390534.P10323929509461459919

`(A275609(A111531(n+2)+1)+n)*n+4^n`
-/

namespace A390534.P10323929509461459919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A275609 (A111531 (n + 2) + 1).toNat + (n : ℤ)) * (n : ℤ) + (4 ^ n : ℤ)

end

end A390534.P10323929509461459919

/-!
# A390535: Smallest integer > 1 whose radix-A013929(n) congruence speed never stabilizes.

The programs for A390535, there is no canonical definition to state claims against.
-/

/-! ## A390535.P2251053094496566610

`A389365(lcm(2, A013929(n+1)))`
-/

namespace A390535.P2251053094496566610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389365 (Int.lcm 2 (A013929 (n + 1)))

end

end A390535.P2251053094496566610

/-!
# A390538: Numbers that do not exceed the square of their squarefree kernel.

The programs for A390538, the canonical program `A390538.P484711700725292266` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390538 has offset 1).

The definition of A390538 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9723 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390538.P7301707503666950037

`lt[A380439(n+1), 1]+1`
-/

namespace A390538.P7301707503666950037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380439 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390538.P7301707503666950037

namespace A390538

/-- `lt[A380439(n+1), 1]+1` -/
def P7301707503666950037.Spec : Prop :=
  ∀ n, (P7301707503666950037.a n : ℤ) = A390538 (n + 1)

end A390538

/-! ## A390538.P15883875972546182251

`comp[A059172(n+1)-1]+1`
-/

namespace A390538.P15883875972546182251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390538.P15883875972546182251

namespace A390538

/-- `comp[A059172(n+1)-1]+1` -/
def P15883875972546182251.Spec : Prop :=
  ∀ n, (P15883875972546182251.a n : ℤ) = A390538 (n + 1)

end A390538

/-! ## A390538.P484711700725292266

`lt[n, ∏{p}[n+1, #²]]+1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390538

/-- `lt[n, ∏{p}[n+1, #²]]+1` -/
def P484711700725292266.Spec : Prop :=
  ∀ n, (P484711700725292266.a n : ℤ) = A390538 (n + 1)

theorem P484711700725292266.correct : P484711700725292266.Spec := by
  intro n
  simp only [A390538, Nat.add_sub_cancel]

end A390538

/-! ## A390538.P15670630251579037732

`lt[(1-n)², ∏{p}[n, #^4]]`
-/

namespace A390538.P15670630251579037732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p ^ 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A390538.P15670630251579037732

namespace A390538

/-- `lt[(1-n)², ∏{p}[n, #^4]]` -/
def P15670630251579037732.Spec : Prop :=
  ∀ n, (P15670630251579037732.a n : ℤ) = A390538 (n + 1)

end A390538

/-! ## A390538.P580344065020843773

`lt[((n-1)/∏{p}[n, #])², n]`
-/

namespace A390538.P580344065020843773
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℚ)) n

end

end A390538.P580344065020843773

namespace A390538

/-- `lt[((n-1)/∏{p}[n, #])², n]` -/
def P580344065020843773.Spec : Prop :=
  ∀ n, (P580344065020843773.a n : ℤ) = A390538 (n + 1)

end A390538

/-! ## A390538.P568381728978687186

`lt[(n-1)², ∏{p}[n, #²]²]`
-/

namespace A390538.P568381728978687186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ p ∈ Nat.primeFactors (f3 n), p ^ 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A390538.P568381728978687186

namespace A390538

/-- `lt[(n-1)², ∏{p}[n, #²]²]` -/
def P568381728978687186.Spec : Prop :=
  ∀ n, (P568381728978687186.a n : ℤ) = A390538 (n + 1)

end A390538

/-! ## A390538.P10071269700219903339

`lt[0, A341592(n+1)]+1`
-/

namespace A390538.P10071269700219903339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341592 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A390538.P10071269700219903339

namespace A390538

/-- `lt[0, A341592(n+1)]+1` -/
def P10071269700219903339.Spec : Prop :=
  ∀ n, (P10071269700219903339.a n : ℤ) = A390538 (n + 1)

end A390538

/-! ## A390538.P1413072462349935932

`lt[n, A078615(n+1)]+1`
-/

namespace A390538.P1413072462349935932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078615 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A390538.P1413072462349935932

namespace A390538

/-- `lt[n, A078615(n+1)]+1` -/
def P1413072462349935932.Spec : Prop :=
  ∀ n, (P1413072462349935932.a n : ℤ) = A390538 (n + 1)

end A390538

/-!
# A390539: Achilles numbers that are not cubefull.

The programs for A390539, there is no canonical definition to state claims against.
-/

/-! ## A390539.P8511709619330053560

`∪[A375073(n+1), A392907(n+1)]`
-/

namespace A390539.P8511709619330053560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375073 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392907 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P8511709619330053560

/-! ## A390539.P18238720300533356539

`∩[A052486(n+1), A389558(n+1)]`
-/

namespace A390539.P18238720300533356539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P18238720300533356539

/-! ## A390539.P9840164229761801213

`∩[A102834(n+1), A389558(n+1)]`
-/

namespace A390539.P9840164229761801213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P9840164229761801213

/-! ## A390539.P7809884853807740451

`∩[A389558(n+1), A389959(n+1)]`
-/

namespace A390539.P7809884853807740451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P7809884853807740451

/-! ## A390539.P1155926902278921265

`∩[A052486(n+1), A387256(n+1)]`
-/

namespace A390539.P1155926902278921265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P1155926902278921265

/-! ## A390539.P13576748653263235527

`∩[A102834(n+1), A387256(n+1)]`
-/

namespace A390539.P13576748653263235527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P13576748653263235527

/-! ## A390539.P13311558460641941025

`∩[A387256(n+1), A389959(n+1)]`
-/

namespace A390539.P13311558460641941025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P13311558460641941025

/-! ## A390539.P15391501623568826783

`∩[A052486(n+1), A325240(n+1)]`
-/

namespace A390539.P15391501623568826783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P15391501623568826783

/-! ## A390539.P17301804798335517877

`∩[A102834(n+1), A325240(n+1)]`
-/

namespace A390539.P17301804798335517877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P17301804798335517877

/-! ## A390539.P15511397184142752922

`∩[A325240(n+1), A389959(n+1)]`
-/

namespace A390539.P15511397184142752922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389959 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P15511397184142752922

/-! ## A390539.P948267729059373928

`∩[A069236(n+1), A325240(n+1)]`
-/

namespace A390539.P948267729059373928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P948267729059373928

/-! ## A390539.P17550266219457879422

`∩[A069236(n+1), A387256(n+1)]`
-/

namespace A390539.P17550266219457879422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P17550266219457879422

/-! ## A390539.P6547662715250782433

`∩[A069236(n+1), A389558(n+1)]`
-/

namespace A390539.P6547662715250782433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P6547662715250782433

/-! ## A390539.P313238835306003964

`∩[A325240(n+1), A389753(n+1)]`
-/

namespace A390539.P313238835306003964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P313238835306003964

/-! ## A390539.P11459615388112626878

`∩[A387256(n+1), A389753(n+1)]`
-/

namespace A390539.P11459615388112626878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P11459615388112626878

/-! ## A390539.P9685260381149150119

`∩[A389558(n+1), A389753(n+1)]`
-/

namespace A390539.P9685260381149150119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389753 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P9685260381149150119

/-! ## A390539.P15144399858084527849

`∩[A325240(n+1), A388306(n+1)]`
-/

namespace A390539.P15144399858084527849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P15144399858084527849

/-! ## A390539.P1417168219421188160

`∩[A387256(n+1), A388306(n+1)]`
-/

namespace A390539.P1417168219421188160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387256 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P1417168219421188160

/-! ## A390539.P2287470872328192575

`∩[A388306(n+1), A389558(n+1)]`
-/

namespace A390539.P2287470872328192575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388306 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389558 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P2287470872328192575

/-! ## A390539.P3492012171065858190

`∩[A325240(n+1), A380168(n+1)]`
-/

namespace A390539.P3492012171065858190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325240 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380168 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390539.P3492012171065858190

/-!
# A390540: Cubefull powers of squarefree numbers.

The programs for A390540, there is no canonical definition to state claims against.
-/

/-! ## A390540.P3835883904161808385

`∪[A246549(n+1), A388304(n+1)]`
-/

namespace A390540.P3835883904161808385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388304 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P3835883904161808385

/-! ## A390540.P203335727358781572

`∩[A036966(n+1), A072777(n+1)]`
-/

namespace A390540.P203335727358781572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P203335727358781572

/-! ## A390540.P6066355661083545361

`∩[A072777(n+1), A076467(n+1)]`
-/

namespace A390540.P6066355661083545361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076467 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P6066355661083545361

/-! ## A390540.P16396672195985023650

`∩[A072777(n+1), A349306(n+1)]`
-/

namespace A390540.P16396672195985023650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349306 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P16396672195985023650

/-! ## A390540.P7116167213749824643

`∩[A072777(n+1), A320966(n+1)]`
-/

namespace A390540.P7116167213749824643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P7116167213749824643

/-! ## A390540.P15063987356220337253

`∩[A076292(n+1), A320966(n+1)]`
-/

namespace A390540.P15063987356220337253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076292 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P15063987356220337253

/-! ## A390540.P7460253957447552799

`∩[A072777(n+1), A354561(n+1)]`
-/

namespace A390540.P7460253957447552799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P7460253957447552799

/-! ## A390540.P7385570787115747912

`∩[A076292(n+1), A354561(n+1)]`
-/

namespace A390540.P7385570787115747912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076292 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354561 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P7385570787115747912

/-! ## A390540.P8130261241358079229

`∩[A059172(n+1), A072777(n+1)]`
-/

namespace A390540.P8130261241358079229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072777 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P8130261241358079229

/-! ## A390540.P12799434172662904617

`∩[A059172(n+1), A076292(n+1)]`
-/

namespace A390540.P12799434172662904617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059172 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390540.P12799434172662904617

/-!
# A390541: a(n) = Sum_{k=0..n} (-1)^(n-k) * binomial(3*k+1,k).

The programs for A390541, the canonical program `A390541.P13629483670581937413` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390541 has offset 0).

The definition of A390541 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A390541.anchor (n : ℕ) : (A390541 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (3 * k + 1) k : ℚ)` in `Proof.A390.A390541`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390541.P13629483670581937413

`∑{#}[n, (-1)^(n-#)*C(3*#+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390541

/-- `∑{#}[n, (-1)^(n-#)*C(3*#+1, #)]` -/
def P13629483670581937413.Spec : Prop :=
  ∀ n, P13629483670581937413.a n = (A390541 n : ℚ)

end A390541

/-! ## A390541.P3504011345047521333

`A045721(n)-a(n-1)` with `a(0)=1`
-/

namespace A390541.P3504011345047521333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A045721 n - a (n - 1)

end

end A390541.P3504011345047521333

namespace A390541

/-- `A045721(n)-a(n-1)` -/
def P3504011345047521333.Spec : Prop :=
  ∀ n, P3504011345047521333.a n = A390541 n

end A390541

/-! ## A390541.P6076266780752258055

`record[A144484(n)]-a(n-1)` with `a(0)=1`
-/

namespace A390541.P6076266780752258055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144484 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A390541.P6076266780752258055

namespace A390541

/-- `record[A144484(n)]-a(n-1)` -/
def P6076266780752258055.Spec : Prop :=
  ∀ n, P6076266780752258055.a n = A390541 n

end A390541

/-! ## A390541.P3318838483323841069

`A099578(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A390541.P3318838483323841069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A099578 (2 * n) - a (n - 1)

end

end A390541.P3318838483323841069

namespace A390541

/-- `A099578(2*n)-a(n-1)` -/
def P3318838483323841069.Spec : Prop :=
  ∀ n, P3318838483323841069.a n = A390541 n

end A390541

/-! ## A390541.P2026042010972797380

`A065942(2*n+1)-a(n-1)` with `a(0)=1`
-/

namespace A390541.P2026042010972797380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A065942 (2 * n + 1) - a (n - 1)

end

end A390541.P2026042010972797380

namespace A390541

/-- `A065942(2*n+1)-a(n-1)` -/
def P2026042010972797380.Spec : Prop :=
  ∀ n, P2026042010972797380.a n = A390541 n

end A390541

/-! ## A390541.P17717618644648023805

`(n+1)*A006013(n)-a(n-1)` with `a(0)=1`
-/

namespace A390541.P17717618644648023805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * A006013 n - a (n - 1)

end

end A390541.P17717618644648023805

namespace A390541

/-- `(n+1)*A006013(n)-a(n-1)` -/
def P17717618644648023805.Spec : Prop :=
  ∀ n, P17717618644648023805.a n = A390541 n

end A390541

/-! ## A390541.P15329557320853189523

`(n+1)*A073148(∑[n])-a(n-1)` with `a(0)=1`
-/

namespace A390541.P15329557320853189523
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * A073148 (∑ j ∈ Finset.range (n + 1), f1 j) - a (n - 1)

end

end A390541.P15329557320853189523

namespace A390541

/-- `(n+1)*A073148(∑[n])-a(n-1)` -/
def P15329557320853189523.Spec : Prop :=
  ∀ n, P15329557320853189523.a n = A390541 n

end A390541

/-! ## A390541.P13095397175537482804

`(n+1)*record[A134565(n+1)]-a(n-1)` with `a(0)=1`
-/

namespace A390541.P13095397175537482804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134565 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - a (n - 1)

end

end A390541.P13095397175537482804

namespace A390541

/-- `(n+1)*record[A134565(n+1)]-a(n-1)` -/
def P13095397175537482804.Spec : Prop :=
  ∀ n, P13095397175537482804.a n = A390541 n

end A390541

/-! ## A390541.P7642601027268212665

`(n+1)/3*A024485(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A390541.P7642601027268212665
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℚ) / 3 * (A024485 (n + 1) : ℚ) - a (n - 1)

end

end A390541.P7642601027268212665

namespace A390541

/-- `(n+1)/3*A024485(n+1)-a(n-1)` -/
def P7642601027268212665.Spec : Prop :=
  ∀ n, P7642601027268212665.a n = (A390541 n : ℚ)

end A390541

/-! ## A390541.P15292749564550518678

`A264772(∑[n+1]+1)-a(n-1)` with `a(0)=1`
-/

namespace A390541.P15292749564550518678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A264772 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - a (n - 1)

end

end A390541.P15292749564550518678

namespace A390541

/-- `A264772(∑[n+1]+1)-a(n-1)` -/
def P15292749564550518678.Spec : Prop :=
  ∀ n, P15292749564550518678.a n = A390541 n

end A390541

/-! ## A390541.P11381211771776704244

`C(2*n+1+n, n)-a(n-1)` with `a(0)=1`
-/

namespace A390541.P11381211771776704244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (2 * n + 1 + n) n : ℤ) - a (n - 1)

end

end A390541.P11381211771776704244

namespace A390541

/-- `C(2*n+1+n, n)-a(n-1)` -/
def P11381211771776704244.Spec : Prop :=
  ∀ n, P11381211771776704244.a n = A390541 n

end A390541

/-!
# A390542: a(n) = Sum_{k=0..n} (-1)^(n-k) * binomial(n+2*k+1,k).

The programs for A390542, the canonical program `A390542.P17150677611682475609` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390542 has offset 0).

The definition of A390542 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A390542.anchor (n : ℕ) : (A390542 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 2 * k + 1) k : ℚ)` in `Proof.A390.A390542`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390542.P17150677611682475609

`∑{#}[n, (-1)^(n-#)*C(n+2*#+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390542

/-- `∑{#}[n, (-1)^(n-#)*C(n+2*#+1, #)]` -/
def P17150677611682475609.Spec : Prop :=
  ∀ n, P17150677611682475609.a n = (A390542 n : ℚ)

end A390542

/-! ## A390542.P7575243566225534586

`A054106(C(4*n+2-n, 2)+n)`
-/

namespace A390542.P7575243566225534586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054106 (Nat.choose ((4 * n + 2 : ℤ) - (n : ℤ)).toNat 2 + n)

end

end A390542.P7575243566225534586

namespace A390542

/-- `A054106(C(4*n+2-n, 2)+n)` -/
def P7575243566225534586.Spec : Prop :=
  ∀ n, P7575243566225534586.a n = A390542 n

end A390542

/-!
# A390543: a(n) = Sum_{k=0..n} (-1)^k * binomial(3*n-k+1,n-k).

The programs for A390543, the canonical program `A390543.P3075550854475415653` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390543 has offset 0).

The definition of A390543 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(3*n-#+1, n-#)]` (program `A390543.P3075550854475415653`, by `A390543.P3075550854475415653.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390543.P18262565186624992105

`∑{#}[n, (-2)^#*C(3*n+2, n-#)]`
-/

namespace A390543.P18262565186624992105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-2) ^ k * (Nat.choose (3 * n + 2) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A390543.P18262565186624992105

namespace A390543

/-- `∑{#}[n, (-2)^#*C(3*n+2, n-#)]` -/
def P18262565186624992105.Spec : Prop :=
  ∀ n, P18262565186624992105.a n = A390543 n

end A390543

/-! ## A390543.P13102230840931885763

`∑{#}[floor(n/2), C(3*n-2*#, n-2*#)]`
-/

namespace A390543.P13102230840931885763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((3 * n : ℤ) - (2 * k : ℤ)).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390543.P13102230840931885763

namespace A390543

/-- `∑{#}[floor(n/2), C(3*n-2*#, n-2*#)]` -/
def P13102230840931885763.Spec : Prop :=
  ∀ n, (P13102230840931885763.a n : ℤ) = A390543 n

end A390543

/-! ## A390543.P3075550854475415653

`∑{#}[n, (-1)^#*C(3*n-#+1, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390543

/-- `∑{#}[n, (-1)^#*C(3*n-#+1, n-#)]` -/
def P3075550854475415653.Spec : Prop :=
  ∀ n, P3075550854475415653.a n = A390543 n

theorem P3075550854475415653.correct : P3075550854475415653.Spec := by
  intro n
  simp only [A390543]

end A390543

/-! ## A390543.P4061584840938735981

`A165817(n+1)-A371813(n+1)`
-/

namespace A390543.P4061584840938735981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165817 (n + 1) - A371813 (n + 1)

end

end A390543.P4061584840938735981

namespace A390543

/-- `A165817(n+1)-A371813(n+1)` -/
def P4061584840938735981.Spec : Prop :=
  ∀ n, P4061584840938735981.a n = A390543 n

end A390543

/-! ## A390543.P17033711315939230196

`A092879(∑[4*n])`
-/

namespace A390543.P17033711315939230196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092879 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A390543.P17033711315939230196

namespace A390543

/-- `A092879(∑[4*n])` -/
def P17033711315939230196.Spec : Prop :=
  ∀ n, P17033711315939230196.a n = A390543 n

end A390543

/-! ## A390543.P9980249892859064626

`A158909(∑[4*n])`
-/

namespace A390543.P9980249892859064626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158909 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A390543.P9980249892859064626

namespace A390543

/-- `A158909(∑[4*n])` -/
def P9980249892859064626.Spec : Prop :=
  ∀ n, P9980249892859064626.a n = A390543 n

end A390543

/-! ## A390543.P4233547678724039929

`A109244(2*(n+1)²)`
-/

namespace A390543.P4233547678724039929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (2 * (n + 1) ^ 2)

end

end A390543.P4233547678724039929

namespace A390543

/-- `A109244(2*(n+1)²)` -/
def P4233547678724039929.Spec : Prop :=
  ∀ n, P4233547678724039929.a n = A390543 n

end A390543

/-! ## A390543.P9941009717481412414

`A201635(A132209(n+1))`
-/

namespace A390543.P9941009717481412414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201635 (A132209 (n + 1)).toNat

end

end A390543.P9941009717481412414

namespace A390543

/-- `A201635(A132209(n+1))` -/
def P9941009717481412414.Spec : Prop :=
  ∀ n, P9941009717481412414.a n = A390543 n

end A390543

/-!
# A390544: a(n) = Sum_{k=0..n} (-1)^k * binomial(3*n+2*k+1,n-k).

The programs for A390544, the canonical program `A390544.P6515677853241476764` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390544 has offset 0).

The definition of A390544 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(3*n+2*#+1, n-#)]` (program `A390544.P6515677853241476764`, by `A390544.P6515677853241476764.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390544.P6515677853241476764

`∑{#}[n, (-1)^#*C(3*n+2*#+1, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390544

/-- `∑{#}[n, (-1)^#*C(3*n+2*#+1, n-#)]` -/
def P6515677853241476764.Spec : Prop :=
  ∀ n, P6515677853241476764.a n = A390544 n

theorem P6515677853241476764.correct : P6515677853241476764.Spec := by
  intro n
  simp only [A390544]

end A390544

/-! ## A390544.P799626244995128956

`A005374(A007564(n+1)-col(A129212(n+1)))`
-/

namespace A390544.P799626244995128956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 (A007564 (n + 1) - (SequenceMachineLib.triCol (A129212 (n + 1)).toNat : ℤ)).toNat

end

end A390544.P799626244995128956

namespace A390544

/-- `A005374(A007564(n+1)-col(A129212(n+1)))` -/
def P799626244995128956.Spec : Prop :=
  ∀ n, P799626244995128956.a n = A390544 n

end A390544

/-!
# A390545: a(n) = Sum_{k=0..n} (-1)^k * binomial(3*n+3*k+1,n-k).

The programs for A390545, the canonical program `A390545.P14037121177430266608` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390545 has offset 0).

The definition of A390545 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(3*n+3*#+1, n-#)]` (program `A390545.P14037121177430266608`, by `A390545.P14037121177430266608.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390545.P14037121177430266608

`∑{#}[n, (-1)^#*C(3*n+3*#+1, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390545

/-- `∑{#}[n, (-1)^#*C(3*n+3*#+1, n-#)]` -/
def P14037121177430266608.Spec : Prop :=
  ∀ n, P14037121177430266608.a n = A390545 n

theorem P14037121177430266608.correct : P14037121177430266608.Spec := by
  intro n
  simp only [A390545]

end A390545

/-!
# A390546: Triangle read by rows: T(n,k) = number of heapable permutations of length n that contain the max element on position k (positions starting from 0).

The programs for A390546, there is no canonical definition to state claims against.
-/

/-! ## A390546.P17194432054329750026

`A011731(A008281(n)!)+A008281(n)`
-/

namespace A390546.P17194432054329750026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011731 (Nat.factorial (A008281 n).toNat) + A008281 n

end

end A390546.P17194432054329750026

/-! ## A390546.P12878788356629250072

`A107846(A137761(3*n+5))+A008281(n)`
-/

namespace A390546.P12878788356629250072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (A137761 (3 * n + 5)).toNat + A008281 n

end

end A390546.P12878788356629250072

/-! ## A390546.P2553322480262203186

`or(A008281(n), A107846(A107348(3*n+4)))`
-/

namespace A390546.P2553322480262203186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A008281 n) (A107846 (A107348 (3 * n + 4)).toNat)

end

end A390546.P2553322480262203186

/-! ## A390546.P14369518855374588492

`A008281(lt[A200648(n+1), 5])`
-/

namespace A390546.P14369518855374588492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200648 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008281 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A390546.P14369518855374588492

/-! ## A390546.P13345460513634005932

`A024326(A173047(2*n))+A008281(n)`
-/

namespace A390546.P13345460513634005932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024326 (A173047 (2 * n)).toNat + A008281 n

end

end A390546.P13345460513634005932

/-!
# A390547: a(n) = Sum_{k=0..n} (-1)^k * binomial(4*n-k+2,n-k).

The programs for A390547, the canonical program `A390547.P3159854374113451899` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390547 has offset 0).

The definition of A390547 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(4*n-#+2, n-#)]` (program `A390547.P3159854374113451899`, by `A390547.P3159854374113451899.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390547.P5364725964651806413

`∑{#}[n, (-2)^#*C(4*n+3, n-#)]`
-/

namespace A390547.P5364725964651806413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-2) ^ k * (Nat.choose (4 * n + 3) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A390547.P5364725964651806413

namespace A390547

/-- `∑{#}[n, (-2)^#*C(4*n+3, n-#)]` -/
def P5364725964651806413.Spec : Prop :=
  ∀ n, P5364725964651806413.a n = A390547 n

end A390547

/-! ## A390547.P3159854374113451899

`∑{#}[n, (-1)^#*C(4*n-#+2, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390547

/-- `∑{#}[n, (-1)^#*C(4*n-#+2, n-#)]` -/
def P3159854374113451899.Spec : Prop :=
  ∀ n, P3159854374113451899.a n = A390547 n

theorem P3159854374113451899.correct : P3159854374113451899.Spec := by
  intro n
  simp only [A390547]

end A390547

/-! ## A390547.P18116617504640693503

`∑{#}[floor(n/2), C(4*n-2*#+1, n-2*#)]`
-/

namespace A390547.P18116617504640693503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((4 * n : ℤ) - (2 * k : ℤ) + 1).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390547.P18116617504640693503

namespace A390547

/-- `∑{#}[floor(n/2), C(4*n-2*#+1, n-2*#)]` -/
def P18116617504640693503.Spec : Prop :=
  ∀ n, (P18116617504640693503.a n : ℤ) = A390547 n

end A390547

/-! ## A390547.P9332473378494140179

`A109244(A022267(n+1))`
-/

namespace A390547.P9332473378494140179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (A022267 (n + 1)).toNat

end

end A390547.P9332473378494140179

namespace A390547

/-- `A109244(A022267(n+1))` -/
def P9332473378494140179.Spec : Prop :=
  ∀ n, P9332473378494140179.a n = A390547 n

end A390547

/-! ## A390547.P8473166111317201384

`A395545(A236267(n))`
-/

namespace A390547.P8473166111317201384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395545 (A236267 n).toNat

end

end A390547.P8473166111317201384

namespace A390547

/-- `A395545(A236267(n))` -/
def P8473166111317201384.Spec : Prop :=
  ∀ n, P8473166111317201384.a n = A390547 n

end A390547

/-!
# A390548: a(n) = Sum_{k=0..n} (-1)^k * binomial(5*n-k+2,n-k).

The programs for A390548, the canonical program `A390548.P9742616081271204726` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390548 has offset 0).

The definition of A390548 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(5*n-#+2, n-#)]` (program `A390548.P9742616081271204726`, by `A390548.P9742616081271204726.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390548.P7533565487632750986

`∑{#}[n, (-2)^#*C(5*n+3, n-#)]`
-/

namespace A390548.P7533565487632750986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-2) ^ k * (Nat.choose (5 * n + 3) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A390548.P7533565487632750986

namespace A390548

/-- `∑{#}[n, (-2)^#*C(5*n+3, n-#)]` -/
def P7533565487632750986.Spec : Prop :=
  ∀ n, P7533565487632750986.a n = A390548 n

end A390548

/-! ## A390548.P9742616081271204726

`∑{#}[n, (-1)^#*C(5*n-#+2, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390548

/-- `∑{#}[n, (-1)^#*C(5*n-#+2, n-#)]` -/
def P9742616081271204726.Spec : Prop :=
  ∀ n, P9742616081271204726.a n = A390548 n

theorem P9742616081271204726.correct : P9742616081271204726.Spec := by
  intro n
  simp only [A390548]

end A390548

/-! ## A390548.P2807366571681456780

`∑{#}[floor(n/2), C(5*n-2*#+1, n-2*#)]`
-/

namespace A390548.P2807366571681456780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((5 * n : ℤ) - (2 * k : ℤ) + 1).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390548.P2807366571681456780

namespace A390548

/-- `∑{#}[floor(n/2), C(5*n-2*#+1, n-2*#)]` -/
def P2807366571681456780.Spec : Prop :=
  ∀ n, (P2807366571681456780.a n : ℤ) = A390548 n

end A390548

/-! ## A390548.P12235225459966839374

`A109244(A139273(n+1))`
-/

namespace A390548.P12235225459966839374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (A139273 (n + 1)).toNat

end

end A390548.P12235225459966839374

namespace A390548

/-- `A109244(A139273(n+1))` -/
def P12235225459966839374.Spec : Prop :=
  ∀ n, P12235225459966839374.a n = A390548 n

end A390548

/-! ## A390548.P12680772224557231874

`A108561(A139272(n+1)+A000217(3*n+2))`
-/

namespace A390548.P12680772224557231874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108561 (A139272 (n + 1) + A000217 (3 * n + 2)).toNat

end

end A390548.P12680772224557231874

namespace A390548

/-- `A108561(A139272(n+1)+A000217(3*n+2))` -/
def P12680772224557231874.Spec : Prop :=
  ∀ n, P12680772224557231874.a n = A390548 n

end A390548

/-!
# A390551: a(n) = Sum_{i = 0..n} i*A070939(i).

The programs for A390551, the canonical program `A390551.P15079219375331483298` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390551 has offset 0).

The definition of A390551 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390551.P15079219375331483298

`∑[n*fp[2^n]]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390551

/-- `∑[n*fp[2^n]]` -/
def P15079219375331483298.Spec : Prop :=
  ∀ n, (P15079219375331483298.a n : ℤ) = A390551 n

theorem P15079219375331483298.correct : P15079219375331483298.Spec := by
  intro n
  simp only [A390551]

end A390551

/-! ## A390551.P9400821328203338950

`∑[ceil(log2(1+n))*n]`
-/

namespace A390551.P9400821328203338950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (1 + n : ℝ)⌉ * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390551.P9400821328203338950

namespace A390551

/-- `∑[ceil(log2(1+n))*n]` -/
def P9400821328203338950.Spec : Prop :=
  ∀ n, P9400821328203338950.a n = A390551 n

end A390551

/-! ## A390551.P15954907085126284489

`∑[2*n*A070939(n)]/2`
-/

namespace A390551.P15954907085126284489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A070939 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A390551.P15954907085126284489

namespace A390551

/-- `∑[2*n*A070939(n)]/2` -/
def P15954907085126284489.Spec : Prop :=
  ∀ n, P15954907085126284489.a n = (A390551 n : ℚ)

end A390551

/-! ## A390551.P8214148087392990223

`∑[A028310(n)*A070939(n)]-1`
-/

namespace A390551.P8214148087392990223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n * A070939 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A390551.P8214148087392990223

namespace A390551

/-- `∑[A028310(n)*A070939(n)]-1` -/
def P8214148087392990223.Spec : Prop :=
  ∀ n, P8214148087392990223.a n = A390551 n

end A390551

/-! ## A390551.P17361548284012338597

`∑[n*A070939(2*n)]-∑[n]`
-/

namespace A390551.P17361548284012338597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A070939 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A390551.P17361548284012338597

namespace A390551

/-- `∑[n*A070939(2*n)]-∑[n]` -/
def P17361548284012338597.Spec : Prop :=
  ∀ n, P17361548284012338597.a n = A390551 n

end A390551

/-! ## A390551.P14903530812430876057

`∑[A028310(3*n)*A029837(n+1)]/3`
-/

namespace A390551.P14903530812430876057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (3 * n) * A029837 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3

end

end A390551.P14903530812430876057

namespace A390551

/-- `∑[A028310(3*n)*A029837(n+1)]/3` -/
def P14903530812430876057.Spec : Prop :=
  ∀ n, P14903530812430876057.a n = (A390551 n : ℚ)

end A390551

/-! ## A390551.P11008478382520808852

`∑[A028310(n*A070939(n))]-1`
-/

namespace A390551.P11008478382520808852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ((n : ℤ) * A070939 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A390551.P11008478382520808852

namespace A390551

/-- `∑[A028310(n*A070939(n))]-1` -/
def P11008478382520808852.Spec : Prop :=
  ∀ n, P11008478382520808852.a n = A390551 n

end A390551

/-!
# A390554: a(n) is the sum of the bi-unitary divisors of n^2.

The programs for A390554, the canonical program `A390554.P5277183224943981996` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390554 has offset 1).

The definition of A390554 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390554.P639468247037572701

`A188999((n+1)²)`
-/

namespace A390554.P639468247037572701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188999 ((n + 1) ^ 2)

end

end A390554.P639468247037572701

namespace A390554

/-- `A188999((n+1)²)` -/
def P639468247037572701.Spec : Prop :=
  ∀ n, P639468247037572701.a n = A390554 (n + 1)

end A390554

/-! ## A390554.P5277183224943981996

`A000203((n+1)/A007947(n+1))*A034448((n+1)*A007947(n+1))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A390554

/-- `A000203((n+1)/A007947(n+1))*A034448((n+1)*A007947(n+1))` -/
def P5277183224943981996.Spec : Prop :=
  ∀ n, P5277183224943981996.a n = A390554 (n + 1)

theorem P5277183224943981996.correct : P5277183224943981996.Spec := by
  intro n
  simp only [A390554, Nat.add_sub_cancel]

end A390554

/-! ## A390554.P13289811006559902734

`∑{d}[n+1, A001001(#)*A390954((n+1)/#)]`
-/

namespace A390554.P13289811006559902734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001001 d * A390954 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390554.P13289811006559902734

namespace A390554

/-- `∑{d}[n+1, A001001(#)*A390954((n+1)/#)]` -/
def P13289811006559902734.Spec : Prop :=
  ∀ n, P13289811006559902734.a n = A390554 (n + 1)

end A390554

/-! ## A390554.P13902744035690090587

`A331970((n+1)²)+(n+1)²`
-/

namespace A390554.P13902744035690090587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331970 ((n + 1) ^ 2) + ((n + 1) ^ 2 : ℤ)

end

end A390554.P13902744035690090587

namespace A390554

/-- `A331970((n+1)²)+(n+1)²` -/
def P13902744035690090587.Spec : Prop :=
  ∀ n, P13902744035690090587.a n = A390554 (n + 1)

end A390554

/-!
# A390555: The number of exponential divisors of n^2.

The programs for A390555, the canonical program `A390555.P16369205481321223814` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390555 has offset 1).

The definition of A390555 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390555.P16369205481321223814

`∏{e}[1+n, A099777(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A390555

/-- `∏{e}[1+n, A099777(#)]` -/
def P16369205481321223814.Spec : Prop :=
  ∀ n, P16369205481321223814.a n = A390555 (n + 1)

theorem P16369205481321223814.correct : P16369205481321223814.Spec := by
  intro n
  simp only [A390555, Nat.add_sub_cancel]

end A390555

/-! ## A390555.P596783762340320001

`A368979(n+1)*A401422(n+1)`
-/

namespace A390555.P596783762340320001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368979 (n + 1) * A401422 (n + 1)

end

end A390555.P596783762340320001

namespace A390555

/-- `A368979(n+1)*A401422(n+1)` -/
def P596783762340320001.Spec : Prop :=
  ∀ n, P596783762340320001.a n = A390555 (n + 1)

end A390555

/-! ## A390555.P11154992361056000603

`∏{e}[(1+n)², A000005(#)]`
-/

namespace A390555.P11154992361056000603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A000005 (Nat.factorization (f1 n) p)

end

end A390555.P11154992361056000603

namespace A390555

/-- `∏{e}[(1+n)², A000005(#)]` -/
def P11154992361056000603.Spec : Prop :=
  ∀ n, P11154992361056000603.a n = A390555 (n + 1)

end A390555

/-! ## A390555.P10745295288628569327

`∏{e}[(n+1)², A122667(#)]`
-/

namespace A390555.P10745295288628569327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A122667 (Nat.factorization (f1 n) p)

end

end A390555.P10745295288628569327

namespace A390555

/-- `∏{e}[(n+1)², A122667(#)]` -/
def P10745295288628569327.Spec : Prop :=
  ∀ n, P10745295288628569327.a n = A390555 (n + 1)

end A390555

/-! ## A390555.P17646847840929459503

`∏{e}[(n+1)², A179941(#)]`
-/

namespace A390555.P17646847840929459503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A179941 (Nat.factorization (f1 n) p)

end

end A390555.P17646847840929459503

namespace A390555

/-- `∏{e}[(n+1)², A179941(#)]` -/
def P17646847840929459503.Spec : Prop :=
  ∀ n, P17646847840929459503.a n = A390555 (n + 1)

end A390555

/-!
# A390556: The sum of the exponential divisors of n^2.

The programs for A390556, there is no canonical definition to state claims against.
-/

/-! ## A390556.P6114082783347327483

`A051377((n+1)²)`
-/

namespace A390556.P6114082783347327483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051377 ((n + 1) ^ 2)

end

end A390556.P6114082783347327483

/-! ## A390556.P10251799620368758826

`A126164((n+1)²)+(n+1)²`
-/

namespace A390556.P10251799620368758826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126164 ((n + 1) ^ 2) + ((n + 1) ^ 2 : ℤ)

end

end A390556.P10251799620368758826

/-!
# A390557: Numbers whose square is a bi-unitary abundant number.

The programs for A390557, there is no canonical definition to state claims against.
-/

/-! ## A390557.P14301266083645554720

`∩[A048166(n+1), A125006(n+1)]`
-/

namespace A390557.P14301266083645554720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125006 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390557.P14301266083645554720

/-! ## A390557.P12925294824313275090

`∩[A378878(n+1), A393024(n+1)]`
-/

namespace A390557.P12925294824313275090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393024 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390557.P12925294824313275090

/-! ## A390557.P908327899647449795

`A113311(A116427(n))*A252849(n+2)`
-/

namespace A390557.P908327899647449795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113311 (A116427 n).toNat * A252849 (n + 2)

end

end A390557.P908327899647449795

/-!
# A390558: Numbers whose square is an exponential abundant number.

The programs for A390558, there is no canonical definition to state claims against.
-/

/-! ## A390558.P6736458947023809197

`sqrt(∩[n², A328136(n+1)])`
-/

namespace A390558.P6736458947023809197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328136 (n + 1)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n : ℝ)

end

end A390558.P6736458947023809197

/-! ## A390558.P14558787066873528261

`lt[A091823(n+1), A390556(n+1)]+1`
-/

namespace A390558.P14558787066873528261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390556 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A390558.P14558787066873528261

/-! ## A390558.P8711067040848181924

`sqrt(∩[n², A129575(n+1)])`
-/

namespace A390558.P8711067040848181924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129575 (n + 1)

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n : ℝ)

end

end A390558.P8711067040848181924

/-! ## A390558.P7777719468800623996

`record[A056926(A129575(n+1))]`
-/

namespace A390558.P7777719468800623996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A129575 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390558.P7777719468800623996

/-!
# A390559: Lower (1/2)-midsequence of (2^n) and F(n), where F = A000045 (Fibonacci numbers); see Comments.

The programs for A390559, the canonical program `A390559.P13488038190295984930` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390559 has offset 0).

The definition of A390559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390559.P13488038190295984930

`ogf((x-x^2-3x^4+x^5+x^6)/(1-3x+x^2+x^3+3x^4-x^5-2x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390559

/-- `ogf((x-x^2-3x^4+x^5+x^6)/(1-3x+x^2+x^3+3x^4-x^5-2x^6))` -/
def P13488038190295984930.Spec : Prop :=
  ∀ n, P13488038190295984930.a n = A390559 n

theorem P13488038190295984930.correct : P13488038190295984930.Spec := by
  intro n
  simp only [A390559]

end A390559

/-! ## A390559.P15335506340618190270

`A390560(n)-(n²%3)^n`
-/

namespace A390559.P15335506340618190270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390560 n - (((n ^ 2 % 3) ^ n : ℕ) : ℤ)

end

end A390559.P15335506340618190270

namespace A390559

/-- `A390560(n)-(n²%3)^n` -/
def P15335506340618190270.Spec : Prop :=
  ∀ n, P15335506340618190270.a n = A390559 n

end A390559

/-! ## A390559.P6089567644541937050

`floor(2^(n-1))+floor(A000045(n)/2)`
-/

namespace A390559.P6089567644541937050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + ⌊(A000045 n : ℚ) / 2⌋

end

end A390559.P6089567644541937050

namespace A390559

/-- `floor(2^(n-1))+floor(A000045(n)/2)` -/
def P6089567644541937050.Spec : Prop :=
  ∀ n, P6089567644541937050.a n = A390559 n

end A390559

/-! ## A390559.P4001292015129294840

`A131577(n)+A004695(n)`
-/

namespace A390559.P4001292015129294840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 n + A004695 n

end

end A390559.P4001292015129294840

namespace A390559

/-- `A131577(n)+A004695(n)` -/
def P4001292015129294840.Spec : Prop :=
  ∀ n, P4001292015129294840.a n = A390559 n

end A390559

/-! ## A390559.P2362132833811201675

`A390560(n)-A267208(n)`
-/

namespace A390559.P2362132833811201675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390560 n - A267208 n

end

end A390559.P2362132833811201675

namespace A390559

/-- `A390560(n)-A267208(n)` -/
def P2362132833811201675.Spec : Prop :=
  ∀ n, P2362132833811201675.a n = A390559 n

end A390559

/-! ## A390559.P10760414489286571726

`A117591(n)-A390560(n)`
-/

namespace A390559.P10760414489286571726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117591 n - A390560 n

end

end A390559.P10760414489286571726

namespace A390559

/-- `A117591(n)-A390560(n)` -/
def P10760414489286571726.Spec : Prop :=
  ∀ n, P10760414489286571726.a n = A390559 n

end A390559

/-! ## A390559.P16953334754304887516

`A004695(n)+Δ[A011782(n)]`
-/

namespace A390559.P16953334754304887516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 n + (f1 (n + 1) - f1 n)

end

end A390559.P16953334754304887516

namespace A390559

/-- `A004695(n)+Δ[A011782(n)]` -/
def P16953334754304887516.Spec : Prop :=
  ∀ n, P16953334754304887516.a n = A390559 n

end A390559

/-! ## A390559.P15734023106878706814

`A000045(n)+A000079(n)-A390560(n)`
-/

namespace A390559.P15734023106878706814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A000079 n - A390560 n)

end

end A390559.P15734023106878706814

namespace A390559

/-- `A000045(n)+A000079(n)-A390560(n)` -/
def P15734023106878706814.Spec : Prop :=
  ∀ n, P15734023106878706814.a n = A390559 n

end A390559

/-!
# A390560: Upper (1/2)-midsequence of (2^n) and F(n), where F = A000045 (Fibonacci numbers); see Comments.

The programs for A390560, the canonical program `A390560.P3262957955042582020` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390560 has offset 0).

The definition of A390560 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390560.P3262957955042582020

`ogf((1-x-2x^2-x^3+3x^4+2x^5-x^6)/(1-3x+x^2+x^3+3x^4-x^5-2x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390560

/-- `ogf((1-x-2x^2-x^3+3x^4+2x^5-x^6)/(1-3x+x^2+x^3+3x^4-x^5-2x^6))` -/
def P3262957955042582020.Spec : Prop :=
  ∀ n, P3262957955042582020.a n = A390560 n

theorem P3262957955042582020.correct : P3262957955042582020.Spec := by
  intro n
  simp only [A390560]

end A390560

/-! ## A390560.P743129945307559154

`A173173(n)+ceil(2^(n-1))`
-/

namespace A390560.P743129945307559154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173173 n + ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A390560.P743129945307559154

namespace A390560

/-- `A173173(n)+ceil(2^(n-1))` -/
def P743129945307559154.Spec : Prop :=
  ∀ n, P743129945307559154.a n = A390560 n

end A390560

/-! ## A390560.P1166947563753678027

`A390559(n)+(n²%3)^n`
-/

namespace A390560.P1166947563753678027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390559 n + (((n ^ 2 % 3) ^ n : ℕ) : ℤ)

end

end A390560.P1166947563753678027

namespace A390560

/-- `A390559(n)+(n²%3)^n` -/
def P1166947563753678027.Spec : Prop :=
  ∀ n, P1166947563753678027.a n = A390560 n

end A390560

/-! ## A390560.P7957309151773005846

`A390559(n)+A267208(n)`
-/

namespace A390560.P7957309151773005846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390559 n + A267208 n

end

end A390560.P7957309151773005846

namespace A390560

/-- `A390559(n)+A267208(n)` -/
def P7957309151773005846.Spec : Prop :=
  ∀ n, P7957309151773005846.a n = A390560 n

end A390560

/-! ## A390560.P11246535285776408470

`A011782(n)+ceil(A000045(n)/2)`
-/

namespace A390560.P11246535285776408470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n + ⌈(A000045 n : ℚ) / 2⌉

end

end A390560.P11246535285776408470

namespace A390560

/-- `A011782(n)+ceil(A000045(n)/2)` -/
def P11246535285776408470.Spec : Prop :=
  ∀ n, P11246535285776408470.a n = A390560 n

end A390560

/-! ## A390560.P14005050479179451566

`A117591(n)-A390559(n)`
-/

namespace A390560.P14005050479179451566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117591 n - A390559 n

end

end A390560.P14005050479179451566

namespace A390560

/-- `A117591(n)-A390559(n)` -/
def P14005050479179451566.Spec : Prop :=
  ∀ n, P14005050479179451566.a n = A390560 n

end A390560

/-! ## A390560.P11203996857041394930

`A000045(n)+A000079(n)-A390559(n)`
-/

namespace A390560.P11203996857041394930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A000079 n - A390559 n)

end

end A390560.P11203996857041394930

namespace A390560

/-- `A000045(n)+A000079(n)-A390559(n)` -/
def P11203996857041394930.Spec : Prop :=
  ∀ n, P11203996857041394930.a n = A390560 n

end A390560

/-!
# A390561: Lower (1/5,1/2) midsequence of (2^n) and (5*n); see Comments.

The programs for A390561, the canonical program `A390561.P14577017584596399777` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390561 has offset 0).

The definition of A390561 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390561.P14577017584596399777

`ogf((2x-3x^2+x^3-5x^4)/(1-4x+6x^2-6x^3+5x^4-2x^5))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390561

/-- `ogf((2x-3x^2+x^3-5x^4)/(1-4x+6x^2-6x^3+5x^4-2x^5))` -/
def P14577017584596399777.Spec : Prop :=
  ∀ n, P14577017584596399777.a n = A390561 n

theorem P14577017584596399777.correct : P14577017584596399777.Spec := by
  intro n
  simp only [A390561]

end A390561

/-! ## A390561.P5357792885921023480

`A390562(n)-1`
-/

namespace A390561.P5357792885921023480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390562 n - 1

end

end A390561.P5357792885921023480

namespace A390561

/-- `A390562(n)-1` -/
def P5357792885921023480.Spec : Prop :=
  ∀ n, P5357792885921023480.a n = A390561 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5357792885921023480.correct : P5357792885921023480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390561, Nat.add_sub_cancel, A390561.P5357792885921023480.a, A390561.P14577017584596399777.a, A390562, A390562.P3418181458753356945.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 2, -3, 1, -5] [1, -4, 6, -6, 5, -2] [1] [1, -4, 6, -6, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 0, -2, -3] [1, -4, 6, -6, 5, -2] [1] [1, -4, 6, -6, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A390561

/-! ## A390561.P4843384173743202793

`A023443(A390562(n))`
-/

namespace A390561.P4843384173743202793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A390562 n).toNat

end

end A390561.P4843384173743202793

namespace A390561

/-- `A023443(A390562(n))` -/
def P4843384173743202793.Spec : Prop :=
  ∀ n, P4843384173743202793.a n = A390561 n

end A390561

/-!
# A390562: Upper (1/5,1/2) midsequence of (2^n) and (5*n); see Comments.

The programs for A390562, the canonical program `A390562.P3418181458753356945` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390562 has offset 0).

The definition of A390562 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390562.P3418181458753356945

`ogf((1-x-2x^3-3x^4)/(1-4x+6x^2-6x^3+5x^4-2x^5))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390562

/-- `ogf((1-x-2x^3-3x^4)/(1-4x+6x^2-6x^3+5x^4-2x^5))` -/
def P3418181458753356945.Spec : Prop :=
  ∀ n, P3418181458753356945.a n = A390562 n

theorem P3418181458753356945.correct : P3418181458753356945.Spec := by
  intro n
  simp only [A390562]

end A390562

/-! ## A390562.P1684249189898440273

`A390561(n)+1`
-/

namespace A390562.P1684249189898440273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390561 n + 1

end

end A390562.P1684249189898440273

namespace A390562

/-- `A390561(n)+1` -/
def P1684249189898440273.Spec : Prop :=
  ∀ n, P1684249189898440273.a n = A390562 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1684249189898440273.correct : P1684249189898440273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390562, Nat.add_sub_cancel, A390562.P1684249189898440273.a, A390562.P3418181458753356945.a, A390561, A390561.P14577017584596399777.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 0, -2, -3] [1, -4, 6, -6, 5, -2] [1] [1, -4, 6, -6, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 2, -3, 1, -5] [1, -4, 6, -6, 5, -2] [1] [1, -4, 6, -6, 5, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A390562

/-! ## A390562.P11016725646029615047

`A187331(n)+A118406(n)`
-/

namespace A390562.P11016725646029615047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187331 n + A118406 n

end

end A390562.P11016725646029615047

namespace A390562

/-- `A187331(n)+A118406(n)` -/
def P11016725646029615047.Spec : Prop :=
  ∀ n, P11016725646029615047.a n = A390562 n

end A390562

/-!
# A390563: Lower (1/5,1/2) midsequence of (3^n) and (5*n); see Comments.

The programs for A390563, the canonical program `A390563.P5790390636404236457` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390563 has offset 0).

The definition of A390563 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390563.P5790390636404236457

`ogf((2x-5x^2+x^3-4x^4+2x^5-5x^6+2x^7-8x^8+6x^9-9x^10+5x^11-7x^12)/(1-5x+8x^2-8x^3+8x^4-8x^5+8x^6-8x^7+8x^8-8x^9+8x^10-8x^11+7x^12-3x^13))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390563

/-- `ogf((2x-5x^2+x^3-4x^4+2x^5-5x^6+2x^7-8x^8+6x^9-9x^10+5x^11-7x^12)/(1-5x+8x^2-8x^3+8x^4-8x^5+8x^6-8x^7+8x^8-8x^9+8x^10-8x^11+7x^12-3x^13))` -/
def P5790390636404236457.Spec : Prop :=
  ∀ n, P5790390636404236457.a n = A390563 n

theorem P5790390636404236457.correct : P5790390636404236457.Spec := by
  intro n
  simp only [A390563]

end A390563

/-! ## A390563.P7750124318404246344

`A390564(n)-1`
-/

namespace A390563.P7750124318404246344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390564 n - 1

end

end A390563.P7750124318404246344

namespace A390563

/-- `A390564(n)-1` -/
def P7750124318404246344.Spec : Prop :=
  ∀ n, P7750124318404246344.a n = A390563 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7750124318404246344.correct : P7750124318404246344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390563, Nat.add_sub_cancel, A390563.P7750124318404246344.a, A390563.P5790390636404236457.a, A390564, A390564.P5391237465287541923.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, -5, 1, -4, 2, -5, 2, -8, 6, -9, 5, -7] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] [1] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, -2, -1, -3, 0, -2, -1, -2, -4, 2, -5, 1, -4] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] [1] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A390563

/-! ## A390563.P16042332411994724326

`A023443(A390564(n))`
-/

namespace A390563.P16042332411994724326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A390564 n).toNat

end

end A390563.P16042332411994724326

namespace A390563

/-- `A023443(A390564(n))` -/
def P16042332411994724326.Spec : Prop :=
  ∀ n, P16042332411994724326.a n = A390563 n

end A390563

/-!
# A390564: Upper (1/5,1/2) midsequence of (3^n) and (5*n); see Comments.

The programs for A390564, the canonical program `A390564.P5391237465287541923` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390564 has offset 0).

The definition of A390564 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390564.P5391237465287541923

`ogf((1-2x-x^2-3x^3-2x^5-x^6-2x^7-4x^8+2x^9-5x^10+x^11-4x^12)/(1-5x+8x^2-8x^3+8x^4-8x^5+8x^6-8x^7+8x^8-8x^9+8x^10-8x^11+7x^12-3x^13))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390564

/-- `ogf((1-2x-x^2-3x^3-2x^5-x^6-2x^7-4x^8+2x^9-5x^10+x^11-4x^12)/(1-5x+8x^2-8x^3+8x^4-8x^5+8x^6-8x^7+8x^8-8x^9+8x^10-8x^11+7x^12-3x^13))` -/
def P5391237465287541923.Spec : Prop :=
  ∀ n, P5391237465287541923.a n = A390564 n

theorem P5391237465287541923.correct : P5391237465287541923.Spec := by
  intro n
  simp only [A390564]

end A390564

/-! ## A390564.P494091443103823826

`A390563(n)+1`
-/

namespace A390564.P494091443103823826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390563 n + 1

end

end A390564.P494091443103823826

namespace A390564

/-- `A390563(n)+1` -/
def P494091443103823826.Spec : Prop :=
  ∀ n, P494091443103823826.a n = A390564 n

/-- Found by the tactic `common_recurrence`. -/
theorem P494091443103823826.correct : P494091443103823826.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390564, Nat.add_sub_cancel, A390564.P494091443103823826.a, A390564.P5391237465287541923.a, A390563, A390563.P5790390636404236457.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, -2, -1, -3, 0, -2, -1, -2, -4, 2, -5, 1, -4] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] [1] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 2, -5, 1, -4, 2, -5, 2, -8, 6, -9, 5, -7] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] [1] [1, -5, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -3] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A390564

/-! ## A390564.P16721004326461664499

`∑[A372306(A072850(n)+A011655(n))]`
-/

namespace A390564.P16721004326461664499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372306 (A072850 n + A011655 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390564.P16721004326461664499

namespace A390564

/-- `∑[A372306(A072850(n)+A011655(n))]` -/
def P16721004326461664499.Spec : Prop :=
  ∀ n, P16721004326461664499.a n = A390564 n

end A390564

/-!
# A390565: a(n) = floor(n^2/3 + n^3/2).

The programs for A390565, the canonical program `A390565.P17191714061800070819` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390565 has offset 0).

The definition of A390565 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n²/3+n^3/2)` (program `A390565.P17191714061800070819`, by `A390565.P17191714061800070819.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390565.P17191714061800070819

`floor(n²/3+n^3/2)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390565

/-- `floor(n²/3+n^3/2)` -/
def P17191714061800070819.Spec : Prop :=
  ∀ n, P17191714061800070819.a n = A390565 n

theorem P17191714061800070819.correct : P17191714061800070819.Spec := by
  intro n
  simp only [A390565]

end A390565

/-! ## A390565.P5890392150994810189

`ogf((5x^2+6x^3+5x^4+x^5+x^6)/(1-2x+x^3+x^4-2x^6+x^7))`
-/

namespace A390565.P5890392150994810189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 5, 6, 5, 1, 1] [1, -2, 0, 1, 1, 0, -2, 1] n

end

end A390565.P5890392150994810189

namespace A390565

/-- `ogf((5x^2+6x^3+5x^4+x^5+x^6)/(1-2x+x^3+x^4-2x^6+x^7))` -/
def P5890392150994810189.Spec : Prop :=
  ∀ n, P5890392150994810189.a n = A390565 n

end A390565

/-! ## A390565.P5617041101202316392

`2*a(n-1)-a(n-3)-a(n-4)+2*a(n-6)-a(n-7)` with `a(0)=0, a(1)=0, a(2)=5, a(3)=16, a(4)=37, a(5)=70, a(6)=120`
-/

namespace A390565.P5617041101202316392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 5, 16, 37, 70, 120] fun n a =>
  2 * a (n - 1) - a (n - 3) - a (n - 4) + 2 * a (n - 6) - a (n - 7)

end

end A390565.P5617041101202316392

namespace A390565

/-- `2*a(n-1)-a(n-3)-a(n-4)+2*a(n-6)-a(n-7)` -/
def P5617041101202316392.Spec : Prop :=
  ∀ n, P5617041101202316392.a n = A390565 n

end A390565

/-! ## A390565.P10142500189788980296

`A036487(n)+∑[floor(2*n/3)]`
-/

namespace A390565.P10142500189788980296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036487 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390565.P10142500189788980296

namespace A390565

/-- `A036487(n)+∑[floor(2*n/3)]` -/
def P10142500189788980296.Spec : Prop :=
  ∀ n, P10142500189788980296.a n = A390565 n

end A390565

/-! ## A390565.P52462255635579699

`floor(n*A045944(n)/6+n)-n`
-/

namespace A390565.P52462255635579699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * A045944 n : ℚ) / 6 + (n : ℚ)⌋ - (n : ℤ)

end

end A390565.P52462255635579699

namespace A390565

/-- `floor(n*A045944(n)/6+n)-n` -/
def P52462255635579699.Spec : Prop :=
  ∀ n, P52462255635579699.a n = A390565 n

end A390565

/-! ## A390565.P9376391844022618851

`A390566(n)-A097325(n)`
-/

namespace A390565.P9376391844022618851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390566 n - A097325 n

end

end A390565.P9376391844022618851

namespace A390565

/-- `A390566(n)-A097325(n)` -/
def P9376391844022618851.Spec : Prop :=
  ∀ n, P9376391844022618851.a n = A390565 n

end A390565

/-!
# A390566: Upper (1/3,1/2) midsequence of (n^2) and (n^3); see Comments.

The programs for A390566, the canonical program `A390566.P17232026005215162007` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390566 has offset 0).

The definition of A390566 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390566.P7253438240086565545

`ceil(n²*(2+3*n)/6)`
-/

namespace A390566.P7253438240086565545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 * (2 + 3 * n) : ℚ) / 6⌉

end

end A390566.P7253438240086565545

namespace A390566

/-- `ceil(n²*(2+3*n)/6)` -/
def P7253438240086565545.Spec : Prop :=
  ∀ n, P7253438240086565545.a n = A390566 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P7253438240086565545.correct : P7253438240086565545.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390566, Nat.add_sub_cancel, A390566.P7253438240086565545.a, A390566.P17232026005215162007.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 6 * k ∨ m = 6 * k + 1 ∨ m = 6 * k + 2 ∨ m = 6 * k + 3 ∨ m = 6 * k + 4 ∨ m = 6 * k + 5 := ⟨m / 6, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A390566

/-! ## A390566.P17232026005215162007

`ogf((x+3x^2+2x^3+4x^4+2x^5+4x^6+2x^7)/(1-3x+3x^2-x^3-x^6+3x^7-3x^8+x^9))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390566

/-- `ogf((x+3x^2+2x^3+4x^4+2x^5+4x^6+2x^7)/(1-3x+3x^2-x^3-x^6+3x^7-3x^8+x^9))` -/
def P17232026005215162007.Spec : Prop :=
  ∀ n, P17232026005215162007.a n = A390566 n

theorem P17232026005215162007.correct : P17232026005215162007.Spec := by
  intro n
  simp only [A390566]

end A390566

/-! ## A390566.P16608803760485965948

`n*∑[n]-A056827(n)`
-/

namespace A390566.P16608803760485965948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - A056827 n

end

end A390566.P16608803760485965948

namespace A390566

/-- `n*∑[n]-A056827(n)` -/
def P16608803760485965948.Spec : Prop :=
  ∀ n, P16608803760485965948.a n = A390566 n

end A390566

/-! ## A390566.P18297814627455854824

`A097325(n)+floor(n²/3+n^3/2)`
-/

namespace A390566.P18297814627455854824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 n + ⌊(n ^ 2 : ℚ) / 3 + (n ^ 3 : ℚ) / 2⌋

end

end A390566.P18297814627455854824

namespace A390566

/-- `A097325(n)+floor(n²/3+n^3/2)` -/
def P18297814627455854824.Spec : Prop :=
  ∀ n, P18297814627455854824.a n = A390566 n

end A390566

/-! ## A390566.P1705967293038553936

`A390565(n)+A097325(n)`
-/

namespace A390566.P1705967293038553936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390565 n + A097325 n

end

end A390566.P1705967293038553936

namespace A390566

/-- `A390565(n)+A097325(n)` -/
def P1705967293038553936.Spec : Prop :=
  ∀ n, P1705967293038553936.a n = A390566 n

end A390566

/-! ## A390566.P3431981278602602482

`A011934(n)-A033438(n)`
-/

namespace A390566.P3431981278602602482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011934 n - A033438 n

end

end A390566.P3431981278602602482

namespace A390566

/-- `A011934(n)-A033438(n)` -/
def P3431981278602602482.Spec : Prop :=
  ∀ n, P3431981278602602482.a n = A390566 n

end A390566

/-! ## A390566.P4678828195674974982

`round((A000212(3*n+1)*n+1)/6)`
-/

namespace A390566.P4678828195674974982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000212 (3 * n + 1) * (n : ℤ) + 1 : ℚ) / 6)

end

end A390566.P4678828195674974982

namespace A390566

/-- `round((A000212(3*n+1)*n+1)/6)` -/
def P4678828195674974982.Spec : Prop :=
  ∀ n, P4678828195674974982.a n = A390566 n

end A390566

/-!
# A390567: Number of integer compositions of n with all distinct first sums.

The programs for A390567, there is no canonical definition to state claims against.
-/

/-! ## A390567.P3414487127650341643

`runs[A062383(A390673(n+1))]`
-/

namespace A390567.P3414487127650341643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062383 (A390673 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A390567.P3414487127650341643

/-! ## A390567.P2933088192082517355

`A100617(A026150(n))`
-/

namespace A390567.P2933088192082517355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100617 (A026150 n).toNat

end

end A390567.P2933088192082517355

/-! ## A390567.P11569017951471187754

`A227568(A000501(n))`
-/

namespace A390567.P11569017951471187754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227568 (A000501 n).toNat

end

end A390567.P11569017951471187754

/-! ## A390567.P4694348656727987368

`A135664(A229912(n+1))`
-/

namespace A390567.P4694348656727987368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135664 (A229912 (n + 1)).toNat

end

end A390567.P4694348656727987368

/-! ## A390567.P18284923144265724170

`A180447(A261331(n+1))`
-/

namespace A390567.P18284923144265724170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180447 (A261331 (n + 1)).toNat

end

end A390567.P18284923144265724170

/-!
# A390569: Odd Heinz numbers of multisets that are not the first sums of any nonempty multiset.

The programs for A390569, there is no canonical definition to state claims against.
-/

/-! ## A390569.P8263660118919159298

`∩[2*n+1, A390445(n+1)]`
-/

namespace A390569.P8263660118919159298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390445 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390569.P8263660118919159298

/-! ## A390569.P7328745708596300462

`filter[A390445(n+1), A000035(#)]`
-/

namespace A390569.P7328745708596300462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390445 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A390569.P7328745708596300462

/-! ## A390569.P6654023344407053157

`filter[A390445(n+1), A266070(#)]`
-/

namespace A390569.P6654023344407053157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390445 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266070 (f1 j).toNat = 1) n)

end

end A390569.P6654023344407053157

/-! ## A390569.P6619929804327210014

`filter[A390445(n+2), A266611(#)]`
-/

namespace A390569.P6619929804327210014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390445 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266611 (f1 j).toNat = 1) n)

end

end A390569.P6619929804327210014

/-! ## A390569.P11056562790015229594

`filter[A390445(n+2), A266719(#)]`
-/

namespace A390569.P11056562790015229594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390445 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266719 (f1 j).toNat = 1) n)

end

end A390569.P11056562790015229594

/-! ## A390569.P15832644590808488592

`filter[A390445(n+2), A296066(#)]`
-/

namespace A390569.P15832644590808488592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390445 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A296066 (f1 j).toNat = 1) n)

end

end A390569.P15832644590808488592

/-! ## A390569.P3866243476195778426

`filter[A390445(n+3), A266246(#)]`
-/

namespace A390569.P3866243476195778426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390445 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266246 (f1 j).toNat = 1) n)

end

end A390569.P3866243476195778426

/-!
# A390570: a(n) = Sum_{k=0..n} (-1)^k * binomial(3*n+k,n-k).

The programs for A390570, the canonical program `A390570.P1277446935478662867` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390570 has offset 0).

The definition of A390570 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(3*n+#, n-#)]` (program `A390570.P1277446935478662867`, by `A390570.P1277446935478662867.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390570.P1277446935478662867

`∑{#}[n, (-1)^#*C(3*n+#, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390570

/-- `∑{#}[n, (-1)^#*C(3*n+#, n-#)]` -/
def P1277446935478662867.Spec : Prop :=
  ∀ n, P1277446935478662867.a n = A390570 n

theorem P1277446935478662867.correct : P1277446935478662867.Spec := by
  intro n
  simp only [A390570]

end A390570

/-! ## A390570.P16443578200496061893

`A291697(n)+A008616(A007047(n))`
-/

namespace A390570.P16443578200496061893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291697 n + A008616 (A007047 n).toNat

end

end A390570.P16443578200496061893

namespace A390570

/-- `A291697(n)+A008616(A007047(n))` -/
def P16443578200496061893.Spec : Prop :=
  ∀ n, P16443578200496061893.a n = A390570 n

end A390570

/-!
# A390571: a(n) = Sum_{k=0..n} (-1)^k * binomial(4*n+k,n-k).

The programs for A390571, the canonical program `A390571.P9490136235419656198` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390571 has offset 0).

The definition of A390571 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(4*n+#, n-#)]` (program `A390571.P9490136235419656198`, by `A390571.P9490136235419656198.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390571.P9490136235419656198

`∑{#}[n, (-1)^#*C(4*n+#, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390571

/-- `∑{#}[n, (-1)^#*C(4*n+#, n-#)]` -/
def P9490136235419656198.Spec : Prop :=
  ∀ n, P9490136235419656198.a n = A390571 n

theorem P9490136235419656198.correct : P9490136235419656198.Spec := by
  intro n
  simp only [A390571]

end A390571

/-! ## A390571.P11754258294625735053

`A013580(A383464(n))`
-/

namespace A390571.P11754258294625735053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013580 (A383464 n).toNat

end

end A390571.P11754258294625735053

namespace A390571

/-- `A013580(A383464(n))` -/
def P11754258294625735053.Spec : Prop :=
  ∀ n, P11754258294625735053.a n = A390571 n

end A390571

/-!
# A390572: a(n) = Sum_{k=0..n} (-1)^k * binomial(5*n+k,n-k).

The programs for A390572, the canonical program `A390572.P13633836141906714451` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390572 has offset 0).

The definition of A390572 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(5*n+#, n-#)]` (program `A390572.P13633836141906714451`, by `A390572.P13633836141906714451.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390572.P13633836141906714451

`∑{#}[n, (-1)^#*C(5*n+#, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390572

/-- `∑{#}[n, (-1)^#*C(5*n+#, n-#)]` -/
def P13633836141906714451.Spec : Prop :=
  ∀ n, P13633836141906714451.a n = A390572 n

theorem P13633836141906714451.correct : P13633836141906714451.Spec := by
  intro n
  simp only [A390572]

end A390572

/-! ## A390572.P3019329560950538147

`A397514(n)+A397511(n)`
-/

namespace A390572.P3019329560950538147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397514 n + A397511 n

end

end A390572.P3019329560950538147

namespace A390572

/-- `A397514(n)+A397511(n)` -/
def P3019329560950538147.Spec : Prop :=
  ∀ n, P3019329560950538147.a n = A390572 n

end A390572

/-! ## A390572.P8917609063671835258

`A396577(n)+2*A397514(n)`
-/

namespace A390572.P8917609063671835258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396577 n + 2 * A397514 n

end

end A390572.P8917609063671835258

namespace A390572

/-- `A396577(n)+2*A397514(n)` -/
def P8917609063671835258.Spec : Prop :=
  ∀ n, P8917609063671835258.a n = A390572 n

end A390572

/-! ## A390572.P391265897010886276

`2*A397511(n)-A396577(n)`
-/

namespace A390572.P391265897010886276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A397511 n - A396577 n

end

end A390572.P391265897010886276

namespace A390572

/-- `2*A397511(n)-A396577(n)` -/
def P391265897010886276.Spec : Prop :=
  ∀ n, P391265897010886276.a n = A390572 n

end A390572

/-! ## A390572.P4741885304348369899

`A397511(n)+∑{#}[n-1, C(2*n+n-1+#+#, #)]`
-/

namespace A390572.P4741885304348369899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397511 n + ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) + ((n : ℤ) - 1) + (k : ℤ) + (k : ℤ)).toNat k : ℕ) : ℤ)

end

end A390572.P4741885304348369899

namespace A390572

/-- `A397511(n)+∑{#}[n-1, C(2*n+n-1+#+#, #)]` -/
def P4741885304348369899.Spec : Prop :=
  ∀ n, P4741885304348369899.a n = A390572 n

end A390572

/-!
# A390573: Expansion of e.g.f. 2/(2 - x^2*sinh(x)).

The programs for A390573, there is no canonical definition to state claims against.
-/

/-! ## A390573.P10949842865658618037

`A135010(A300785(2*n))*A389224(n)`
-/

namespace A390573.P10949842865658618037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (A300785 (2 * n)).toNat * A389224 n

end

end A390573.P10949842865658618037

/-! ## A390573.P4547909053705778554

`A001405(n)*A177416(A000079(n))`
-/

namespace A390573.P4547909053705778554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n * A177416 (A000079 n).toNat

end

end A390573.P4547909053705778554

/-! ## A390573.P2484066888410092853

`A001221(A006862(n))*A389224(n)`
-/

namespace A390573.P2484066888410092853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A006862 n).toNat * A389224 n

end

end A390573.P2484066888410092853

/-!
# A390574: Numbers for which the square of its largest prime factor equals the sum of the squares of its other prime factors.

The programs for A390574, there is no canonical definition to state claims against.
-/

/-! ## A390574.P15304038384958505417

`∪[A001248(1+n), A391874(n+1)]`
-/

namespace A390574.P15304038384958505417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391874 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A390574.P15304038384958505417

/-! ## A390574.P17834979068773156548

`∩[A320913(n+1), A337103(n+1)]`
-/

namespace A390574.P17834979068773156548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337103 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390574.P17834979068773156548

/-! ## A390574.P16736111444427704082

`∩[A076083(n+2), A337534(n+1)]`
-/

namespace A390574.P16736111444427704082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076083 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390574.P16736111444427704082

/-! ## A390574.P15231397316962351573

`filter[A349931(n+1), A065043(#)]`
-/

namespace A390574.P15231397316962351573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349931 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j).toNat = 1) n)

end

end A390574.P15231397316962351573

/-!
# A390577: Remainder when (prime(n) * prime(n+1)) is divided by n.

The programs for A390577, the canonical program `A390577.P15375437403461670826` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390577 has offset 1).

The definition of A390577 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390577.P15375437403461670826

`(A000040(n+1)*A000040(n+2))%(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A390577

/-- `(A000040(n+1)*A000040(n+2))%(n+1)` -/
def P15375437403461670826.Spec : Prop :=
  ∀ n, P15375437403461670826.a n = A390577 (n + 1)

theorem P15375437403461670826.correct : P15375437403461670826.Spec := by
  intro n
  simp only [A390577, Nat.add_sub_cancel]

end A390577

/-! ## A390577.P9041682147768918779

`A006094(1+n)%(1+n)`
-/

namespace A390577.P9041682147768918779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006094 (1 + n)) (1 + n : ℤ)

end

end A390577.P9041682147768918779

namespace A390577

/-- `A006094(1+n)%(1+n)` -/
def P9041682147768918779.Spec : Prop :=
  ∀ n, P9041682147768918779.a n = A390577 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9041682147768918779.correct : P9041682147768918779.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390577] [A390577.P9041682147768918779.a, A390577.P15375437403461670826.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006094, A006094.P10257567645245129766.a]

end A390577

/-! ## A390577.P10537186180873289827

`sqrt(A166329(1+n))%(n+1)`
-/

namespace A390577.P10537186180873289827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A166329 (1 + n) : ℝ))) (n + 1 : ℤ)

end

end A390577.P10537186180873289827

namespace A390577

/-- `sqrt(A166329(1+n))%(n+1)` -/
def P10537186180873289827.Spec : Prop :=
  ∀ n, P10537186180873289827.a n = A390577 (n + 1)

end A390577

/-! ## A390577.P16695898801351055592

`(A023515(n+2)+1)%(n+1)`
-/

namespace A390577.P16695898801351055592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023515 (n + 2) + 1) (n + 1 : ℤ)

end

end A390577.P16695898801351055592

namespace A390577

/-- `(A023515(n+2)+1)%(n+1)` -/
def P16695898801351055592.Spec : Prop :=
  ∀ n, P16695898801351055592.a n = A390577 (n + 1)

end A390577

/-! ## A390577.P808509797266060463

`record[A116570(n)]%(n+1)`
-/

namespace A390577.P808509797266060463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116570 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (n + 1 : ℤ)

end

end A390577.P808509797266060463

namespace A390577

/-- `record[A116570(n)]%(n+1)` -/
def P808509797266060463.Spec : Prop :=
  ∀ n, P808509797266060463.a n = A390577 (n + 1)

end A390577

/-! ## A390577.P8009366716318280430

`A116570(2*n)%(n+1)`
-/

namespace A390577.P8009366716318280430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A116570 (2 * n)) (n + 1 : ℤ)

end

end A390577.P8009366716318280430

namespace A390577

/-- `A116570(2*n)%(n+1)` -/
def P8009366716318280430.Spec : Prop :=
  ∀ n, P8009366716318280430.a n = A390577 (n + 1)

end A390577

/-! ## A390577.P16866353012486822001

`A033476(2*n+1)%(n+1)`
-/

namespace A390577.P16866353012486822001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033476 (2 * n + 1)) (n + 1 : ℤ)

end

end A390577.P16866353012486822001

namespace A390577

/-- `A033476(2*n+1)%(n+1)` -/
def P16866353012486822001.Spec : Prop :=
  ∀ n, P16866353012486822001.a n = A390577 (n + 1)

end A390577

/-! ## A390577.P14943664534609788250

`A333747(2*n+1)%(n+1)`
-/

namespace A390577.P14943664534609788250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A333747 (2 * n + 1)) (n + 1 : ℤ)

end

end A390577.P14943664534609788250

namespace A390577

/-- `A333747(2*n+1)%(n+1)` -/
def P14943664534609788250.Spec : Prop :=
  ∀ n, P14943664534609788250.a n = A390577 (n + 1)

end A390577

/-! ## A390577.P2277958055454074922

`(A124669(n+1)+2)%(n+1)`
-/

namespace A390577.P2277958055454074922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124669 (n + 1) + 2) (n + 1 : ℤ)

end

end A390577.P2277958055454074922

namespace A390577

/-- `(A124669(n+1)+2)%(n+1)` -/
def P2277958055454074922.Spec : Prop :=
  ∀ n, P2277958055454074922.a n = A390577 (n + 1)

end A390577

/-!
# A390581: Antidiagonal sums of the array A389800.

The programs for A390581, the canonical program `A390581.P3602776754298798625` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390581 has offset 0).

The definition of A390581 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390581.P9714300352286181079

`ogf((3x-7x^2+2x^3+2x^4)/(1-4x+10x^3-4x^5+x^6))`
-/

namespace A390581.P9714300352286181079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -7, 2, 2] [1, -4, 0, 10, 0, -4, 1] n

end

end A390581.P9714300352286181079

namespace A390581

/-- `ogf((3x-7x^2+2x^3+2x^4)/(1-4x+10x^3-4x^5+x^6))` -/
def P9714300352286181079.Spec : Prop :=
  ∀ n, P9714300352286181079.a n = A390581 n

/-- Found by the tactic `generating_function`. -/
theorem P9714300352286181079.correct : P9714300352286181079.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390581, Nat.add_sub_cancel, A390581.P9714300352286181079.a, A390581.P3602776754298798625.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A390581

/-! ## A390581.P3602776754298798625

`4*a(n-1)-10*a(n-3)+4*a(n-5)-a(n-6)` with `a(0)=0, a(1)=3, a(2)=5, a(3)=22, a(4)=60, a(5)=190`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390581

/-- `4*a(n-1)-10*a(n-3)+4*a(n-5)-a(n-6)` -/
def P3602776754298798625.Spec : Prop :=
  ∀ n, P3602776754298798625.a n = A390581 n

theorem P3602776754298798625.correct : P3602776754298798625.Spec := by
  intro n
  simp only [A390581]

end A390581

/-! ## A390581.P16151932840550079580

`A169630(n)+A059929(n)`
-/

namespace A390581.P16151932840550079580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169630 n + A059929 n

end

end A390581.P16151932840550079580

namespace A390581

/-- `A169630(n)+A059929(n)` -/
def P16151932840550079580.Spec : Prop :=
  ∀ n, P16151932840550079580.a n = A390581 n

end A390581

/-! ## A390581.P748801297407342376

`Δ[A023607(n)]*A000045(n)`
-/

namespace A390581.P748801297407342376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023607 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000045 n

end

end A390581.P748801297407342376

namespace A390581

/-- `Δ[A023607(n)]*A000045(n)` -/
def P748801297407342376.Spec : Prop :=
  ∀ n, P748801297407342376.a n = A390581 n

end A390581

/-! ## A390581.P8792316175624491341

`A000045(n)*A094588(n+1)`
-/

namespace A390581.P8792316175624491341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A094588 (n + 1)

end

end A390581.P8792316175624491341

namespace A390581

/-- `A000045(n)*A094588(n+1)` -/
def P8792316175624491341.Spec : Prop :=
  ∀ n, P8792316175624491341.a n = A390581 n

end A390581

/-! ## A390581.P2624536908433327895

`(A131913(n)-A001629(n))*A000045(n)`
-/

namespace A390581.P2624536908433327895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A131913 n - A001629 n) * A000045 n

end

end A390581.P2624536908433327895

namespace A390581

/-- `(A131913(n)-A001629(n))*A000045(n)` -/
def P2624536908433327895.Spec : Prop :=
  ∀ n, P2624536908433327895.a n = A390581 n

end A390581

/-! ## A390581.P6475660719018377755

`(A007502(n+1)+A000045(n))*A000045(n)`
-/

namespace A390581.P6475660719018377755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007502 (n + 1) + A000045 n) * A000045 n

end

end A390581.P6475660719018377755

namespace A390581

/-- `(A007502(n+1)+A000045(n))*A000045(n)` -/
def P6475660719018377755.Spec : Prop :=
  ∀ n, P6475660719018377755.a n = A390581 n

end A390581

/-! ## A390581.P4094538999696086250

`(A029907(n+1)+A010049(n))*A000045(n)`
-/

namespace A390581.P4094538999696086250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A029907 (n + 1) + A010049 n) * A000045 n

end

end A390581.P4094538999696086250

namespace A390581

/-- `(A029907(n+1)+A010049(n))*A000045(n)` -/
def P4094538999696086250.Spec : Prop :=
  ∀ n, P4094538999696086250.a n = A390581 n

end A390581

/-! ## A390581.P3223346035675897807

`(A099920(n)+A000045(n+1))*A000045(n)`
-/

namespace A390581.P3223346035675897807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A099920 n + A000045 (n + 1)) * A000045 n

end

end A390581.P3223346035675897807

namespace A390581

/-- `(A099920(n)+A000045(n+1))*A000045(n)` -/
def P3223346035675897807.Spec : Prop :=
  ∀ n, P3223346035675897807.a n = A390581 n

end A390581

/-! ## A390581.P16323377794589830810

`(A023607(n+1)-A023607(n))*A000045(n)`
-/

namespace A390581.P16323377794589830810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A023607 (n + 1) - A023607 n) * A000045 n

end

end A390581.P16323377794589830810

namespace A390581

/-- `(A023607(n+1)-A023607(n))*A000045(n)` -/
def P16323377794589830810.Spec : Prop :=
  ∀ n, P16323377794589830810.a n = A390581 n

end A390581

/-! ## A390581.P10508846027342724446

`(A022098(n)-A022097(n))*A094588(n+1)`
-/

namespace A390581.P10508846027342724446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022098 n - A022097 n) * A094588 (n + 1)

end

end A390581.P10508846027342724446

namespace A390581

/-- `(A022098(n)-A022097(n))*A094588(n+1)` -/
def P10508846027342724446.Spec : Prop :=
  ∀ n, P10508846027342724446.a n = A390581 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10508846027342724446.correct : P10508846027342724446.Spec := by
  sequence_tactic Tactics.window7_closers_references [A390581] [A390581.P10508846027342724446.a, A390581.P3602776754298798625.a] [A022097, A022097.P3484395744453812616.a, A022098, A022098.P1510917254586767225.a, A094588, A094588.P7499974636102139960.a]

end A390581

/-! ## A390581.P8602237775037065713

`(A023607(n)-A178521(n))*A094588(n+1)`
-/

namespace A390581.P8602237775037065713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A023607 n - A178521 n) * A094588 (n + 1)

end

end A390581.P8602237775037065713

namespace A390581

/-- `(A023607(n)-A178521(n))*A094588(n+1)` -/
def P8602237775037065713.Spec : Prop :=
  ∀ n, P8602237775037065713.a n = A390581 n

end A390581

/-! ## A390581.P2965993497416396268

`(A045925(n+1)-A264147(n))*A000045(n)`
-/

namespace A390581.P2965993497416396268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A045925 (n + 1) - A264147 n) * A000045 n

end

end A390581.P2965993497416396268

namespace A390581

/-- `(A045925(n+1)-A264147(n))*A000045(n)` -/
def P2965993497416396268.Spec : Prop :=
  ∀ n, P2965993497416396268.a n = A390581 n

end A390581

/-! ## A390581.P8400210852408803602

`(A136376(n+1)-A178521(n))*A000045(n)`
-/

namespace A390581.P8400210852408803602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A136376 (n + 1) - A178521 n) * A000045 n

end

end A390581.P8400210852408803602

namespace A390581

/-- `(A136376(n+1)-A178521(n))*A000045(n)` -/
def P8400210852408803602.Spec : Prop :=
  ∀ n, P8400210852408803602.a n = A390581 n

end A390581

/-! ## A390581.P5525601992838849768

`(A354044(n)-A023607(n))*A094588(n+1)`
-/

namespace A390581.P5525601992838849768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A354044 n - A023607 n) * A094588 (n + 1)

end

end A390581.P5525601992838849768

namespace A390581

/-- `(A354044(n)-A023607(n))*A094588(n+1)` -/
def P5525601992838849768.Spec : Prop :=
  ∀ n, P5525601992838849768.a n = A390581 n

end A390581

/-! ## A390581.P13368937168133200750

`(A136391(n+2)-A000045(n))*A000045(n)`
-/

namespace A390581.P13368937168133200750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A136391 (n + 2) - A000045 n) * A000045 n

end

end A390581.P13368937168133200750

namespace A390581

/-- `(A136391(n+2)-A000045(n))*A000045(n)` -/
def P13368937168133200750.Spec : Prop :=
  ∀ n, P13368937168133200750.a n = A390581 n

end A390581

/-! ## A390581.P5362833737262974507

`A059840(n+2)+A169630(n)-A059840(n+1)`
-/

namespace A390581.P5362833737262974507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059840 (n + 2) + (A169630 n - A059840 (n + 1))

end

end A390581.P5362833737262974507

namespace A390581

/-- `A059840(n+2)+A169630(n)-A059840(n+1)` -/
def P5362833737262974507.Spec : Prop :=
  ∀ n, P5362833737262974507.a n = A390581 n

end A390581

/-! ## A390581.P1016245900313722795

`(A354044(n+1)-A045925(n+1))*A000045(n)`
-/

namespace A390581.P1016245900313722795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A354044 (n + 1) - A045925 (n + 1)) * A000045 n

end

end A390581.P1016245900313722795

namespace A390581

/-- `(A354044(n+1)-A045925(n+1))*A000045(n)` -/
def P1016245900313722795.Spec : Prop :=
  ∀ n, P1016245900313722795.a n = A390581 n

end A390581

/-! ## A390581.P16195049972635667262

`(A212804(n)+A006490(n+2))*A212804(n+1)`
-/

namespace A390581.P16195049972635667262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A212804 n + A006490 (n + 2)) * A212804 (n + 1)

end

end A390581.P16195049972635667262

namespace A390581

/-- `(A212804(n)+A006490(n+2))*A212804(n+1)` -/
def P16195049972635667262.Spec : Prop :=
  ∀ n, P16195049972635667262.a n = A390581 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16195049972635667262.correct : P16195049972635667262.Spec := by
  sequence_tactic Tactics.window7_closers_references [A390581] [A390581.P16195049972635667262.a, A390581.P3602776754298798625.a] [A006490, A006490.P10224100167950449829.a, A212804, A212804.P11720252403142705008.a]

end A390581

/-! ## A390581.P16680828717812217369

`(A094588(n+1)-A007502(n+1))*A094588(n+1)`
-/

namespace A390581.P16680828717812217369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A094588 (n + 1) - A007502 (n + 1)) * A094588 (n + 1)

end

end A390581.P16680828717812217369

namespace A390581

/-- `(A094588(n+1)-A007502(n+1))*A094588(n+1)` -/
def P16680828717812217369.Spec : Prop :=
  ∀ n, P16680828717812217369.a n = A390581 n

end A390581

/-!
# A390582: a(n) = (2*n - sigma(n))/gcd(n, sigma(n)).

The programs for A390582, the canonical program `A390582.P9712316944901875088` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390582 has offset 1).

The definition of A390582 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390582.P9712316944901875088

`A033879(n+1)/A009194(n+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A390582

/-- `A033879(n+1)/A009194(n+1)` -/
def P9712316944901875088.Spec : Prop :=
  ∀ n, P9712316944901875088.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P1934437318191873696

`(2*(n+1)-A000203(n+1))/gcd(n+1, A000203(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A390582.P1934437318191873696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - A000203 (n + 1) : ℚ) / (Int.gcd (n + 1 : ℤ) (A000203 (n + 1)) : ℚ)

end

end A390582.P1934437318191873696

namespace A390582

/-- `(2*(n+1)-A000203(n+1))/gcd(n+1, A000203(n+1))` -/
def P1934437318191873696.Spec : Prop :=
  ∀ n, P1934437318191873696.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P3225487672401330082

`(2*(n+1)-∑{d}[n+1, #])/gcd(2*(n+1)-∑{d}[n+1, #], n+1)`
-/

namespace A390582.P3225487672401330082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) : ℚ) / (Int.gcd ((2 * (n + 1) : ℤ) - ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)) (n + 1 : ℤ) : ℚ)

end

end A390582.P3225487672401330082

namespace A390582

/-- `(2*(n+1)-∑{d}[n+1, #])/gcd(2*(n+1)-∑{d}[n+1, #], n+1)` -/
def P3225487672401330082.Spec : Prop :=
  ∀ n, P3225487672401330082.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P3051394503762969931

`(2*(n+1)-∑{d}[n+1, #])/A009194(n+1)`
-/

namespace A390582.P3051394503762969931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) : ℚ) / (A009194 (n + 1) : ℚ)

end

end A390582.P3051394503762969931

namespace A390582

/-- `(2*(n+1)-∑{d}[n+1, #])/A009194(n+1)` -/
def P3051394503762969931.Spec : Prop :=
  ∀ n, P3051394503762969931.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P3161982429021664171

`(n+1)/gcd(n+1, ∑{d}[n+1, #])-A243473(n+1)`
-/

namespace A390582.P3161982429021664171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.gcd (n + 1) (∑ d ∈ Nat.divisors (f1 n), d) : ℚ) - (A243473 (n + 1) : ℚ)

end

end A390582.P3161982429021664171

namespace A390582

/-- `(n+1)/gcd(n+1, ∑{d}[n+1, #])-A243473(n+1)` -/
def P3161982429021664171.Spec : Prop :=
  ∀ n, P3161982429021664171.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P15364145048664735968

`A017666(n+1)-A243473(n+1)`
-/

namespace A390582.P15364145048664735968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (n + 1) - A243473 (n + 1)

end

end A390582.P15364145048664735968

namespace A390582

/-- `A017666(n+1)-A243473(n+1)` -/
def P15364145048664735968.Spec : Prop :=
  ∀ n, P15364145048664735968.a n = A390582 (n + 1)

end A390582

/-! ## A390582.P13514411001308542518

`A388283(n+1)-A017666(n+1)`
-/

namespace A390582.P13514411001308542518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388283 (n + 1) - A017666 (n + 1)

end

end A390582.P13514411001308542518

namespace A390582

/-- `A388283(n+1)-A017666(n+1)` -/
def P13514411001308542518.Spec : Prop :=
  ∀ n, P13514411001308542518.a n = A390582 (n + 1)

end A390582

/-! ## A390582.P17710406289188148736

`(1+n)/A009194(1+n)-A243473(n+1)`
-/

namespace A390582.P17710406289188148736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A009194 (1 + n) : ℚ) - (A243473 (n + 1) : ℚ)

end

end A390582.P17710406289188148736

namespace A390582

/-- `(1+n)/A009194(1+n)-A243473(n+1)` -/
def P17710406289188148736.Spec : Prop :=
  ∀ n, P17710406289188148736.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P8194090903080917615

`A388283(n+1)-(1+n)/A009194(1+n)`
-/

namespace A390582.P8194090903080917615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388283 (n + 1) : ℚ) - (1 + n : ℚ) / (A009194 (1 + n) : ℚ)

end

end A390582.P8194090903080917615

namespace A390582

/-- `A388283(n+1)-(1+n)/A009194(1+n)` -/
def P8194090903080917615.Spec : Prop :=
  ∀ n, P8194090903080917615.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P2792159010804133667

`A388283(n+1)-(n+1)/gcd(n²+n, A306682(n+1))`
-/

namespace A390582.P2792159010804133667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A388283 (n + 1) : ℚ) - (n + 1 : ℚ) / (Int.gcd (n ^ 2 + n : ℤ) (A306682 (n + 1)) : ℚ)

end

end A390582.P2792159010804133667

namespace A390582

/-- `A388283(n+1)-(n+1)/gcd(n²+n, A306682(n+1))` -/
def P2792159010804133667.Spec : Prop :=
  ∀ n, P2792159010804133667.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P18419378328537090847

`A017666(n+1)+A017666(n+1)-A017665(n+1)`
-/

namespace A390582.P18419378328537090847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017666 (n + 1) + (A017666 (n + 1) - A017665 (n + 1))

end

end A390582.P18419378328537090847

namespace A390582

/-- `A017666(n+1)+A017666(n+1)-A017665(n+1)` -/
def P18419378328537090847.Spec : Prop :=
  ∀ n, P18419378328537090847.a n = A390582 (n + 1)

end A390582

/-! ## A390582.P8894070880855519130

`A017665(n+1)-(A243473(n+1)+A243473(n+1))`
-/

namespace A390582.P8894070880855519130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017665 (n + 1) - (A243473 (n + 1) + A243473 (n + 1))

end

end A390582.P8894070880855519130

namespace A390582

/-- `A017665(n+1)-(A243473(n+1)+A243473(n+1))` -/
def P8894070880855519130.Spec : Prop :=
  ∀ n, P8894070880855519130.a n = A390582 (n + 1)

end A390582

/-! ## A390582.P16120571730965916222

`A033885(n+1)/A009194(n+1)-A017666(n+1)`
-/

namespace A390582.P16120571730965916222
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033885 (n + 1) : ℚ) / (A009194 (n + 1) : ℚ) - (A017666 (n + 1) : ℚ)

end

end A390582.P16120571730965916222

namespace A390582

/-- `A033885(n+1)/A009194(n+1)-A017666(n+1)` -/
def P16120571730965916222.Spec : Prop :=
  ∀ n, P16120571730965916222.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P17043242322036942550

`(A326128(n+1)-A326127(n+1))/A009194(n+1)`
-/

namespace A390582.P17043242322036942550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326128 (n + 1) - A326127 (n + 1) : ℚ) / (A009194 (n + 1) : ℚ)

end

end A390582.P17043242322036942550

namespace A390582

/-- `(A326128(n+1)-A326127(n+1))/A009194(n+1)` -/
def P17043242322036942550.Spec : Prop :=
  ∀ n, P17043242322036942550.a n = (A390582 (n + 1) : ℚ)

end A390582

/-! ## A390582.P5972360707781061612

`Δ[∑{#}[n, n%(#+1)]]/A009194(n+1)`
-/

namespace A390582.P5972360707781061612
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), n % (k + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) / (A009194 (n + 1) : ℚ)

end

end A390582.P5972360707781061612

namespace A390582

/-- `Δ[∑{#}[n, n%(#+1)]]/A009194(n+1)` -/
def P5972360707781061612.Spec : Prop :=
  ∀ n, P5972360707781061612.a n = (A390582 (n + 1) : ℚ)

end A390582

/-!
# A390587: Primes generated by skipping a(n-1) - a(n-2) primes after a(n-1), starting with primes a(1)=2, a(2)=3.

The programs for A390587, the canonical program `A390587.P10651787233076413835` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390587 has offset 1).

The definition of A390587 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390587.P10651787233076413835

`A000040(A000720(a(n-1))+a(n-1)-a(n-2)+1)` with `a(0)=2, a(1)=3`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A390587

/-- `A000040(A000720(a(n-1))+a(n-1)-a(n-2)+1)` -/
def P10651787233076413835.Spec : Prop :=
  ∀ n, P10651787233076413835.a n = A390587 (n + 1)

theorem P10651787233076413835.correct : P10651787233076413835.Spec := by
  intro n
  simp only [A390587, Nat.add_sub_cancel]

end A390587

/-! ## A390587.P4629778436154502834

`A008578(a(n-1)+n)` with `a(0)=2`
-/

namespace A390587.P4629778436154502834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A008578 (a (n - 1) + (n : ℤ)).toNat

end

end A390587.P4629778436154502834

namespace A390587

/-- `A008578(a(n-1)+n)` -/
def P4629778436154502834.Spec : Prop :=
  ∀ n, P4629778436154502834.a n = A390587 (n + 1)

end A390587

/-! ## A390587.P705621351611263138

`A182986(a(n-1)+n)` with `a(0)=2`
-/

namespace A390587.P705621351611263138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A182986 (a (n - 1) + (n : ℤ)).toNat

end

end A390587.P705621351611263138

namespace A390587

/-- `A182986(a(n-1)+n)` -/
def P705621351611263138.Spec : Prop :=
  ∀ n, P705621351611263138.a n = A390587 (n + 1)

end A390587

/-! ## A390587.P10738547019000191770

`A394660(a(n-1)+n)` with `a(0)=2`
-/

namespace A390587.P10738547019000191770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A394660 (a (n - 1) + (n : ℤ)).toNat

end

end A390587.P10738547019000191770

namespace A390587

/-- `A394660(a(n-1)+n)` -/
def P10738547019000191770.Spec : Prop :=
  ∀ n, P10738547019000191770.a n = A390587 (n + 1)

end A390587

/-!
# A390588: a(n) = Sum_{k=0..n} (-1)^k * binomial(3*n-k+3,n-k).

The programs for A390588, the canonical program `A390588.P4324983457239979060` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390588 has offset 0).

The definition of A390588 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(3*n-#+3, n-#)]` (program `A390588.P4324983457239979060`, by `A390588.P4324983457239979060.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390588.P4324983457239979060

`∑{#}[n, (-1)^#*C(3*n-#+3, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390588

/-- `∑{#}[n, (-1)^#*C(3*n-#+3, n-#)]` -/
def P4324983457239979060.Spec : Prop :=
  ∀ n, P4324983457239979060.a n = A390588 n

theorem P4324983457239979060.correct : P4324983457239979060.Spec := by
  intro n
  simp only [A390588]

end A390588

/-! ## A390588.P7213824869674497006

`∑{#}[floor(n/2), C(3*n-2*#+2, n-2*#)]`
-/

namespace A390588.P7213824869674497006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((3 * n : ℤ) - (2 * k : ℤ) + 2).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390588.P7213824869674497006

namespace A390588

/-- `∑{#}[floor(n/2), C(3*n-2*#+2, n-2*#)]` -/
def P7213824869674497006.Spec : Prop :=
  ∀ n, (P7213824869674497006.a n : ℤ) = A390588 n

end A390588

/-! ## A390588.P6768289135541264412

`A390543(n+1)-A183160(n+1)`
-/

namespace A390588.P6768289135541264412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390543 (n + 1) - A183160 (n + 1)

end

end A390588.P6768289135541264412

namespace A390588

/-- `A390543(n+1)-A183160(n+1)` -/
def P6768289135541264412.Spec : Prop :=
  ∀ n, P6768289135541264412.a n = A390588 n

end A390588

/-! ## A390588.P10683840392904370988

`A158909(2*(n+1)²)`
-/

namespace A390588.P10683840392904370988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158909 (2 * (n + 1) ^ 2)

end

end A390588.P10683840392904370988

namespace A390588

/-- `A158909(2*(n+1)²)` -/
def P10683840392904370988.Spec : Prop :=
  ∀ n, P10683840392904370988.a n = A390588 n

end A390588

/-! ## A390588.P13233978956580808216

`A092879(A056220(n+1))`
-/

namespace A390588.P13233978956580808216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092879 (A056220 (n + 1)).toNat

end

end A390588.P13233978956580808216

namespace A390588

/-- `A092879(A056220(n+1))` -/
def P13233978956580808216.Spec : Prop :=
  ∀ n, P13233978956580808216.a n = A390588 n

end A390588

/-!
# A390589: a(n) = Sum_{k=0..n} (-1)^k * binomial(4*n-k+3,n-k).

The programs for A390589, the canonical program `A390589.P8594629750415222590` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390589 has offset 0).

The definition of A390589 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(4*n-#+3, n-#)]` (program `A390589.P8594629750415222590`, by `A390589.P8594629750415222590.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390589.P8594629750415222590

`∑{#}[n, (-1)^#*C(4*n-#+3, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390589

/-- `∑{#}[n, (-1)^#*C(4*n-#+3, n-#)]` -/
def P8594629750415222590.Spec : Prop :=
  ∀ n, P8594629750415222590.a n = A390589 n

theorem P8594629750415222590.correct : P8594629750415222590.Spec := by
  intro n
  simp only [A390589]

end A390589

/-! ## A390589.P4939581405728863279

`∑{#}[floor(n/2), C(4*n-2*#+2, n-2*#)]`
-/

namespace A390589.P4939581405728863279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((4 * n : ℤ) - (2 * k : ℤ) + 2).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390589.P4939581405728863279

namespace A390589

/-- `∑{#}[floor(n/2), C(4*n-2*#+2, n-2*#)]` -/
def P4939581405728863279.Spec : Prop :=
  ∀ n, (P4939581405728863279.a n : ℤ) = A390589 n

end A390589

/-! ## A390589.P8605434666169398618

`A109244(A081267(n+1))`
-/

namespace A390589.P8605434666169398618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (A081267 (n + 1)).toNat

end

end A390589.P8605434666169398618

namespace A390589

/-- `A109244(A081267(n+1))` -/
def P8605434666169398618.Spec : Prop :=
  ∀ n, P8605434666169398618.a n = A390589 n

end A390589

/-! ## A390589.P13472085782959758229

`A035317(A139272(n+1))`
-/

namespace A390589.P13472085782959758229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035317 (A139272 (n + 1)).toNat

end

end A390589.P13472085782959758229

namespace A390589

/-- `A035317(A139272(n+1))` -/
def P13472085782959758229.Spec : Prop :=
  ∀ n, P13472085782959758229.a n = A390589 n

end A390589

/-! ## A390589.P4435962257400268460

`A059260(A139275(n+1))`
-/

namespace A390589.P4435962257400268460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059260 (A139275 (n + 1)).toNat

end

end A390589.P4435962257400268460

namespace A390589

/-- `A059260(A139275(n+1))` -/
def P4435962257400268460.Spec : Prop :=
  ∀ n, P4435962257400268460.a n = A390589 n

end A390589

/-!
# A390590: a(n) = Sum_{k=0..n} (-1)^k * binomial(5*n-k+3,n-k).

The programs for A390590, the canonical program `A390590.P1353423079041411087` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390590 has offset 0).

The definition of A390590 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(5*n-#+3, n-#)]` (program `A390590.P1353423079041411087`, by `A390590.P1353423079041411087.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390590.P1353423079041411087

`∑{#}[n, (-1)^#*C(5*n-#+3, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390590

/-- `∑{#}[n, (-1)^#*C(5*n-#+3, n-#)]` -/
def P1353423079041411087.Spec : Prop :=
  ∀ n, P1353423079041411087.a n = A390590 n

theorem P1353423079041411087.correct : P1353423079041411087.Spec := by
  intro n
  simp only [A390590]

end A390590

/-! ## A390590.P5037997634369071933

`∑{#}[floor(n/2), C(5*n-2*#+2, n-2*#)]`
-/

namespace A390590.P5037997634369071933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((5 * n : ℤ) - (2 * k : ℤ) + 2).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390590.P5037997634369071933

namespace A390590

/-- `∑{#}[floor(n/2), C(5*n-2*#+2, n-2*#)]` -/
def P5037997634369071933.Spec : Prop :=
  ∀ n, (P5037997634369071933.a n : ℤ) = A390590 n

end A390590

/-! ## A390590.P10717625130220701379

`A092879(A051682(n+1))`
-/

namespace A390590.P10717625130220701379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092879 (A051682 (n + 1)).toNat

end

end A390590.P10717625130220701379

namespace A390590

/-- `A092879(A051682(n+1))` -/
def P10717625130220701379.Spec : Prop :=
  ∀ n, P10717625130220701379.a n = A390590 n

end A390590

/-! ## A390590.P16162209977337084495

`A158909(A062708(n+1))`
-/

namespace A390590.P16162209977337084495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158909 (A062708 (n + 1)).toNat

end

end A390590.P16162209977337084495

namespace A390590

/-- `A158909(A062708(n+1))` -/
def P16162209977337084495.Spec : Prop :=
  ∀ n, P16162209977337084495.a n = A390590 n

end A390590

/-! ## A390590.P3365307437149129579

`A109244(A139275(n+1))`
-/

namespace A390590.P3365307437149129579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (A139275 (n + 1)).toNat

end

end A390590.P3365307437149129579

namespace A390590

/-- `A109244(A139275(n+1))` -/
def P3365307437149129579.Spec : Prop :=
  ∀ n, P3365307437149129579.a n = A390590 n

end A390590

/-!
# A390591: a(n) = Sum_{k=0..n} (-1)^k * binomial(3*n-k+4,n-k).

The programs for A390591, the canonical program `A390591.P9068354773686285042` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390591 has offset 0).

The definition of A390591 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(3*n-#+4, n-#)]` (program `A390591.P9068354773686285042`, by `A390591.P9068354773686285042.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390591.P9068354773686285042

`∑{#}[n, (-1)^#*C(3*n-#+4, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390591

/-- `∑{#}[n, (-1)^#*C(3*n-#+4, n-#)]` -/
def P9068354773686285042.Spec : Prop :=
  ∀ n, P9068354773686285042.a n = A390591 n

theorem P9068354773686285042.correct : P9068354773686285042.Spec := by
  intro n
  simp only [A390591]

end A390591

/-! ## A390591.P16792905480256672623

`∑{#}[floor(n/2), C(3*n-2*#+3, n-2*#)]`
-/

namespace A390591.P16792905480256672623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((3 * n : ℤ) - (2 * k : ℤ) + 3).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390591.P16792905480256672623

namespace A390591

/-- `∑{#}[floor(n/2), C(3*n-2*#+3, n-2*#)]` -/
def P16792905480256672623.Spec : Prop :=
  ∀ n, (P16792905480256672623.a n : ℤ) = A390591 n

end A390591

/-! ## A390591.P7134933344440555394

`A199033(n+1)-A390543(n+1)`
-/

namespace A390591.P7134933344440555394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199033 (n + 1) - A390543 (n + 1)

end

end A390591.P7134933344440555394

namespace A390591

/-- `A199033(n+1)-A390543(n+1)` -/
def P7134933344440555394.Spec : Prop :=
  ∀ n, P7134933344440555394.a n = A390591 n

end A390591

/-! ## A390591.P14926230372013773873

`A123521((n+2)*Δ[n²])`
-/

namespace A390591.P14926230372013773873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123521 ((n + 2 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A390591.P14926230372013773873

namespace A390591

/-- `A123521((n+2)*Δ[n²])` -/
def P14926230372013773873.Spec : Prop :=
  ∀ n, P14926230372013773873.a n = A390591 n

end A390591

/-! ## A390591.P13658572586693086077

`A201635(A268581(n+1))`
-/

namespace A390591.P13658572586693086077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201635 (A268581 (n + 1)).toNat

end

end A390591.P13658572586693086077

namespace A390591

/-- `A201635(A268581(n+1))` -/
def P13658572586693086077.Spec : Prop :=
  ∀ n, P13658572586693086077.a n = A390591 n

end A390591

/-!
# A390592: a(n) = Sum_{k=0..n} (-1)^k * binomial(4*n-k+4,n-k).

The programs for A390592, the canonical program `A390592.P6771176206985550611` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390592 has offset 0).

The definition of A390592 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(4*n-#+4, n-#)]` (program `A390592.P6771176206985550611`, by `A390592.P6771176206985550611.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390592.P6771176206985550611

`∑{#}[n, (-1)^#*C(4*n-#+4, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390592

/-- `∑{#}[n, (-1)^#*C(4*n-#+4, n-#)]` -/
def P6771176206985550611.Spec : Prop :=
  ∀ n, P6771176206985550611.a n = A390592 n

theorem P6771176206985550611.correct : P6771176206985550611.Spec := by
  intro n
  simp only [A390592]

end A390592

/-! ## A390592.P1642761807925865760

`∑{#}[floor(n/2), C(4*n-2*#+3, n-2*#)]`
-/

namespace A390592.P1642761807925865760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((4 * n : ℤ) - (2 * k : ℤ) + 3).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390592.P1642761807925865760

namespace A390592

/-- `∑{#}[floor(n/2), C(4*n-2*#+3, n-2*#)]` -/
def P1642761807925865760.Spec : Prop :=
  ∀ n, (P1642761807925865760.a n : ℤ) = A390592 n

end A390592

/-! ## A390592.P12836010919380812356

`A109244(A064226(n+1))`
-/

namespace A390592.P12836010919380812356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109244 (A064226 (n + 1)).toNat

end

end A390592.P12836010919380812356

namespace A390592

/-- `A109244(A064226(n+1))` -/
def P12836010919380812356.Spec : Prop :=
  ∀ n, P12836010919380812356.a n = A390592 n

end A390592

/-! ## A390592.P12696643757348327792

`A177993(A139275(n+1))`
-/

namespace A390592.P12696643757348327792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177993 (A139275 (n + 1)).toNat

end

end A390592.P12696643757348327792

namespace A390592

/-- `A177993(A139275(n+1))` -/
def P12696643757348327792.Spec : Prop :=
  ∀ n, P12696643757348327792.a n = A390592 n

end A390592

/-! ## A390592.P9419739915984675633

`A395545(A383464(n+1))`
-/

namespace A390592.P9419739915984675633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395545 (A383464 (n + 1)).toNat

end

end A390592.P9419739915984675633

namespace A390592

/-- `A395545(A383464(n+1))` -/
def P9419739915984675633.Spec : Prop :=
  ∀ n, P9419739915984675633.a n = A390592 n

end A390592

/-!
# A390593: a(n) = Sum_{k=0..n} (-1)^k * binomial(5*n-k+4,n-k).

The programs for A390593, the canonical program `A390593.P337184617533369706` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390593 has offset 0).

The definition of A390593 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(5*n-#+4, n-#)]` (program `A390593.P337184617533369706`, by `A390593.P337184617533369706.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390593.P17581712094212264195

`∑{#}[floor(n/2), C(5*n-2*#+3, n-2*#)]`
-/

namespace A390593.P17581712094212264195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((5 * n : ℤ) - (2 * k : ℤ) + 3).toNat ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A390593.P17581712094212264195

namespace A390593

/-- `∑{#}[floor(n/2), C(5*n-2*#+3, n-2*#)]` -/
def P17581712094212264195.Spec : Prop :=
  ∀ n, (P17581712094212264195.a n : ℤ) = A390593 n

end A390593

/-! ## A390593.P3171530589708279102

`∑{#}[n, (-2)^#*C(5*n+5, n-#)]`
-/

namespace A390593.P3171530589708279102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-2) ^ k * (Nat.choose (5 * n + 5) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A390593.P3171530589708279102

namespace A390593

/-- `∑{#}[n, (-2)^#*C(5*n+5, n-#)]` -/
def P3171530589708279102.Spec : Prop :=
  ∀ n, P3171530589708279102.a n = A390593 n

end A390593

/-! ## A390593.P337184617533369706

`∑{#}[n, (-1)^#*C(5*n-#+4, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390593

/-- `∑{#}[n, (-1)^#*C(5*n-#+4, n-#)]` -/
def P337184617533369706.Spec : Prop :=
  ∀ n, P337184617533369706.a n = A390593 n

theorem P337184617533369706.correct : P337184617533369706.Spec := by
  intro n
  simp only [A390593]

end A390593

/-! ## A390593.P12207510825999844910

`A108561(C(5*(n+1)+1, 2)+n)`
-/

namespace A390593.P12207510825999844910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108561 (Nat.choose (5 * (n + 1) + 1) 2 + n)

end

end A390593.P12207510825999844910

namespace A390593

/-- `A108561(C(5*(n+1)+1, 2)+n)` -/
def P12207510825999844910.Spec : Prop :=
  ∀ n, P12207510825999844910.a n = A390593 n

end A390593

/-! ## A390593.P5374573577007736462

`A201635(A139278(n+1))`
-/

namespace A390593.P5374573577007736462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201635 (A139278 (n + 1)).toNat

end

end A390593.P5374573577007736462

namespace A390593

/-- `A201635(A139278(n+1))` -/
def P5374573577007736462.Spec : Prop :=
  ∀ n, P5374573577007736462.a n = A390593 n

end A390593

/-!
# A390594: Primes of the form (prime(k-1)*prime(k+1)) mod prime(k).

The programs for A390594, there is no canonical definition to state claims against.
-/

/-! ## A390594.P12609727396410832806

`∩[A248560(n+1), A322184(n+1)]`
-/

namespace A390594.P12609727396410832806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322184 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390594.P12609727396410832806

/-! ## A390594.P17881234518933701137

`A139637(A162358(n+2))`
-/

namespace A390594.P17881234518933701137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139637 (A162358 (n + 2)).toNat

end

end A390594.P17881234518933701137

/-! ## A390594.P6766243561506287157

`A245048(A062399(n+1))`
-/

namespace A390594.P6766243561506287157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245048 (A062399 (n + 1)).toNat

end

end A390594.P6766243561506287157

/-! ## A390594.P2269278650420067315

`∩[A172146(n+1), A248560(n+1)]`
-/

namespace A390594.P2269278650420067315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172146 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248560 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390594.P2269278650420067315

/-!
# A390595: Numbers k such that the binary length of k is the same as the binary length of 3*k+1 reduced by the largest possible power of two.

The programs for A390595, the canonical program `A390595.P2162690412655160614` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390595 has offset 1).

The definition of A390595 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2719 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390595.P2162690412655160614

`eq[0, A390768(n+1)]+1`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A390595

/-- `eq[0, A390768(n+1)]+1` -/
def P2162690412655160614.Spec : Prop :=
  ∀ n, (P2162690412655160614.a n : ℤ) = A390595 (n + 1)

theorem P2162690412655160614.correct : P2162690412655160614.Spec := by
  intro n
  simp only [A390595, Nat.add_sub_cancel]

end A390595

/-! ## A390595.P13905684079355047265

`eq[A070940(3*n+4), A070940(n+1)]+1`
-/

namespace A390595.P13905684079355047265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (3 * n + 4)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A390595.P13905684079355047265

namespace A390595

/-- `eq[A070940(3*n+4), A070940(n+1)]+1` -/
def P13905684079355047265.Spec : Prop :=
  ∀ n, (P13905684079355047265.a n : ℤ) = A390595 (n + 1)

end A390595

/-! ## A390595.P7169383239222305666

`eq[A053644(n), A053644(A000265(3*n+1))]`
-/

namespace A390595.P7169383239222305666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 (A000265 (3 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A390595.P7169383239222305666

namespace A390595

/-- `eq[A053644(n), A053644(A000265(3*n+1))]` -/
def P7169383239222305666.Spec : Prop :=
  ∀ n, (P7169383239222305666.a n : ℤ) = A390595 (n + 1)

end A390595

/-! ## A390595.P7612919641858841626

`eq[A053644(n), A053644(A030101(3*n+1))]`
-/

namespace A390595.P7612919641858841626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053644 (A030101 (3 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A390595.P7612919641858841626

namespace A390595

/-- `eq[A053644(n), A053644(A030101(3*n+1))]` -/
def P7612919641858841626.Spec : Prop :=
  ∀ n, (P7612919641858841626.a n : ℤ) = A390595 (n + 1)

end A390595

/-! ## A390595.P14559675438240981955

`A003602(eq[A000523(n+1), A070940(3*n+5)])`
-/

namespace A390595.P14559675438240981955
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070940 (3 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A390595.P14559675438240981955

namespace A390595

/-- `A003602(eq[A000523(n+1), A070940(3*n+5)])` -/
def P14559675438240981955.Spec : Prop :=
  ∀ n, P14559675438240981955.a n = A390595 (n + 1)

end A390595

