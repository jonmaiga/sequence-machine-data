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
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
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
import Seq.B000.C049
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A157400: A partition product with biggest-part statistic of Stirling_1 type (with parameter k = -2) as well as of Stirling_2 type (with parameter k = -2), (triangle read by rows).

The programs for A157400, there is no canonical definition to state claims against.
-/

/-! ## A157400.P2049152761599091865

`A072084(A346214(n+1))`
-/

namespace A157400.P2049152761599091865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072084 (A346214 (n + 1)).toNat

end

end A157400.P2049152761599091865

/-! ## A157400.P2150266353716984350

`A260323(n*A135302(n)+1)`
-/

namespace A157400.P2150266353716984350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260323 ((n : ℤ) * A135302 n + 1).toNat

end

end A157400.P2150266353716984350

/-!
# A157402: A partition product of Stirling_2 type [parameter k = 2] with biggest-part statistic (triangle read by rows).

The programs for A157402, there is no canonical definition to state claims against.
-/

/-! ## A157402.P17071227373678916673

`A000003(A062705(n+1)^4)`
-/

namespace A157402.P17071227373678916673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000003 (A062705 (n + 1) ^ 4).toNat

end

end A157402.P17071227373678916673

/-! ## A157402.P12039402206002639481

`A269384((2-char[∑[n]])^A239467(n+1))`
-/

namespace A157402.P12039402206002639481
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269384 (SequenceMachineLib.roundAway ((2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) : ℚ) ^ (A239467 (n + 1) : ℤ))).toNat

end

end A157402.P12039402206002639481

/-!
# A157404: A partition product of Stirling_2 type [parameter k = 4] with biggest-part statistic (triangle read by rows).

The programs for A157404, there is no canonical definition to state claims against.
-/

/-! ## A157404.P10025723266994348717

`A277906(5^A271439(n))`
-/

namespace A157404.P10025723266994348717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277906 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (A271439 n : ℤ))).toNat

end

end A157404.P10025723266994348717

/-! ## A157404.P1410481719993661558

`A268444(A002262(n)*A302205(n))`
-/

namespace A157404.P1410481719993661558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268444 (A002262 n * A302205 n).toNat

end

end A157404.P1410481719993661558

/-! ## A157404.P2965521730486767952

`A259884(lcm(A130045(n+1), A143844(n)))`
-/

namespace A157404.P2965521730486767952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259884 (Int.lcm (A130045 (n + 1)) (A143844 n))

end

end A157404.P2965521730486767952

/-! ## A157404.P14511882548016216533

`A236852(A157384(n+1)^A001222(2*n+3))`
-/

namespace A157404.P14511882548016216533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236852 (SequenceMachineLib.roundAway ((A157384 (n + 1) : ℚ) ^ (A001222 (2 * n + 3) : ℤ))).toNat

end

end A157404.P14511882548016216533

/-! ## A157404.P15194718242960886581

`A046523(A157398(n+1)^A250261(n))*A124794(n+1)`
-/

namespace A157404.P15194718242960886581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046523 (SequenceMachineLib.roundAway ((A157398 (n + 1) : ℚ) ^ (A250261 n : ℤ))).toNat * A124794 (n + 1)

end

end A157404.P15194718242960886581

/-!
# A157405: A partition product of Stirling_2 type [parameter k = 5] with biggest-part statistic (triangle read by rows).

The programs for A157405, there is no canonical definition to state claims against.
-/

/-! ## A157405.P7883168675409571061

`A354091(C(A078008(n), A268441(n)))`
-/

namespace A157405.P7883168675409571061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354091 (Nat.choose (A078008 n).toNat (A268441 n).toNat)

end

end A157405.P7883168675409571061

/-! ## A157405.P11907252347682151274

`A242096(A052394(n))+A157385(n+1)`
-/

namespace A157405.P11907252347682151274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242096 (A052394 n).toNat + A157385 (n + 1)

end

end A157405.P11907252347682151274

/-! ## A157405.P16423597780442543191

`A220692(A152046(n))+A157397(n+1)`
-/

namespace A157405.P16423597780442543191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220692 (A152046 n).toNat + A157397 (n + 1)

end

end A157405.P16423597780442543191

/-!
# A157409: Minimum of { k > 0 : [2^n / 3^k] mod 6 = 3 } if such k exists, 0 otherwise.

The programs for A157409, there is no canonical definition to state claims against.
-/

/-! ## A157409.P13942360428210955911

`val(A176210(A000211(n+6)), A138136(n+4))`
-/

namespace A157409.P13942360428210955911
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A176210 (A000211 (n + 6)).toNat).toNat (A138136 (n + 4)).toNat

end

end A157409.P13942360428210955911

/-! ## A157409.P17109189447048542947

`A122634(3*n+2)%A099246(n)`
-/

namespace A157409.P17109189447048542947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122634 (3 * n + 2)) (A099246 n)

end

end A157409.P17109189447048542947

/-! ## A157409.P7801108178198961398

`A361978(A318273(n+2))%A211956(n+2)`
-/

namespace A157409.P7801108178198961398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A361978 (A318273 (n + 2)).toNat) (A211956 (n + 2))

end

end A157409.P7801108178198961398

/-! ## A157409.P17689911156642589782

`A010873(A320320(3*n+4)*A320340(2*n+3))`
-/

namespace A157409.P17689911156642589782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A320320 (3 * n + 4) * A320340 (2 * n + 3)).toNat

end

end A157409.P17689911156642589782

/-! ## A157409.P17617782564520934141

`A056976(A006450(n+1)*A176077(n+1))`
-/

namespace A157409.P17617782564520934141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056976 (A006450 (n + 1) * A176077 (n + 1)).toNat

end

end A157409.P17617782564520934141

/-!
# A157410: Final primes in successive prime centuries.

The programs for A157410, there is no canonical definition to state claims against.
-/

/-! ## A157410.P5240786031297183721

`A122072(10*(n+1))`
-/

namespace A157410.P5240786031297183721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122072 (10 * (n + 1))

end

end A157410.P5240786031297183721

/-! ## A157410.P16179888732650453559

`A060265(50*(n+1))`
-/

namespace A157410.P16179888732650453559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060265 (50 * (n + 1))

end

end A157410.P16179888732650453559

/-! ## A157410.P4332145329369566916

`A060308(50*(n+1))`
-/

namespace A157410.P4332145329369566916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060308 (50 * (n + 1))

end

end A157410.P4332145329369566916

/-! ## A157410.P10922292406207637693

`A151799(10*10*(n+1))`
-/

namespace A157410.P10922292406207637693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (10 * (10 * (n + 1)))

end

end A157410.P10922292406207637693

/-! ## A157410.P12706645143821107812

`A000040(∑[A038822(n)])`
-/

namespace A157410.P12706645143821107812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038822 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A157410.P12706645143821107812

/-!
# A157411: a(n) = 30*n^4 - 120*n^3 + 120*n^2 - 19.

The programs for A157411, the canonical program `A157411.P10580488486172764726` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157411 has offset 0).

The definition of A157411 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `30*n^4-120*n^3+120*n²-19` (program `A157411.P10580488486172764726`, by `A157411.P10580488486172764726.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157411.P8236064166607502160

`ogf((-19+106x-264x^2+646x^3+251x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A157411.P8236064166607502160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-19, 106, -264, 646, 251] [1, -5, 10, -10, 5, -1] n

end

end A157411.P8236064166607502160

namespace A157411

/-- `ogf((-19+106x-264x^2+646x^3+251x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8236064166607502160.Spec : Prop :=
  ∀ n, P8236064166607502160.a n = A157411 n

/-- Found by the tactic `generating_function`. -/
theorem P8236064166607502160.correct : P8236064166607502160.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157411, Nat.add_sub_cancel, A157411.P8236064166607502160.a, A157411.P10580488486172764726.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A157411

/-! ## A157411.P10580488486172764726

`30*n^4-120*n^3+120*n²-19`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157411

/-- `30*n^4-120*n^3+120*n²-19` -/
def P10580488486172764726.Spec : Prop :=
  ∀ n, P10580488486172764726.a n = A157411 n

theorem P10580488486172764726.correct : P10580488486172764726.Spec := by
  intro n
  simp only [A157411]

end A157411

/-! ## A157411.P8683385857406352400

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+720` with `a(0)=-19, a(1)=11, a(2)=-19, a(3)=251`
-/

namespace A157411.P8683385857406352400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-19, 11, -19, 251] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) + 720

end

end A157411.P8683385857406352400

namespace A157411

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)+720` -/
def P8683385857406352400.Spec : Prop :=
  ∀ n, P8683385857406352400.a n = A157411 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8683385857406352400.correct : P8683385857406352400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A157411, Nat.add_sub_cancel, A157411.P8683385857406352400.a, A157411.P10580488486172764726.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A157411, Nat.add_sub_cancel, A157411.P8683385857406352400.a, A157411.P10580488486172764726.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157411

/-! ## A157411.P14538117948632027549

`Δ[A165281(n)]`
-/

namespace A157411.P14538117948632027549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165281 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157411.P14538117948632027549

namespace A157411

/-- `Δ[A165281(n)]` -/
def P14538117948632027549.Spec : Prop :=
  ∀ n, P14538117948632027549.a n = A157411 n

/-- Found by the tactic `unfold_references`. -/
theorem P14538117948632027549.correct : P14538117948632027549.Spec := by
  intro n
  simp only [A157411, Nat.add_sub_cancel, A157411.P14538117948632027549.f1, A157411.P14538117948632027549.a, A157411.P10580488486172764726.a, A165281, A165281.P3161803436449717200.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157411

/-!
# A157412: Triangular read by rows: T(n,m) = J(prime(n),prime(m)) where J is the Jacobi symbol. Each row starts with prime(2) = 3.

The programs for A157412, there is no canonical definition to state claims against.
-/

/-! ## A157412.P1987802008436928414

`A306453(A209705(n+2))`
-/

namespace A157412.P1987802008436928414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306453 (A209705 (n + 2)).toNat

end

end A157412.P1987802008436928414

/-! ## A157412.P2552297211486228645

`C(2, n+2)-A215200(A061493(n+1))`
-/

namespace A157412.P2552297211486228645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) - A215200 (A061493 (n + 1)).toNat

end

end A157412.P2552297211486228645

/-! ## A157412.P3394795368347023279

`A131372(A173043(n)+A131321(n))`
-/

namespace A157412.P3394795368347023279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131372 (A173043 n + A131321 n).toNat

end

end A157412.P3394795368347023279

/-! ## A157412.P9117989588478528925

`A257834(A180653(n+1)+A111125(n))`
-/

namespace A157412.P9117989588478528925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257834 (A180653 (n + 1) + A111125 n).toNat

end

end A157412.P9117989588478528925

/-! ## A157412.P12579123882501172151

`A008683(A085151(n+1)-A145973(n))`
-/

namespace A157412.P12579123882501172151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A085151 (n + 1) - A145973 n).toNat

end

end A157412.P12579123882501172151

/-!
# A157416: Length of maximal uncrossed cycle of knight moves on n X n board.

The programs for A157416, there is no canonical definition to state claims against.
-/

/-! ## A157416.P8974429843880162960

`2*floor(row(n)*∑[n]/5)`
-/

namespace A157416.P8974429843880162960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(SequenceMachineLib.triRow n : ℚ) * (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 5)⌋

end

end A157416.P8974429843880162960

/-! ## A157416.P11164342847706273110

`2*floor(∑[char[∑[n]]]/12*n²)`
-/

namespace A157416.P11164342847706273110
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 12 * (n ^ 2 : ℚ)⌋

end

end A157416.P11164342847706273110

/-! ## A157416.P17143437216430585361

`floor(n²/3*∑{d}[row(n), #]/2)`
-/

namespace A157416.P17143437216430585361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 : ℚ) / 3 * ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 2⌋

end

end A157416.P17143437216430585361

/-! ## A157416.P12269655441315735392

`∑[floor(n/3)*(A358169(2*(n+2))+3)]`
-/

namespace A157416.P12269655441315735392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋ * (A358169 (2 * (n + 2)) + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157416.P12269655441315735392

/-! ## A157416.P4058377389319693044

`∑[A066380(n)%A300628(n)]`
-/

namespace A157416.P4058377389319693044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A066380 n) (A300628 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157416.P4058377389319693044

/-!
# A157417: Primes of the form floor((4*n^2-8*n-9)/3).

The programs for A157417, there is no canonical definition to state claims against.
-/

/-! ## A157417.P9370581900864630475

`∪[A154616(1+n), A201717(n+1)]`
-/

namespace A157417.P9370581900864630475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154616 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201717 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A157417.P9370581900864630475

/-! ## A157417.P18107816114421384793

`p?[ceil(n²/3)-5]`
-/

namespace A157417.P18107816114421384793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 3⌉ - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157417.P18107816114421384793

/-!
# A157418: a(n) is the number of ways to insert single pairs of parenthesis to completely separate n identical objects in a straight line such that at least one of the objects at the two ends is not enclosed.

The programs for A157418, the canonical program `A157418.P6337702910023503881` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157418 has offset 1).

The definition of A157418 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157418.P6337702910023503881

`A052709(n+1)+A052705(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A157418

/-- `A052709(n+1)+A052705(n+1)` -/
def P6337702910023503881.Spec : Prop :=
  ∀ n, P6337702910023503881.a n = A157418 (n + 1)

theorem P6337702910023503881.correct : P6337702910023503881.Spec := by
  intro n
  simp only [A157418, Nat.add_sub_cancel]

end A157418

/-! ## A157418.P606605162927035770

`A025227(n+2)-A052705(n+2)`
-/

namespace A157418.P606605162927035770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025227 (n + 2) - A052705 (n + 2)

end

end A157418.P606605162927035770

namespace A157418

/-- `A025227(n+2)-A052705(n+2)` -/
def P606605162927035770.Spec : Prop :=
  ∀ n, P606605162927035770.a n = A157418 (n + 1)

end A157418

/-! ## A157418.P13595396243361384936

`A071943(∑[n]+n)+A052705(n+1)`
-/

namespace A157418.P13595396243361384936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071943 (∑ j ∈ Finset.range (n + 1), f1 j + n) + A052705 (n + 1)

end

end A157418.P13595396243361384936

namespace A157418

/-- `A071943(∑[n]+n)+A052705(n+1)` -/
def P13595396243361384936.Spec : Prop :=
  ∀ n, P13595396243361384936.a n = A157418 (n + 1)

end A157418

/-! ## A157418.P7771234248295355577

`A071945(∑[n]+n)+A052705(n+1)`
-/

namespace A157418.P7771234248295355577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071945 (∑ j ∈ Finset.range (n + 1), f1 j + n) + A052705 (n + 1)

end

end A157418.P7771234248295355577

namespace A157418

/-- `A071945(∑[n]+n)+A052705(n+1)` -/
def P7771234248295355577.Spec : Prop :=
  ∀ n, P7771234248295355577.a n = A157418 (n + 1)

end A157418

/-! ## A157418.P18385435444026495786

`A108075(A000217(n))+A052705(n+1)`
-/

namespace A157418.P18385435444026495786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108075 (A000217 n).toNat + A052705 (n + 1)

end

end A157418.P18385435444026495786

namespace A157418

/-- `A108075(A000217(n))+A052705(n+1)` -/
def P18385435444026495786.Spec : Prop :=
  ∀ n, P18385435444026495786.a n = A157418 (n + 1)

end A157418

/-!
# A157419: a(0)=1. a(n) = the smallest integer coprime to a(n-1) and greater than the n-th prime.

The programs for A157419, there is no canonical definition to state claims against.
-/

/-! ## A157419.P5539986493631442110

`xor(A162800(n), A267683(A200743(n+1)))`
-/

namespace A157419.P5539986493631442110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A162800 n) (A267683 (A200743 (n + 1)).toNat)

end

end A157419.P5539986493631442110

/-! ## A157419.P17324900327361596769

`xor(A162800(n), A316824(A162665(2*n+5)))`
-/

namespace A157419.P17324900327361596769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A162800 n) (A316824 (A162665 (2 * n + 5)).toNat)

end

end A157419.P17324900327361596769

/-!
# A157420: a(0)=1. a(n) = the smallest integer coprime to a(n-1) and greater than the n-th Fibonacci number.

The programs for A157420, there is no canonical definition to state claims against.
-/

/-! ## A157420.P3839243737790319144

`A321405(n)+A240862(n+4)`
-/

namespace A157420.P3839243737790319144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321405 n + A240862 (n + 4)

end

end A157420.P3839243737790319144

/-! ## A157420.P8381094468066631358

`A289508(A070009(n+1))+A000045(n)`
-/

namespace A157420.P8381094468066631358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 (A070009 (n + 1)).toNat + A000045 n

end

end A157420.P8381094468066631358

/-! ## A157420.P6946537072738185704

`A111077(n)+A056170(A346634(3*n))`
-/

namespace A157420.P6946537072738185704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111077 n + A056170 (A346634 (3 * n)).toNat

end

end A157420.P6946537072738185704

/-! ## A157420.P16330026668882693219

`A305079(A238374(3*n+1))+A000045(n)`
-/

namespace A157420.P16330026668882693219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305079 (A238374 (3 * n + 1)).toNat + A000045 n

end

end A157420.P16330026668882693219

/-! ## A157420.P17257047621634539938

`∑[A322813(A147012(n+1)²)]`
-/

namespace A157420.P17257047621634539938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322813 (A147012 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157420.P17257047621634539938

/-!
# A157421: a(0)=1. a(n) = the smallest integer coprime to a(n-1) and greater than n^2.

The programs for A157421, there is no canonical definition to state claims against.
-/

/-! ## A157421.P2690366506254076219

`A055641(A033429(2*(n+2)))+n²`
-/

namespace A157421.P2690366506254076219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055641 (A033429 (2 * (n + 2))).toNat + (n ^ 2 : ℤ)

end

end A157421.P2690366506254076219

/-! ## A157421.P8981030275062434345

`or(A002522(n), A087990(A154355(n)))`
-/

namespace A157421.P8981030275062434345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002522 n) (A087990 (A154355 n).toNat)

end

end A157421.P8981030275062434345

/-! ## A157421.P14762525846091653145

`n²+1+A112765(A033562(n))`
-/

namespace A157421.P14762525846091653145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 1 : ℤ) + A112765 (A033562 n).toNat

end

end A157421.P14762525846091653145

/-! ## A157421.P14995646663923070927

`or(A002522(n), A170958(3*n+2))`
-/

namespace A157421.P14995646663923070927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A002522 n) (A170958 (3 * n + 2))

end

end A157421.P14995646663923070927

/-! ## A157421.P14715139069652076850

`A373126(A303815(n+2))+n²`
-/

namespace A157421.P14715139069652076850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373126 (A303815 (n + 2)).toNat + (n ^ 2 : ℤ)

end

end A157421.P14715139069652076850

/-!
# A157423: Triangle read by rows, T(n,k) = 0 if (n-k+1) is prime, else 1.

The programs for A157423, the canonical program `A157423.P14095833463426196418` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157423 has offset 1).

The definition of A157423 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157423.P14095833463426196418

`A005171(1+row(n)-col(n))`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A157423

/-- `A005171(1+row(n)-col(n))` -/
def P14095833463426196418.Spec : Prop :=
  ∀ n, P14095833463426196418.a n = A157423 (n + 1)

theorem P14095833463426196418.correct : P14095833463426196418.Spec := by
  intro n
  simp only [A157423, Nat.add_sub_cancel]

end A157423

/-! ## A157423.P12126019762960750260

`1-A010051(1+row(n)-col(n))`
-/

namespace A157423.P12126019762960750260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010051 (1 + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A157423.P12126019762960750260

namespace A157423

/-- `1-A010051(1+row(n)-col(n))` -/
def P12126019762960750260.Spec : Prop :=
  ∀ n, P12126019762960750260.a n = A157423 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12126019762960750260.correct : P12126019762960750260.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157423] [A157423.P12126019762960750260.a, A157423.P14095833463426196418.a] [A005171, A005171.P15860856746370777121.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A157423

/-! ## A157423.P11387002232451217012

`1-A010051(C(comp[∑[n]]-n, 2)-n)`
-/

namespace A157423.P11387002232451217012
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010051 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)

end

end A157423.P11387002232451217012

namespace A157423

/-- `1-A010051(C(comp[∑[n]]-n, 2)-n)` -/
def P11387002232451217012.Spec : Prop :=
  ∀ n, P11387002232451217012.a n = A157423 (n + 1)

end A157423

/-! ## A157423.P7450066345082758619

`1-A143538(A038722(n+1))`
-/

namespace A157423.P7450066345082758619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A143538 (A038722 (n + 1)).toNat

end

end A157423.P7450066345082758619

namespace A157423

/-- `1-A143538(A038722(n+1))` -/
def P7450066345082758619.Spec : Prop :=
  ∀ n, P7450066345082758619.a n = A157423 (n + 1)

end A157423

/-! ## A157423.P17983710534793427556

`1-A010051(A352001(n+1))`
-/

namespace A157423.P17983710534793427556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010051 (A352001 (n + 1)).toNat

end

end A157423.P17983710534793427556

namespace A157423

/-- `1-A010051(A352001(n+1))` -/
def P17983710534793427556.Spec : Prop :=
  ∀ n, P17983710534793427556.a n = A157423 (n + 1)

end A157423

/-! ## A157423.P18255854692953432860

`A029692(A104796(n+1))`
-/

namespace A157423.P18255854692953432860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029692 (A104796 (n + 1)).toNat

end

end A157423.P18255854692953432860

namespace A157423

/-- `A029692(A104796(n+1))` -/
def P18255854692953432860.Spec : Prop :=
  ∀ n, P18255854692953432860.a n = A157423 (n + 1)

end A157423

/-! ## A157423.P12307407974160222767

`A125070(A090988(n+1))`
-/

namespace A157423.P12307407974160222767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125070 (A090988 (n + 1)).toNat

end

end A157423.P12307407974160222767

namespace A157423

/-- `A125070(A090988(n+1))` -/
def P12307407974160222767.Spec : Prop :=
  ∀ n, P12307407974160222767.a n = A157423 (n + 1)

end A157423

/-! ## A157423.P2328069954340088608

`A087049(A337470(n))`
-/

namespace A157423.P2328069954340088608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087049 (A337470 n).toNat

end

end A157423.P2328069954340088608

namespace A157423

/-- `A087049(A337470(n))` -/
def P2328069954340088608.Spec : Prop :=
  ∀ n, P2328069954340088608.a n = A157423 (n + 1)

end A157423

/-! ## A157423.P3508497443126726633

`A126760(A323882(A126760(A135765(n+1))))`
-/

namespace A157423.P3508497443126726633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126760 (A323882 (A126760 (A135765 (n + 1)).toNat).toNat).toNat

end

end A157423.P3508497443126726633

namespace A157423

/-- `A126760(A323882(A126760(A135765(n+1))))` -/
def P3508497443126726633.Spec : Prop :=
  ∀ n, P3508497443126726633.a n = A157423 (n + 1)

end A157423

/-!
# A157424: Triangle read by rows, A157423 * (A052284 * 0^(n-k)).

The programs for A157424, there is no canonical definition to state claims against.
-/

/-! ## A157424.P9528319765167746112

`A144961(n)*A168181(A147955(n))`
-/

namespace A157424.P9528319765167746112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144961 n * A168181 (A147955 n).toNat

end

end A157424.P9528319765167746112

/-! ## A157424.P6374786839782673847

`A145765(n+1)^A145753(A004736(n+1))`
-/

namespace A157424.P6374786839782673847
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A145765 (n + 1) : ℚ) ^ (A145753 (A004736 (n + 1)).toNat : ℤ)

end

end A157424.P6374786839782673847

/-! ## A157424.P4443059653405396765

`or(A124763(A034500(n+1)), A145765(n+1))`
-/

namespace A157424.P4443059653405396765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A124763 (A034500 (n + 1)).toNat) (A145765 (n + 1))

end

end A157424.P4443059653405396765

/-! ## A157424.P8442436872481765302

`A144961(n)%A136374(n+2)`
-/

namespace A157424.P8442436872481765302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A144961 n) (A136374 (n + 2))

end

end A157424.P8442436872481765302

/-!
# A157428: Lower left-hand x-coordinates of invisible 2 X 2 squares with 0 < y < x.

The programs for A157428, there is no canonical definition to state claims against.
-/

/-! ## A157428.P7994702503769408217

`xor(A178793(A090106(n+1)), 1)`
-/

namespace A157428.P7994702503769408217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A178793 (A090106 (n + 1)).toNat) 1

end

end A157428.P7994702503769408217

/-! ## A157428.P1668474920145386304

`A113520(A178793(n+1))`
-/

namespace A157428.P1668474920145386304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113520 (A178793 (n + 1)).toNat

end

end A157428.P1668474920145386304

/-!
# A157429: Lower left-hand y-coordinates of invisible 2x2 squares with 0 < y < x.

The programs for A157429, there is no canonical definition to state claims against.
-/

/-! ## A157429.P16756930212305540440

`A178794(∑[A280865(n)!!])-1`
-/

namespace A157429.P16756930212305540440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.factorial (A280865 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178794 (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A157429.P16756930212305540440

/-! ## A157429.P15352338890170069281

`xor(A178794(A090106(n+1)), 1)`
-/

namespace A157429.P15352338890170069281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A178794 (A090106 (n + 1)).toNat) 1

end

end A157429.P15352338890170069281

/-! ## A157429.P12193169242948366135

`A233583(A178794(n+1))`
-/

namespace A157429.P12193169242948366135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A178794 (n + 1)).toNat

end

end A157429.P12193169242948366135

/-!
# A157431: a(n) = 4*n^2 + 73*n + 333.

The programs for A157431, the canonical program `A157431.P6207357881625028623` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157431 has offset 1).

The definition of A157431 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n+1)²+73*(n+1)+333` (program `A157431.P6207357881625028623`, by `A157431.P6207357881625028623.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157431.P16440620190263429325

`ogf((410-735x+333x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157431.P16440620190263429325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [410, -735, 333] [1, -3, 3, -1] n

end

end A157431.P16440620190263429325

namespace A157431

/-- `ogf((410-735x+333x^2)/(1-3x+3x^2-x^3))` -/
def P16440620190263429325.Spec : Prop :=
  ∀ n, P16440620190263429325.a n = A157431 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16440620190263429325.correct : P16440620190263429325.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157431, Nat.add_sub_cancel, A157431.P16440620190263429325.a, A157431.P6207357881625028623.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157431

/-! ## A157431.P6207357881625028623

`4*(n+1)²+73*(n+1)+333`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157431

/-- `4*(n+1)²+73*(n+1)+333` -/
def P6207357881625028623.Spec : Prop :=
  ∀ n, (P6207357881625028623.a n : ℤ) = A157431 (n + 1)

theorem P6207357881625028623.correct : P6207357881625028623.Spec := by
  intro n
  simp only [A157431, Nat.add_sub_cancel]

end A157431

/-! ## A157431.P2359796781725965121

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=410, a(1)=495, a(2)=588`
-/

namespace A157431.P2359796781725965121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [410, 495, 588] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157431.P2359796781725965121

namespace A157431

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P2359796781725965121.Spec : Prop :=
  ∀ n, P2359796781725965121.a n = A157431 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P2359796781725965121.correct : P2359796781725965121.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157431, Nat.add_sub_cancel, A157431.P2359796781725965121.a, A157431.P6207357881625028623.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157431, Nat.add_sub_cancel, A157431.P2359796781725965121.a, A157431.P6207357881625028623.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157431

/-! ## A157431.P1971136263125345625

`A007742(10+n)`
-/

namespace A157431.P1971136263125345625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007742 (10 + n)

end

end A157431.P1971136263125345625

namespace A157431

/-- `A007742(10+n)` -/
def P1971136263125345625.Spec : Prop :=
  ∀ n, P1971136263125345625.a n = A157431 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1971136263125345625.correct : P1971136263125345625.Spec := by
  intro n
  simp only [A157431, Nat.add_sub_cancel, A157431.P1971136263125345625.a, A157431.P6207357881625028623.a, A007742, A007742.P14173437786459717136.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157431

/-! ## A157431.P10402227990112330245

`A035608(2*(n+10))`
-/

namespace A157431.P10402227990112330245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035608 (2 * (n + 10))

end

end A157431.P10402227990112330245

namespace A157431

/-- `A035608(2*(n+10))` -/
def P10402227990112330245.Spec : Prop :=
  ∀ n, P10402227990112330245.a n = A157431 (n + 1)

end A157431

/-! ## A157431.P10549027372071435850

`A110349(2*(n+10))`
-/

namespace A157431.P10549027372071435850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110349 (2 * (n + 10))

end

end A157431.P10549027372071435850

namespace A157431

/-- `A110349(2*(n+10))` -/
def P10549027372071435850.Spec : Prop :=
  ∀ n, P10549027372071435850.a n = A157431 (n + 1)

end A157431

/-! ## A157431.P11315849519355493505

`A074378(2*(n+10))`
-/

namespace A157431.P11315849519355493505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074378 (2 * (n + 10))

end

end A157431.P11315849519355493505

namespace A157431

/-- `A074378(2*(n+10))` -/
def P11315849519355493505.Spec : Prop :=
  ∀ n, P11315849519355493505.a n = A157431 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11315849519355493505.correct : P11315849519355493505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157431] [A157431.P11315849519355493505.a, A157431.P6207357881625028623.a] [A074378, A074378.P2787837138064449848.a]

end A157431

/-! ## A157431.P9833409655633020347

`A064038(4*(n+10)+1)`
-/

namespace A157431.P9833409655633020347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064038 (4 * (n + 10) + 1)

end

end A157431.P9833409655633020347

namespace A157431

/-- `A064038(4*(n+10)+1)` -/
def P9833409655633020347.Spec : Prop :=
  ∀ n, P9833409655633020347.a n = A157431 (n + 1)

end A157431

/-! ## A157431.P17662940273870769418

`A153192(A224535(n+2))`
-/

namespace A157431.P17662940273870769418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153192 (A224535 (n + 2)).toNat

end

end A157431.P17662940273870769418

namespace A157431

/-- `A153192(A224535(n+2))` -/
def P17662940273870769418.Spec : Prop :=
  ∀ n, P17662940273870769418.a n = A157431 (n + 1)

end A157431

/-!
# A157432: a(n) = 64*n + 584.

The programs for A157432, the canonical program `A157432.P8790184531527829556` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157432 has offset 1).

The definition of A157432 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `64*(n+1)+584` (program `A157432.P8790184531527829556`, by `A157432.P8790184531527829556.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157432.P8790184531527829556

`64*(n+1)+584`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157432

/-- `64*(n+1)+584` -/
def P8790184531527829556.Spec : Prop :=
  ∀ n, (P8790184531527829556.a n : ℤ) = A157432 (n + 1)

theorem P8790184531527829556.correct : P8790184531527829556.Spec := by
  intro n
  simp only [A157432, Nat.add_sub_cancel]

end A157432

/-!
# A157433: a(n) = 128n^2 + 2336n + 10657.

The programs for A157433, the canonical program `A157433.P13730914805304613161` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157433 has offset 1).

The definition of A157433 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157433.P13730914805304613161

`A275543(A004768(n)+72)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157433

/-- `A275543(A004768(n)+72)` -/
def P13730914805304613161.Spec : Prop :=
  ∀ n, P13730914805304613161.a n = A157433 (n + 1)

theorem P13730914805304613161.correct : P13730914805304613161.Spec := by
  intro n
  simp only [A157433, Nat.add_sub_cancel]

end A157433

/-! ## A157433.P10165467951127966844

`round(sqrt(A157431(n+1))*A157432(n+1))`
-/

namespace A157433.P10165467951127966844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157431 (n + 1) : ℝ) * (A157432 (n + 1) : ℝ))

end

end A157433.P10165467951127966844

namespace A157433

/-- `round(sqrt(A157431(n+1))*A157432(n+1))` -/
def P10165467951127966844.Spec : Prop :=
  ∀ n, P10165467951127966844.a n = A157433 (n + 1)

end A157433

/-! ## A157433.P15248571439728528584

`A275543(A004768(n+9))`
-/

namespace A157433.P15248571439728528584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275543 (A004768 (n + 9)).toNat

end

end A157433.P15248571439728528584

namespace A157433

/-- `A275543(A004768(n+9))` -/
def P15248571439728528584.Spec : Prop :=
  ∀ n, P15248571439728528584.a n = A157433 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15248571439728528584.correct : P15248571439728528584.Spec := by
  intro n
  simp only [A157433, Nat.add_sub_cancel, A157433.P15248571439728528584.a, A157433.P13730914805304613161.a, A004768, A004768.P10813831617649309423.a, A275543, A275543.P10676769887343348769.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157433

/-! ## A157433.P16363900922053401459

`A157337(n+10)`
-/

namespace A157433.P16363900922053401459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157337 (n + 10)

end

end A157433.P16363900922053401459

namespace A157433

/-- `A157337(n+10)` -/
def P16363900922053401459.Spec : Prop :=
  ∀ n, P16363900922053401459.a n = A157433 (n + 1)

end A157433

/-! ## A157433.P5400073435355135961

`A069129((n+2)²-n²+37)`
-/

namespace A157433.P5400073435355135961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (((n + 2) ^ 2 : ℤ) - (n ^ 2 : ℤ) + 37).toNat

end

end A157433.P5400073435355135961

namespace A157433

/-- `A069129((n+2)²-n²+37)` -/
def P5400073435355135961.Spec : Prop :=
  ∀ n, P5400073435355135961.a n = A157433 (n + 1)

end A157433

/-! ## A157433.P8381146658234464120

`A056220(8*(n+10)+1)`
-/

namespace A157433.P8381146658234464120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (8 * (n + 10) + 1)

end

end A157433.P8381146658234464120

namespace A157433

/-- `A056220(8*(n+10)+1)` -/
def P8381146658234464120.Spec : Prop :=
  ∀ n, P8381146658234464120.a n = A157433 (n + 1)

end A157433

/-! ## A157433.P6101545773918552972

`A077221(8*(n+10)+1)`
-/

namespace A157433.P6101545773918552972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077221 (8 * (n + 10) + 1)

end

end A157433.P6101545773918552972

namespace A157433

/-- `A077221(8*(n+10)+1)` -/
def P6101545773918552972.Spec : Prop :=
  ∀ n, P6101545773918552972.a n = A157433 (n + 1)

end A157433

/-! ## A157433.P4830188131468795482

`A326658(4*4*(n+10))`
-/

namespace A157433.P4830188131468795482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326658 (4 * (4 * (n + 10)))

end

end A157433.P4830188131468795482

namespace A157433

/-- `A326658(4*4*(n+10))` -/
def P4830188131468795482.Spec : Prop :=
  ∀ n, P4830188131468795482.a n = A157433 (n + 1)

end A157433

/-!
# A157434: a(n) = 4*n^2 + 79*n + 390.

The programs for A157434, the canonical program `A157434.P8596092165083650969` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157434 has offset 1).

The definition of A157434 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n+1)²+79*(n+1)+390` (program `A157434.P8596092165083650969`, by `A157434.P8596092165083650969.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157434.P5259004281625819473

`ogf((473-855x+390x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157434.P5259004281625819473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [473, -855, 390] [1, -3, 3, -1] n

end

end A157434.P5259004281625819473

namespace A157434

/-- `ogf((473-855x+390x^2)/(1-3x+3x^2-x^3))` -/
def P5259004281625819473.Spec : Prop :=
  ∀ n, P5259004281625819473.a n = A157434 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5259004281625819473.correct : P5259004281625819473.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157434, Nat.add_sub_cancel, A157434.P5259004281625819473.a, A157434.P8596092165083650969.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157434

/-! ## A157434.P8596092165083650969

`4*(n+1)²+79*(n+1)+390`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157434

/-- `4*(n+1)²+79*(n+1)+390` -/
def P8596092165083650969.Spec : Prop :=
  ∀ n, (P8596092165083650969.a n : ℤ) = A157434 (n + 1)

theorem P8596092165083650969.correct : P8596092165083650969.Spec := by
  intro n
  simp only [A157434, Nat.add_sub_cancel]

end A157434

/-! ## A157434.P13911057101020122820

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=473, a(1)=564, a(2)=663`
-/

namespace A157434.P13911057101020122820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [473, 564, 663] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157434.P13911057101020122820

namespace A157434

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P13911057101020122820.Spec : Prop :=
  ∀ n, P13911057101020122820.a n = A157434 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P13911057101020122820.correct : P13911057101020122820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157434, Nat.add_sub_cancel, A157434.P13911057101020122820.a, A157434.P8596092165083650969.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157434, Nat.add_sub_cancel, A157434.P13911057101020122820.a, A157434.P8596092165083650969.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157434

/-! ## A157434.P6270066163552790465

`round(A157431(n+2)-sqrt(A157431(n+2)))`
-/

namespace A157434.P6270066163552790465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A157431 (n + 2) : ℝ) - Real.sqrt (A157431 (n + 2) : ℝ))

end

end A157434.P6270066163552790465

namespace A157434

/-- `round(A157431(n+2)-sqrt(A157431(n+2)))` -/
def P6270066163552790465.Spec : Prop :=
  ∀ n, P6270066163552790465.a n = A157434 (n + 1)

end A157434

/-! ## A157434.P4785453174125078673

`A033991(n+11)`
-/

namespace A157434.P4785453174125078673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033991 (n + 11)

end

end A157434.P4785453174125078673

namespace A157434

/-- `A033991(n+11)` -/
def P4785453174125078673.Spec : Prop :=
  ∀ n, P4785453174125078673.a n = A157434 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4785453174125078673.correct : P4785453174125078673.Spec := by
  intro n
  simp only [A157434, Nat.add_sub_cancel, A157434.P4785453174125078673.a, A157434.P8596092165083650969.a, A033991, A033991.P11968073306702908903.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157434

/-! ## A157434.P11205955933114267598

`A341770(12+n)`
-/

namespace A157434.P11205955933114267598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341770 (12 + n)

end

end A157434.P11205955933114267598

namespace A157434

/-- `A341770(12+n)` -/
def P11205955933114267598.Spec : Prop :=
  ∀ n, P11205955933114267598.a n = A157434 (n + 1)

end A157434

/-! ## A157434.P5718815840423876234

`A173209(2*(n+11))`
-/

namespace A157434.P5718815840423876234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173209 (2 * (n + 11))

end

end A157434.P5718815840423876234

namespace A157434

/-- `A173209(2*(n+11))` -/
def P5718815840423876234.Spec : Prop :=
  ∀ n, P5718815840423876234.a n = A157434 (n + 1)

end A157434

/-! ## A157434.P4134040806829054438

`A074378(2*(n+10)+1)`
-/

namespace A157434.P4134040806829054438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074378 (2 * (n + 10) + 1)

end

end A157434.P4134040806829054438

namespace A157434

/-- `A074378(2*(n+10)+1)` -/
def P4134040806829054438.Spec : Prop :=
  ∀ n, P4134040806829054438.a n = A157434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4134040806829054438.correct : P4134040806829054438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157434] [A157434.P4134040806829054438.a, A157434.P8596092165083650969.a] [A074378, A074378.P2787837138064449848.a]

end A157434

/-! ## A157434.P13038227082665259627

`A156859(A139580(n+2)/(n+2))`
-/

namespace A157434.P13038227082665259627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156859 (SequenceMachineLib.roundAway ((A139580 (n + 2) : ℚ) / (n + 2 : ℚ))).toNat

end

end A157434.P13038227082665259627

namespace A157434

/-- `A156859(A139580(n+2)/(n+2))` -/
def P13038227082665259627.Spec : Prop :=
  ∀ n, P13038227082665259627.a n = A157434 (n + 1)

end A157434

/-! ## A157434.P2563431043655027957

`A014848(2*(n+11))`
-/

namespace A157434.P2563431043655027957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014848 (2 * (n + 11))

end

end A157434.P2563431043655027957

namespace A157434

/-- `A014848(2*(n+11))` -/
def P2563431043655027957.Spec : Prop :=
  ∀ n, P2563431043655027957.a n = A157434 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2563431043655027957.correct : P2563431043655027957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157434] [A157434.P2563431043655027957.a, A157434.P8596092165083650969.a] [A014848, A014848.P13929426272128160422.a]

end A157434

/-!
# A157435: a(n) = 64n + 632.

The programs for A157435, the canonical program `A157435.P6742280329165437626` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157435 has offset 1).

The definition of A157435 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `64*(n+1)+632` (program `A157435.P6742280329165437626`, by `A157435.P6742280329165437626.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157435.P6742280329165437626

`64*(n+1)+632`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157435

/-- `64*(n+1)+632` -/
def P6742280329165437626.Spec : Prop :=
  ∀ n, (P6742280329165437626.a n : ℤ) = A157435 (n + 1)

theorem P6742280329165437626.correct : P6742280329165437626.Spec := by
  intro n
  simp only [A157435, Nat.add_sub_cancel]

end A157435

/-!
# A157436: a(n) = 128*n^2 + 2528*n + 12481.

The programs for A157436, the canonical program `A157436.P7975827807383193179` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157436 has offset 1).

The definition of A157436 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157436.P7975827807383193179

`round(sqrt(A157434(n+1))*A157435(n+1))`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157436

/-- `round(sqrt(A157434(n+1))*A157435(n+1))` -/
def P7975827807383193179.Spec : Prop :=
  ∀ n, P7975827807383193179.a n = A157436 (n + 1)

theorem P7975827807383193179.correct : P7975827807383193179.Spec := by
  intro n
  simp only [A157436, Nat.add_sub_cancel]

end A157436

/-! ## A157436.P10144682446266904630

`A157331(n+11)`
-/

namespace A157436.P10144682446266904630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (n + 11)

end

end A157436.P10144682446266904630

namespace A157436

/-- `A157331(n+11)` -/
def P10144682446266904630.Spec : Prop :=
  ∀ n, P10144682446266904630.a n = A157436 (n + 1)

end A157436

/-! ## A157436.P6411262721827886451

`A081593(2*(n+11))`
-/

namespace A157436.P6411262721827886451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081593 (2 * (n + 11))

end

end A157436.P6411262721827886451

namespace A157436

/-- `A081593(2*(n+11))` -/
def P6411262721827886451.Spec : Prop :=
  ∀ n, P6411262721827886451.a n = A157436 (n + 1)

end A157436

/-! ## A157436.P12479202978797772568

`A069129(4*(n+11))`
-/

namespace A157436.P12479202978797772568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (4 * (n + 11))

end

end A157436.P12479202978797772568

namespace A157436

/-- `A069129(4*(n+11))` -/
def P12479202978797772568.Spec : Prop :=
  ∀ n, P12479202978797772568.a n = A157436 (n + 1)

end A157436

/-! ## A157436.P10831523915413965760

`A056220(A004771(n+10))`
-/

namespace A157436.P10831523915413965760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (A004771 (n + 10)).toNat

end

end A157436.P10831523915413965760

namespace A157436

/-- `A056220(A004771(n+10))` -/
def P10831523915413965760.Spec : Prop :=
  ∀ n, P10831523915413965760.a n = A157436 (n + 1)

end A157436

/-!
# A157437: Primes congruent to 1, 5, 7, or 11 modulo 24.

The programs for A157437, the canonical program `A157437.P5415185452354151325` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157437 has offset 1).

The definition of A157437 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8985 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157437.P873315582666165389

`A296924(3+n)`
-/

namespace A157437.P873315582666165389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296924 (3 + n)

end

end A157437.P873315582666165389

namespace A157437

/-- `A296924(3+n)` -/
def P873315582666165389.Spec : Prop :=
  ∀ n, P873315582666165389.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P15870613527666605758

`p?[A391366(n+3)]`
-/

namespace A157437.P15870613527666605758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157437.P15870613527666605758

namespace A157437

/-- `p?[A391366(n+3)]` -/
def P15870613527666605758.Spec : Prop :=
  ∀ n, P15870613527666605758.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P5415185452354151325

`p?[gcd(2*n+1, or(2, n+1)%3)]`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157437

/-- `p?[gcd(2*n+1, or(2, n+1)%3)]` -/
def P5415185452354151325.Spec : Prop :=
  ∀ n, (P5415185452354151325.a n : ℤ) = A157437 (n + 1)

theorem P5415185452354151325.correct : P5415185452354151325.Spec := by
  intro n
  simp only [A157437, Nat.add_sub_cancel]

end A157437

/-! ## A157437.P4755885602772979760

`p?[xor(4, a(n-2)+3)]` with `a(0)=0, a(1)=5`
-/

namespace A157437.P4755885602772979760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  Nat.xor 4 (f1 (n - 2) + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A157437.P4755885602772979760

namespace A157437

/-- `p?[xor(4, a(n-2)+3)]` -/
def P4755885602772979760.Spec : Prop :=
  ∀ n, (P4755885602772979760.a n : ℤ) = A157437 (n + 1)

end A157437

/-! ## A157437.P13531849382152309876

`∩[A083249(n+1), A391366(n+1)]`
-/

namespace A157437.P13531849382152309876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157437.P13531849382152309876

namespace A157437

/-- `∩[A083249(n+1), A391366(n+1)]` -/
def P13531849382152309876.Spec : Prop :=
  ∀ n, (P13531849382152309876.a n : ℤ) = A157437 (n + 1)

end A157437

/-! ## A157437.P16368140921149180722

`∩[A066047(n+1), A391366(n+1)]`
-/

namespace A157437.P16368140921149180722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066047 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157437.P16368140921149180722

namespace A157437

/-- `∩[A066047(n+1), A391366(n+1)]` -/
def P16368140921149180722.Spec : Prop :=
  ∀ n, (P16368140921149180722.a n : ℤ) = A157437 (n + 1)

end A157437

/-! ## A157437.P7987525000362052012

`p?[(n+3)*xor(5, n)%3]`
-/

namespace A157437.P7987525000362052012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 3) * (Nat.xor 5 n % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A157437.P7987525000362052012

namespace A157437

/-- `p?[(n+3)*xor(5, n)%3]` -/
def P7987525000362052012.Spec : Prop :=
  ∀ n, (P7987525000362052012.a n : ℤ) = A157437 (n + 1)

end A157437

/-! ## A157437.P17801460982323501878

`filter[A391366(n+1), A373154(#)]`
-/

namespace A157437.P17801460982323501878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373154 (f1 j).toNat = 1) n)

end

end A157437.P17801460982323501878

namespace A157437

/-- `filter[A391366(n+1), A373154(#)]` -/
def P17801460982323501878.Spec : Prop :=
  ∀ n, P17801460982323501878.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P9020920995565232743

`filter[A391366(n+2), A359172(#)]`
-/

namespace A157437.P9020920995565232743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359172 (f1 j).toNat = 1) n)

end

end A157437.P9020920995565232743

namespace A157437

/-- `filter[A391366(n+2), A359172(#)]` -/
def P9020920995565232743.Spec : Prop :=
  ∀ n, P9020920995565232743.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P14147991616384430381

`filter[A391366(n+2), A359377(#)]`
-/

namespace A157437.P14147991616384430381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359377 (f1 j).toNat = 1) n)

end

end A157437.P14147991616384430381

namespace A157437

/-- `filter[A391366(n+2), A359377(#)]` -/
def P14147991616384430381.Spec : Prop :=
  ∀ n, P14147991616384430381.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P16843999618919111651

`filter[A391366(n+2), A369961(#)]`
-/

namespace A157437.P16843999618919111651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369961 (f1 j).toNat = 1) n)

end

end A157437.P16843999618919111651

namespace A157437

/-- `filter[A391366(n+2), A369961(#)]` -/
def P16843999618919111651.Spec : Prop :=
  ∀ n, P16843999618919111651.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P14562119313920324671

`filter[A391366(n+3), A008966(#)]`
-/

namespace A157437.P14562119313920324671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A157437.P14562119313920324671

namespace A157437

/-- `filter[A391366(n+3), A008966(#)]` -/
def P14562119313920324671.Spec : Prop :=
  ∀ n, P14562119313920324671.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P791915356900163249

`filter[A391366(n+3), A010051(#)]`
-/

namespace A157437.P791915356900163249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A157437.P791915356900163249

namespace A157437

/-- `filter[A391366(n+3), A010051(#)]` -/
def P791915356900163249.Spec : Prop :=
  ∀ n, P791915356900163249.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P15853946795357128002

`filter[A391366(n+3), A066829(#)]`
-/

namespace A157437.P15853946795357128002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A157437.P15853946795357128002

namespace A157437

/-- `filter[A391366(n+3), A066829(#)]` -/
def P15853946795357128002.Spec : Prop :=
  ∀ n, P15853946795357128002.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P10120097011174821381

`filter[A391366(n+3), A257531(#)]`
-/

namespace A157437.P10120097011174821381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A157437.P10120097011174821381

namespace A157437

/-- `filter[A391366(n+3), A257531(#)]` -/
def P10120097011174821381.Spec : Prop :=
  ∀ n, P10120097011174821381.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P12719533455418369666

`filter[A391366(n+2), A323511(#)]`
-/

namespace A157437.P12719533455418369666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323511 (f1 j).toNat = 1) n)

end

end A157437.P12719533455418369666

namespace A157437

/-- `filter[A391366(n+2), A323511(#)]` -/
def P12719533455418369666.Spec : Prop :=
  ∀ n, P12719533455418369666.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P12149214308717593593

`filter[A391366(n+2), A323512(#)]`
-/

namespace A157437.P12149214308717593593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323512 (f1 j).toNat = 1) n)

end

end A157437.P12149214308717593593

namespace A157437

/-- `filter[A391366(n+2), A323512(#)]` -/
def P12149214308717593593.Spec : Prop :=
  ∀ n, P12149214308717593593.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P12563798165115730934

`filter[A391366(n+2), A364250(#)]`
-/

namespace A157437.P12563798165115730934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A364250 (f1 j).toNat = 1) n)

end

end A157437.P12563798165115730934

namespace A157437

/-- `filter[A391366(n+2), A364250(#)]` -/
def P12563798165115730934.Spec : Prop :=
  ∀ n, P12563798165115730934.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P9079547181780676650

`filter[A391366(n+3), A049240(#)]`
-/

namespace A157437.P9079547181780676650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A157437.P9079547181780676650

namespace A157437

/-- `filter[A391366(n+3), A049240(#)]` -/
def P9079547181780676650.Spec : Prop :=
  ∀ n, P9079547181780676650.a n = A157437 (n + 1)

end A157437

/-! ## A157437.P8019802413164382517

`filter[A391366(n+3), A099104(#)]`
-/

namespace A157437.P8019802413164382517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391366 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A099104 (f1 j).toNat = 1) n)

end

end A157437.P8019802413164382517

namespace A157437

/-- `filter[A391366(n+3), A099104(#)]` -/
def P8019802413164382517.Spec : Prop :=
  ∀ n, P8019802413164382517.a n = A157437 (n + 1)

end A157437

/-!
# A157439: A090822 without every 1,1,2.

The programs for A157439, there is no canonical definition to state claims against.
-/

/-! ## A157439.P7078642789879111436

`gcd(A134478(n), A229054(n))+1`
-/

namespace A157439.P7078642789879111436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A134478 n) (A229054 n) + 1

end

end A157439.P7078642789879111436

/-! ## A157439.P5115496631171000514

`A000040(gcd(A134478(n), A229054(n)))`
-/

namespace A157439.P5115496631171000514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (Int.gcd (A134478 n) (A229054 n))

end

end A157439.P5115496631171000514

/-! ## A157439.P8777389716301166435

`p?[A001221(A073757(∑[10*n+15]))]`
-/

namespace A157439.P8777389716301166435
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + 15

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A073757 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157439.P8777389716301166435

/-! ## A157439.P16593362693347315155

`A374369(A401894(n+2))`
-/

namespace A157439.P16593362693347315155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374369 (A401894 (n + 2)).toNat

end

end A157439.P16593362693347315155

/-! ## A157439.P11626722934275247908

`A260452(A208069(2*n+5)-1)`
-/

namespace A157439.P11626722934275247908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260452 (A208069 (2 * n + 5) - 1).toNat

end

end A157439.P11626722934275247908

/-!
# A157440: a(n) = 121*n^2 - 204*n + 86.

The programs for A157440, the canonical program `A157440.P7578082168919146828` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157440 has offset 1).

The definition of A157440 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `121*(n+1)²-204*(n+1)+86` (program `A157440.P7578082168919146828`, by `A157440.P7578082168919146828.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157440.P9799308491287315812

`ogf((3+153x+86x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157440.P9799308491287315812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 153, 86] [1, -3, 3, -1] n

end

end A157440.P9799308491287315812

namespace A157440

/-- `ogf((3+153x+86x^2)/(1-3x+3x^2-x^3))` -/
def P9799308491287315812.Spec : Prop :=
  ∀ n, P9799308491287315812.a n = A157440 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9799308491287315812.correct : P9799308491287315812.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157440, Nat.add_sub_cancel, A157440.P9799308491287315812.a, A157440.P7578082168919146828.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157440

/-! ## A157440.P7578082168919146828

`121*(n+1)²-204*(n+1)+86`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157440

/-- `121*(n+1)²-204*(n+1)+86` -/
def P7578082168919146828.Spec : Prop :=
  ∀ n, P7578082168919146828.a n = A157440 (n + 1)

theorem P7578082168919146828.correct : P7578082168919146828.Spec := by
  intro n
  simp only [A157440, Nat.add_sub_cancel]

end A157440

/-! ## A157440.P17817131246230810672

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=3, a(1)=162, a(2)=563`
-/

namespace A157440.P17817131246230810672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 162, 563] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157440.P17817131246230810672

namespace A157440

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P17817131246230810672.Spec : Prop :=
  ∀ n, P17817131246230810672.a n = A157440 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P17817131246230810672.correct : P17817131246230810672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157440, Nat.add_sub_cancel, A157440.P17817131246230810672.a, A157440.P7578082168919146828.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157440, Nat.add_sub_cancel, A157440.P17817131246230810672.a, A157440.P7578082168919146828.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157440

/-! ## A157440.P13665342973580140262

`floor((sqrt(a(n-1))+11)²)` with `a(0)=3`
-/

namespace A157440.P13665342973580140262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊(Real.sqrt (a (n - 1) : ℝ) + 11) ^ 2⌋

end

end A157440.P13665342973580140262

namespace A157440

/-- `floor((sqrt(a(n-1))+11)²)` -/
def P13665342973580140262.Spec : Prop :=
  ∀ n, P13665342973580140262.a n = A157440 (n + 1)

end A157440

/-! ## A157440.P1495718792399940476

`round((sqrt(a(n-1))+11)²)` with `a(0)=3`
-/

namespace A157440.P1495718792399940476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (a (n - 1) : ℝ) + 11) ^ 2)

end

end A157440.P1495718792399940476

namespace A157440

/-- `round((sqrt(a(n-1))+11)²)` -/
def P1495718792399940476.Spec : Prop :=
  ∀ n, P1495718792399940476.a n = A157440 (n + 1)

end A157440

/-! ## A157440.P3669221256958293365

`floor((sqrt(a(n-1))+11)^2)` with `a(0)=3`
-/

namespace A157440.P3669221256958293365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  ⌊(Real.sqrt (a (n - 1) : ℝ) + 11) ^ 2⌋

end

end A157440.P3669221256958293365

namespace A157440

/-- `floor((sqrt(a(n-1))+11)^2)` -/
def P3669221256958293365.Spec : Prop :=
  ∀ n, P3669221256958293365.a n = A157440 (n + 1)

end A157440

/-! ## A157440.P11499567302551062679

`round((sqrt(a(n-1))+11)^2)` with `a(0)=3`
-/

namespace A157440.P11499567302551062679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (a (n - 1) : ℝ) + 11) ^ 2)

end

end A157440.P11499567302551062679

namespace A157440

/-- `round((sqrt(a(n-1))+11)^2)` -/
def P11499567302551062679.Spec : Prop :=
  ∀ n, P11499567302551062679.a n = A157440 (n + 1)

end A157440

/-!
# A157441: a(n) = 1331*n - 1122.

The programs for A157441, the canonical program `A157441.P9900113587646556657` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157441 has offset 1).

The definition of A157441 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157441.P9900113587646556657

`11*(11*11*n+19)`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157441

/-- `11*(11*11*n+19)` -/
def P9900113587646556657.Spec : Prop :=
  ∀ n, (P9900113587646556657.a n : ℤ) = A157441 (n + 1)

theorem P9900113587646556657.correct : P9900113587646556657.Spec := by
  intro n
  simp only [A157441, Nat.add_sub_cancel]

end A157441

/-!
# A157442: a(n) = 14641*n^2 - 24684*n + 10405.

The programs for A157442, the canonical program `A157442.P1859832919989261530` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157442 has offset 1).

The definition of A157442 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157442.P1859832919989261530

`A017485(11*(n+1)-10)²+1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157442

/-- `A017485(11*(n+1)-10)²+1` -/
def P1859832919989261530.Spec : Prop :=
  ∀ n, P1859832919989261530.a n = A157442 (n + 1)

theorem P1859832919989261530.correct : P1859832919989261530.Spec := by
  intro n
  simp only [A157442, Nat.add_sub_cancel]

end A157442

/-! ## A157442.P16979124603582513288

`(11*11*n+19)²+1`
-/

namespace A157442.P16979124603582513288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (11 * (11 * n) + 19) ^ 2 + 1

end

end A157442.P16979124603582513288

namespace A157442

/-- `(11*11*n+19)²+1` -/
def P16979124603582513288.Spec : Prop :=
  ∀ n, (P16979124603582513288.a n : ℤ) = A157442 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16979124603582513288.correct : P16979124603582513288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157442] [A157442.P16979124603582513288.a, A157442.P1859832919989261530.a] [A017485, A017485.P4370091181196038588.a]

end A157442

/-! ## A157442.P7743196369339573943

`round(sqrt(A157440(n+1))*A157441(n+1))`
-/

namespace A157442.P7743196369339573943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157440 (n + 1) : ℝ) * (A157441 (n + 1) : ℝ))

end

end A157442.P7743196369339573943

namespace A157442

/-- `round(sqrt(A157440(n+1))*A157441(n+1))` -/
def P7743196369339573943.Spec : Prop :=
  ∀ n, P7743196369339573943.a n = A157442 (n + 1)

end A157442

/-! ## A157442.P2895019677789703890

`A002522(11*11*n+19)`
-/

namespace A157442.P2895019677789703890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (11 * (11 * n) + 19)

end

end A157442.P2895019677789703890

namespace A157442

/-- `A002522(11*11*n+19)` -/
def P2895019677789703890.Spec : Prop :=
  ∀ n, P2895019677789703890.a n = A157442 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2895019677789703890.correct : P2895019677789703890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157442] [A157442.P2895019677789703890.a, A157442.P1859832919989261530.a] [A002522, A002522.P3778392011853271743.a, A017485, A017485.P4370091181196038588.a]

end A157442

/-! ## A157442.P14641593214156567582

`A158130(A157440(n+1))`
-/

namespace A157442.P14641593214156567582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158130 (A157440 (n + 1)).toNat

end

end A157442.P14641593214156567582

namespace A157442

/-- `A158130(A157440(n+1))` -/
def P14641593214156567582.Spec : Prop :=
  ∀ n, P14641593214156567582.a n = A157442 (n + 1)

end A157442

/-!
# A157443: a(n) = 121*n^2 - 38*n + 3.

The programs for A157443, the canonical program `A157443.P12278938652975466488` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157443 has offset 1).

The definition of A157443 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `121*(n+1)²-38*(n+1)+3` (program `A157443.P12278938652975466488`, by `A157443.P12278938652975466488.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157443.P17016743448813376086

`ogf((86+153x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A157443.P17016743448813376086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [86, 153, 3] [1, -3, 3, -1] n

end

end A157443.P17016743448813376086

namespace A157443

/-- `ogf((86+153x+3x^2)/(1-3x+3x^2-x^3))` -/
def P17016743448813376086.Spec : Prop :=
  ∀ n, P17016743448813376086.a n = A157443 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17016743448813376086.correct : P17016743448813376086.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157443, Nat.add_sub_cancel, A157443.P17016743448813376086.a, A157443.P12278938652975466488.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157443

/-! ## A157443.P12278938652975466488

`121*(n+1)²-38*(n+1)+3`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157443

/-- `121*(n+1)²-38*(n+1)+3` -/
def P12278938652975466488.Spec : Prop :=
  ∀ n, P12278938652975466488.a n = A157443 (n + 1)

theorem P12278938652975466488.correct : P12278938652975466488.Spec := by
  intro n
  simp only [A157443, Nat.add_sub_cancel]

end A157443

/-! ## A157443.P1530116859315508855

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=86, a(1)=411, a(2)=978`
-/

namespace A157443.P1530116859315508855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [86, 411, 978] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157443.P1530116859315508855

namespace A157443

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P1530116859315508855.Spec : Prop :=
  ∀ n, P1530116859315508855.a n = A157443 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P1530116859315508855.correct : P1530116859315508855.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157443, Nat.add_sub_cancel, A157443.P1530116859315508855.a, A157443.P12278938652975466488.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157443, Nat.add_sub_cancel, A157443.P1530116859315508855.a, A157443.P12278938652975466488.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157443

/-! ## A157443.P14024304058496682418

`(A084849(A017497(n))+n)/2`
-/

namespace A157443.P14024304058496682418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084849 (A017497 n).toNat + (n : ℤ) : ℚ) / 2

end

end A157443.P14024304058496682418

namespace A157443

/-- `(A084849(A017497(n))+n)/2` -/
def P14024304058496682418.Spec : Prop :=
  ∀ n, P14024304058496682418.a n = (A157443 (n + 1) : ℚ)

end A157443

/-!
# A157444: a(n) = 1331*n - 209.

The programs for A157444, the canonical program `A157444.P3765960402501703196` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157444 has offset 1).

The definition of A157444 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157444.P3765960402501703196

`11*(A158130(n+1)-18)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157444

/-- `11*(A158130(n+1)-18)` -/
def P3765960402501703196.Spec : Prop :=
  ∀ n, P3765960402501703196.a n = A157444 (n + 1)

theorem P3765960402501703196.correct : P3765960402501703196.Spec := by
  intro n
  simp only [A157444, Nat.add_sub_cancel]

end A157444

/-!
# A157445: a(n) = 14641*n^2 - 4598*n + 362.

The programs for A157445, the canonical program `A157445.P4640667069781430741` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157445 has offset 1).

The definition of A157445 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157445.P4640667069781430741

`(A158130(1+n)-18)²+1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157445

/-- `(A158130(1+n)-18)²+1` -/
def P4640667069781430741.Spec : Prop :=
  ∀ n, P4640667069781430741.a n = A157445 (n + 1)

theorem P4640667069781430741.correct : P4640667069781430741.Spec := by
  intro n
  simp only [A157445, Nat.add_sub_cancel]

end A157445

/-! ## A157445.P662376980006878166

`(20*A016969(n)+2+n)²+1`
-/

namespace A157445.P662376980006878166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (20 * A016969 n + 2 + (n : ℤ)) ^ 2 + 1

end

end A157445.P662376980006878166

namespace A157445

/-- `(20*A016969(n)+2+n)²+1` -/
def P662376980006878166.Spec : Prop :=
  ∀ n, P662376980006878166.a n = A157445 (n + 1)

end A157445

/-! ## A157445.P4530444001587248500

`round(sqrt(A157443(n+1))*A157444(n+1))`
-/

namespace A157445.P4530444001587248500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A157443 (n + 1) : ℝ) * (A157444 (n + 1) : ℝ))

end

end A157445.P4530444001587248500

namespace A157445

/-- `round(sqrt(A157443(n+1))*A157444(n+1))` -/
def P4530444001587248500.Spec : Prop :=
  ∀ n, P4530444001587248500.a n = A157445 (n + 1)

end A157445

/-! ## A157445.P12298837089414097956

`A017425(A017497(n))²+1`
-/

namespace A157445.P12298837089414097956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017425 (A017497 n).toNat ^ 2 + 1

end

end A157445.P12298837089414097956

namespace A157445

/-- `A017425(A017497(n))²+1` -/
def P12298837089414097956.Spec : Prop :=
  ∀ n, P12298837089414097956.a n = A157445 (n + 1)

end A157445

/-! ## A157445.P11005160542860794028

`A017425(A017425(n)+6)²+1`
-/

namespace A157445.P11005160542860794028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017425 (A017425 n + 6).toNat ^ 2 + 1

end

end A157445.P11005160542860794028

namespace A157445

/-- `A017425(A017425(n)+6)²+1` -/
def P11005160542860794028.Spec : Prop :=
  ∀ n, P11005160542860794028.a n = A157445 (n + 1)

end A157445

/-! ## A157445.P3367768664369992229

`A158130(A016969(n))+A017390(A017497(n))`
-/

namespace A157445.P3367768664369992229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158130 (A016969 n).toNat + A017390 (A017497 n).toNat

end

end A157445.P3367768664369992229

namespace A157445

/-- `A158130(A016969(n))+A017390(A017497(n))` -/
def P3367768664369992229.Spec : Prop :=
  ∀ n, P3367768664369992229.a n = A157445 (n + 1)

end A157445

/-!
# A157446: a(n) = 16*n^2 - n.

The programs for A157446, the canonical program `A157446.P6226797554834386845` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157446 has offset 1).

The definition of A157446 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `16*(n+1)²-(n+1)` (program `A157446.P6226797554834386845`, by `A157446.P6226797554834386845.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157446.P9251080058633305008

`ogf((15+17x)/(1-3x+3x^2-x^3))`
-/

namespace A157446.P9251080058633305008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [15, 17] [1, -3, 3, -1] n

end

end A157446.P9251080058633305008

namespace A157446

/-- `ogf((15+17x)/(1-3x+3x^2-x^3))` -/
def P9251080058633305008.Spec : Prop :=
  ∀ n, P9251080058633305008.a n = A157446 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9251080058633305008.correct : P9251080058633305008.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157446, Nat.add_sub_cancel, A157446.P9251080058633305008.a, A157446.P6226797554834386845.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157446

/-! ## A157446.P6226797554834386845

`16*(n+1)²-(n+1)`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157446

/-- `16*(n+1)²-(n+1)` -/
def P6226797554834386845.Spec : Prop :=
  ∀ n, P6226797554834386845.a n = A157446 (n + 1)

theorem P6226797554834386845.correct : P6226797554834386845.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel]

end A157446

/-! ## A157446.P15512618227182812450

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=15, a(1)=62, a(2)=141`
-/

namespace A157446.P15512618227182812450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [15, 62, 141] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157446.P15512618227182812450

namespace A157446

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15512618227182812450.Spec : Prop :=
  ∀ n, P15512618227182812450.a n = A157446 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15512618227182812450.correct : P15512618227182812450.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157446, Nat.add_sub_cancel, A157446.P15512618227182812450.a, A157446.P6226797554834386845.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157446, Nat.add_sub_cancel, A157446.P15512618227182812450.a, A157446.P6226797554834386845.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157446

/-! ## A157446.P15283010867782357843

`∑[or(15, 32*n)]`
-/

namespace A157446.P15283010867782357843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 15 (32 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157446.P15283010867782357843

namespace A157446

/-- `∑[or(15, 32*n)]` -/
def P15283010867782357843.Spec : Prop :=
  ∀ n, (P15283010867782357843.a n : ℤ) = A157446 (n + 1)

end A157446

/-! ## A157446.P5536170624948999349

`∑[xor(15, 32*n)]`
-/

namespace A157446.P5536170624948999349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 15 (32 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157446.P5536170624948999349

namespace A157446

/-- `∑[xor(15, 32*n)]` -/
def P5536170624948999349.Spec : Prop :=
  ∀ n, (P5536170624948999349.a n : ℤ) = A157446 (n + 1)

end A157446

/-! ## A157446.P7612292511046574899

`∑[32+a(n-1)]` with `a(0)=15`
-/

namespace A157446.P7612292511046574899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [15] fun n f1 =>
  32 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157446.P7612292511046574899

namespace A157446

/-- `∑[32+a(n-1)]` -/
def P7612292511046574899.Spec : Prop :=
  ∀ n, (P7612292511046574899.a n : ℤ) = A157446 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7612292511046574899.correct : P7612292511046574899.Spec := by
  sequence_tactic Tactics.keepers_merged [A157446] [A157446.P7612292511046574899.f1, A157446.P7612292511046574899.a, A157446.P6226797554834386845.a] []

end A157446

/-! ## A157446.P6799075573785675465

`lcm(n+1, 16*n+15)`
-/

namespace A157446.P6799075573785675465
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (16 * n + 15)

end

end A157446.P6799075573785675465

namespace A157446

/-- `lcm(n+1, 16*n+15)` -/
def P6799075573785675465.Spec : Prop :=
  ∀ n, (P6799075573785675465.a n : ℤ) = A157446 (n + 1)

end A157446

/-! ## A157446.P15700895429197770679

`(16*n+15)*C(n+1, n)`
-/

namespace A157446.P15700895429197770679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (16 * n + 15) * Nat.choose (n + 1) n

end

end A157446.P15700895429197770679

namespace A157446

/-- `(16*n+15)*C(n+1, n)` -/
def P15700895429197770679.Spec : Prop :=
  ∀ n, (P15700895429197770679.a n : ℤ) = A157446 (n + 1)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P15700895429197770679.correct : P15700895429197770679.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel, A157446.P15700895429197770679.a, A157446.P6226797554834386845.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A157446

/-! ## A157446.P8541588895598503326

`record[(4*(1-n))²-abs(1-n)]`
-/

namespace A157446.P8541588895598503326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (1 - (n : ℤ))) ^ 2 - |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157446.P8541588895598503326

namespace A157446

/-- `record[(4*(1-n))²-abs(1-n)]` -/
def P8541588895598503326.Spec : Prop :=
  ∀ n, P8541588895598503326.a n = A157446 (n + 1)

end A157446

/-! ## A157446.P7740632078323236101

`(n+1)*or(7, 4*(4*n+2))`
-/

namespace A157446.P7740632078323236101
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.lor 7 (4 * (4 * n + 2))

end

end A157446.P7740632078323236101

namespace A157446

/-- `(n+1)*or(7, 4*(4*n+2))` -/
def P7740632078323236101.Spec : Prop :=
  ∀ n, (P7740632078323236101.a n : ℤ) = A157446 (n + 1)

end A157446

/-! ## A157446.P12100277941653279992

`(n+1)*xor(7, 4*(4*n+2))`
-/

namespace A157446.P12100277941653279992
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.xor 7 (4 * (4 * n + 2))

end

end A157446.P12100277941653279992

namespace A157446

/-- `(n+1)*xor(7, 4*(4*n+2))` -/
def P12100277941653279992.Spec : Prop :=
  ∀ n, (P12100277941653279992.a n : ℤ) = A157446 (n + 1)

end A157446

/-! ## A157446.P4672093804228863095

`(n+1)*A125169(n)`
-/

namespace A157446.P4672093804228863095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A125169 n

end

end A157446.P4672093804228863095

namespace A157446

/-- `(n+1)*A125169(n)` -/
def P4672093804228863095.Spec : Prop :=
  ∀ n, P4672093804228863095.a n = A157446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4672093804228863095.correct : P4672093804228863095.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel, A157446.P4672093804228863095.a, A157446.P6226797554834386845.a, A125169, A125169.P15085034264192254056.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157446

/-! ## A157446.P15213486251618895915

`(n+1)*Δ[A194268(n)]`
-/

namespace A157446.P15213486251618895915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A157446.P15213486251618895915

namespace A157446

/-- `(n+1)*Δ[A194268(n)]` -/
def P15213486251618895915.Spec : Prop :=
  ∀ n, P15213486251618895915.a n = A157446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15213486251618895915.correct : P15213486251618895915.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel, A157446.P15213486251618895915.f1, A157446.P15213486251618895915.a, A157446.P6226797554834386845.a, A194268, A194268.P13709870917259288745.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157446

/-! ## A157446.P12818820308435598262

`(n+1)*(A082285(n)+2)`
-/

namespace A157446.P12818820308435598262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A082285 n + 2)

end

end A157446.P12818820308435598262

namespace A157446

/-- `(n+1)*(A082285(n)+2)` -/
def P12818820308435598262.Spec : Prop :=
  ∀ n, P12818820308435598262.a n = A157446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12818820308435598262.correct : P12818820308435598262.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel, A157446.P12818820308435598262.a, A157446.P6226797554834386845.a, A082285, A082285.P16772271562907915058.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157446

/-! ## A157446.P183136023357604978

`(n+1)*(A098502(n+1)+3)`
-/

namespace A157446.P183136023357604978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A098502 (n + 1) + 3)

end

end A157446.P183136023357604978

namespace A157446

/-- `(n+1)*(A098502(n+1)+3)` -/
def P183136023357604978.Spec : Prop :=
  ∀ n, P183136023357604978.a n = A157446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P183136023357604978.correct : P183136023357604978.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel, A157446.P183136023357604978.a, A157446.P6226797554834386845.a, A098502, A098502.P2263672566962012192.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157446

/-! ## A157446.P7148162765211414186

`(n+1)*(A257645(n)+n+1)`
-/

namespace A157446.P7148162765211414186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A257645 n + (n + 1 : ℤ))

end

end A157446.P7148162765211414186

namespace A157446

/-- `(n+1)*(A257645(n)+n+1)` -/
def P7148162765211414186.Spec : Prop :=
  ∀ n, P7148162765211414186.a n = A157446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7148162765211414186.correct : P7148162765211414186.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel, A157446.P7148162765211414186.a, A157446.P6226797554834386845.a, A257645, A257645.P14432218990266036054.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157446

/-! ## A157446.P10567177840501806317

`(n+1)*(A361692(n+1)-(n+1))`
-/

namespace A157446.P10567177840501806317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A361692 (n + 1) - (n + 1 : ℤ))

end

end A157446.P10567177840501806317

namespace A157446

/-- `(n+1)*(A361692(n+1)-(n+1))` -/
def P10567177840501806317.Spec : Prop :=
  ∀ n, P10567177840501806317.a n = A157446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10567177840501806317.correct : P10567177840501806317.Spec := by
  intro n
  simp only [A157446, Nat.add_sub_cancel, A157446.P10567177840501806317.a, A157446.P6226797554834386845.a, A361692, A361692.P1603049286899998838.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157446

/-! ## A157446.P15439894566612071

`A157953(n+1)%A165798(n+1)`
-/

namespace A157446.P15439894566612071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157953 (n + 1)) (A165798 (n + 1))

end

end A157446.P15439894566612071

namespace A157446

/-- `A157953(n+1)%A165798(n+1)` -/
def P15439894566612071.Spec : Prop :=
  ∀ n, P15439894566612071.a n = A157446 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15439894566612071.correct : P15439894566612071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157446] [A157446.P15439894566612071.a, A157446.P6226797554834386845.a] [A157953, A157953.P53253869954381866.a, A165798, A165798.P7018146217322468176.a]

end A157446

/-! ## A157446.P10125465196534042474

`A165798(n+1)%A173141(n+1)`
-/

namespace A157446.P10125465196534042474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A165798 (n + 1)) (A173141 (n + 1))

end

end A157446.P10125465196534042474

namespace A157446

/-- `A165798(n+1)%A173141(n+1)` -/
def P10125465196534042474.Spec : Prop :=
  ∀ n, P10125465196534042474.a n = A157446 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10125465196534042474.correct : P10125465196534042474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157446] [A157446.P10125465196534042474.a, A157446.P6226797554834386845.a] [A165798, A165798.P7018146217322468176.a, A173141, A173141.P7971151032588999872.a]

end A157446

/-! ## A157446.P7726530391542971484

`A157659(n+1)%A210645(n+1)`
-/

namespace A157446.P7726530391542971484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157659 (n + 1)) (A210645 (n + 1))

end

end A157446.P7726530391542971484

namespace A157446

/-- `A157659(n+1)%A210645(n+1)` -/
def P7726530391542971484.Spec : Prop :=
  ∀ n, P7726530391542971484.a n = A157446 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7726530391542971484.correct : P7726530391542971484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157446] [A157446.P7726530391542971484.a, A157446.P6226797554834386845.a] [A157659, A157659.P9951143036320821416.a, A210645, A210645.P11962332448011689548.a]

end A157446

/-!
# A157447: a(n) = 512*n - 16.

The programs for A157447, the canonical program `A157447.P10078489666081575486` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157447 has offset 1).

The definition of A157447 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `512*(n+1)-16` (program `A157447.P10078489666081575486`, by `A157447.P10078489666081575486.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157447.P10078489666081575486

`512*(n+1)-16`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157447

/-- `512*(n+1)-16` -/
def P10078489666081575486.Spec : Prop :=
  ∀ n, P10078489666081575486.a n = A157447 (n + 1)

theorem P10078489666081575486.correct : P10078489666081575486.Spec := by
  intro n
  simp only [A157447, Nat.add_sub_cancel]

end A157447

/-!
# A157448: a(n) = 2048*n^2 - 128*n + 1.

The programs for A157448, the canonical program `A157448.P10982465410716432833` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157448 has offset 1).

The definition of A157448 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157448.P5229926463884237816

`16*C(16*(n+1), 2)+1`
-/

namespace A157448.P5229926463884237816
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * Nat.choose (16 * (n + 1)) 2 + 1

end

end A157448.P5229926463884237816

namespace A157448

/-- `16*C(16*(n+1), 2)+1` -/
def P5229926463884237816.Spec : Prop :=
  ∀ n, (P5229926463884237816.a n : ℤ) = A157448 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5229926463884237816.correct : P5229926463884237816.Spec := by
  intro n
  simp only [A157448, Nat.add_sub_cancel, A157448.P5229926463884237816.a, A157448.P10982465410716432833.a, A239128, A239128.P2502981903512126287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A157448

/-! ## A157448.P10982465410716432833

`2*A239128(n+1)²-1`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157448

/-- `2*A239128(n+1)²-1` -/
def P10982465410716432833.Spec : Prop :=
  ∀ n, P10982465410716432833.a n = A157448 (n + 1)

theorem P10982465410716432833.correct : P10982465410716432833.Spec := by
  intro n
  simp only [A157448, Nat.add_sub_cancel]

end A157448

/-! ## A157448.P6605509023958307414

`A275543(A139098(n+2)-A275543(2*n))`
-/

namespace A157448.P6605509023958307414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275543 (A139098 (n + 2) - A275543 (2 * n)).toNat

end

end A157448.P6605509023958307414

namespace A157448

/-- `A275543(A139098(n+2)-A275543(2*n))` -/
def P6605509023958307414.Spec : Prop :=
  ∀ n, P6605509023958307414.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P18125848355968616067

`A157331(4*(1+n))`
-/

namespace A157448.P18125848355968616067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157331 (4 * (1 + n))

end

end A157448.P18125848355968616067

namespace A157448

/-- `A157331(4*(1+n))` -/
def P18125848355968616067.Spec : Prop :=
  ∀ n, P18125848355968616067.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P3599121012046703353

`A017138(A004771(n))/2-1`
-/

namespace A157448.P3599121012046703353
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017138 (A004771 n).toNat : ℚ) / 2 - 1

end

end A157448.P3599121012046703353

namespace A157448

/-- `A017138(A004771(n))/2-1` -/
def P3599121012046703353.Spec : Prop :=
  ∀ n, P3599121012046703353.a n = (A157448 (n + 1) : ℚ)

end A157448

/-! ## A157448.P5151448222164186880

`A081593(8*(n+1))`
-/

namespace A157448.P5151448222164186880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081593 (8 * (n + 1))

end

end A157448.P5151448222164186880

namespace A157448

/-- `A081593(8*(n+1))` -/
def P5151448222164186880.Spec : Prop :=
  ∀ n, P5151448222164186880.a n = A157448 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5151448222164186880.correct : P5151448222164186880.Spec := by
  intro n
  simp only [A157448, Nat.add_sub_cancel, A157448.P5151448222164186880.a, A157448.P10982465410716432833.a, A081593, A081593.P2694235575521233725.a, A239128, A239128.P2502981903512126287.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157448

/-! ## A157448.P14996060638052532968

`A069129(8*2*(n+1))`
-/

namespace A157448.P14996060638052532968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (8 * (2 * (n + 1)))

end

end A157448.P14996060638052532968

namespace A157448

/-- `A069129(8*2*(n+1))` -/
def P14996060638052532968.Spec : Prop :=
  ∀ n, P14996060638052532968.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P13111005118492420903

`2*A033996(A125169(n))+1`
-/

namespace A157448.P13111005118492420903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A033996 (A125169 n).toNat + 1

end

end A157448.P13111005118492420903

namespace A157448

/-- `2*A033996(A125169(n))+1` -/
def P13111005118492420903.Spec : Prop :=
  ∀ n, P13111005118492420903.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P14513557064051206458

`A077591(Δ[A077591(n+1)])-1`
-/

namespace A157448.P14513557064051206458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077591 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077591 (f1 (n + 1) - f1 n).toNat - 1

end

end A157448.P14513557064051206458

namespace A157448

/-- `A077591(Δ[A077591(n+1)])-1` -/
def P14513557064051206458.Spec : Prop :=
  ∀ n, P14513557064051206458.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P12600287498194039682

`A056220(A239128(n+1))`
-/

namespace A157448.P12600287498194039682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (A239128 (n + 1)).toNat

end

end A157448.P12600287498194039682

namespace A157448

/-- `A056220(A239128(n+1))` -/
def P12600287498194039682.Spec : Prop :=
  ∀ n, P12600287498194039682.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P617895452151225726

`A077221(A047522(A139098(n+1)/(n+1)))`
-/

namespace A157448.P617895452151225726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077221 (A047522 (SequenceMachineLib.roundAway ((A139098 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat).toNat

end

end A157448.P617895452151225726

namespace A157448

/-- `A077221(A047522(A139098(n+1)/(n+1)))` -/
def P617895452151225726.Spec : Prop :=
  ∀ n, P617895452151225726.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P520569657296029077

`A105638(A152691(n+1))`
-/

namespace A157448.P520569657296029077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105638 (A152691 (n + 1)).toNat

end

end A157448.P520569657296029077

namespace A157448

/-- `A105638(A152691(n+1))` -/
def P520569657296029077.Spec : Prop :=
  ∀ n, P520569657296029077.a n = A157448 (n + 1)

end A157448

/-! ## A157448.P17484280920446395956

`A194274(A016813(A004767(A004767(n))))`
-/

namespace A157448.P17484280920446395956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194274 (A016813 (A004767 (A004767 n).toNat).toNat).toNat

end

end A157448.P17484280920446395956

namespace A157448

/-- `A194274(A016813(A004767(A004767(n))))` -/
def P17484280920446395956.Spec : Prop :=
  ∀ n, P17484280920446395956.a n = A157448 (n + 1)

end A157448

/-!
# A157449: Difference between n and the sum of its divisors except 1 and itself.

The programs for A157449, the canonical program `A157449.P13170254361894922479` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157449 has offset 2).

The definition of A157449 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157449.P13170254361894922479

`2*(n+2)+1-A000203(n+2)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157449

/-- `2*(n+2)+1-A000203(n+2)` -/
def P13170254361894922479.Spec : Prop :=
  ∀ n, P13170254361894922479.a n = A157449 (n + 2)

theorem P13170254361894922479.correct : P13170254361894922479.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel]

end A157449

/-! ## A157449.P8094442520443741575

`2*n+5-∑{d}[n+2, #]`
-/

namespace A157449.P8094442520443741575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + (5 - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ))

end

end A157449.P8094442520443741575

namespace A157449

/-- `2*n+5-∑{d}[n+2, #]` -/
def P8094442520443741575.Spec : Prop :=
  ∀ n, P8094442520443741575.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8094442520443741575.correct : P8094442520443741575.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P8094442520443741575.f1, A157449.P8094442520443741575.a, A157449.P13170254361894922479.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P12530548932838914126

`∑[2-Δ[∑{d}[n+1, #]]]+2`
-/

namespace A157449.P12530548932838914126
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A157449.P12530548932838914126

namespace A157449

/-- `∑[2-Δ[∑{d}[n+1, #]]]+2` -/
def P12530548932838914126.Spec : Prop :=
  ∀ n, P12530548932838914126.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P3206611700024727948

`n+5-∑{d}[n+2, #]+n`
-/

namespace A157449.P3206611700024727948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 5 : ℤ) - ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) + (n : ℤ)

end

end A157449.P3206611700024727948

namespace A157449

/-- `n+5-∑{d}[n+2, #]+n` -/
def P3206611700024727948.Spec : Prop :=
  ∀ n, P3206611700024727948.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P3206611700024727948.correct : P3206611700024727948.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P3206611700024727948.f1, A157449.P3206611700024727948.a, A157449.P13170254361894922479.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P8056592262139512831

`1+A033879(2+n)`
-/

namespace A157449.P8056592262139512831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A033879 (2 + n)

end

end A157449.P8056592262139512831

namespace A157449

/-- `1+A033879(2+n)` -/
def P8056592262139512831.Spec : Prop :=
  ∀ n, P8056592262139512831.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P15302755503595144814

`A120444(n+1)+2`
-/

namespace A157449.P15302755503595144814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120444 (n + 1) + 2

end

end A157449.P15302755503595144814

namespace A157449

/-- `A120444(n+1)+2` -/
def P15302755503595144814.Spec : Prop :=
  ∀ n, P15302755503595144814.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15302755503595144814.correct : P15302755503595144814.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P15302755503595144814.a, A157449.P13170254361894922479.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A120444, A120444.P14466474420296758408.a, A005408, A005408.P17437947328870227736.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P7707449097437831786

`∑[1-A053246(n+1)]+1`
-/

namespace A157449.P7707449097437831786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A053246 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A157449.P7707449097437831786

namespace A157449

/-- `∑[1-A053246(n+1)]+1` -/
def P7707449097437831786.Spec : Prop :=
  ∀ n, P7707449097437831786.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P8468255869730684419

`∑[2-A053222(n+1)]+2`
-/

namespace A157449.P8468255869730684419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A053222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A157449.P8468255869730684419

namespace A157449

/-- `∑[2-A053222(n+1)]+2` -/
def P8468255869730684419.Spec : Prop :=
  ∀ n, P8468255869730684419.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P10258632438104870748

`∑[A163553(n+1)-n]+2`
-/

namespace A157449.P10258632438104870748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163553 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A157449.P10258632438104870748

namespace A157449

/-- `∑[A163553(n+1)-n]+2` -/
def P10258632438104870748.Spec : Prop :=
  ∀ n, P10258632438104870748.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P12208804207462225781

`2*n+5-A000203(n+2)`
-/

namespace A157449.P12208804207462225781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) + (5 - A000203 (n + 2))

end

end A157449.P12208804207462225781

namespace A157449

/-- `2*n+5-A000203(n+2)` -/
def P12208804207462225781.Spec : Prop :=
  ∀ n, P12208804207462225781.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_ring`. -/
theorem P12208804207462225781.correct : P12208804207462225781.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P12208804207462225781.a, A157449.P13170254361894922479.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A157449

/-! ## A157449.P15158593532642410739

`∑[2-Δ[A000203(n+1)]]+2`
-/

namespace A157449.P15158593532642410739
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A157449.P15158593532642410739

namespace A157449

/-- `∑[2-Δ[A000203(n+1)]]+2` -/
def P15158593532642410739.Spec : Prop :=
  ∀ n, P15158593532642410739.a n = A157449 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P15158593532642410739.correct : P15158593532642410739.Spec := by
  sequence_tactic Tactics.keepers_merged [A157449] [A157449.P15158593532642410739.f2, A157449.P15158593532642410739.f1, A157449.P15158593532642410739.a, A157449.P13170254361894922479.a] []

end A157449

/-! ## A157449.P13438799348049789857

`5-(A000203(2*n-(n-2))-2*n)`
-/

namespace A157449.P13438799348049789857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - (A000203 ((2 * n : ℤ) - ((n : ℤ) - 2)).toNat - (2 * n : ℤ))

end

end A157449.P13438799348049789857

namespace A157449

/-- `5-(A000203(2*n-(n-2))-2*n)` -/
def P13438799348049789857.Spec : Prop :=
  ∀ n, P13438799348049789857.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P2002615374165430448

`A117966(A295882(n+2))+1`
-/

namespace A157449.P2002615374165430448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (A295882 (n + 2)).toNat + 1

end

end A157449.P2002615374165430448

namespace A157449

/-- `A117966(A295882(n+2))+1` -/
def P2002615374165430448.Spec : Prop :=
  ∀ n, P2002615374165430448.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P3319016164142918055

`A000203(n+2)-A062967(n+2)`
-/

namespace A157449.P3319016164142918055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 2) - A062967 (n + 2)

end

end A157449.P3319016164142918055

namespace A157449

/-- `A000203(n+2)-A062967(n+2)` -/
def P3319016164142918055.Spec : Prop :=
  ∀ n, P3319016164142918055.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P3319016164142918055.correct : P3319016164142918055.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P3319016164142918055.a, A157449.P13170254361894922479.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A062967, A062967.P18374354357009488384.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P4277898172436992015

`A000010(n+2)+1-A051709(n+2)`
-/

namespace A157449.P4277898172436992015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 2) + (1 - A051709 (n + 2))

end

end A157449.P4277898172436992015

namespace A157449

/-- `A000010(n+2)+1-A051709(n+2)` -/
def P4277898172436992015.Spec : Prop :=
  ∀ n, P4277898172436992015.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P4277898172436992015.correct : P4277898172436992015.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P4277898172436992015.a, A157449.P13170254361894922479.a, A000010, A000010.P4673923239450215316.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051709, A051709.P8066883811744733228.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P8760163264587985831

`A000203(n+2)+1-A091818(n+2)`
-/

namespace A157449.P8760163264587985831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 2) + (1 - A091818 (n + 2))

end

end A157449.P8760163264587985831

namespace A157449

/-- `A000203(n+2)+1-A091818(n+2)` -/
def P8760163264587985831.Spec : Prop :=
  ∀ n, P8760163264587985831.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P8760163264587985831.correct : P8760163264587985831.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P8760163264587985831.a, A157449.P13170254361894922479.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A091818, A091818.P1536144604709334989.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P2318626442848699438

`lcm(n+2, A006530(n+2))-A000203(n+2)+n+3`
-/

namespace A157449.P2318626442848699438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n + 2 : ℤ) (A006530 (n + 2)) : ℤ) - A000203 (n + 2) + (n + 3 : ℤ)

end

end A157449.P2318626442848699438

namespace A157449

/-- `lcm(n+2, A006530(n+2))-A000203(n+2)+n+3` -/
def P2318626442848699438.Spec : Prop :=
  ∀ n, P2318626442848699438.a n = A157449 (n + 2)

end A157449

/-! ## A157449.P15691699728873693598

`1-A033880(n+2)`
-/

namespace A157449.P15691699728873693598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A033880 (n + 2)

end

end A157449.P15691699728873693598

namespace A157449

/-- `1-A033880(n+2)` -/
def P15691699728873693598.Spec : Prop :=
  ∀ n, P15691699728873693598.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P15691699728873693598.correct : P15691699728873693598.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P15691699728873693598.a, A157449.P13170254361894922479.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A033880, A033880.P6005875780263802708.a, A001065, A001065.P4097147489331274860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P1776160165354427825

`A235796(n+2)+2`
-/

namespace A157449.P1776160165354427825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235796 (n + 2) + 2

end

end A157449.P1776160165354427825

namespace A157449

/-- `A235796(n+2)+2` -/
def P1776160165354427825.Spec : Prop :=
  ∀ n, P1776160165354427825.a n = A157449 (n + 2)

/-- Found by the tactic `unfold_references`. -/
theorem P1776160165354427825.correct : P1776160165354427825.Spec := by
  intro n
  simp only [A157449, Nat.add_sub_cancel, A157449.P1776160165354427825.a, A157449.P13170254361894922479.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A235796, A235796.P5769590272751401819.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157449

/-! ## A157449.P12759398308226599786

`A281626(n+2)-1`
-/

namespace A157449.P12759398308226599786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281626 (n + 2) - 1

end

end A157449.P12759398308226599786

namespace A157449

/-- `A281626(n+2)-1` -/
def P12759398308226599786.Spec : Prop :=
  ∀ n, P12759398308226599786.a n = A157449 (n + 2)

end A157449

/-!
# A157451: Number generated by regarding the numbers in row n of A139038 as digits of a base n number.

The programs for A157451, there is no canonical definition to state claims against.
-/

/-! ## A157451.P3464441126016445174

`A065033(∑[∑[(n+2)^n]])`
-/

namespace A157451.P3464441126016445174
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A157451.P3464441126016445174

/-!
# A157452: Number generated by regarding the numbers in row n of A003983 as digits of a base n number.

The programs for A157452, there is no canonical definition to state claims against.
-/

/-! ## A157452.P6973262597220180209

`A360746(A337167(n))`
-/

namespace A157452.P6973262597220180209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360746 (A337167 n).toNat

end

end A157452.P6973262597220180209

/-!
# A157453: A general recursion sequence:m=8:Half tent function: f(n,m)== Min[1 + Floor[m/2], 1 + Floor[(n - m)/2]]; Recursion: A(n,k,m)=(m*(n - k) + 1)*A(n - 1, k - 1, m) + (m*k + 1)*A(n - 1, k, m) + m*f(n, k)*A(n - 2, k - 1, m).

The programs for A157453, there is no canonical definition to state claims against.
-/

/-! ## A157453.P16961380342604945960

`A261226(A173006(n))`
-/

namespace A157453.P16961380342604945960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261226 (A173006 n).toNat

end

end A157453.P16961380342604945960

/-! ## A157453.P4662396929888474670

`A291149(A176203(n))`
-/

namespace A157453.P4662396929888474670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291149 (A176203 n).toNat

end

end A157453.P4662396929888474670

/-! ## A157453.P8375477005858174009

`A038568(A015116(n)²)`
-/

namespace A157453.P8375477005858174009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038568 (A015116 n ^ 2).toNat

end

end A157453.P8375477005858174009

/-! ## A157453.P5036873268902031331

`A240729(A143007(n)+2)`
-/

namespace A157453.P5036873268902031331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240729 (A143007 n + 2).toNat

end

end A157453.P5036873268902031331

/-!
# A157454: Triangle read by rows: T(n, m) = min(2*m - 1, 2*(n - m) + 1).

The programs for A157454, the canonical program `A157454.P433853479728180456` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157454 has offset 1).

The definition of A157454 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `min(2*(col(n)+1)-1, 2*(row(n)+1-(col(n)+1))+1)` (program `A157454.P433853479728180456`, by `A157454.P433853479728180456.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157454.P433853479728180456

`min(2*(col(n)+1)-1, 2*(row(n)+1-(col(n)+1))+1)`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157454

/-- `min(2*(col(n)+1)-1, 2*(row(n)+1-(col(n)+1))+1)` -/
def P433853479728180456.Spec : Prop :=
  ∀ n, P433853479728180456.a n = A157454 (n + 1)

theorem P433853479728180456.correct : P433853479728180456.Spec := by
  intro n
  simp only [A157454, Nat.add_sub_cancel]

end A157454

/-! ## A157454.P7226600810378442084

`2*A004197(n)+1`
-/

namespace A157454.P7226600810378442084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004197 n + 1

end

end A157454.P7226600810378442084

namespace A157454

/-- `2*A004197(n)+1` -/
def P7226600810378442084.Spec : Prop :=
  ∀ n, P7226600810378442084.a n = A157454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7226600810378442084.correct : P7226600810378442084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157454] [A157454.P7226600810378442084.a, A157454.P433853479728180456.a] [A004197, A004197.P2905520585302697030.a, A003983, A003983.P7727487912887196060.a]

end A157454

/-! ## A157454.P17668505500422354539

`2*A003983(n+1)-1`
-/

namespace A157454.P17668505500422354539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003983 (n + 1) - 1

end

end A157454.P17668505500422354539

namespace A157454

/-- `2*A003983(n+1)-1` -/
def P17668505500422354539.Spec : Prop :=
  ∀ n, P17668505500422354539.a n = A157454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17668505500422354539.correct : P17668505500422354539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157454] [A157454.P17668505500422354539.a, A157454.P433853479728180456.a] [A003983, A003983.P7727487912887196060.a]

end A157454

/-! ## A157454.P17958483760181188644

`A002024(n+1)-A049581(n)`
-/

namespace A157454.P17958483760181188644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) - A049581 n

end

end A157454.P17958483760181188644

namespace A157454

/-- `A002024(n+1)-A049581(n)` -/
def P17958483760181188644.Spec : Prop :=
  ∀ n, P17958483760181188644.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P10748579296230436347

`A204012(n+1)-A003056(n)`
-/

namespace A157454.P10748579296230436347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204012 (n + 1) - A003056 n

end

end A157454.P10748579296230436347

namespace A157454

/-- `A204012(n+1)-A003056(n)` -/
def P10748579296230436347.Spec : Prop :=
  ∀ n, P10748579296230436347.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P4473115809233903880

`A204028(n+1)-A004197(n)`
-/

namespace A157454.P4473115809233903880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204028 (n + 1) - A004197 n

end

end A157454.P4473115809233903880

namespace A157454

/-- `A204028(n+1)-A004197(n)` -/
def P4473115809233903880.Spec : Prop :=
  ∀ n, P4473115809233903880.a n = A157454 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4473115809233903880.correct : P4473115809233903880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157454] [A157454.P4473115809233903880.a, A157454.P433853479728180456.a] [A004197, A004197.P2905520585302697030.a, A204028, A204028.P4133959895438007890.a, A003983, A003983.P7727487912887196060.a]

end A157454

/-! ## A157454.P328334418280379601

`A102515(n)-A220073(n+1)`
-/

namespace A157454.P328334418280379601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102515 n - A220073 (n + 1)

end

end A157454.P328334418280379601

namespace A157454

/-- `A102515(n)-A220073(n+1)` -/
def P328334418280379601.Spec : Prop :=
  ∀ n, P328334418280379601.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P5401468725832333148

`A111650(n+1)-A204022(n+1)`
-/

namespace A157454.P5401468725832333148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111650 (n + 1) - A204022 (n + 1)

end

end A157454.P5401468725832333148

namespace A157454

/-- `A111650(n+1)-A204022(n+1)` -/
def P5401468725832333148.Spec : Prop :=
  ∀ n, P5401468725832333148.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P1548057590320206070

`A053615(2*(n+1)-1)`
-/

namespace A157454.P1548057590320206070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053615 (2 * (n + 1) - 1)

end

end A157454.P1548057590320206070

namespace A157454

/-- `A053615(2*(n+1)-1)` -/
def P1548057590320206070.Spec : Prop :=
  ∀ n, P1548057590320206070.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P2092805158525786699

`2*min(col(n)+1, row(n)-col(n)+1)-1`
-/

namespace A157454.P2092805158525786699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * min (SequenceMachineLib.triCol n + 1 : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) - 1

end

end A157454.P2092805158525786699

namespace A157454

/-- `2*min(col(n)+1, row(n)-col(n)+1)-1` -/
def P2092805158525786699.Spec : Prop :=
  ∀ n, P2092805158525786699.a n = A157454 (n + 1)

/-- Found by the tactic `unfold_omega`. -/
theorem P2092805158525786699.correct : P2092805158525786699.Spec := by
  intro n
  simp only [A157454, Nat.add_sub_cancel, A157454.P2092805158525786699.a, A157454.P433853479728180456.a, SequenceMachineLib.memo_apply]
  try push_cast
  try omega

end A157454

/-! ## A157454.P693542652783062103

`or(1, A157458(n))`
-/

namespace A157454.P693542652783062103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A157458 n)

end

end A157454.P693542652783062103

namespace A157454

/-- `or(1, A157458(n))` -/
def P693542652783062103.Spec : Prop :=
  ∀ n, P693542652783062103.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P7804231785574309071

`ceil(A115281(n)/2)`
-/

namespace A157454.P7804231785574309071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A115281 n : ℚ) / 2⌉

end

end A157454.P7804231785574309071

namespace A157454

/-- `ceil(A115281(n)/2)` -/
def P7804231785574309071.Spec : Prop :=
  ∀ n, P7804231785574309071.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P9556233714875730826

`val(A152716(n), 2)+1`
-/

namespace A157454.P9556233714875730826
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A152716 n).toNat 2 + 1

end

end A157454.P9556233714875730826

namespace A157454

/-- `val(A152716(n), 2)+1` -/
def P9556233714875730826.Spec : Prop :=
  ∀ n, (P9556233714875730826.a n : ℤ) = A157454 (n + 1)

end A157454

/-! ## A157454.P4251773374651459105

`log2(A144464(n)²)+1`
-/

namespace A157454.P4251773374651459105
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A144464 n ^ 2 : ℝ) + 1

end

end A157454.P4251773374651459105

namespace A157454

/-- `log2(A144464(n)²)+1` -/
def P4251773374651459105.Spec : Prop :=
  ∀ n, P4251773374651459105.a n = (A157454 (n + 1) : ℝ)

end A157454

/-! ## A157454.P2502874457036440411

`log2(A082693(2*n+1))`
-/

namespace A157454.P2502874457036440411
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A082693 (2 * n + 1) : ℝ)

end

end A157454.P2502874457036440411

namespace A157454

/-- `log2(A082693(2*n+1))` -/
def P2502874457036440411.Spec : Prop :=
  ∀ n, P2502874457036440411.a n = (A157454 (n + 1) : ℝ)

end A157454

/-! ## A157454.P7057523601274197882

`or(1, A194959(n+1)-1)`
-/

namespace A157454.P7057523601274197882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A194959 (n + 1) - 1)

end

end A157454.P7057523601274197882

namespace A157454

/-- `or(1, A194959(n+1)-1)` -/
def P7057523601274197882.Spec : Prop :=
  ∀ n, P7057523601274197882.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P18407570873655173235

`2*sqrt(A106314(n+1))-1`
-/

namespace A157454.P18407570873655173235
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * Real.sqrt (A106314 (n + 1) : ℝ) - 1

end

end A157454.P18407570873655173235

namespace A157454

/-- `2*sqrt(A106314(n+1))-1` -/
def P18407570873655173235.Spec : Prop :=
  ∀ n, P18407570873655173235.a n = (A157454 (n + 1) : ℝ)

end A157454

/-! ## A157454.P1463174318999175408

`sqrt(2*A168281(n+1))-1`
-/

namespace A157454.P1463174318999175408
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 * A168281 (n + 1) : ℝ) - 1

end

end A157454.P1463174318999175408

namespace A157454

/-- `sqrt(2*A168281(n+1))-1` -/
def P1463174318999175408.Spec : Prop :=
  ∀ n, P1463174318999175408.a n = (A157454 (n + 1) : ℝ)

end A157454

/-! ## A157454.P11135830343309467743

`A005408(A004197(n))`
-/

namespace A157454.P11135830343309467743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A004197 n).toNat

end

end A157454.P11135830343309467743

namespace A157454

/-- `A005408(A004197(n))` -/
def P11135830343309467743.Spec : Prop :=
  ∀ n, P11135830343309467743.a n = A157454 (n + 1)

end A157454

/-! ## A157454.P7014999838762093878

`A004525(A115281(n))`
-/

namespace A157454.P7014999838762093878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A115281 n).toNat

end

end A157454.P7014999838762093878

namespace A157454

/-- `A004525(A115281(n))` -/
def P7014999838762093878.Spec : Prop :=
  ∀ n, P7014999838762093878.a n = A157454 (n + 1)

end A157454

/-!
# A157455: Number generated by regarding the numbers in row n of A157454 as digits of a base n number.

The programs for A157455, there is no canonical definition to state claims against.
-/

/-! ## A157455.P13605430533226916511

`or(1, A293646(A006116(n)))`
-/

namespace A157455.P13605430533226916511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A293646 (A006116 n).toNat)

end

end A157455.P13605430533226916511

/-!
# A157456: Expansion of x * (1 - x) / (1 - 16*x + x^2).

The programs for A157456, the canonical program `A157456.P2045084562373896250` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157456 has offset 1).

The definition of A157456 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-16x+x^2))` (program `A157456.P2045084562373896250`, by `A157456.P2045084562373896250.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157456.P2045084562373896250

`ogf((1-x)/(1-16x+x^2))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157456

/-- `ogf((1-x)/(1-16x+x^2))` -/
def P2045084562373896250.Spec : Prop :=
  ∀ n, P2045084562373896250.a n = A157456 (n + 1)

theorem P2045084562373896250.correct : P2045084562373896250.Spec := by
  intro n
  simp only [A157456, Nat.add_sub_cancel]

end A157456

/-! ## A157456.P13061809257677112012

`16*a(n-1)-a(n-2)` with `a(0)=1, a(1)=15`
-/

namespace A157456.P13061809257677112012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  16 * a (n - 1) - a (n - 2)

end

end A157456.P13061809257677112012

namespace A157456

/-- `16*a(n-1)-a(n-2)` -/
def P13061809257677112012.Spec : Prop :=
  ∀ n, P13061809257677112012.a n = A157456 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13061809257677112012.correct : P13061809257677112012.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157456, Nat.add_sub_cancel, A157456.P13061809257677112012.a, A157456.P2045084562373896250.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157456

/-! ## A157456.P16476100312793664726

`1/18*(9-sqrt(63))*(1+(8+sqrt(63))^(2*(n+1)-1))/(8+sqrt(63))^n`
-/

namespace A157456.P16476100312793664726
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 18 : ℝ) * (9 - Real.sqrt (63 : ℝ)) * (1 + (8 + Real.sqrt (63 : ℝ)) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ)) / (8 + Real.sqrt (63 : ℝ)) ^ n

end

end A157456.P16476100312793664726

namespace A157456

/-- `1/18*(9-sqrt(63))*(1+(8+sqrt(63))^(2*(n+1)-1))/(8+sqrt(63))^n` -/
def P16476100312793664726.Spec : Prop :=
  ∀ n, P16476100312793664726.a n = (A157456 (n + 1) : ℝ)

end A157456

/-! ## A157456.P11376180150135584239

`A041111(2*n)`
-/

namespace A157456.P11376180150135584239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041111 (2 * n)

end

end A157456.P11376180150135584239

namespace A157456

/-- `A041111(2*n)` -/
def P11376180150135584239.Spec : Prop :=
  ∀ n, P11376180150135584239.a n = A157456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11376180150135584239.correct : P11376180150135584239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157456] [A157456.P11376180150135584239.a, A157456.P2045084562373896250.a] [A041111, A041111.P6815192844580179073.a]

end A157456

/-! ## A157456.P5263995279381791588

`A243469(Δ[n²])`
-/

namespace A157456.P5263995279381791588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243469 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A157456.P5263995279381791588

namespace A157456

/-- `A243469(Δ[n²])` -/
def P5263995279381791588.Spec : Prop :=
  ∀ n, P5263995279381791588.a n = A157456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5263995279381791588.correct : P5263995279381791588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157456] [A157456.P5263995279381791588.f1, A157456.P5263995279381791588.a, A157456.P2045084562373896250.a] [A243469, A243469.P15025580723211482668.a]

end A157456

/-! ## A157456.P14509649287947436417

`A243470(Δ[n²])`
-/

namespace A157456.P14509649287947436417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243470 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A157456.P14509649287947436417

namespace A157456

/-- `A243470(Δ[n²])` -/
def P14509649287947436417.Spec : Prop :=
  ∀ n, P14509649287947436417.a n = A157456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14509649287947436417.correct : P14509649287947436417.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157456] [A157456.P14509649287947436417.f1, A157456.P14509649287947436417.a, A157456.P2045084562373896250.a] [A243470, A243470.P734117941903588768.a]

end A157456

/-! ## A157456.P12222770131274475025

`A090727(n)-a(n-1)` with `a(0)=1`
-/

namespace A157456.P12222770131274475025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A090727 n - a (n - 1)

end

end A157456.P12222770131274475025

namespace A157456

/-- `A090727(n)-a(n-1)` -/
def P12222770131274475025.Spec : Prop :=
  ∀ n, P12222770131274475025.a n = A157456 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12222770131274475025.correct : P12222770131274475025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157456] [A157456.P12222770131274475025.a, A157456.P2045084562373896250.a] [A090727, A090727.P8229929483819381010.a]

end A157456

/-! ## A157456.P14123552906467366243

`record[A041111(n)/(-1)^n]`
-/

namespace A157456.P14123552906467366243
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041111 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157456.P14123552906467366243

namespace A157456

/-- `record[A041111(n)/(-1)^n]` -/
def P14123552906467366243.Spec : Prop :=
  ∀ n, P14123552906467366243.a n = (A157456 (n + 1) : ℚ)

end A157456

/-! ## A157456.P6652369811960045164

`record[log2(gcd(2, n))*A243469(n+1)]`
-/

namespace A157456.P6652369811960045164
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ) * (A243469 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157456.P6652369811960045164

namespace A157456

/-- `record[log2(gcd(2, n))*A243469(n+1)]` -/
def P6652369811960045164.Spec : Prop :=
  ∀ n, P6652369811960045164.a n = (A157456 (n + 1) : ℝ)

end A157456

/-! ## A157456.P2928403775671501742

`record[A041111(A014681(n))]`
-/

namespace A157456.P2928403775671501742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041111 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157456.P2928403775671501742

namespace A157456

/-- `record[A041111(A014681(n))]` -/
def P2928403775671501742.Spec : Prop :=
  ∀ n, P2928403775671501742.a n = A157456 (n + 1)

end A157456

/-!
# A157457: Read n-th row of triangle in A157458 and regard it as the expansion of a number in base n+1.

The programs for A157457, there is no canonical definition to state claims against.
-/

/-! ## A157457.P2659792312501909766

`A289437(xor(3, A016130(n))-n)`
-/

namespace A157457.P2659792312501909766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289437 (Int.xor 3 (A016130 n) - (n : ℤ)).toNat

end

end A157457.P2659792312501909766

/-!
# A157458: Triangle, read by rows, double tent function: T(n,k) = min(1 + 2*k, 1 + 2*(n-k), n).

The programs for A157458, the canonical program `A157458.P16856629470642738053` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157458 has offset 0).

The definition of A157458 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157458.P14295752954173132534

`ceil(sqrt(T(n-1,k)*T(n-1,k-1)))+1` with `a(0)=0`
-/

namespace A157458.P14295752954173132534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌈Real.sqrt (SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n : ℝ)⌉ + 1

end

end A157458.P14295752954173132534

namespace A157458

/-- `ceil(sqrt(T(n-1,k)*T(n-1,k-1)))+1` -/
def P14295752954173132534.Spec : Prop :=
  ∀ n, P14295752954173132534.a n = A157458 n

end A157458

/-! ## A157458.P12437875245683796616

`(1+T(n-2,k-1))%C(row(n), col(n))²+1` with `a(0)=0`
-/

namespace A157458.P12437875245683796616
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (1 + SequenceMachineLib.triUp2Left a n) % Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) ^ 2 + 1

end

end A157458.P12437875245683796616

namespace A157458

/-- `(1+T(n-2,k-1))%C(row(n), col(n))²+1` -/
def P12437875245683796616.Spec : Prop :=
  ∀ n, (P12437875245683796616.a n : ℤ) = A157458 n

end A157458

/-! ## A157458.P13457674221893382779

`floor(A115281(n)/2)`
-/

namespace A157458.P13457674221893382779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A115281 n : ℚ) / 2⌋

end

end A157458.P13457674221893382779

namespace A157458

/-- `floor(A115281(n)/2)` -/
def P13457674221893382779.Spec : Prop :=
  ∀ n, P13457674221893382779.a n = A157458 n

end A157458

/-! ## A157458.P8475115042843222582

`A004525(T(n-1,k)+T(n-1,k-1)+2)` with `a(0)=0, a(1)=1`
-/

namespace A157458.P8475115042843222582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A004525 (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + 2).toNat

end

end A157458.P8475115042843222582

namespace A157458

/-- `A004525(T(n-1,k)+T(n-1,k-1)+2)` -/
def P8475115042843222582.Spec : Prop :=
  ∀ n, P8475115042843222582.a n = A157458 n

end A157458

/-! ## A157458.P14843657064820399710

`A004524(T(n-1,k-1)+T(n-1,k)+1)+1` with `a(0)=0`
-/

namespace A157458.P14843657064820399710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A004524 (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + 1).toNat + 1

end

end A157458.P14843657064820399710

namespace A157458

/-- `A004524(T(n-1,k-1)+T(n-1,k)+1)+1` -/
def P14843657064820399710.Spec : Prop :=
  ∀ n, P14843657064820399710.a n = A157458 n

end A157458

/-! ## A157458.P14807080981895624338

`T(n-2,k-1)+2-char[∑[n]]-A023531(n)` with `a(0)=0`
-/

namespace A157458.P14807080981895624338
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.triUp2Left a n + (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) - A023531 n

end

end A157458.P14807080981895624338

namespace A157458

/-- `T(n-2,k-1)+2-char[∑[n]]-A023531(n)` -/
def P14807080981895624338.Spec : Prop :=
  ∀ n, P14807080981895624338.a n = A157458 n

end A157458

/-! ## A157458.P6538139509356682660

`A004526(A115281(n))`
-/

namespace A157458.P6538139509356682660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A115281 n).toNat

end

end A157458.P6538139509356682660

namespace A157458

/-- `A004526(A115281(n))` -/
def P6538139509356682660.Spec : Prop :=
  ∀ n, P6538139509356682660.a n = A157458 n

end A157458

/-! ## A157458.P11146094237169331288

`A289133(A115282(n))`
-/

namespace A157458.P11146094237169331288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289133 (A115282 n).toNat

end

end A157458.P11146094237169331288

namespace A157458

/-- `A289133(A115282(n))` -/
def P11146094237169331288.Spec : Prop :=
  ∀ n, P11146094237169331288.a n = A157458 n

end A157458

/-! ## A157458.P5946062456329960398

`A002265(2*A115281(n))`
-/

namespace A157458.P5946062456329960398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * A115281 n).toNat

end

end A157458.P5946062456329960398

namespace A157458

/-- `A002265(2*A115281(n))` -/
def P5946062456329960398.Spec : Prop :=
  ∀ n, P5946062456329960398.a n = A157458 n

end A157458

/-! ## A157458.P11537343277259605572

`A008621(2*A115281(n))-1`
-/

namespace A157458.P11537343277259605572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (2 * A115281 n).toNat - 1

end

end A157458.P11537343277259605572

namespace A157458

/-- `A008621(2*A115281(n))-1` -/
def P11537343277259605572.Spec : Prop :=
  ∀ n, P11537343277259605572.a n = A157458 n

end A157458

/-! ## A157458.P16856629470642738053

`A157454(n+1)-A003982(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A157458

/-- `A157454(n+1)-A003982(n)` -/
def P16856629470642738053.Spec : Prop :=
  ∀ n, P16856629470642738053.a n = A157458 n

theorem P16856629470642738053.correct : P16856629470642738053.Spec := by
  intro n
  simp only [A157458]

end A157458

/-! ## A157458.P2363083949177747833

`A115281(n)-A157454(n+1)`
-/

namespace A157458.P2363083949177747833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115281 n - A157454 (n + 1)

end

end A157458.P2363083949177747833

namespace A157458

/-- `A115281(n)-A157454(n+1)` -/
def P2363083949177747833.Spec : Prop :=
  ∀ n, P2363083949177747833.a n = A157458 n

end A157458

/-! ## A157458.P10127718218825778876

`A194959(n+1)-A101688(n)`
-/

namespace A157458.P10127718218825778876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194959 (n + 1) - A101688 n

end

end A157458.P10127718218825778876

namespace A157458

/-- `A194959(n+1)-A101688(n)` -/
def P10127718218825778876.Spec : Prop :=
  ∀ n, P10127718218825778876.a n = A157458 n

/-- Found by the tactic `unfold_references`. -/
theorem P10127718218825778876.correct : P10127718218825778876.Spec := by
  intro n
  simp only [A157458, Nat.add_sub_cancel, A157458.P10127718218825778876.a, A157458.P16856629470642738053.a, A003982, A003982.P6136202056268562101.a, A101688, A101688.P16852833126151798959.a, A157454, A157454.P433853479728180456.a, A194959, A194959.P7468883608781216461.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A157458

/-! ## A157458.P373234222042104529

`A101776(n)-A220073(n+1)`
-/

namespace A157458.P373234222042104529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101776 n - A220073 (n + 1)

end

end A157458.P373234222042104529

namespace A157458

/-- `A101776(n)-A220073(n+1)` -/
def P373234222042104529.Spec : Prop :=
  ∀ n, P373234222042104529.a n = A157458 n

end A157458

/-! ## A157458.P9010753204921649381

`(A115281(n)-A003982(n))/2`
-/

namespace A157458.P9010753204921649381
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115281 n - A003982 n : ℚ) / 2

end

end A157458.P9010753204921649381

namespace A157458

/-- `(A115281(n)-A003982(n))/2` -/
def P9010753204921649381.Spec : Prop :=
  ∀ n, P9010753204921649381.a n = (A157458 n : ℚ)

end A157458

/-! ## A157458.P9162009891345133007

`A157454(n+1)-char[A046092(n)]`
-/

namespace A157458.P9162009891345133007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157454 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A157458.P9162009891345133007

namespace A157458

/-- `A157454(n+1)-char[A046092(n)]` -/
def P9162009891345133007.Spec : Prop :=
  ∀ n, P9162009891345133007.a n = A157458 n

end A157458

/-! ## A157458.P12908774224819349397

`A115281(n)-A004273(A004197(n)+1)`
-/

namespace A157458.P12908774224819349397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115281 n - A004273 (A004197 n + 1).toNat

end

end A157458.P12908774224819349397

namespace A157458

/-- `A115281(n)-A004273(A004197(n)+1)` -/
def P12908774224819349397.Spec : Prop :=
  ∀ n, P12908774224819349397.a n = A157458 n

end A157458

/-! ## A157458.P2529490248803688298

`A157454(n+1)-A000007(A204016(n+1))`
-/

namespace A157458.P2529490248803688298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157454 (n + 1) - A000007 (A204016 (n + 1)).toNat

end

end A157458.P2529490248803688298

namespace A157458

/-- `A157454(n+1)-A000007(A204016(n+1))` -/
def P2529490248803688298.Spec : Prop :=
  ∀ n, P2529490248803688298.a n = A157458 n

end A157458

/-! ## A157458.P1885325089761654577

`A053616(n+1)+A053616(n)`
-/

namespace A157458.P1885325089761654577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053616 (n + 1) + A053616 n

end

end A157458.P1885325089761654577

namespace A157458

/-- `A053616(n+1)+A053616(n)` -/
def P1885325089761654577.Spec : Prop :=
  ∀ n, P1885325089761654577.a n = A157458 n

end A157458

/-! ## A157458.P3490366977727890100

`A210535(n+1)-A077605(n+1)`
-/

namespace A157458.P3490366977727890100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210535 (n + 1) - A077605 (n + 1)

end

end A157458.P3490366977727890100

namespace A157458

/-- `A210535(n+1)-A077605(n+1)` -/
def P3490366977727890100.Spec : Prop :=
  ∀ n, P3490366977727890100.a n = A157458 n

end A157458

/-!
# A157459: Expansion of 72*x^2 / (1 - 323*x + 323*x^2 - x^3).

The programs for A157459, the canonical program `A157459.P2718267031667698843` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157459 has offset 1).

The definition of A157459 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(72x/(1-323x+323x^2-x^3))` (program `A157459.P2718267031667698843`, by `A157459.P2718267031667698843.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157459.P2718267031667698843

`ogf(72x/(1-323x+323x^2-x^3))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157459

/-- `ogf(72x/(1-323x+323x^2-x^3))` -/
def P2718267031667698843.Spec : Prop :=
  ∀ n, P2718267031667698843.a n = A157459 (n + 1)

theorem P2718267031667698843.correct : P2718267031667698843.Spec := by
  intro n
  simp only [A157459, Nat.add_sub_cancel]

end A157459

/-! ## A157459.P11164572467771712150

`2*A201003(n)`
-/

namespace A157459.P11164572467771712150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A201003 n

end

end A157459.P11164572467771712150

namespace A157459

/-- `2*A201003(n)` -/
def P11164572467771712150.Spec : Prop :=
  ∀ n, P11164572467771712150.a n = A157459 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11164572467771712150.correct : P11164572467771712150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157459] [A157459.P11164572467771712150.a, A157459.P2718267031667698843.a] [A201003, A201003.P15443204175329768226.a]

end A157459

/-! ## A157459.P7303576368937819399

`72*A298271(n)`
-/

namespace A157459.P7303576368937819399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  72 * A298271 n

end

end A157459.P7303576368937819399

namespace A157459

/-- `72*A298271(n)` -/
def P7303576368937819399.Spec : Prop :=
  ∀ n, P7303576368937819399.a n = A157459 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7303576368937819399.correct : P7303576368937819399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157459, Nat.add_sub_cancel, A157459.P7303576368937819399.a, A157459.P2718267031667698843.a, A298271, A298271.P2586412904252829200.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 72] [1, -323, 323, -1] [1] [1, -323, 323, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1] [1, -323, 323, -1] [1] [1, -323, 323, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A157459

/-! ## A157459.P15858170687432629217

`∑[A060645(2*n)]`
-/

namespace A157459.P15858170687432629217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060645 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157459.P15858170687432629217

namespace A157459

/-- `∑[A060645(2*n)]` -/
def P15858170687432629217.Spec : Prop :=
  ∀ n, P15858170687432629217.a n = A157459 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15858170687432629217.correct : P15858170687432629217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157459] [A157459.P15858170687432629217.f1, A157459.P15858170687432629217.a, A157459.P2718267031667698843.a] [A060645, A060645.P4934202469655894999.a]

end A157459

/-! ## A157459.P11853617136710563360

`∑[A001076(4*n)]`
-/

namespace A157459.P11853617136710563360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001076 (4 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157459.P11853617136710563360

namespace A157459

/-- `∑[A001076(4*n)]` -/
def P11853617136710563360.Spec : Prop :=
  ∀ n, P11853617136710563360.a n = A157459 (n + 1)

end A157459

/-!
# A157460: Expansion of 88*x^2 / (1-483*x+483*x^2-x^3).

The programs for A157460, the canonical program `A157460.P14235211315506737354` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157460 has offset 1).

The definition of A157460 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(88x/(1-483x+483x^2-x^3))` (program `A157460.P14235211315506737354`, by `A157460.P14235211315506737354.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157460.P14235211315506737354

`ogf(88x/(1-483x+483x^2-x^3))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157460

/-- `ogf(88x/(1-483x+483x^2-x^3))` -/
def P14235211315506737354.Spec : Prop :=
  ∀ n, P14235211315506737354.a n = A157460 (n + 1)

theorem P14235211315506737354.correct : P14235211315506737354.Spec := by
  intro n
  simp only [A157460, Nat.add_sub_cancel]

end A157460

/-! ## A157460.P17617353947364513133

`8/5*A201008(n)`
-/

namespace A157460.P17617353947364513133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 : ℚ) / 5 * (A201008 n : ℚ)

end

end A157460.P17617353947364513133

namespace A157460

/-- `8/5*A201008(n)` -/
def P17617353947364513133.Spec : Prop :=
  ∀ n, P17617353947364513133.a n = (A157460 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17617353947364513133.correct : P17617353947364513133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157460] [A157460.P17617353947364513133.a, A157460.P14235211315506737354.a] [A201008, A201008.P8240038144861656259.a]

end A157460

/-! ## A157460.P12614383723623807226

`floor(A133274(n+1)/9)`
-/

namespace A157460.P12614383723623807226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A133274 (n + 1) : ℚ) / 9⌋

end

end A157460.P12614383723623807226

namespace A157460

/-- `floor(A133274(n+1)/9)` -/
def P12614383723623807226.Spec : Prop :=
  ∀ n, P12614383723623807226.a n = A157460 (n + 1)

end A157460

/-! ## A157460.P4864984050072301706

`floor(A157014(n+1)²/5)`
-/

namespace A157460.P4864984050072301706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A157014 (n + 1) ^ 2 : ℚ) / 5⌋

end

end A157460.P4864984050072301706

namespace A157460

/-- `floor(A157014(n+1)²/5)` -/
def P4864984050072301706.Spec : Prop :=
  ∀ n, P4864984050072301706.a n = A157460 (n + 1)

end A157460

/-! ## A157460.P8300992033374120177

`floor(A133283(n+1)²/6)`
-/

namespace A157460.P8300992033374120177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A133283 (n + 1) ^ 2 : ℚ) / 6⌋

end

end A157460.P8300992033374120177

namespace A157460

/-- `floor(A133283(n+1)²/6)` -/
def P8300992033374120177.Spec : Prop :=
  ∀ n, P8300992033374120177.a n = A157460 (n + 1)

end A157460

/-!
# A157461: Expansion of x*(x+1) / (x^2-26*x+1).

The programs for A157461, the canonical program `A157461.P2308746714508906715` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157461 has offset 1).

The definition of A157461 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-26x+x^2))` (program `A157461.P2308746714508906715`, by `A157461.P2308746714508906715.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157461.P2308746714508906715

`ogf((1+x)/(1-26x+x^2))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157461

/-- `ogf((1+x)/(1-26x+x^2))` -/
def P2308746714508906715.Spec : Prop :=
  ∀ n, P2308746714508906715.a n = A157461 (n + 1)

theorem P2308746714508906715.correct : P2308746714508906715.Spec := by
  intro n
  simp only [A157461, Nat.add_sub_cancel]

end A157461

/-! ## A157461.P15148820883685211993

`26*a(n-1)-a(n-2)` with `a(0)=1, a(1)=27`
-/

namespace A157461.P15148820883685211993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 27] fun n a =>
  26 * a (n - 1) - a (n - 2)

end

end A157461.P15148820883685211993

namespace A157461

/-- `26*a(n-1)-a(n-2)` -/
def P15148820883685211993.Spec : Prop :=
  ∀ n, P15148820883685211993.a n = A157461 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15148820883685211993.correct : P15148820883685211993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157461, Nat.add_sub_cancel, A157461.P15148820883685211993.a, A157461.P2308746714508906715.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157461

/-! ## A157461.P12306925865138323445

`∑[A090247(n)]-1`
-/

namespace A157461.P12306925865138323445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090247 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A157461.P12306925865138323445

namespace A157461

/-- `∑[A090247(n)]-1` -/
def P12306925865138323445.Spec : Prop :=
  ∀ n, P12306925865138323445.a n = A157461 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12306925865138323445.correct : P12306925865138323445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157461] [A157461.P12306925865138323445.f1, A157461.P12306925865138323445.a, A157461.P2308746714508906715.a] [A090247, A090247.P9842007902395926973.a]

end A157461

/-! ## A157461.P495033205851245590

`Δ[A322708(n)/6]`
-/

namespace A157461.P495033205851245590
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A322708 n : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157461.P495033205851245590

namespace A157461

/-- `Δ[A322708(n)/6]` -/
def P495033205851245590.Spec : Prop :=
  ∀ n, P495033205851245590.a n = (A157461 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P495033205851245590.correct : P495033205851245590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157461] [A157461.P495033205851245590.f1, A157461.P495033205851245590.a, A157461.P2308746714508906715.a] [A322708, A322708.P5643082611058019864.a]

end A157461

/-! ## A157461.P8569481276927757107

`A041070(2*n)/6`
-/

namespace A157461.P8569481276927757107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041070 (2 * n) : ℚ) / 6

end

end A157461.P8569481276927757107

namespace A157461

/-- `A041070(2*n)/6` -/
def P8569481276927757107.Spec : Prop :=
  ∀ n, P8569481276927757107.a n = (A157461 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8569481276927757107.correct : P8569481276927757107.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157461] [A157461.P8569481276927757107.a, A157461.P2308746714508906715.a] [A041070, A041070.P8936791455332164385.a]

end A157461

/-! ## A157461.P2647369687839403131

`∑[2*A097308(n)]-1`
-/

namespace A157461.P2647369687839403131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097308 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A157461.P2647369687839403131

namespace A157461

/-- `∑[2*A097308(n)]-1` -/
def P2647369687839403131.Spec : Prop :=
  ∀ n, P2647369687839403131.a n = A157461 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2647369687839403131.correct : P2647369687839403131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157461] [A157461.P2647369687839403131.f1, A157461.P2647369687839403131.a, A157461.P2308746714508906715.a] [A097308, A097308.P16571362007131473664.a]

end A157461

/-! ## A157461.P13450661878830083400

`2*A253457(n+1)-1`
-/

namespace A157461.P13450661878830083400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A253457 (n + 1) - 1

end

end A157461.P13450661878830083400

namespace A157461

/-- `2*A253457(n+1)-1` -/
def P13450661878830083400.Spec : Prop :=
  ∀ n, P13450661878830083400.a n = A157461 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13450661878830083400.correct : P13450661878830083400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157461, Nat.add_sub_cancel, A157461.P13450661878830083400.a, A157461.P2308746714508906715.a, A253457, A253457.P18356821852052065236.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1] [1, -26, 1] [1, -27, 27, -1] [1, -53, 730, -730, 53, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A157461

/-! ## A157461.P9918835230348034851

`A004293(n)-a(n-1)` with `a(0)=1`
-/

namespace A157461.P9918835230348034851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004293 n - a (n - 1)

end

end A157461.P9918835230348034851

namespace A157461

/-- `A004293(n)-a(n-1)` -/
def P9918835230348034851.Spec : Prop :=
  ∀ n, P9918835230348034851.a n = A157461 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9918835230348034851.correct : P9918835230348034851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157461] [A157461.P9918835230348034851.a, A157461.P2308746714508906715.a] [A004293, A004293.P14649247052245700277.a]

end A157461

/-! ## A157461.P16388123597025023492

`∑[A097308(n)*A280193(2*n)]`
-/

namespace A157461.P16388123597025023492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097308 n * A280193 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157461.P16388123597025023492

namespace A157461

/-- `∑[A097308(n)*A280193(2*n)]` -/
def P16388123597025023492.Spec : Prop :=
  ∀ n, P16388123597025023492.a n = A157461 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16388123597025023492.correct : P16388123597025023492.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157461] [A157461.P16388123597025023492.f1, A157461.P16388123597025023492.a, A157461.P2308746714508906715.a] [A097308, A097308.P16571362007131473664.a, A280193, A280193.P18260406305001419357.a]

end A157461

/-!
# A157462: Denominator of Euler(n, 1/30).

The programs for A157462, there is no canonical definition to state claims against.
-/

/-! ## A157462.P1992379722875702239

`30*30*a(n-2)` with `a(0)=1, a(1)=15`
-/

namespace A157462.P1992379722875702239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 15] fun n a =>
  30 * (30 * a (n - 2))

end

end A157462.P1992379722875702239

/-! ## A157462.P945335083685988420

`∏[∏[1/a(n-1)]]` with `a(0)=1, a(1)=15, a(2)=4`
-/

namespace A157462.P945335083685988420
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 15, 4] fun n f2 =>
  1 / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A157462.P945335083685988420

/-! ## A157462.P11196954416056933911

`∏[gcd(60, A126898(n))]`
-/

namespace A157462.P11196954416056933911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 60 (A126898 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A157462.P11196954416056933911

/-! ## A157462.P6866154036925772876

`30^n/A000034(n)`
-/

namespace A157462.P6866154036925772876
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (30 ^ n : ℚ) / (A000034 n : ℚ)

end

end A157462.P6866154036925772876

/-! ## A157462.P8490765005583945607

`a(n-1)*A040873(n)` with `a(0)=1`
-/

namespace A157462.P8490765005583945607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A040873 n

end

end A157462.P8490765005583945607

/-! ## A157462.P17036417656151019191

`30^n/A176895(2*n)`
-/

namespace A157462.P17036417656151019191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (30 ^ n : ℚ) / (A176895 (2 * n) : ℚ)

end

end A157462.P17036417656151019191

/-! ## A157462.P16870108082349191997

`A016116(n)²*A001024(n)`
-/

namespace A157462.P16870108082349191997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n ^ 2 * A001024 n

end

end A157462.P16870108082349191997

/-! ## A157462.P4354599225614352720

`A000302(A004526(n))*A001024(n)`
-/

namespace A157462.P4354599225614352720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (A004526 n).toNat * A001024 n

end

end A157462.P4354599225614352720

/-! ## A157462.P700604735024479189

`A009974(n)/A001511(A019565(n))`
-/

namespace A157462.P700604735024479189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A009974 n : ℚ) / (A001511 (A019565 n).toNat : ℚ)

end

end A157462.P700604735024479189

/-!
# A157465: Numbers seen as squares with at most one missing digit in decimal representation.

The programs for A157465, there is no canonical definition to state claims against.
-/

/-! ## A157465.P4421551337660870661

`fp[A157466(n)]`
-/

namespace A157465.P4421551337660870661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157466 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157465.P4421551337660870661

/-! ## A157465.P7553191650221421384

`lt[0, A157464(n)]`
-/

namespace A157465.P7553191650221421384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157464 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A157465.P7553191650221421384

/-! ## A157465.P4101496470216890847

`eq[1, ceil(A157464(n)/A087475(n))]`
-/

namespace A157465.P4101496470216890847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A087475 n : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157465.P4101496470216890847

/-! ## A157465.P9852320309892674120

`eq[1, ceil(A157464(n)/A157432(n+1))]`
-/

namespace A157465.P9852320309892674120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157432 (n + 1) : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157465.P9852320309892674120

/-! ## A157465.P6434981099770434983

`eq[1, ceil(A157464(n)/A157433(n+1))]`
-/

namespace A157465.P6434981099770434983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157433 (n + 1) : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157465.P6434981099770434983

/-! ## A157465.P10964489948681231220

`eq[1, ceil(A157464(n)/A157434(n+1))]`
-/

namespace A157465.P10964489948681231220
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157434 (n + 1) : ℚ)⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A157465.P10964489948681231220

/-!
# A157466: Numbers of numbers <= n, that are squares when inserting at most one digit in decimal representation (see A157465).

The programs for A157466, there is no canonical definition to state claims against.
-/

/-! ## A157466.P3784032937261002217

`∑[round(atan(A157464(n)))]`
-/

namespace A157466.P3784032937261002217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan (A157464 n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P3784032937261002217

/-! ## A157466.P6354740526876213428

`∑[ceil(A157464(n)/A087475(n))]`
-/

namespace A157466.P6354740526876213428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A087475 n : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P6354740526876213428

/-! ## A157466.P18390579855640834583

`∑[ceil(A157464(n)/A157431(n+1))]`
-/

namespace A157466.P18390579855640834583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157431 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P18390579855640834583

/-! ## A157466.P4348435739638598176

`∑[ceil(A157464(n)/A157432(n+1))]`
-/

namespace A157466.P4348435739638598176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157432 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P4348435739638598176

/-! ## A157466.P11349588679780386512

`∑[ceil(A157464(n)/A157433(n+1))]`
-/

namespace A157466.P11349588679780386512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157433 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P11349588679780386512

/-! ## A157466.P16873873291652969514

`∑[ceil(A157464(n)/A157434(n+1))]`
-/

namespace A157466.P16873873291652969514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157434 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P16873873291652969514

/-! ## A157466.P208099332928899939

`∑[ceil(A157464(n)/A157445(n+1))]`
-/

namespace A157466.P208099332928899939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157445 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P208099332928899939

/-! ## A157466.P4113144077609053061

`∑[char[A157465(n+1)]]`
-/

namespace A157466.P4113144077609053061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157465 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P4113144077609053061

/-! ## A157466.P15107670737744459460

`fp[A157465(n+1)]`
-/

namespace A157466.P15107670737744459460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157465 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157466.P15107670737744459460

/-! ## A157466.P6726087590640002021

`∑[ceil(A157464(n)/A157427(n+1))]`
-/

namespace A157466.P6726087590640002021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A157464 n : ℚ) / (A157427 (n + 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157466.P6726087590640002021

/-!
# A157467: Primes of the form p^2 + 2*p + 2 where p is prime.

The programs for A157467, there is no canonical definition to state claims against.
-/

/-! ## A157467.P1785583222487890488

`(1+A157468(n+1))²+1`
-/

namespace A157467.P1785583222487890488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + A157468 (n + 1)) ^ 2 + 1

end

end A157467.P1785583222487890488

/-! ## A157467.P6453588936172400946

`A000203(A157468(n+1))²+1`
-/

namespace A157467.P6453588936172400946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A157468 (n + 1)).toNat ^ 2 + 1

end

end A157467.P6453588936172400946

/-! ## A157467.P2963599947253131825

`A065018(A157468(1+n))`
-/

namespace A157467.P2963599947253131825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065018 (A157468 (1 + n)).toNat

end

end A157467.P2963599947253131825

/-! ## A157467.P7521697625015391078

`A002522(A157468(1+n)+1)`
-/

namespace A157467.P7521697625015391078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (A157468 (1 + n) + 1).toNat

end

end A157467.P7521697625015391078

/-! ## A157467.P2190399700504077094

`record[A014442(A065091(n+1)+1)]`
-/

namespace A157467.P2190399700504077094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (A065091 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157467.P2190399700504077094

/-! ## A157467.P13354527619005547964

`record[A014442(1+A000040(2+n))]`
-/

namespace A157467.P13354527619005547964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (1 + A000040 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157467.P13354527619005547964

/-! ## A157467.P3045870022771850801

`record[A259036(A000040(n+2)+1)]`
-/

namespace A157467.P3045870022771850801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 (A000040 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157467.P3045870022771850801

/-! ## A157467.P4284690812471767460

`A000290(A157468(n+1)+1)+1`
-/

namespace A157467.P4284690812471767460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A157468 (n + 1) + 1).toNat + 1

end

end A157467.P4284690812471767460

/-! ## A157467.P4318239589650205649

`A083266(2*A157468(n+1))`
-/

namespace A157467.P4318239589650205649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083266 (2 * A157468 (n + 1)).toNat

end

end A157467.P4318239589650205649

/-!
# A157468: Primes of the form sqrt(p-1)-1, where p is a prime.

The programs for A157468, there is no canonical definition to state claims against.
-/

/-! ## A157468.P3910491740420552774

`p?[A359185(n+1)]`
-/

namespace A157468.P3910491740420552774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359185 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P3910491740420552774

/-! ## A157468.P15324212506976008007

`p?[A089593(n+1)]`
-/

namespace A157468.P15324212506976008007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P15324212506976008007

/-! ## A157468.P16702137986347326123

`p?[∑[A214516(n+1)]]`
-/

namespace A157468.P16702137986347326123
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214516 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P16702137986347326123

/-! ## A157468.P17646723818291955458

`p?[A005574(n+1)-1]`
-/

namespace A157468.P17646723818291955458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P17646723818291955458

/-! ## A157468.P7802782334741568284

`p?[A090693(n+1)-2]`
-/

namespace A157468.P7802782334741568284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090693 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P7802782334741568284

/-! ## A157468.P1737562187350636801

`p?[2*A001912(n+1)-1]`
-/

namespace A157468.P1737562187350636801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001912 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P1737562187350636801

/-! ## A157468.P5043767861748715191

`p?[floor(sqrt(A002496(n+1)))-1]`
-/

namespace A157468.P5043767861748715191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A002496 (n + 1)) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P5043767861748715191

/-! ## A157468.P1714517628909793751

`p?[A001912(n+2)+A001912(n+2)-1]`
-/

namespace A157468.P1714517628909793751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001912 (n + 2) + (A001912 (n + 2) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157468.P1714517628909793751

/-! ## A157468.P17483239345322602285

`∩[A045405(n+1), A089593(n+1)]`
-/

namespace A157468.P17483239345322602285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045405 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P17483239345322602285

/-! ## A157468.P9713505986211778339

`∩[A042991(n+1), A089593(n+1)]`
-/

namespace A157468.P9713505986211778339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P9713505986211778339

/-! ## A157468.P5576908844943553050

`∩[A049557(n+1), A089593(n+1)]`
-/

namespace A157468.P5576908844943553050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049557 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P5576908844943553050

/-! ## A157468.P7728471835217055129

`∩[A040179(n+1), A089593(n+1)]`
-/

namespace A157468.P7728471835217055129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P7728471835217055129

/-! ## A157468.P13246454425546838063

`∩[A040161(n+1), A089593(n+1)]`
-/

namespace A157468.P13246454425546838063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P13246454425546838063

/-! ## A157468.P14908095286751388959

`∩[A040970(n+1), A089593(n+1)]`
-/

namespace A157468.P14908095286751388959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P14908095286751388959

/-! ## A157468.P12167311743615595012

`∩[A040972(n+1), A089593(n+1)]`
-/

namespace A157468.P12167311743615595012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P12167311743615595012

/-! ## A157468.P17836401684953180232

`∩[A040986(n+1), A089593(n+1)]`
-/

namespace A157468.P17836401684953180232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P17836401684953180232

/-! ## A157468.P5003161661629622213

`∩[A040990(n+1), A089593(n+1)]`
-/

namespace A157468.P5003161661629622213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040990 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P5003161661629622213

/-! ## A157468.P1759954135686662104

`∩[A040169(n+1), A089593(n+1)]`
-/

namespace A157468.P1759954135686662104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P1759954135686662104

/-! ## A157468.P7938591548522932089

`∩[A040159(n+1), A089593(n+1)]`
-/

namespace A157468.P7938591548522932089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P7938591548522932089

/-! ## A157468.P17458397151522035024

`∩[A040980(n+1), A089593(n+1)]`
-/

namespace A157468.P17458397151522035024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040980 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089593 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157468.P17458397151522035024

/-!
# A157469: Positive numbers y such that y^2 is of the form x^2 + (x+97)^2 with integer x.

The programs for A157469, the canonical program `A157469.P15203427322609379750` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157469 has offset 1).

The definition of A157469 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A157469.P7509900496335402323

`ogf((85+97x+113x^2-113x^3-97x^4-85x^5)/(1-6x^3+x^6))`
-/

namespace A157469.P7509900496335402323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [85, 97, 113, -113, -97, -85] [1, 0, 0, -6, 0, 0, 1] n

end

end A157469.P7509900496335402323

namespace A157469

/-- `ogf((85+97x+113x^2-113x^3-97x^4-85x^5)/(1-6x^3+x^6))` -/
def P7509900496335402323.Spec : Prop :=
  ∀ n, P7509900496335402323.a n = A157469 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7509900496335402323.correct : P7509900496335402323.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A157469, Nat.add_sub_cancel, A157469.P7509900496335402323.a, A157469.P15203427322609379750.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A157469

/-! ## A157469.P15203427322609379750

`6*a(n-3)-a(n-6)` with `a(0)=85, a(1)=97, a(2)=113, a(3)=397, a(4)=485, a(5)=593`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157469

/-- `6*a(n-3)-a(n-6)` -/
def P15203427322609379750.Spec : Prop :=
  ∀ n, P15203427322609379750.a n = A157469 (n + 1)

theorem P15203427322609379750.correct : P15203427322609379750.Spec := by
  intro n
  simp only [A157469, Nat.add_sub_cancel]

end A157469

/-!
# A157473: Primes p such that (p-2)^(1/3) -+ 2 are also primes.

The programs for A157473, there is no canonical definition to state claims against.
-/

/-! ## A157473.P14813536480379333359

`A144953(gcd(A144922(n+1), A144950(3*n+4)))`
-/

namespace A157473.P14813536480379333359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144953 (Int.gcd (A144922 (n + 1)) (A144950 (3 * n + 4)))

end

end A157473.P14813536480379333359

/-!
# A157474: a(n) = 16n^2 + n.

The programs for A157474, the canonical program `A157474.P9009052472332458401` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157474 has offset 1).

The definition of A157474 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `16*(n+1)²+n+1` (program `A157474.P9009052472332458401`, by `A157474.P9009052472332458401.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157474.P9009052472332458401

`16*(n+1)²+n+1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157474

/-- `16*(n+1)²+n+1` -/
def P9009052472332458401.Spec : Prop :=
  ∀ n, (P9009052472332458401.a n : ℤ) = A157474 (n + 1)

theorem P9009052472332458401.correct : P9009052472332458401.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel]

end A157474

/-! ## A157474.P16338280449018444670

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=17, a(1)=66, a(2)=147`
-/

namespace A157474.P16338280449018444670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [17, 66, 147] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A157474.P16338280449018444670

namespace A157474

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P16338280449018444670.Spec : Prop :=
  ∀ n, P16338280449018444670.a n = A157474 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P16338280449018444670.correct : P16338280449018444670.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A157474, Nat.add_sub_cancel, A157474.P16338280449018444670.a, A157474.P9009052472332458401.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A157474, Nat.add_sub_cancel, A157474.P16338280449018444670.a, A157474.P9009052472332458401.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A157474

/-! ## A157474.P12410107907441170601

`A173511(2*(n+1))`
-/

namespace A157474.P12410107907441170601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173511 (2 * (n + 1))

end

end A157474.P12410107907441170601

namespace A157474

/-- `A173511(2*(n+1))` -/
def P12410107907441170601.Spec : Prop :=
  ∀ n, P12410107907441170601.a n = A157474 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12410107907441170601.correct : P12410107907441170601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157474] [A157474.P12410107907441170601.a, A157474.P9009052472332458401.a] [A173511, A173511.P15855760004363908529.a]

end A157474

/-! ## A157474.P15711872356343558850

`∑[or(17, 32*n)]`
-/

namespace A157474.P15711872356343558850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 17 (32 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157474.P15711872356343558850

namespace A157474

/-- `∑[or(17, 32*n)]` -/
def P15711872356343558850.Spec : Prop :=
  ∀ n, (P15711872356343558850.a n : ℤ) = A157474 (n + 1)

end A157474

/-! ## A157474.P2365286322854739122

`∑[xor(17, 32*n)]`
-/

namespace A157474.P2365286322854739122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 17 (32 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157474.P2365286322854739122

namespace A157474

/-- `∑[xor(17, 32*n)]` -/
def P2365286322854739122.Spec : Prop :=
  ∀ n, (P2365286322854739122.a n : ℤ) = A157474 (n + 1)

end A157474

/-! ## A157474.P7037094252542054644

`∑[32+a(n-1)]` with `a(0)=17`
-/

namespace A157474.P7037094252542054644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [17] fun n f1 =>
  32 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157474.P7037094252542054644

namespace A157474

/-- `∑[32+a(n-1)]` -/
def P7037094252542054644.Spec : Prop :=
  ∀ n, (P7037094252542054644.a n : ℤ) = A157474 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7037094252542054644.correct : P7037094252542054644.Spec := by
  sequence_tactic Tactics.keepers_merged [A157474] [A157474.P7037094252542054644.f1, A157474.P7037094252542054644.a, A157474.P9009052472332458401.a] []

end A157474

/-! ## A157474.P15005328017675765228

`lcm(n+1, 16*n+17)`
-/

namespace A157474.P15005328017675765228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (16 * n + 17)

end

end A157474.P15005328017675765228

namespace A157474

/-- `lcm(n+1, 16*n+17)` -/
def P15005328017675765228.Spec : Prop :=
  ∀ n, (P15005328017675765228.a n : ℤ) = A157474 (n + 1)

end A157474

/-! ## A157474.P1009110480571163140

`or(1, 16*(n+1))*(n+1)`
-/

namespace A157474.P1009110480571163140
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (16 * (n + 1)) * (n + 1)

end

end A157474.P1009110480571163140

namespace A157474

/-- `or(1, 16*(n+1))*(n+1)` -/
def P1009110480571163140.Spec : Prop :=
  ∀ n, (P1009110480571163140.a n : ℤ) = A157474 (n + 1)

end A157474

/-! ## A157474.P3194051648358911814

`xor(1, 16*(n+1))*(n+1)`
-/

namespace A157474.P3194051648358911814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (16 * (n + 1)) * (n + 1)

end

end A157474.P3194051648358911814

namespace A157474

/-- `xor(1, 16*(n+1))*(n+1)` -/
def P3194051648358911814.Spec : Prop :=
  ∀ n, (P3194051648358911814.a n : ℤ) = A157474 (n + 1)

end A157474

/-! ## A157474.P6803047602765934459

`(n+1)*(A125169(n)+2)`
-/

namespace A157474.P6803047602765934459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A125169 n + 2)

end

end A157474.P6803047602765934459

namespace A157474

/-- `(n+1)*(A125169(n)+2)` -/
def P6803047602765934459.Spec : Prop :=
  ∀ n, P6803047602765934459.a n = A157474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6803047602765934459.correct : P6803047602765934459.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel, A157474.P6803047602765934459.a, A157474.P9009052472332458401.a, A125169, A125169.P15085034264192254056.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157474

/-! ## A157474.P1004305254727040961

`A055438(n+1)%A210645(n+1)`
-/

namespace A157474.P1004305254727040961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055438 (n + 1)) (A210645 (n + 1))

end

end A157474.P1004305254727040961

namespace A157474

/-- `A055438(n+1)%A210645(n+1)` -/
def P1004305254727040961.Spec : Prop :=
  ∀ n, P1004305254727040961.a n = A157474 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1004305254727040961.correct : P1004305254727040961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157474] [A157474.P1004305254727040961.a, A157474.P9009052472332458401.a] [A055438, A055438.P9723371937741257450.a, A210645, A210645.P11962332448011689548.a]

end A157474

/-! ## A157474.P11497086780699786789

`A156635(n+1)%A157948(n+1)`
-/

namespace A157474.P11497086780699786789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A156635 (n + 1)) (A157948 (n + 1))

end

end A157474.P11497086780699786789

namespace A157474

/-- `A156635(n+1)%A157948(n+1)` -/
def P11497086780699786789.Spec : Prop :=
  ∀ n, P11497086780699786789.a n = A157474 (n + 1)

end A157474

/-! ## A157474.P18143413097652720844

`A158398(n+1)%A158010(n+1)`
-/

namespace A157474.P18143413097652720844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158398 (n + 1)) (A158010 (n + 1))

end

end A157474.P18143413097652720844

namespace A157474

/-- `A158398(n+1)%A158010(n+1)` -/
def P18143413097652720844.Spec : Prop :=
  ∀ n, P18143413097652720844.a n = A157474 (n + 1)

end A157474

/-! ## A157474.P13790428993162820380

`A165798(n+1)%A157923(n+1)`
-/

namespace A157474.P13790428993162820380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A165798 (n + 1)) (A157923 (n + 1))

end

end A157474.P13790428993162820380

namespace A157474

/-- `A165798(n+1)%A157923(n+1)` -/
def P13790428993162820380.Spec : Prop :=
  ∀ n, P13790428993162820380.a n = A157474 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13790428993162820380.correct : P13790428993162820380.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157474] [A157474.P13790428993162820380.a, A157474.P9009052472332458401.a] [A157923, A157923.P11488389607895145215.a, A165798, A165798.P7018146217322468176.a]

end A157474

/-! ## A157474.P6216767521875234904

`(n+1)*A158057(n+1)`
-/

namespace A157474.P6216767521875234904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A158057 (n + 1)

end

end A157474.P6216767521875234904

namespace A157474

/-- `(n+1)*A158057(n+1)` -/
def P6216767521875234904.Spec : Prop :=
  ∀ n, P6216767521875234904.a n = A157474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6216767521875234904.correct : P6216767521875234904.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel, A157474.P6216767521875234904.a, A157474.P9009052472332458401.a, A158057, A158057.P1501325603255949209.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157474

/-! ## A157474.P2097986182330635971

`(n+1)*Δ[A125201(n+1)]`
-/

namespace A157474.P2097986182330635971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A157474.P2097986182330635971

namespace A157474

/-- `(n+1)*Δ[A125201(n+1)]` -/
def P2097986182330635971.Spec : Prop :=
  ∀ n, P2097986182330635971.a n = A157474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2097986182330635971.correct : P2097986182330635971.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel, A157474.P2097986182330635971.f1, A157474.P2097986182330635971.a, A157474.P9009052472332458401.a, A125201, A125201.P9072291273738928373.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157474

/-! ## A157474.P17626217097453595639

`(n+1)*(A008598(n+1)+1)`
-/

namespace A157474.P17626217097453595639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A008598 (n + 1) + 1)

end

end A157474.P17626217097453595639

namespace A157474

/-- `(n+1)*(A008598(n+1)+1)` -/
def P17626217097453595639.Spec : Prop :=
  ∀ n, P17626217097453595639.a n = A157474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17626217097453595639.correct : P17626217097453595639.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel, A157474.P17626217097453595639.a, A157474.P9009052472332458401.a, A008598, A008598.P6226039880973179911.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157474

/-! ## A157474.P10512096566153494094

`(n+1)*(A008599(n+1)-n)`
-/

namespace A157474.P10512096566153494094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A008599 (n + 1) - (n : ℤ))

end

end A157474.P10512096566153494094

namespace A157474

/-- `(n+1)*(A008599(n+1)-n)` -/
def P10512096566153494094.Spec : Prop :=
  ∀ n, P10512096566153494094.a n = A157474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10512096566153494094.correct : P10512096566153494094.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel, A157474.P10512096566153494094.a, A157474.P9009052472332458401.a, A008599, A008599.P9337740256108162749.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157474

/-! ## A157474.P13871828213837855624

`(n+1)*(A215137(n+1)-(n+1))`
-/

namespace A157474.P13871828213837855624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A215137 (n + 1) - (n + 1 : ℤ))

end

end A157474.P13871828213837855624

namespace A157474

/-- `(n+1)*(A215137(n+1)-(n+1))` -/
def P13871828213837855624.Spec : Prop :=
  ∀ n, P13871828213837855624.a n = A157474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13871828213837855624.correct : P13871828213837855624.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel, A157474.P13871828213837855624.a, A157474.P9009052472332458401.a, A215137, A215137.P16345260773211617231.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157474

/-! ## A157474.P820728749873286116

`(n+1)*Δ[A051870(n+1)]`
-/

namespace A157474.P820728749873286116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051870 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A157474.P820728749873286116

namespace A157474

/-- `(n+1)*Δ[A051870(n+1)]` -/
def P820728749873286116.Spec : Prop :=
  ∀ n, P820728749873286116.a n = A157474 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P820728749873286116.correct : P820728749873286116.Spec := by
  intro n
  simp only [A157474, Nat.add_sub_cancel, A157474.P820728749873286116.f1, A157474.P820728749873286116.a, A157474.P9009052472332458401.a, A051870, A051870.P3674433124874018284.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157474

/-!
# A157475: a(n) = 512n + 16.

The programs for A157475, the canonical program `A157475.P17756595763320017323` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157475 has offset 1).

The definition of A157475 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `512*(n+1)+16` (program `A157475.P17756595763320017323`, by `A157475.P17756595763320017323.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A157475.P17756595763320017323

`512*(n+1)+16`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157475

/-- `512*(n+1)+16` -/
def P17756595763320017323.Spec : Prop :=
  ∀ n, (P17756595763320017323.a n : ℤ) = A157475 (n + 1)

theorem P17756595763320017323.correct : P17756595763320017323.Spec := by
  intro n
  simp only [A157475, Nat.add_sub_cancel]

end A157475

/-!
# A157476: a(n) = 2048n^2 + 128n + 1.

The programs for A157476, the canonical program `A157476.P10288451093754062275` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157476 has offset 1).

The definition of A157476 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157476.P10288451093754062275

`2*(32*(n+1)+1)²-1`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A157476

/-- `2*(32*(n+1)+1)²-1` -/
def P10288451093754062275.Spec : Prop :=
  ∀ n, P10288451093754062275.a n = A157476 (n + 1)

theorem P10288451093754062275.correct : P10288451093754062275.Spec := by
  intro n
  simp only [A157476, Nat.add_sub_cancel]

end A157476

/-! ## A157476.P7711119301656921909

`Δ[∑[16*C(16*n+1, 2)]+n]`
-/

namespace A157476.P7711119301656921909
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * Nat.choose (16 * n + 1) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A157476.P7711119301656921909

namespace A157476

/-- `Δ[∑[16*C(16*n+1, 2)]+n]` -/
def P7711119301656921909.Spec : Prop :=
  ∀ n, P7711119301656921909.a n = A157476 (n + 1)

end A157476

/-! ## A157476.P5084625356245665932

`A157337(4*(1+n))`
-/

namespace A157476.P5084625356245665932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157337 (4 * (1 + n))

end

end A157476.P5084625356245665932

namespace A157476

/-- `A157337(4*(1+n))` -/
def P5084625356245665932.Spec : Prop :=
  ∀ n, P5084625356245665932.a n = A157476 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5084625356245665932.correct : P5084625356245665932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157476] [A157476.P5084625356245665932.a, A157476.P10288451093754062275.a] [A157337, A157337.P630669980650984077.a]

end A157476

/-! ## A157476.P15683024960653476869

`A069129(A158057(n+1))`
-/

namespace A157476.P15683024960653476869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069129 (A158057 (n + 1)).toNat

end

end A157476.P15683024960653476869

namespace A157476

/-- `A069129(A158057(n+1))` -/
def P15683024960653476869.Spec : Prop :=
  ∀ n, P15683024960653476869.a n = A157476 (n + 1)

end A157476

/-! ## A157476.P9193944046187617253

`A249356(32*(n+1))`
-/

namespace A157476.P9193944046187617253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249356 (32 * (n + 1))

end

end A157476.P9193944046187617253

namespace A157476

/-- `A249356(32*(n+1))` -/
def P9193944046187617253.Spec : Prop :=
  ∀ n, P9193944046187617253.a n = A157476 (n + 1)

end A157476

/-! ## A157476.P15651127239112313709

`A056220(1+32*(n+1))`
-/

namespace A157476.P15651127239112313709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 (1 + 32 * (n + 1))

end

end A157476.P15651127239112313709

namespace A157476

/-- `A056220(1+32*(n+1))` -/
def P15651127239112313709.Spec : Prop :=
  ∀ n, P15651127239112313709.a n = A157476 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15651127239112313709.correct : P15651127239112313709.Spec := by
  intro n
  simp only [A157476, Nat.add_sub_cancel, A157476.P15651127239112313709.a, A157476.P10288451093754062275.a, A056220, A056220.P5045014962229294692.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A157476

/-! ## A157476.P6561815063193378243

`A060626(Δ[A060626(2*n)])/2`
-/

namespace A157476.P6561815063193378243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060626 (2 * n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060626 (f1 (n + 1) - f1 n).toNat : ℚ) / 2

end

end A157476.P6561815063193378243

namespace A157476

/-- `A060626(Δ[A060626(2*n)])/2` -/
def P6561815063193378243.Spec : Prop :=
  ∀ n, P6561815063193378243.a n = (A157476 (n + 1) : ℚ)

end A157476

/-! ## A157476.P4768776816486368121

`A077221(A081585(n+2)-8*n²)`
-/

namespace A157476.P4768776816486368121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077221 (A081585 (n + 2) - (8 * n ^ 2 : ℤ)).toNat

end

end A157476.P4768776816486368121

namespace A157476

/-- `A077221(A081585(n+2)-8*n²)` -/
def P4768776816486368121.Spec : Prop :=
  ∀ n, P4768776816486368121.a n = A157476 (n + 1)

end A157476

/-! ## A157476.P14669270299592240505

`A074148(A158071(n+1))`
-/

namespace A157476.P14669270299592240505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074148 (A158071 (n + 1)).toNat

end

end A157476.P14669270299592240505

namespace A157476

/-- `A074148(A158071(n+1))` -/
def P14669270299592240505.Spec : Prop :=
  ∀ n, P14669270299592240505.a n = A157476 (n + 1)

end A157476

/-! ## A157476.P11976755220849597050

`A326658(A152691(n+1))`
-/

namespace A157476.P11976755220849597050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326658 (A152691 (n + 1)).toNat

end

end A157476.P11976755220849597050

namespace A157476

/-- `A326658(A152691(n+1))` -/
def P11976755220849597050.Spec : Prop :=
  ∀ n, P11976755220849597050.a n = A157476 (n + 1)

end A157476

/-!
# A157477: Number of values k < n for which k is a greedy sum of squares.

The programs for A157477, there is no canonical definition to state claims against.
-/

/-! ## A157477.P14959033420108647157

`fp[A380175(n+1)+1]`
-/

namespace A157477.P14959033420108647157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380175 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A157477.P14959033420108647157

/-! ## A157477.P7462870878738635429

`∑[char[1+A332385(A332385(n+2))]]`
-/

namespace A157477.P7462870878738635429
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A332385 (A332385 (n + 2)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157477.P7462870878738635429

/-! ## A157477.P11981294283505256575

`∑[(A002265(∑[A000124(n+6)])+1)%2]`
-/

namespace A157477.P11981294283505256575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (n + 6)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002265 (∑ j ∈ Finset.range (n + 1), f2 j).toNat + 1) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157477.P11981294283505256575

/-! ## A157477.P3442139191066985604

`∑[A047201(A139276(n+4)+A000292(n))%2]`
-/

namespace A157477.P3442139191066985604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047201 (A139276 (n + 4) + A000292 n).toNat) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157477.P3442139191066985604

/-! ## A157477.P14922100096812380999

`∑[A130198(n*A056119(n))]`
-/

namespace A157477.P14922100096812380999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130198 ((n : ℤ) * A056119 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157477.P14922100096812380999

/-!
# A157478: a(n) is the least prime p such that p is greater than any previous term and is representable as the arithmetic mean of two other primes in exactly n different ways.

The programs for A157478, there is no canonical definition to state claims against.
-/

/-! ## A157478.P9642451307110273035

`p?[A325425(A267304(3*(n+1))-A267299(n+1))]`
-/

namespace A157478.P9642451307110273035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325425 (A267304 (3 * (n + 1)) - A267299 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A157478.P9642451307110273035

/-! ## A157478.P11196754162175705245

`A299791(A136034(n))`
-/

namespace A157478.P11196754162175705245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299791 (A136034 n).toNat

end

end A157478.P11196754162175705245

/-!
# A157480: a(n) = least prime p such that p + prime(n) is a square.

The programs for A157480, there is no canonical definition to state claims against.
-/

/-! ## A157480.P6295144025469915002

`A075555(p?[comp[n²]])`
-/

namespace A157480.P6295144025469915002
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075555 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A157480.P6295144025469915002

/-!
# A157481: Number of primes between n^3-n^2 and (n+1)^3-(n+1)^2.

The programs for A157481, there is no canonical definition to state claims against.
-/

/-! ## A157481.P17789150886584760202

`Δ[A000720(A151800((n-1)*n²))]`
-/

namespace A157481.P17789150886584760202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A151800 (((n : ℤ) - 1) * (n ^ 2 : ℤ)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157481.P17789150886584760202

/-! ## A157481.P16435383441273746848

`Δ[A000720(A028310(n)*A103505(n))]`
-/

namespace A157481.P16435383441273746848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A028310 n * A103505 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157481.P16435383441273746848

/-! ## A157481.P4492939950528422202

`Δ[A000720(A004277((n-1)/2*n²))]`
-/

namespace A157481.P4492939950528422202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A004277 (SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℚ) / 2 * (n ^ 2 : ℚ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157481.P4492939950528422202

/-! ## A157481.P16566880066492443598

`Δ[A230980((n-1)*n²)]`
-/

namespace A157481.P16566880066492443598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (((n : ℤ) - 1) * (n ^ 2 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157481.P16566880066492443598

/-! ## A157481.P4548921933012955907

`Δ[A000720(A007918((n-1)*n²))]`
-/

namespace A157481.P4548921933012955907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A007918 (((n : ℤ) - 1) * (n ^ 2 : ℤ)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157481.P4548921933012955907

/-!
# A157482: Number of primes between n^3-n^2-n^1 and (n+1)^3-(n+1)^2-(n+1)^1.

The programs for A157482, there is no canonical definition to state claims against.
-/

/-! ## A157482.P9725289023511802445

`Δ[A230980(abs(2*n*C(n, 2)-n))]`
-/

namespace A157482.P9725289023511802445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 |(2 * (n * Nat.choose n 2) : ℤ) - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157482.P9725289023511802445

/-! ## A157482.P14554437399346638096

`Δ[A230980(abs(A152015(n)))]`
-/

namespace A157482.P14554437399346638096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 |A152015 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157482.P14554437399346638096

/-! ## A157482.P7754660511499936227

`Δ[A230980(lcm(n, A165900(n)))]`
-/

namespace A157482.P7754660511499936227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (Int.lcm (n : ℤ) (A165900 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157482.P7754660511499936227

/-! ## A157482.P10312972906766383516

`Δ[A036234(A007918(A152618(n)))]`
-/

namespace A157482.P10312972906766383516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A007918 (A152618 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A157482.P10312972906766383516

/-!
# A157483: Numbers k such that k-1 and k+1 are divisible by exactly 3 primes, counted with multiplicity.

The programs for A157483, the canonical program `A157483.P11233449028365873034` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157483 has offset 1).

The definition of A157483 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1678 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157483.P12180356544595291150

`record[A273943(A124941(n+1))+1]`
-/

namespace A157483.P12180356544595291150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A124941 (n + 1)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157483.P12180356544595291150

namespace A157483

/-- `record[A273943(A124941(n+1))+1]` -/
def P12180356544595291150.Spec : Prop :=
  ∀ n, P12180356544595291150.a n = A157483 (n + 1)

end A157483

/-! ## A157483.P11233449028365873034

`record[A103391(A124941(1+n))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A157483

/-- `record[A103391(A124941(1+n))]` -/
def P11233449028365873034.Spec : Prop :=
  ∀ n, P11233449028365873034.a n = A157483 (n + 1)

theorem P11233449028365873034.correct : P11233449028365873034.Spec := by
  intro n
  simp only [A157483, Nat.add_sub_cancel]

end A157483

/-! ## A157483.P1568603663204833315

`A180117(1+n)+1`
-/

namespace A157483.P1568603663204833315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180117 (1 + n) + 1

end

end A157483.P1568603663204833315

namespace A157483

/-- `A180117(1+n)+1` -/
def P1568603663204833315.Spec : Prop :=
  ∀ n, P1568603663204833315.a n = A157483 (n + 1)

end A157483

/-! ## A157483.P17127389890134183906

`A011760(A180117(n+1))`
-/

namespace A157483.P17127389890134183906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (A180117 (n + 1)).toNat

end

end A157483.P17127389890134183906

namespace A157483

/-- `A011760(A180117(n+1))` -/
def P17127389890134183906.Spec : Prop :=
  ∀ n, P17127389890134183906.a n = A157483 (n + 1)

end A157483

/-! ## A157483.P15368350374386535706

`record[A001057(A124941(n+1)+1)]`
-/

namespace A157483.P15368350374386535706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A124941 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157483.P15368350374386535706

namespace A157483

/-- `record[A001057(A124941(n+1)+1)]` -/
def P15368350374386535706.Spec : Prop :=
  ∀ n, P15368350374386535706.a n = A157483 (n + 1)

end A157483

/-! ## A157483.P17061031502882310731

`record[A003602(A124941(n+1)+1)]`
-/

namespace A157483.P17061031502882310731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A124941 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A157483.P17061031502882310731

namespace A157483

/-- `record[A003602(A124941(n+1)+1)]` -/
def P17061031502882310731.Spec : Prop :=
  ∀ n, P17061031502882310731.a n = A157483 (n + 1)

end A157483

/-! ## A157483.P1176665292842500977

`A008619(record[A131738(A124941(n+1))])`
-/

namespace A157483.P1176665292842500977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131738 (A124941 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A157483.P1176665292842500977

namespace A157483

/-- `A008619(record[A131738(A124941(n+1))])` -/
def P1176665292842500977.Spec : Prop :=
  ∀ n, P1176665292842500977.a n = A157483 (n + 1)

end A157483

/-!
# A157484: Numbers k such that k+-1 are divisible by exactly 4 primes, counted with multiplicity.

The programs for A157484, there is no canonical definition to state claims against.
-/

/-! ## A157484.P3856996257465766822

`A180150(1+n)+1`
-/

namespace A157484.P3856996257465766822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180150 (1 + n) + 1

end

end A157484.P3856996257465766822

/-! ## A157484.P17643233133791740133

`∩[A014613(n+1)+1, A014613(n+1)-1]`
-/

namespace A157484.P17643233133791740133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157484.P17643233133791740133

/-! ## A157484.P7340241524396074531

`A011760(A180150(1+n))`
-/

namespace A157484.P7340241524396074531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (A180150 (1 + n)).toNat

end

end A157484.P7340241524396074531

/-! ## A157484.P4409469663320195237

`A126762(A180150(n+1))`
-/

namespace A157484.P4409469663320195237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126762 (A180150 (n + 1)).toNat

end

end A157484.P4409469663320195237

/-!
# A157485: Numbers k such that k-+1 are divisible by exactly 5 primes, counted with multiplicity.

The programs for A157485, there is no canonical definition to state claims against.
-/

/-! ## A157485.P13338504454374707232

`A180151(1+n)+1`
-/

namespace A157485.P13338504454374707232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180151 (1 + n) + 1

end

end A157485.P13338504454374707232

/-! ## A157485.P8906803134136857418

`∩[A014614(n+1)+1, A014614(n+1)-1]`
-/

namespace A157485.P8906803134136857418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014614 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014614 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157485.P8906803134136857418

/-! ## A157485.P4478209824491340751

`∩[A014614(n+1)+1, A280382(n+1)]`
-/

namespace A157485.P4478209824491340751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014614 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157485.P4478209824491340751

/-! ## A157485.P15250611476893065931

`A011760(A180151(n+1))`
-/

namespace A157485.P15250611476893065931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011760 (A180151 (n + 1)).toNat

end

end A157485.P15250611476893065931

/-! ## A157485.P1318240243185197248

`∩[A065475(A014614(n+1)), A280382(n+1)]`
-/

namespace A157485.P1318240243185197248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A014614 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157485.P1318240243185197248

/-!
# A157488: a(1) = 1; for n > 1, a(n) = product of exponential divisors of n.

The programs for A157488, there is no canonical definition to state claims against.
-/

/-! ## A157488.P12016479264263551664

`∏{d}[n+1, #]/A160199(n+1)`
-/

namespace A157488.P12016479264263551664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / (A160199 (n + 1) : ℚ)

end

end A157488.P12016479264263551664

/-! ## A157488.P12819327561878504840

`A007955(n+1)/A160199(n+1)`
-/

namespace A157488.P12819327561878504840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A160199 (n + 1) : ℚ)

end

end A157488.P12819327561878504840

/-! ## A157488.P4792595807555131413

`∑{d}[n+1, A174940(#)]/A160199(n+1)`
-/

namespace A157488.P4792595807555131413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), A174940 d : ℤ) : ℚ) / (A160199 (n + 1) : ℚ)

end

end A157488.P4792595807555131413

/-! ## A157488.P13514193698666613122

`(n+1)*A007956(n+1)/A160199(n+1)`
-/

namespace A157488.P13514193698666613122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A007956 (n + 1) : ℚ) / (A160199 (n + 1) : ℚ))

end

end A157488.P13514193698666613122

/-! ## A157488.P5639515371285511018

`sqrt(n+1)^Δ[A006218(n)]/A160199(n+1)`
-/

namespace A157488.P5639515371285511018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ) ^ (f1 (n + 1) - f1 n : ℤ) / (A160199 (n + 1) : ℝ)

end

end A157488.P5639515371285511018

/-! ## A157488.P11052402218149391056

`sqrt(n+1)^A000005(n+1)/A160199(n+1)`
-/

namespace A157488.P11052402218149391056
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ) ^ (A000005 (n + 1) : ℤ) / (A160199 (n + 1) : ℝ)

end

end A157488.P11052402218149391056

/-! ## A157488.P8879962283805601528

`(n+1)^(A000005(2*n+1-n)/2)/A160199(n+1)`
-/

namespace A157488.P8879962283805601528
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((A000005 (2 * n + 1 - n) : ℚ) / 2 : ℝ) / (A160199 (n + 1) : ℝ)

end

end A157488.P8879962283805601528

/-! ## A157488.P17945364364002936529

`A056925(n+1)*A056926(n+1)/A160199(n+1)`
-/

namespace A157488.P17945364364002936529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056925 (n + 1) * A056926 (n + 1) : ℚ) / (A160199 (n + 1) : ℚ)

end

end A157488.P17945364364002936529

/-! ## A157488.P3625196063849313516

`A306705(n+1)/(A160199(n+1)*A211776(n+1))`
-/

namespace A157488.P3625196063849313516
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A306705 (n + 1) : ℚ) / (A160199 (n + 1) * A211776 (n + 1) : ℚ)

end

end A157488.P3625196063849313516

/-! ## A157488.P10866729658646818470

`sqrt(A062758(n+1))/A160199(n+1)`
-/

namespace A157488.P10866729658646818470
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062758 (n + 1) : ℝ) / (A160199 (n + 1) : ℝ)

end

end A157488.P10866729658646818470

/-!
# A157491: A050165*A130595 as infinite lower triangular matrices.

The programs for A157491, there is no canonical definition to state claims against.
-/

/-! ## A157491.P18357697641290484937

`(and(2, comp[∑[n]]+n)-1)*A094385(n)`
-/

namespace A157491.P18357697641290484937
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1) * A094385 n

end

end A157491.P18357697641290484937

/-! ## A157491.P16841203880450082205

`A094385(n)*A097807(n)`
-/

namespace A157491.P16841203880450082205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094385 n * A097807 n

end

end A157491.P16841203880450082205

/-! ## A157491.P4403663959191952096

`A033999(A051162(n))*A094385(n)`
-/

namespace A157491.P4403663959191952096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A051162 n).toNat * A094385 n

end

end A157491.P4403663959191952096

/-! ## A157491.P325775832149350490

`A008836(A130321(n))*A094385(n)`
-/

namespace A157491.P325775832149350490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (A130321 n).toNat * A094385 n

end

end A157491.P325775832149350490

/-! ## A157491.P4610095391034075471

`A033999(A244788(n+1))*A094385(n)`
-/

namespace A157491.P4610095391034075471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A244788 (n + 1)).toNat * A094385 n

end

end A157491.P4610095391034075471

/-!
# A157492: Apply partial sum operator twice to sequence of squares of the first n primes.

The programs for A157492, the canonical program `A157492.P2141916098897575956` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157492 has offset 1).

The definition of A157492 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157492.P2141916098897575956

`∑[A024450(1+n)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A157492

/-- `∑[A024450(1+n)]` -/
def P2141916098897575956.Spec : Prop :=
  ∀ n, P2141916098897575956.a n = A157492 (n + 1)

theorem P2141916098897575956.correct : P2141916098897575956.Spec := by
  intro n
  simp only [A157492, Nat.add_sub_cancel]

end A157492

/-! ## A157492.P5285152165202102161

`∑[∑[A001248(1+n)]]`
-/

namespace A157492.P5285152165202102161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P5285152165202102161

namespace A157492

/-- `∑[∑[A001248(1+n)]]` -/
def P5285152165202102161.Spec : Prop :=
  ∀ n, P5285152165202102161.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P18073479612321463228

`∑[∑[Δ[A007504(n)]²]]`
-/

namespace A157492.P18073479612321463228
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) - f3 n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P18073479612321463228

namespace A157492

/-- `∑[∑[Δ[A007504(n)]²]]` -/
def P18073479612321463228.Spec : Prop :=
  ∀ n, P18073479612321463228.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P180139496555627177

`∑[∑[Δ[A022837(n)]²]]`
-/

namespace A157492.P180139496555627177
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) - f3 n) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P180139496555627177

namespace A157492

/-- `∑[∑[Δ[A022837(n)]²]]` -/
def P180139496555627177.Spec : Prop :=
  ∀ n, P180139496555627177.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P13506505474748303420

`∑[∑[A000040(n+1)²]]`
-/

namespace A157492.P13506505474748303420
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P13506505474748303420

namespace A157492

/-- `∑[∑[A000040(n+1)²]]` -/
def P13506505474748303420.Spec : Prop :=
  ∀ n, P13506505474748303420.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P3957826153976132836

`∑[∑[A273960(n+1)²]]`
-/

namespace A157492.P3957826153976132836
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273960 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P3957826153976132836

namespace A157492

/-- `∑[∑[A273960(n+1)²]]` -/
def P3957826153976132836.Spec : Prop :=
  ∀ n, P3957826153976132836.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P955865117975434671

`∑[∑[sqrt(A030514(n+1))]]`
-/

namespace A157492.P955865117975434671
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A030514 (n + 1) : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P955865117975434671

namespace A157492

/-- `∑[∑[sqrt(A030514(n+1))]]` -/
def P955865117975434671.Spec : Prop :=
  ∀ n, P955865117975434671.a n = (A157492 (n + 1) : ℝ)

end A157492

/-! ## A157492.P304749865951309904

`∑[∑[A084920(n+1)+1]]`
-/

namespace A157492.P304749865951309904
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084920 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P304749865951309904

namespace A157492

/-- `∑[∑[A084920(n+1)+1]]` -/
def P304749865951309904.Spec : Prop :=
  ∀ n, P304749865951309904.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P16725125392782594356

`∑[∑[A049001(n+1)+2]]`
-/

namespace A157492.P16725125392782594356
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049001 (n + 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P16725125392782594356

namespace A157492

/-- `∑[∑[A049001(n+1)+2]]` -/
def P16725125392782594356.Spec : Prop :=
  ∀ n, P16725125392782594356.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P2844087062347460314

`∑[∑[A066872(n+1)-1]]`
-/

namespace A157492.P2844087062347460314
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P2844087062347460314

namespace A157492

/-- `∑[∑[A066872(n+1)-1]]` -/
def P2844087062347460314.Spec : Prop :=
  ∀ n, P2844087062347460314.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P1284244558585305897

`∑[∑[A061725(n+1)-2]]`
-/

namespace A157492.P1284244558585305897
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061725 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P1284244558585305897

namespace A157492

/-- `∑[∑[A061725(n+1)-2]]` -/
def P1284244558585305897.Spec : Prop :=
  ∀ n, P1284244558585305897.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P6411098389633165531

`∑[∑[A079704(n+1)/2]]`
-/

namespace A157492.P6411098389633165531
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079704 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P6411098389633165531

namespace A157492

/-- `∑[∑[A079704(n+1)/2]]` -/
def P6411098389633165531.Spec : Prop :=
  ∀ n, P6411098389633165531.a n = (A157492 (n + 1) : ℚ)

end A157492

/-! ## A157492.P9517159773733511265

`∑[∑[(A006093(n+1)+1)²]]`
-/

namespace A157492.P9517159773733511265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P9517159773733511265

namespace A157492

/-- `∑[∑[(A006093(n+1)+1)²]]` -/
def P9517159773733511265.Spec : Prop :=
  ∀ n, P9517159773733511265.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P5695035670414748914

`∑[∑[(1-A008864(n+1))²]]`
-/

namespace A157492.P5695035670414748914
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A008864 (n + 1)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P5695035670414748914

namespace A157492

/-- `∑[∑[(1-A008864(n+1))²]]` -/
def P5695035670414748914.Spec : Prop :=
  ∀ n, P5695035670414748914.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P9312273648590890474

`∑[∑[(A040976(n+1)+2)²]]`
-/

namespace A157492.P9312273648590890474
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P9312273648590890474

namespace A157492

/-- `∑[∑[(A040976(n+1)+2)²]]` -/
def P9312273648590890474.Spec : Prop :=
  ∀ n, P9312273648590890474.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P3397057649126133104

`∑[∑[(2-A052147(n+1))²]]`
-/

namespace A157492.P3397057649126133104
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A052147 (n + 1)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P3397057649126133104

namespace A157492

/-- `∑[∑[(2-A052147(n+1))²]]` -/
def P3397057649126133104.Spec : Prop :=
  ∀ n, P3397057649126133104.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P10617500881066049828

`∑[∑[(A014692(n+1)+n)²]]`
-/

namespace A157492.P10617500881066049828
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014692 (n + 1) + (n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P10617500881066049828

namespace A157492

/-- `∑[∑[(A014692(n+1)+n)²]]` -/
def P10617500881066049828.Spec : Prop :=
  ∀ n, P10617500881066049828.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P17181112220964692732

`∑[∑[A036689(n+1)+A000040(n+1)]]`
-/

namespace A157492.P17181112220964692732
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036689 (n + 1) + A000040 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P17181112220964692732

namespace A157492

/-- `∑[∑[A036689(n+1)+A000040(n+1)]]` -/
def P17181112220964692732.Spec : Prop :=
  ∀ n, P17181112220964692732.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P1075297693127025977

`∑[∑[A280076(2+n)]]`
-/

namespace A157492.P1075297693127025977
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280076 (2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P1075297693127025977

namespace A157492

/-- `∑[∑[A280076(2+n)]]` -/
def P1075297693127025977.Spec : Prop :=
  ∀ n, P1075297693127025977.a n = A157492 (n + 1)

end A157492

/-! ## A157492.P6367799473253501635

`∑[A024525(n+1)-1]`
-/

namespace A157492.P6367799473253501635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024525 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157492.P6367799473253501635

namespace A157492

/-- `∑[A024525(n+1)-1]` -/
def P6367799473253501635.Spec : Prop :=
  ∀ n, P6367799473253501635.a n = A157492 (n + 1)

end A157492

/-!
# A157493: Apply partial sum operator thrice to sequence of squares of the first n primes.

The programs for A157493, the canonical program `A157493.P11356340333353159316` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A157493 has offset 1).

The definition of A157493 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A157493.P11356340333353159316

`∑[A157492(1+n)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A157493

/-- `∑[A157492(1+n)]` -/
def P11356340333353159316.Spec : Prop :=
  ∀ n, P11356340333353159316.a n = A157493 (n + 1)

theorem P11356340333353159316.correct : P11356340333353159316.Spec := by
  intro n
  simp only [A157493, Nat.add_sub_cancel]

end A157493

/-! ## A157493.P17828012109612754336

`∑[∑[A024450(1+n)]]`
-/

namespace A157493.P17828012109612754336
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024450 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P17828012109612754336

namespace A157493

/-- `∑[∑[A024450(1+n)]]` -/
def P17828012109612754336.Spec : Prop :=
  ∀ n, P17828012109612754336.a n = A157493 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17828012109612754336.correct : P17828012109612754336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A157493] [A157493.P17828012109612754336.f2, A157493.P17828012109612754336.f1, A157493.P17828012109612754336.a, A157493.P11356340333353159316.f1, A157493.P11356340333353159316.a] [A024450, A024450.P15958741677867055762.a, A157492, A157492.P2141916098897575956.f1, A157492.P2141916098897575956.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A157493

/-! ## A157493.P3258947659358553997

`∑[∑[∑[A001248(1+n)]]]`
-/

namespace A157493.P3258947659358553997
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P3258947659358553997

namespace A157493

/-- `∑[∑[∑[A001248(1+n)]]]` -/
def P3258947659358553997.Spec : Prop :=
  ∀ n, P3258947659358553997.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P17286617415967398941

`∑[∑[∑[A000040(n+1)²]]]`
-/

namespace A157493.P17286617415967398941
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P17286617415967398941

namespace A157493

/-- `∑[∑[∑[A000040(n+1)²]]]` -/
def P17286617415967398941.Spec : Prop :=
  ∀ n, P17286617415967398941.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P964697859897832274

`∑[∑[∑[(A006093(n+1)+1)²]]]`
-/

namespace A157493.P964697859897832274
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P964697859897832274

namespace A157493

/-- `∑[∑[∑[(A006093(n+1)+1)²]]]` -/
def P964697859897832274.Spec : Prop :=
  ∀ n, P964697859897832274.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P9912679070333612970

`∑[∑[∑[(A040976(n+1)+2)²]]]`
-/

namespace A157493.P9912679070333612970
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040976 (n + 1) + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P9912679070333612970

namespace A157493

/-- `∑[∑[∑[(A040976(n+1)+2)²]]]` -/
def P9912679070333612970.Spec : Prop :=
  ∀ n, P9912679070333612970.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P4437251929812759376

`∑[∑[∑[A280076(2+n)]]]`
-/

namespace A157493.P4437251929812759376
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280076 (2 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P4437251929812759376

namespace A157493

/-- `∑[∑[∑[A280076(2+n)]]]` -/
def P4437251929812759376.Spec : Prop :=
  ∀ n, P4437251929812759376.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P13447416678106670523

`∑[∑[A024525(n+1)-1]]`
-/

namespace A157493.P13447416678106670523
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024525 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P13447416678106670523

namespace A157493

/-- `∑[∑[A024525(n+1)-1]]` -/
def P13447416678106670523.Spec : Prop :=
  ∀ n, P13447416678106670523.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P12023546149789815432

`∑[∑[∑[A008578(n+2)²]]]`
-/

namespace A157493.P12023546149789815432
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P12023546149789815432

namespace A157493

/-- `∑[∑[∑[A008578(n+2)²]]]` -/
def P12023546149789815432.Spec : Prop :=
  ∀ n, P12023546149789815432.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P3118570383341049432

`∑[∑[∑[record[A006530(n+2)²]]]]`
-/

namespace A157493.P3118570383341049432
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => ∀ l < j, f4 l < f4 j) n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P3118570383341049432

namespace A157493

/-- `∑[∑[∑[record[A006530(n+2)²]]]]` -/
def P3118570383341049432.Spec : Prop :=
  ∀ n, P3118570383341049432.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P11356076495295625115

`∑[∑[∑[record[A020639(n+2)²]]]]`
-/

namespace A157493.P11356076495295625115
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => ∀ l < j, f4 l < f4 j) n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P11356076495295625115

namespace A157493

/-- `∑[∑[∑[record[A020639(n+2)²]]]]` -/
def P11356076495295625115.Spec : Prop :=
  ∀ n, P11356076495295625115.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P9512038392134307066

`∑[∑[∑[A033476(2*n)]]]`
-/

namespace A157493.P9512038392134307066
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033476 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P9512038392134307066

namespace A157493

/-- `∑[∑[∑[A033476(2*n)]]]` -/
def P9512038392134307066.Spec : Prop :=
  ∀ n, P9512038392134307066.a n = A157493 (n + 1)

end A157493

/-! ## A157493.P1731384400649791408

`∑[∑[∑[p?[comp[n²]]²]]]`
-/

namespace A157493.P1731384400649791408
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f5 j ≠ x) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => (f4 j).Prime) n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P1731384400649791408

namespace A157493

/-- `∑[∑[∑[p?[comp[n²]]²]]]` -/
def P1731384400649791408.Spec : Prop :=
  ∀ n, (P1731384400649791408.a n : ℤ) = A157493 (n + 1)

end A157493

/-! ## A157493.P15904036384938256415

`∑[∑[∑[record[A014963(n+2)²]]]]`
-/

namespace A157493.P15904036384938256415
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f4 (SequenceMachineLib.nth (fun j => ∀ l < j, f4 l < f4 j) n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A157493.P15904036384938256415

namespace A157493

/-- `∑[∑[∑[record[A014963(n+2)²]]]]` -/
def P15904036384938256415.Spec : Prop :=
  ∀ n, P15904036384938256415.a n = A157493 (n + 1)

end A157493

/-!
# A157496: Composite numbers n where the largest digit m is equal to the sum of all digits of n except for one occurrence of m.

The programs for A157496, there is no canonical definition to state claims against.
-/

/-! ## A157496.P17137696391184108481

`filter[A064544(1+n), A005171(#)]`
-/

namespace A157496.P17137696391184108481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A157496.P17137696391184108481

/-! ## A157496.P10335778185974266729

`filter[A064544(1+n), A066247(#)]`
-/

namespace A157496.P10335778185974266729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A157496.P10335778185974266729

/-! ## A157496.P16630074126733407841

`filter[A064544(1+n), A174898(#)]`
-/

namespace A157496.P16630074126733407841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174898 (f1 j).toNat = 1) n)

end

end A157496.P16630074126733407841

/-! ## A157496.P7886097423947592179

`filter[A064544(n+1), A202238(#)]`
-/

namespace A157496.P7886097423947592179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A202238 (f1 j).toNat = 1) n)

end

end A157496.P7886097423947592179

/-! ## A157496.P17361563202839439780

`∩[A002808(n+1), A064544(n)]`
-/

namespace A157496.P17361563202839439780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157496.P17361563202839439780

/-! ## A157496.P9544276271128407887

`∩[A018252(n+1), A064544(n)]`
-/

namespace A157496.P9544276271128407887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157496.P9544276271128407887

/-! ## A157496.P4221874821387976940

`∩[A056653(n+1), A064544(n)]`
-/

namespace A157496.P4221874821387976940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157496.P4221874821387976940

/-! ## A157496.P12862123283061913921

`∩[A062973(n+1), A064544(n)]`
-/

namespace A157496.P12862123283061913921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062973 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157496.P12862123283061913921

/-! ## A157496.P17370353404484043051

`∩[A065090(n+1), A064544(n)]`
-/

namespace A157496.P17370353404484043051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157496.P17370353404484043051

/-! ## A157496.P17733086789764592671

`∩[A111774(n+1), A064544(n)]`
-/

namespace A157496.P17733086789764592671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111774 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064544 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A157496.P17733086789764592671

/-!
# A157497: Triangle read by rows, A156348 * A127648.

The programs for A157497, there is no canonical definition to state claims against.
-/

/-! ## A157497.P7749939120778811362

`(col(n)+1)*A156348(n+1)`
-/

namespace A157497.P7749939120778811362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A156348 (n + 1)

end

end A157497.P7749939120778811362

/-! ## A157497.P8647510577437215544

`A002260(n+1)*A156348(n+1)`
-/

namespace A157497.P8647510577437215544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A156348 (n + 1)

end

end A157497.P8647510577437215544

/-! ## A157497.P802097577534696585

`(A002262(n)+1)*A156348(n+1)`
-/

namespace A157497.P802097577534696585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A156348 (n + 1)

end

end A157497.P802097577534696585

/-! ## A157497.P17876981852386001480

`A050873(n+1)*A156348(n+1)`
-/

namespace A157497.P17876981852386001480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050873 (n + 1) * A156348 (n + 1)

end

end A157497.P17876981852386001480

/-! ## A157497.P4505184819493250922

`A112544(n+1)*A156348(n+1)`
-/

namespace A157497.P4505184819493250922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112544 (n + 1) * A156348 (n + 1)

end

end A157497.P4505184819493250922

/-! ## A157497.P8823048045587274591

`A123275(n+1)*A156348(n+1)`
-/

namespace A157497.P8823048045587274591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123275 (n + 1) * A156348 (n + 1)

end

end A157497.P8823048045587274591

/-! ## A157497.P9588181033766109254

`A127093(n+1)*A156348(n+1)`
-/

namespace A157497.P9588181033766109254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127093 (n + 1) * A156348 (n + 1)

end

end A157497.P9588181033766109254

/-! ## A157497.P3759364226577752708

`A156348(n+1)*A307662(n+1)`
-/

namespace A157497.P3759364226577752708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156348 (n + 1) * A307662 (n + 1)

end

end A157497.P3759364226577752708

/-! ## A157497.P10779846269568779122

`A156348(n+1)*A327856(n+1)`
-/

namespace A157497.P10779846269568779122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156348 (n + 1) * A327856 (n + 1)

end

end A157497.P10779846269568779122

/-! ## A157497.P3422169918639798515

`A156348(n+1)*A334230(n+1)`
-/

namespace A157497.P3422169918639798515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156348 (n + 1) * A334230 (n + 1)

end

end A157497.P3422169918639798515

/-!
# A157499: Denominator of Euler(n, 1/31).

The programs for A157499, there is no canonical definition to state claims against.
-/

/-! ## A157499.P6427005615620222020

`2^val(n+1, 2)*31^n`
-/

namespace A157499.P6427005615620222020
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (n + 1) 2 * 31 ^ n

end

end A157499.P6427005615620222020

/-! ## A157499.P9793531961913664269

`31^n*A006519(n+1)`
-/

namespace A157499.P9793531961913664269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (31 ^ n : ℤ) * A006519 (n + 1)

end

end A157499.P9793531961913664269

/-! ## A157499.P11053929883754860935

`A006519(1+n)*A009975(n)`
-/

namespace A157499.P11053929883754860935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (1 + n) * A009975 n

end

end A157499.P11053929883754860935

/-! ## A157499.P13981783353931411427

`lcm(A006519(n+1), A009975(n))`
-/

namespace A157499.P13981783353931411427
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006519 (n + 1)) (A009975 n)

end

end A157499.P13981783353931411427

/-! ## A157499.P10030680457923443098

`A000079(A007814(n+1))*A009975(n)`
-/

namespace A157499.P10030680457923443098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A007814 (n + 1)).toNat * A009975 n

end

end A157499.P10030680457923443098

