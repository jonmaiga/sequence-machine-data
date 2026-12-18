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
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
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
# A134300: Period 8: repeat [6, -4, 2, -1, 2, -4, 6, -7].

The programs for A134300, the canonical program `A134300.P16992843373973766349` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134300 has offset 0).

The definition of A134300 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A134300.anchor (n : ℕ) : A134300 n = [6, -4, 2, -1, 2, -4, 6, -7].getD (n % 8) 0` in `Proof.A134.A134300`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134300.P16992843373973766349

`ogf((6+2x-2x^2+x^3+7x^4)/(1+x+x^4+x^5))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134300

/-- `ogf((6+2x-2x^2+x^3+7x^4)/(1+x+x^4+x^5))` -/
def P16992843373973766349.Spec : Prop :=
  ∀ n, P16992843373973766349.a n = A134300 n

theorem P16992843373973766349.correct : P16992843373973766349.Spec := by
  intro n
  simp only [A134300]

end A134300

/-!
# A134301: Periodic sequence (0, 2, 6, 2, 0).

The programs for A134301, the canonical program `A134301.P13931516009357709362` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134301 has offset 0).

The definition of A134301 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134301.P13931516009357709362

`a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=2, a(4)=0`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134301

/-- `a(n-5)` -/
def P13931516009357709362.Spec : Prop :=
  ∀ n, (P13931516009357709362.a n : ℤ) = A134301 n

theorem P13931516009357709362.correct : P13931516009357709362.Spec := by
  intro n
  simp only [A134301]

end A134301

/-!
# A134306: Number of shapes of height-balanced AVL trees of height at most 6 with n nodes.

The programs for A134306, there is no canonical definition to state claims against.
-/

/-! ## A134306.P6927114207723482834

`A006265(A028310(n))%A083045(n)`
-/

namespace A134306.P6927114207723482834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006265 (A028310 n).toNat) (A083045 n)

end

end A134306.P6927114207723482834

/-! ## A134306.P5411811384579459402

`A006265(A028310(n))-A073424(A166046(n))`
-/

namespace A134306.P5411811384579459402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006265 (A028310 n).toNat - A073424 (A166046 n).toNat

end

end A134306.P5411811384579459402

/-! ## A134306.P4069962819288224648

`A006265(A028310(n))*A025474(A018834(n+2))`
-/

namespace A134306.P4069962819288224648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006265 (A028310 n).toNat * A025474 (A018834 (n + 2)).toNat

end

end A134306.P4069962819288224648

/-!
# A134307: Primes p such that A^(p-1) == 1 (mod p^2) for some A in the range 2 <= A <= p-1.

The programs for A134307, there is no canonical definition to state claims against.
-/

/-! ## A134307.P3914481154000820733

`A045319(lt[0, A242830(1+n)])`
-/

namespace A134307.P3914481154000820733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242830 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A134307.P3914481154000820733

/-! ## A134307.P11825821798249181870

`A045344(lt[0, A242830(1+n)])`
-/

namespace A134307.P11825821798249181870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242830 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A134307.P11825821798249181870

/-! ## A134307.P782228814618301279

`A065091(lt[0, A242830(n+1)])`
-/

namespace A134307.P782228814618301279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242830 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A134307.P782228814618301279

/-! ## A134307.P12069799330174009489

`A000040(lt[0, A242830(n+1)]+1)`
-/

namespace A134307.P12069799330174009489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242830 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A134307.P12069799330174009489

/-! ## A134307.P15899902564374626718

`A040976(lt[1, A143811(n+1)]+1)+2`
-/

namespace A134307.P15899902564374626718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) + 2

end

end A134307.P15899902564374626718

/-! ## A134307.P18082437233106378024

`p?[A008864(n+2)-A057427(A242830(n+2))]`
-/

namespace A134307.P18082437233106378024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 2) - A057427 (A242830 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A134307.P18082437233106378024

/-! ## A134307.P10538967586204843181

`p?[A000040(n+1)%(A242830(n+1)+A000040(n+1))]`
-/

namespace A134307.P10538967586204843181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) (A242830 (n + 1) + A000040 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A134307.P10538967586204843181

/-! ## A134307.P5021627108439311526

`lt[A185103(n+2), A110560(n)]+2`
-/

namespace A134307.P5021627108439311526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185103 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110560 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A134307.P5021627108439311526

/-! ## A134307.P3678936479432690062

`A110560(lt[A185103(n+2), A110560(n)])`
-/

namespace A134307.P3678936479432690062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185103 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110560 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110560 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A134307.P3678936479432690062

/-! ## A134307.P9811159713687357105

`lt[A250206(n+1), A014973(n+1)]+1`
-/

namespace A134307.P9811159713687357105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014973 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134307.P9811159713687357105

/-! ## A134307.P8270320600176776939

`lt[A250206(n+1), A061006(n+1)]+1`
-/

namespace A134307.P8270320600176776939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061006 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134307.P8270320600176776939

/-! ## A134307.P8455629543206494033

`lt[A250206(n+1), A166260(n+1)]+1`
-/

namespace A134307.P8455629543206494033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250206 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166260 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134307.P8455629543206494033

/-!
# A134308: A007318 * A082137.

The programs for A134308, the canonical program `A134308.P14992044366070988865` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134308 has offset 0).

The definition of A134308 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134308.P12483741119284477256

`2*(T(n-1,k-1)+2*(T(n-1,k)-(T(n-2,k-1)+T(n-2,k))))` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A134308.P12483741119284477256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n a =>
  2 * (SequenceMachineLib.triUpLeft a n + 2 * (SequenceMachineLib.triUp a n - (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUp2 a n)))

end

end A134308.P12483741119284477256

namespace A134308

/-- `2*(T(n-1,k-1)+2*(T(n-1,k)-(T(n-2,k-1)+T(n-2,k))))` -/
def P12483741119284477256.Spec : Prop :=
  ∀ n, P12483741119284477256.a n = A134308 n

end A134308

/-! ## A134308.P13173145492901338920

`ceil(2^(col(n)-1))*A038207(n)`
-/

namespace A134308.P13173145492901338920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - 1 : ℤ)⌉ * A038207 n

end

end A134308.P13173145492901338920

namespace A134308

/-- `ceil(2^(col(n)-1))*A038207(n)` -/
def P13173145492901338920.Spec : Prop :=
  ∀ n, P13173145492901338920.a n = A134308 n

end A134308

/-! ## A134308.P14992044366070988865

`A082137(n)*A130321(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134308

/-- `A082137(n)*A130321(n)` -/
def P14992044366070988865.Spec : Prop :=
  ∀ n, P14992044366070988865.a n = A134308 n

theorem P14992044366070988865.correct : P14992044366070988865.Spec := by
  intro n
  simp only [A134308]

end A134308

/-! ## A134308.P9739578033339411453

`A038207(n)*A232089(n)`
-/

namespace A134308.P9739578033339411453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n * A232089 n

end

end A134308.P9739578033339411453

namespace A134308

/-- `A038207(n)*A232089(n)` -/
def P9739578033339411453.Spec : Prop :=
  ∀ n, P9739578033339411453.a n = A134308 n

end A134308

/-! ## A134308.P14138888653166810961

`A038208(n)/A238303(n)`
-/

namespace A134308.P14138888653166810961
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (A238303 n : ℚ)

end

end A134308.P14138888653166810961

namespace A134308

/-- `A038208(n)/A238303(n)` -/
def P14138888653166810961.Spec : Prop :=
  ∀ n, P14138888653166810961.a n = (A134308 n : ℚ)

end A134308

/-! ## A134308.P1999799602071291708

`lcm(A038207(n), A055372(n))`
-/

namespace A134308.P1999799602071291708
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A038207 n) (A055372 n)

end

end A134308.P1999799602071291708

namespace A134308

/-- `lcm(A038207(n), A055372(n))` -/
def P1999799602071291708.Spec : Prop :=
  ∀ n, (P1999799602071291708.a n : ℤ) = A134308 n

end A134308

/-! ## A134308.P3989476910788145124

`A038208(n)/(2-A010054(n))`
-/

namespace A134308.P3989476910788145124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (2 - A010054 n : ℚ)

end

end A134308.P3989476910788145124

namespace A134308

/-- `A038208(n)/(2-A010054(n))` -/
def P3989476910788145124.Spec : Prop :=
  ∀ n, P3989476910788145124.a n = (A134308 n : ℚ)

end A134308

/-! ## A134308.P11336255281427278184

`A038208(n)/gcd(2, A038220(n))`
-/

namespace A134308.P11336255281427278184
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 n : ℚ) / (Int.gcd 2 (A038220 n) : ℚ)

end

end A134308.P11336255281427278184

namespace A134308

/-- `A038208(n)/gcd(2, A038220(n))` -/
def P11336255281427278184.Spec : Prop :=
  ∀ n, P11336255281427278184.a n = (A134308 n : ℚ)

end A134308

/-! ## A134308.P3690134360076982967

`A038207(n)/A007318(n)*A082137(n)`
-/

namespace A134308.P3690134360076982967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038207 n : ℚ) / (A007318 n : ℚ) * (A082137 n : ℚ)

end

end A134308.P3690134360076982967

namespace A134308

/-- `A038207(n)/A007318(n)*A082137(n)` -/
def P3690134360076982967.Spec : Prop :=
  ∀ n, P3690134360076982967.a n = (A134308 n : ℚ)

end A134308

/-! ## A134308.P2286866624994569843

`A055372(A066182(n+1))`
-/

namespace A134308.P2286866624994569843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055372 (A066182 (n + 1)).toNat

end

end A134308.P2286866624994569843

namespace A134308

/-- `A055372(A066182(n+1))` -/
def P2286866624994569843.Spec : Prop :=
  ∀ n, P2286866624994569843.a n = A134308 n

end A134308

/-!
# A134309: Triangle read by rows, where row n consists of n zeros followed by 2^(n-1).

The programs for A134309, the canonical program `A134309.P6504127793321082185` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134309 has offset 0).

The definition of A134309 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134309.P8325499527742233611

`2*T(n-1,k-1)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A134309.P8325499527742233611
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n

end

end A134309.P8325499527742233611

namespace A134309

/-- `2*T(n-1,k-1)` -/
def P8325499527742233611.Spec : Prop :=
  ∀ n, (P8325499527742233611.a n : ℤ) = A134309 n

end A134309

/-! ## A134309.P6155239758670729894

`T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A134309.P6155239758670729894
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A134309.P6155239758670729894

namespace A134309

/-- `T(n-1,k-1)+T(n-1,k-1)` -/
def P6155239758670729894.Spec : Prop :=
  ∀ n, (P6155239758670729894.a n : ℤ) = A134309 n

end A134309

/-! ## A134309.P1395499601797188928

`Δ[floor(2^(row(n)-1))]`
-/

namespace A134309.P1395499601797188928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134309.P1395499601797188928

namespace A134309

/-- `Δ[floor(2^(row(n)-1))]` -/
def P1395499601797188928.Spec : Prop :=
  ∀ n, P1395499601797188928.a n = A134309 n

end A134309

/-! ## A134309.P14176242297290141304

`Δ[floor(2^row(n)/2)]`
-/

namespace A134309.P14176242297290141304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 ^ SequenceMachineLib.triRow n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134309.P14176242297290141304

namespace A134309

/-- `Δ[floor(2^row(n)/2)]` -/
def P14176242297290141304.Spec : Prop :=
  ∀ n, P14176242297290141304.a n = A134309 n

end A134309

/-! ## A134309.P7988295557494289127

`ceil(Δ[2^row(n)/2])`
-/

namespace A134309.P7988295557494289127
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.triRow n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈f1 (n + 1) - f1 n⌉

end

end A134309.P7988295557494289127

namespace A134309

/-- `ceil(Δ[2^row(n)/2])` -/
def P7988295557494289127.Spec : Prop :=
  ∀ n, P7988295557494289127.a n = A134309 n

end A134309

/-! ## A134309.P14729355208140490680

`lcm(ceil(2^(col(n)-1)), T(n-1,k-1))` with `a(0)=1`
-/

namespace A134309.P14729355208140490680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm ⌈(2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - 1 : ℤ)⌉ ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ)

end

end A134309.P14729355208140490680

namespace A134309

/-- `lcm(ceil(2^(col(n)-1)), T(n-1,k-1))` -/
def P14729355208140490680.Spec : Prop :=
  ∀ n, (P14729355208140490680.a n : ℤ) = A134309 n

end A134309

/-! ## A134309.P11167728011205966818

`ceil(2^(col(n)-1))*Δ[row(n)]`
-/

namespace A134309.P11167728011205966818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - 1 : ℤ)⌉ * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A134309.P11167728011205966818

namespace A134309

/-- `ceil(2^(col(n)-1))*Δ[row(n)]` -/
def P11167728011205966818.Spec : Prop :=
  ∀ n, P11167728011205966818.a n = A134309 n

end A134309

/-! ## A134309.P8771064668816156037

`2*a(n-round(sqrt(2*n)))` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A134309.P8771064668816156037
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n a =>
  2 * a ((n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

end

end A134309.P8771064668816156037

namespace A134309

/-- `2*a(n-round(sqrt(2*n)))` -/
def P8771064668816156037.Spec : Prop :=
  ∀ n, (P8771064668816156037.a n : ℤ) = A134309 n

end A134309

/-! ## A134309.P6833014612886438284

`Δ[A131577(row(n))]`
-/

namespace A134309.P6833014612886438284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (SequenceMachineLib.triRow n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134309.P6833014612886438284

namespace A134309

/-- `Δ[A131577(row(n))]` -/
def P6833014612886438284.Spec : Prop :=
  ∀ n, P6833014612886438284.a n = A134309 n

end A134309

/-! ## A134309.P6504127793321082185

`ceil(A130123(n)/2)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A134309

/-- `ceil(A130123(n)/2)` -/
def P6504127793321082185.Spec : Prop :=
  ∀ n, P6504127793321082185.a n = A134309 n

theorem P6504127793321082185.correct : P6504127793321082185.Spec := by
  intro n
  simp only [A134309]

end A134309

/-! ## A134309.P11835119946958439095

`ceil(A131436(n+1)/4)`
-/

namespace A134309.P11835119946958439095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A131436 (n + 1) : ℚ) / 4⌉

end

end A134309.P11835119946958439095

namespace A134309

/-- `ceil(A131436(n+1)/4)` -/
def P11835119946958439095.Spec : Prop :=
  ∀ n, P11835119946958439095.a n = A134309 n

end A134309

/-! ## A134309.P13724843750146279855

`A134315(n)-a(n-1)` with `a(0)=1`
-/

namespace A134309.P13724843750146279855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A134315 n - a (n - 1)

end

end A134309.P13724843750146279855

namespace A134309

/-- `A134315(n)-a(n-1)` -/
def P13724843750146279855.Spec : Prop :=
  ∀ n, P13724843750146279855.a n = A134309 n

end A134309

/-! ## A134309.P2854851406729424977

`Δ[floor(2^(A003056(n)-1))]`
-/

namespace A134309.P2854851406729424977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (A003056 n - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134309.P2854851406729424977

namespace A134309

/-- `Δ[floor(2^(A003056(n)-1))]` -/
def P2854851406729424977.Spec : Prop :=
  ∀ n, P2854851406729424977.a n = A134309 n

end A134309

/-! ## A134309.P2412009258472036161

`char[∑[n-1]]*A053120(n)`
-/

namespace A134309.P2412009258472036161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A053120 n

end

end A134309.P2412009258472036161

namespace A134309

/-- `char[∑[n-1]]*A053120(n)` -/
def P2412009258472036161.Spec : Prop :=
  ∀ n, P2412009258472036161.a n = A134309 n

end A134309

/-! ## A134309.P6027164503808955307

`Δ[A034008(round(sqrt(2*(n+1))))]`
-/

namespace A134309.P6027164503808955307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034008 (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134309.P6027164503808955307

namespace A134309

/-- `Δ[A034008(round(sqrt(2*(n+1))))]` -/
def P6027164503808955307.Spec : Prop :=
  ∀ n, P6027164503808955307.a n = A134309 n

end A134309

/-! ## A134309.P8510807360255634989

`Δ[a(n-1)*A035214(n)]` with `a(0)=0, a(1)=1`
-/

namespace A134309.P8510807360255634989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) * A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134309.P8510807360255634989

namespace A134309

/-- `Δ[a(n-1)*A035214(n)]` -/
def P8510807360255634989.Spec : Prop :=
  ∀ n, P8510807360255634989.a n = A134309 n

end A134309

/-! ## A134309.P3874473081723285184

`A131577(A134402(n))`
-/

namespace A134309.P3874473081723285184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (A134402 n).toNat

end

end A134309.P3874473081723285184

namespace A134309

/-- `A131577(A134402(n))` -/
def P3874473081723285184.Spec : Prop :=
  ∀ n, P3874473081723285184.a n = A134309 n

end A134309

/-! ## A134309.P6274539200004378274

`A166444(A127648(n))`
-/

namespace A134309.P6274539200004378274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166444 (A127648 n).toNat

end

end A134309.P6274539200004378274

namespace A134309

/-- `A166444(A127648(n))` -/
def P6274539200004378274.Spec : Prop :=
  ∀ n, P6274539200004378274.a n = A134309 n

end A134309

/-! ## A134309.P6852771291402888164

`Δ[A056469(A003056(n))]`
-/

namespace A134309.P6852771291402888164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056469 (A003056 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134309.P6852771291402888164

namespace A134309

/-- `Δ[A056469(A003056(n))]` -/
def P6852771291402888164.Spec : Prop :=
  ∀ n, P6852771291402888164.a n = A134309 n

end A134309

/-!
# A134310: (A000012 * A134309 + A134309 * A000012) - A000012, where the sequences are interpreted as lower triangular matrices.

The programs for A134310, the canonical program `A134310.P5762516781671223903` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134310 has offset 0).

The definition of A134310 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134310.P18022853385480090843

`floor(cosh(log(A099627(n))))`
-/

namespace A134310.P18022853385480090843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log (A099627 n : ℝ))⌋

end

end A134310.P18022853385480090843

namespace A134310

/-- `floor(cosh(log(A099627(n))))` -/
def P18022853385480090843.Spec : Prop :=
  ∀ n, P18022853385480090843.a n = A134310 n

end A134310

/-! ## A134310.P18052401396640240085

`floor(cosh(log(A173786(n)-1)))`
-/

namespace A134310.P18052401396640240085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.cosh (Real.log (A173786 n - 1 : ℝ))⌋

end

end A134310.P18052401396640240085

namespace A134310

/-- `floor(cosh(log(A173786(n)-1)))` -/
def P18052401396640240085.Spec : Prop :=
  ∀ n, P18052401396640240085.a n = A134310 n

end A134310

/-! ## A134310.P14733628213044777424

`A099627(n-round(sqrt(2*n)))`
-/

namespace A134310.P14733628213044777424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099627 ((n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

end

end A134310.P14733628213044777424

namespace A134310

/-- `A099627(n-round(sqrt(2*n)))` -/
def P14733628213044777424.Spec : Prop :=
  ∀ n, P14733628213044777424.a n = A134310 n

end A134310

/-! ## A134310.P12624851123840775406

`floor(A099627(round(sqrt(n²+1)))/2)`
-/

namespace A134310.P12624851123840775406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A099627 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / 2⌋

end

end A134310.P12624851123840775406

namespace A134310

/-- `floor(A099627(round(sqrt(n²+1)))/2)` -/
def P12624851123840775406.Spec : Prop :=
  ∀ n, P12624851123840775406.a n = A134310 n

end A134310

/-! ## A134310.P14305518207863242165

`A048645(n-round(sqrt(2*n))+2)-1`
-/

namespace A134310.P14305518207863242165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048645 ((n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + 2).toNat - 1

end

end A134310.P14305518207863242165

namespace A134310

/-- `A048645(n-round(sqrt(2*n))+2)-1` -/
def P14305518207863242165.Spec : Prop :=
  ∀ n, P14305518207863242165.a n = A134310 n

end A134310

/-! ## A134310.P5762516781671223903

`A173786(n-A123578(n))-1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A134310

/-- `A173786(n-A123578(n))-1` -/
def P5762516781671223903.Spec : Prop :=
  ∀ n, P5762516781671223903.a n = A134310 n

theorem P5762516781671223903.correct : P5762516781671223903.Spec := by
  intro n
  simp only [A134310]

end A134310

/-! ## A134310.P11666340717513780733

`ceil(A048645(n+2)/A020639(A257255(n+1)))-1`
-/

namespace A134310.P11666340717513780733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A048645 (n + 2) : ℚ) / (A020639 (A257255 (n + 1)).toNat : ℚ)⌉ - 1

end

end A134310.P11666340717513780733

namespace A134310

/-- `ceil(A048645(n+2)/A020639(A257255(n+1)))-1` -/
def P11666340717513780733.Spec : Prop :=
  ∀ n, P11666340717513780733.a n = A134310 n

end A134310

/-! ## A134310.P5911859233898157388

`A065033(A099627(n)-1)`
-/

namespace A134310.P5911859233898157388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A099627 n - 1).toNat

end

end A134310.P5911859233898157388

namespace A134310

/-- `A065033(A099627(n)-1)` -/
def P5911859233898157388.Spec : Prop :=
  ∀ n, P5911859233898157388.a n = A134310 n

end A134310

/-! ## A134310.P12104449195818387336

`A003602(or(1, abs(2-A099627(n))))`
-/

namespace A134310.P12104449195818387336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (Int.lor 1 |2 - A099627 n|).toNat

end

end A134310.P12104449195818387336

namespace A134310

/-- `A003602(or(1, abs(2-A099627(n))))` -/
def P12104449195818387336.Spec : Prop :=
  ∀ n, P12104449195818387336.a n = A134310 n

end A134310

/-!
# A134311: Row sums of triangle A134310.

The programs for A134311, the canonical program `A134311.P17761857516952221676` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134311 has offset 0).

The definition of A134311 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134311.P17761857516952221676

`ogf((1-4x+8x^2-8x^3+2x^4)/(1-6x+13x^2-12x^3+4x^4))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134311

/-- `ogf((1-4x+8x^2-8x^3+2x^4)/(1-6x+13x^2-12x^3+4x^4))` -/
def P17761857516952221676.Spec : Prop :=
  ∀ n, P17761857516952221676.a n = A134311 n

theorem P17761857516952221676.correct : P17761857516952221676.Spec := by
  intro n
  simp only [A134311]

end A134311

/-! ## A134311.P15050776646154984934

`∑[ogf((1-2x+2x^2-2x^3)/(1-4x+4x^2))]-n`
-/

namespace A134311.P15050776646154984934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2, -2] [1, -4, 4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A134311.P15050776646154984934

namespace A134311

/-- `∑[ogf((1-2x+2x^2-2x^3)/(1-4x+4x^2))]-n` -/
def P15050776646154984934.Spec : Prop :=
  ∀ n, P15050776646154984934.a n = A134311 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15050776646154984934.correct : P15050776646154984934.Spec := by
  sequence_tactic Tactics.keepers_merged [A134311] [A134311.P15050776646154984934.f1, A134311.P15050776646154984934.a, A134311.P17761857516952221676.a] []

end A134311

/-! ## A134311.P538118759189282240

`∑[floor((n+4)*2^(n-2))]-n`
-/

namespace A134311.P538118759189282240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 4 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A134311.P538118759189282240

namespace A134311

/-- `∑[floor((n+4)*2^(n-2))]-n` -/
def P538118759189282240.Spec : Prop :=
  ∀ n, P538118759189282240.a n = A134311 n

end A134311

/-! ## A134311.P8405981379148396786

`record[A087447(n)-n]`
-/

namespace A134311.P8405981379148396786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087447 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134311.P8405981379148396786

namespace A134311

/-- `record[A087447(n)-n]` -/
def P8405981379148396786.Spec : Prop :=
  ∀ n, P8405981379148396786.a n = A134311 n

end A134311

/-! ## A134311.P148767110166284100

`abs(n-∑[A131352(n)])`
-/

namespace A134311.P148767110166284100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131352 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j|

end

end A134311.P148767110166284100

namespace A134311

/-- `abs(n-∑[A131352(n)])` -/
def P148767110166284100.Spec : Prop :=
  ∀ n, P148767110166284100.a n = A134311 n

end A134311

/-! ## A134311.P1842983856679666932

`∑[2*A045891(n)-1]`
-/

namespace A134311.P1842983856679666932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A045891 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134311.P1842983856679666932

namespace A134311

/-- `∑[2*A045891(n)-1]` -/
def P1842983856679666932.Spec : Prop :=
  ∀ n, P1842983856679666932.a n = A134311 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1842983856679666932.correct : P1842983856679666932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134311, Nat.add_sub_cancel, A134311.P1842983856679666932.f1, A134311.P1842983856679666932.a, A134311.P17761857516952221676.a, A045891, A045891.P15686489490705584355.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, 8, -8, 2] [1, -6, 13, -12, 4] [1] [1, -6, 13, -12, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 3, -1] [1, -4, 4] [1, -1] [1, -5, 8, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A134311

/-! ## A134311.P17728560367115333373

`∑[∑[2*A034007(n)]-1]`
-/

namespace A134311.P17728560367115333373
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A034007 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134311.P17728560367115333373

namespace A134311

/-- `∑[∑[2*A034007(n)]-1]` -/
def P17728560367115333373.Spec : Prop :=
  ∀ n, P17728560367115333373.a n = A134311 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17728560367115333373.correct : P17728560367115333373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134311] [A134311.P17728560367115333373.f2, A134311.P17728560367115333373.f1, A134311.P17728560367115333373.a, A134311.P17761857516952221676.a] [A034007, A034007.P5421001101609535541.a]

end A134311

/-! ## A134311.P8647310837295241264

`record[(n+2)/2*A011782(n)-n]`
-/

namespace A134311.P8647310837295241264
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * (A011782 n : ℚ) - (n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134311.P8647310837295241264

namespace A134311

/-- `record[(n+2)/2*A011782(n)-n]` -/
def P8647310837295241264.Spec : Prop :=
  ∀ n, P8647310837295241264.a n = (A134311 n : ℚ)

end A134311

/-! ## A134311.P2520936250392974196

`record[Δ[A057711(n)]-n]`
-/

namespace A134311.P2520936250392974196
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057711 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134311.P2520936250392974196

namespace A134311

/-- `record[Δ[A057711(n)]-n]` -/
def P2520936250392974196.Spec : Prop :=
  ∀ n, P2520936250392974196.a n = A134311 n

end A134311

/-! ## A134311.P6503351676128658415

`record[Δ[n*A166444(n)]-n]`
-/

namespace A134311.P6503351676128658415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A166444 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134311.P6503351676128658415

namespace A134311

/-- `record[Δ[n*A166444(n)]-n]` -/
def P6503351676128658415.Spec : Prop :=
  ∀ n, P6503351676128658415.a n = A134311 n

end A134311

/-! ## A134311.P10176547544556103967

`round(A328890(n+1)/2-n)`
-/

namespace A134311.P10176547544556103967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A328890 (n + 1) : ℚ) / 2 - (n : ℚ))

end

end A134311.P10176547544556103967

namespace A134311

/-- `round(A328890(n+1)/2-n)` -/
def P10176547544556103967.Spec : Prop :=
  ∀ n, P10176547544556103967.a n = A134311 n

end A134311

/-! ## A134311.P4821371489832030080

`(A001792(n+1)-A065475(2*n+1))/2`
-/

namespace A134311.P4821371489832030080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001792 (n + 1) - A065475 (2 * n + 1) : ℚ) / 2

end

end A134311.P4821371489832030080

namespace A134311

/-- `(A001792(n+1)-A065475(2*n+1))/2` -/
def P4821371489832030080.Spec : Prop :=
  ∀ n, P4821371489832030080.a n = (A134311 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4821371489832030080.correct : P4821371489832030080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134311] [A134311.P4821371489832030080.a, A134311.P17761857516952221676.a] [A001792, A001792.P8277491211121309808.a, A065475, A065475.P2637304413385993180.a]

end A134311

/-!
# A134312: A097806 * A134309.

The programs for A134312, the canonical program `A134312.P1287057998980359310` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134312 has offset 0).

The definition of A134312 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134312.P7352315246658639915

`2*T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0, a(4)=1`
-/

namespace A134312.P7352315246658639915
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0, 1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n

end

end A134312.P7352315246658639915

namespace A134312

/-- `2*T(n-1,k-1)` -/
def P7352315246658639915.Spec : Prop :=
  ∀ n, (P7352315246658639915.a n : ℤ) = A134312 n

end A134312

/-! ## A134312.P16460132865850312776

`T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0, a(4)=1`
-/

namespace A134312.P16460132865850312776
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A134312.P16460132865850312776

namespace A134312

/-- `T(n-1,k-1)+T(n-1,k-1)` -/
def P16460132865850312776.Spec : Prop :=
  ∀ n, (P16460132865850312776.a n : ℤ) = A134312 n

end A134312

/-! ## A134312.P12642335100106001039

`(T(n,k-1)+T(n-1,k))*(col(n)+2-row(n))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A134312.P12642335100106001039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  (SequenceMachineLib.triLeft a n + SequenceMachineLib.triUp a n) * ((SequenceMachineLib.triCol n + 2 : ℤ) - (SequenceMachineLib.triRow n : ℤ))

end

end A134312.P12642335100106001039

namespace A134312

/-- `(T(n,k-1)+T(n-1,k))*(col(n)+2-row(n))` -/
def P12642335100106001039.Spec : Prop :=
  ∀ n, P12642335100106001039.a n = A134312 n

end A134312

/-! ## A134312.P12575091969085604096

`2*a(n-round(sqrt(2*n)))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0, a(4)=1`
-/

namespace A134312.P12575091969085604096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0, 1] fun n a =>
  2 * a ((n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

end

end A134312.P12575091969085604096

namespace A134312

/-- `2*a(n-round(sqrt(2*n)))` -/
def P12575091969085604096.Spec : Prop :=
  ∀ n, (P12575091969085604096.a n : ℤ) = A134312 n

end A134312

/-! ## A134312.P4111318010102077214

`round(2^abs(A128064(n+1))/4)`
-/

namespace A134312.P4111318010102077214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ (|A128064 (n + 1)| : ℤ) / 4)

end

end A134312.P4111318010102077214

namespace A134312

/-- `round(2^abs(A128064(n+1))/4)` -/
def P4111318010102077214.Spec : Prop :=
  ∀ n, P4111318010102077214.a n = A134312 n

end A134312

/-! ## A134312.P1287057998980359310

`A166444(A144217(n+2))`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A134312

/-- `A166444(A144217(n+2))` -/
def P1287057998980359310.Spec : Prop :=
  ∀ n, P1287057998980359310.a n = A134312 n

theorem P1287057998980359310.correct : P1287057998980359310.Spec := by
  intro n
  simp only [A134312]

end A134312

/-! ## A134312.P14612195203894826768

`A097806(n)*A136523(n)`
-/

namespace A134312.P14612195203894826768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 n * A136523 n

end

end A134312.P14612195203894826768

namespace A134312

/-- `A097806(n)*A136523(n)` -/
def P14612195203894826768.Spec : Prop :=
  ∀ n, P14612195203894826768.a n = A134312 n

end A134312

/-! ## A134312.P12211208330354984446

`A097806(n)*A232089(n)`
-/

namespace A134312.P12211208330354984446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 n * A232089 n

end

end A134312.P12211208330354984446

namespace A134312

/-- `A097806(n)*A232089(n)` -/
def P12211208330354984446.Spec : Prop :=
  ∀ n, P12211208330354984446.a n = A134312 n

end A134312

/-! ## A134312.P13517664623630647199

`lcm(A136523(n), A167374(n))`
-/

namespace A134312.P13517664623630647199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A136523 n) (A167374 n)

end

end A134312.P13517664623630647199

namespace A134312

/-- `lcm(A136523(n), A167374(n))` -/
def P13517664623630647199.Spec : Prop :=
  ∀ n, (P13517664623630647199.a n : ℤ) = A134312 n

end A134312

/-! ## A134312.P9622866219762462527

`A134315(n+1)/A001404(n)`
-/

namespace A134312.P9622866219762462527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A001404 n : ℚ)

end

end A134312.P9622866219762462527

namespace A134312

/-- `A134315(n+1)/A001404(n)` -/
def P9622866219762462527.Spec : Prop :=
  ∀ n, P9622866219762462527.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P16002371979324444264

`A134315(n+1)/A048004(n)`
-/

namespace A134312.P16002371979324444264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A048004 n : ℚ)

end

end A134312.P16002371979324444264

namespace A134312

/-- `A134315(n+1)/A048004(n)` -/
def P16002371979324444264.Spec : Prop :=
  ∀ n, P16002371979324444264.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P9947889761085042288

`A134315(n+1)/A052509(n)`
-/

namespace A134312.P9947889761085042288
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A052509 n : ℚ)

end

end A134312.P9947889761085042288

namespace A134312

/-- `A134315(n+1)/A052509(n)` -/
def P9947889761085042288.Spec : Prop :=
  ∀ n, P9947889761085042288.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P11990890690190178503

`A134315(n+1)/A089688(n)`
-/

namespace A134312.P11990890690190178503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A089688 n : ℚ)

end

end A134312.P11990890690190178503

namespace A134312

/-- `A134315(n+1)/A089688(n)` -/
def P11990890690190178503.Spec : Prop :=
  ∀ n, P11990890690190178503.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P15111433488921873087

`A134315(n+1)/A092905(n)`
-/

namespace A134312.P15111433488921873087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A092905 n : ℚ)

end

end A134312.P15111433488921873087

namespace A134312

/-- `A134315(n+1)/A092905(n)` -/
def P15111433488921873087.Spec : Prop :=
  ∀ n, P15111433488921873087.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P470245210031197457

`A134315(n+1)/A103923(n)`
-/

namespace A134312.P470245210031197457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A103923 n : ℚ)

end

end A134312.P470245210031197457

namespace A134312

/-- `A134315(n+1)/A103923(n)` -/
def P470245210031197457.Spec : Prop :=
  ∀ n, P470245210031197457.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P9489419534768717652

`A134309(n+1-A051340(n+1))`
-/

namespace A134312.P9489419534768717652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134309 ((n + 1 : ℤ) - A051340 (n + 1)).toNat

end

end A134312.P9489419534768717652

namespace A134312

/-- `A134309(n+1-A051340(n+1))` -/
def P9489419534768717652.Spec : Prop :=
  ∀ n, P9489419534768717652.a n = A134312 n

end A134312

/-! ## A134312.P578372226796744900

`A134315(n+1)/A114292(n)`
-/

namespace A134312.P578372226796744900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A114292 n : ℚ)

end

end A134312.P578372226796744900

namespace A134312

/-- `A134315(n+1)/A114292(n)` -/
def P578372226796744900.Spec : Prop :=
  ∀ n, P578372226796744900.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P13310446583421219194

`A134315(n+1)/A140996(n)`
-/

namespace A134312.P13310446583421219194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A140996 n : ℚ)

end

end A134312.P13310446583421219194

namespace A134312

/-- `A134315(n+1)/A140996(n)` -/
def P13310446583421219194.Spec : Prop :=
  ∀ n, P13310446583421219194.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P16121485519465564039

`A134315(n+1)/A140998(n)`
-/

namespace A134312.P16121485519465564039
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134315 (n + 1) : ℚ) / (A140998 n : ℚ)

end

end A134312.P16121485519465564039

namespace A134312

/-- `A134315(n+1)/A140998(n)` -/
def P16121485519465564039.Spec : Prop :=
  ∀ n, P16121485519465564039.a n = (A134312 n : ℚ)

end A134312

/-! ## A134312.P10279535101661572728

`floor(ratio[ratio[A099594(n)+1]])`
-/

namespace A134312.P10279535101661572728
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099594 n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) / f1 n⌋

end

end A134312.P10279535101661572728

namespace A134312

/-- `floor(ratio[ratio[A099594(n)+1]])` -/
def P10279535101661572728.Spec : Prop :=
  ∀ n, P10279535101661572728.a n = A134312 n

end A134312

/-!
# A134314: First differences of A134429.

The programs for A134314, the canonical program `A134314.P16775477535399717095` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134314 has offset 0).

The definition of A134314 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134314.P13215423731259934010

`ogf((-8-8x-8x^2)/(1+2x+2x^2+2x^3+x^4))`
-/

namespace A134314.P13215423731259934010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-8, -8, -8] [1, 2, 2, 2, 1] n

end

end A134314.P13215423731259934010

namespace A134314

/-- `ogf((-8-8x-8x^2)/(1+2x+2x^2+2x^3+x^4))` -/
def P13215423731259934010.Spec : Prop :=
  ∀ n, P13215423731259934010.a n = A134314 n

end A134314

/-! ## A134314.P16775477535399717095

`A134429(n+1)-A134429(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134314

/-- `A134429(n+1)-A134429(n)` -/
def P16775477535399717095.Spec : Prop :=
  ∀ n, P16775477535399717095.a n = A134314 n

theorem P16775477535399717095.correct : P16775477535399717095.Spec := by
  intro n
  simp only [A134314]

end A134314

/-! ## A134314.P4767168618496204135

`Δ[Δ[xor(n, Δ[xor(1, n)])]]`
-/

namespace A134314.P4767168618496204135
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134314.P4767168618496204135

namespace A134314

/-- `Δ[Δ[xor(n, Δ[xor(1, n)])]]` -/
def P4767168618496204135.Spec : Prop :=
  ∀ n, P4767168618496204135.a n = A134314 n

end A134314

/-! ## A134314.P3096842128214605056

`Δ[or(4, (2*n+1)*(1-4/2)^n)]`
-/

namespace A134314.P3096842128214605056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) * (1 - (4 : ℚ) / 2) ^ n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134314.P3096842128214605056

namespace A134314

/-- `Δ[or(4, (2*n+1)*(1-4/2)^n)]` -/
def P3096842128214605056.Spec : Prop :=
  ∀ n, P3096842128214605056.a n = A134314 n

end A134314

/-! ## A134314.P5305706016311849062

`Δ[A134429(n)]`
-/

namespace A134314.P5305706016311849062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134429 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134314.P5305706016311849062

namespace A134314

/-- `Δ[A134429(n)]` -/
def P5305706016311849062.Spec : Prop :=
  ∀ n, P5305706016311849062.a n = A134314 n

/-- Found by the tactic `unfold`. -/
theorem P5305706016311849062.correct : P5305706016311849062.Spec := by
  intro n
  simp only [A134314, Nat.add_sub_cancel, A134314.P5305706016311849062.f1, A134314.P5305706016311849062.a, A134314.P16775477535399717095.a, SequenceMachineLib.memo_apply]

end A134314

/-! ## A134314.P8632524595819773800

`Δ[2*or(3, A038608(n))]`
-/

namespace A134314.P8632524595819773800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.lor 3 (A038608 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134314.P8632524595819773800

namespace A134314

/-- `Δ[2*or(3, A038608(n))]` -/
def P8632524595819773800.Spec : Prop :=
  ∀ n, P8632524595819773800.a n = A134314 n

end A134314

/-! ## A134314.P10229780040128171331

`Δ[2*or(3, A131738(n))]`
-/

namespace A134314.P10229780040128171331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.lor 3 (A131738 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134314.P10229780040128171331

namespace A134314

/-- `Δ[2*or(3, A131738(n))]` -/
def P10229780040128171331.Spec : Prop :=
  ∀ n, P10229780040128171331.a n = A134314 n

end A134314

/-! ## A134314.P3182059555489501673

`(A084099(n+1)+A004277(n+1))*A280560(n+1)`
-/

namespace A134314.P3182059555489501673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A084099 (n + 1) + A004277 (n + 1)) * A280560 (n + 1)

end

end A134314.P3182059555489501673

namespace A134314

/-- `(A084099(n+1)+A004277(n+1))*A280560(n+1)` -/
def P3182059555489501673.Spec : Prop :=
  ∀ n, P3182059555489501673.a n = A134314 n

end A134314

/-! ## A134314.P242712114189264457

`A004525(n+1)*A022144(n+1)/A038608(n+1)`
-/

namespace A134314.P242712114189264457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004525 (n + 1) * A022144 (n + 1) : ℚ) / (A038608 (n + 1) : ℚ)

end

end A134314.P242712114189264457

namespace A134314

/-- `A004525(n+1)*A022144(n+1)/A038608(n+1)` -/
def P242712114189264457.Spec : Prop :=
  ∀ n, P242712114189264457.a n = (A134314 n : ℚ)

end A134314

/-!
# A134315: A134309 * A097806.

The programs for A134315, the canonical program `A134315.P18118181357833699062` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134315 has offset 1).

The definition of A134315 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134315.P15623372270996897243

`2*T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A134315.P15623372270996897243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n

end

end A134315.P15623372270996897243

namespace A134315

/-- `2*T(n-1,k-1)` -/
def P15623372270996897243.Spec : Prop :=
  ∀ n, (P15623372270996897243.a n : ℤ) = A134315 (n + 1)

end A134315

/-! ## A134315.P1553797360492549136

`T(n-1,k-1)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A134315.P1553797360492549136
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpLeft a n

end

end A134315.P1553797360492549136

namespace A134315

/-- `T(n-1,k-1)+T(n-1,k-1)` -/
def P1553797360492549136.Spec : Prop :=
  ∀ n, (P1553797360492549136.a n : ℤ) = A134315 (n + 1)

end A134315

/-! ## A134315.P18049077855573372592

`2*a(n-round(sqrt(2*n)))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A134315.P18049077855573372592
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 0] fun n a =>
  2 * a ((n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

end

end A134315.P18049077855573372592

namespace A134315

/-- `2*a(n-round(sqrt(2*n)))` -/
def P18049077855573372592.Spec : Prop :=
  ∀ n, (P18049077855573372592.a n : ℤ) = A134315 (n + 1)

end A134315

/-! ## A134315.P11612015815831628710

`char[C(ceil(n/2), 2)+n]*A193820(n)`
-/

namespace A134315.P11612015815831628710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2 + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A193820 n

end

end A134315.P11612015815831628710

namespace A134315

/-- `char[C(ceil(n/2), 2)+n]*A193820(n)` -/
def P11612015815831628710.Spec : Prop :=
  ∀ n, P11612015815831628710.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P18118181357833699062

`A158780(A132774(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A134315

/-- `A158780(A132774(n+1))` -/
def P18118181357833699062.Spec : Prop :=
  ∀ n, P18118181357833699062.a n = A134315 (n + 1)

theorem P18118181357833699062.correct : P18118181357833699062.Spec := by
  intro n
  simp only [A134315, Nat.add_sub_cancel]

end A134315

/-! ## A134315.P403961939337725834

`A001404(n)*A134312(n)`
-/

namespace A134315.P403961939337725834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001404 n * A134312 n

end

end A134315.P403961939337725834

namespace A134315

/-- `A001404(n)*A134312(n)` -/
def P403961939337725834.Spec : Prop :=
  ∀ n, P403961939337725834.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P10372005174935748330

`A048004(n)*A134312(n)`
-/

namespace A134315.P10372005174935748330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048004 n * A134312 n

end

end A134315.P10372005174935748330

namespace A134315

/-- `A048004(n)*A134312(n)` -/
def P10372005174935748330.Spec : Prop :=
  ∀ n, P10372005174935748330.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P18321968506958658036

`A052509(n)*A134312(n)`
-/

namespace A134315.P18321968506958658036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052509 n * A134312 n

end

end A134315.P18321968506958658036

namespace A134315

/-- `A052509(n)*A134312(n)` -/
def P18321968506958658036.Spec : Prop :=
  ∀ n, P18321968506958658036.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P11709254871398775103

`A089688(n)*A134312(n)`
-/

namespace A134315.P11709254871398775103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089688 n * A134312 n

end

end A134315.P11709254871398775103

namespace A134315

/-- `A089688(n)*A134312(n)` -/
def P11709254871398775103.Spec : Prop :=
  ∀ n, P11709254871398775103.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P8969668817306276441

`A092905(n)*A134312(n)`
-/

namespace A134315.P8969668817306276441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092905 n * A134312 n

end

end A134315.P8969668817306276441

namespace A134315

/-- `A092905(n)*A134312(n)` -/
def P8969668817306276441.Spec : Prop :=
  ∀ n, P8969668817306276441.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P5163408528526408849

`A103923(n)*A134312(n)`
-/

namespace A134315.P5163408528526408849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103923 n * A134312 n

end

end A134315.P5163408528526408849

namespace A134315

/-- `A103923(n)*A134312(n)` -/
def P5163408528526408849.Spec : Prop :=
  ∀ n, P5163408528526408849.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P11297581041301485339

`A114114(n)*A134312(n)`
-/

namespace A134315.P11297581041301485339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114114 n * A134312 n

end

end A134315.P11297581041301485339

namespace A134315

/-- `A114114(n)*A134312(n)` -/
def P11297581041301485339.Spec : Prop :=
  ∀ n, P11297581041301485339.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P11607094082008055587

`abs(Δ[A134309(n)])`
-/

namespace A134315.P11607094082008055587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134309 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A134315.P11607094082008055587

namespace A134315

/-- `abs(Δ[A134309(n)])` -/
def P11607094082008055587.Spec : Prop :=
  ∀ n, P11607094082008055587.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P10954730672268931814

`abs(floor(Δ[A130123(n)/2]))`
-/

namespace A134315.P10954730672268931814
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130123 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊f1 (n + 1) - f1 n⌋|

end

end A134315.P10954730672268931814

namespace A134315

/-- `abs(floor(Δ[A130123(n)/2]))` -/
def P10954730672268931814.Spec : Prop :=
  ∀ n, P10954730672268931814.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P4477282849231950113

`A134309(char[comp[∑[n-1]]]+n)`
-/

namespace A134315.P4477282849231950113
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134309 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A134315.P4477282849231950113

namespace A134315

/-- `A134309(char[comp[∑[n-1]]]+n)` -/
def P4477282849231950113.Spec : Prop :=
  ∀ n, P4477282849231950113.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P13926075043111709368

`A134309(n+1)+A134309(n)`
-/

namespace A134315.P13926075043111709368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134309 (n + 1) + A134309 n

end

end A134315.P13926075043111709368

namespace A134315

/-- `A134309(n+1)+A134309(n)` -/
def P13926075043111709368.Spec : Prop :=
  ∀ n, P13926075043111709368.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P4632038660419132635

`A193787(n+1)+A193787(n)-A007318(n+1)`
-/

namespace A134315.P4632038660419132635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193787 (n + 1) + (A193787 n - A007318 (n + 1))

end

end A134315.P4632038660419132635

namespace A134315

/-- `A193787(n+1)+A193787(n)-A007318(n+1)` -/
def P4632038660419132635.Spec : Prop :=
  ∀ n, P4632038660419132635.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P10785167990455574795

`A114292(n)*A134312(n)`
-/

namespace A134315.P10785167990455574795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114292 n * A134312 n

end

end A134315.P10785167990455574795

namespace A134315

/-- `A114292(n)*A134312(n)` -/
def P10785167990455574795.Spec : Prop :=
  ∀ n, P10785167990455574795.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P16810610098366486149

`A134312(n)*A140996(n)`
-/

namespace A134315.P16810610098366486149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134312 n * A140996 n

end

end A134315.P16810610098366486149

namespace A134315

/-- `A134312(n)*A140996(n)` -/
def P16810610098366486149.Spec : Prop :=
  ∀ n, P16810610098366486149.a n = A134315 (n + 1)

end A134315

/-! ## A134315.P4448237449348484921

`A134312(n)*A140998(n)`
-/

namespace A134315.P4448237449348484921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134312 n * A140998 n

end

end A134315.P4448237449348484921

namespace A134315

/-- `A134312(n)*A140998(n)` -/
def P4448237449348484921.Spec : Prop :=
  ∀ n, P4448237449348484921.a n = A134315 (n + 1)

end A134315

/-!
# A134316: a(n) = index of first derangement of 1..n (n>=2).

The programs for A134316, the canonical program `A134316.P9027486169868280772` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134316 has offset 2).

The definition of A134316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134316.P9027486169868280772

`a(n-2)+(n+1)!` with `a(0)=2, a(1)=4`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134316

/-- `a(n-2)+(n+1)!` -/
def P9027486169868280772.Spec : Prop :=
  ∀ n, (P9027486169868280772.a n : ℤ) = A134316 (n + 2)

theorem P9027486169868280772.correct : P9027486169868280772.Spec := by
  intro n
  simp only [A134316, Nat.add_sub_cancel]

end A134316

/-! ## A134316.P6983494334628176058

`a(n-2)+(n+1)*(a(n-1)-a(n-3))` with `a(0)=2, a(1)=4, a(2)=8`
-/

namespace A134316.P6983494334628176058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 8] fun n a =>
  a (n - 2) + (n + 1 : ℤ) * (a (n - 1) - a (n - 3))

end

end A134316.P6983494334628176058

namespace A134316

/-- `a(n-2)+(n+1)*(a(n-1)-a(n-3))` -/
def P6983494334628176058.Spec : Prop :=
  ∀ n, P6983494334628176058.a n = A134316 (n + 2)

end A134316

/-! ## A134316.P5654322373053093877

`a(n-1)+abs(A058006(n+1))` with `a(0)=2`
-/

namespace A134316.P5654322373053093877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + |A058006 (n + 1)|

end

end A134316.P5654322373053093877

namespace A134316

/-- `a(n-1)+abs(A058006(n+1))` -/
def P5654322373053093877.Spec : Prop :=
  ∀ n, P5654322373053093877.a n = A134316 (n + 2)

end A134316

/-! ## A134316.P8571349230412454479

`∏[n+1]+a(n-2)` with `a(0)=2, a(1)=4`
-/

namespace A134316.P8571349230412454479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4] fun n a =>
  ∏ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A134316.P8571349230412454479

namespace A134316

/-- `∏[n+1]+a(n-2)` -/
def P8571349230412454479.Spec : Prop :=
  ∀ n, (P8571349230412454479.a n : ℤ) = A134316 (n + 2)

end A134316

/-! ## A134316.P10231223730441996811

`A136580(1+n)+1`
-/

namespace A134316.P10231223730441996811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136580 (1 + n) + 1

end

end A134316.P10231223730441996811

namespace A134316

/-- `A136580(1+n)+1` -/
def P10231223730441996811.Spec : Prop :=
  ∀ n, P10231223730441996811.a n = A134316 (n + 2)

end A134316

/-! ## A134316.P18184844706006059435

`∑[A153229(n+2)]+2`
-/

namespace A134316.P18184844706006059435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153229 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A134316.P18184844706006059435

namespace A134316

/-- `∑[A153229(n+2)]+2` -/
def P18184844706006059435.Spec : Prop :=
  ∀ n, P18184844706006059435.a n = A134316 (n + 2)

end A134316

/-! ## A134316.P13082091546828259667

`or(1, A341900(n+1))+1`
-/

namespace A134316.P13082091546828259667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A341900 (n + 1)) + 1

end

end A134316.P13082091546828259667

namespace A134316

/-- `or(1, A341900(n+1))+1` -/
def P13082091546828259667.Spec : Prop :=
  ∀ n, P13082091546828259667.a n = A134316 (n + 2)

end A134316

/-!
# A134318: A007318 * A134317.

The programs for A134318, the canonical program `A134318.P3545948426481601935` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134318 has offset 0).

The definition of A134318 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134318.P3545948426481601935

`A128175(1+n)*A232089(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A134318

/-- `A128175(1+n)*A232089(n)` -/
def P3545948426481601935.Spec : Prop :=
  ∀ n, P3545948426481601935.a n = A134318 n

theorem P3545948426481601935.correct : P3545948426481601935.Spec := by
  intro n
  simp only [A134318]

end A134318

/-! ## A134318.P7345768581676473852

`A011782(col(n))*A128175(n+1)`
-/

namespace A134318.P7345768581676473852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (SequenceMachineLib.triCol n) * A128175 (n + 1)

end

end A134318.P7345768581676473852

namespace A134318

/-- `A011782(col(n))*A128175(n+1)` -/
def P7345768581676473852.Spec : Prop :=
  ∀ n, P7345768581676473852.a n = A134318 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7345768581676473852.correct : P7345768581676473852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134318] [A134318.P7345768581676473852.a, A134318.P3545948426481601935.a] [A011782, A011782.P7461078519819856082.a, A128175, A128175.P7586382992691236717.f1, A128175.P7586382992691236717.a, A232089, A232089.P13658100046472038826.a, A097805, A097805.P1755176267250853107.a, A137688, A137688.P9746695207037186753.a, A003056, A003056.P5318256527314048597.a, A007318, A007318.P11755526479805562006.a]

end A134318

/-! ## A134318.P16970364274287529182

`A055248(n-round(sqrt(2*n)))*A232089(n)`
-/

namespace A134318.P16970364274287529182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 ((n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat * A232089 n

end

end A134318.P16970364274287529182

namespace A134318

/-- `A055248(n-round(sqrt(2*n)))*A232089(n)` -/
def P16970364274287529182.Spec : Prop :=
  ∀ n, P16970364274287529182.a n = A134318 n

end A134318

/-! ## A134318.P9379273214926933646

`A011782(A002262(n))*A128175(n+1)`
-/

namespace A134318.P9379273214926933646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A002262 n).toNat * A128175 (n + 1)

end

end A134318.P9379273214926933646

namespace A134318

/-- `A011782(A002262(n))*A128175(n+1)` -/
def P9379273214926933646.Spec : Prop :=
  ∀ n, P9379273214926933646.a n = A134318 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9379273214926933646.correct : P9379273214926933646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134318] [A134318.P9379273214926933646.a, A134318.P3545948426481601935.a] [A002262, A002262.P17823619022233514403.a, A011782, A011782.P7461078519819856082.a, A128175, A128175.P7586382992691236717.f1, A128175.P7586382992691236717.a, A232089, A232089.P13658100046472038826.a, A097805, A097805.P1755176267250853107.a, A137688, A137688.P9746695207037186753.a, A003056, A003056.P5318256527314048597.a, A007318, A007318.P11755526479805562006.a]

end A134318

/-! ## A134318.P17898886459779199515

`A118800(A112367(n))*A128175(n+1)`
-/

namespace A134318.P17898886459779199515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118800 (A112367 n).toNat * A128175 (n + 1)

end

end A134318.P17898886459779199515

namespace A134318

/-- `A118800(A112367(n))*A128175(n+1)` -/
def P17898886459779199515.Spec : Prop :=
  ∀ n, P17898886459779199515.a n = A134318 n

end A134318

/-! ## A134318.P10510643530872932007

`A128175(n+1)*A128175(A112367(n)+1)`
-/

namespace A134318.P10510643530872932007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128175 (n + 1) * A128175 (A112367 n + 1).toNat

end

end A134318.P10510643530872932007

namespace A134318

/-- `A128175(n+1)*A128175(A112367(n)+1)` -/
def P10510643530872932007.Spec : Prop :=
  ∀ n, P10510643530872932007.a n = A134318 n

end A134318

/-! ## A134318.P7031194079958871586

`A193820(A061579(n))*A232089(n)`
-/

namespace A134318.P7031194079958871586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193820 (A061579 n).toNat * A232089 n

end

end A134318.P7031194079958871586

namespace A134318

/-- `A193820(A061579(n))*A232089(n)` -/
def P7031194079958871586.Spec : Prop :=
  ∀ n, P7031194079958871586.a n = A134318 n

end A134318

/-! ## A134318.P6778762830624068439

`A054124(A245300(n))*A128175(n+1)`
-/

namespace A134318.P6778762830624068439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054124 (A245300 n).toNat * A128175 (n + 1)

end

end A134318.P6778762830624068439

namespace A134318

/-- `A054124(A245300(n))*A128175(n+1)` -/
def P6778762830624068439.Spec : Prop :=
  ∀ n, P6778762830624068439.a n = A134318 n

end A134318

/-! ## A134318.P4735708939453895922

`A000010(A059268(n))*A128175(n+1)`
-/

namespace A134318.P4735708939453895922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A059268 n).toNat * A128175 (n + 1)

end

end A134318.P4735708939453895922

namespace A134318

/-- `A000010(A059268(n))*A128175(n+1)` -/
def P4735708939453895922.Spec : Prop :=
  ∀ n, P4735708939453895922.a n = A134318 n

end A134318

/-! ## A134318.P6731548981564619821

`A000010(A059268(n))*A193820(A061579(n))`
-/

namespace A134318.P6731548981564619821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A059268 n).toNat * A193820 (A061579 n).toNat

end

end A134318.P6731548981564619821

namespace A134318

/-- `A000010(A059268(n))*A193820(A061579(n))` -/
def P6731548981564619821.Spec : Prop :=
  ∀ n, P6731548981564619821.a n = A134318 n

end A134318

/-!
# A134319: Triangle read by rows. T(n, k) = binomial(n, k)*(2^k - 1 + 0^k).

The programs for A134319, the canonical program `A134319.P2781453565678413852` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134319 has offset 0).

The definition of A134319 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))*(2^col(n)-1+0^col(n))` (program `A134319.P2781453565678413852`, by `A134319.P2781453565678413852.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134319.P2781453565678413852

`C(row(n), col(n))*(2^col(n)-1+0^col(n))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134319

/-- `C(row(n), col(n))*(2^col(n)-1+0^col(n))` -/
def P2781453565678413852.Spec : Prop :=
  ∀ n, P2781453565678413852.a n = A134319 n

theorem P2781453565678413852.correct : P2781453565678413852.Spec := by
  intro n
  simp only [A134319]

end A134319

/-! ## A134319.P5331158965660809409

`A007318(n)*A255047(col(n))`
-/

namespace A134319.P5331158965660809409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A255047 (SequenceMachineLib.triCol n)

end

end A134319.P5331158965660809409

namespace A134319

/-- `A007318(n)*A255047(col(n))` -/
def P5331158965660809409.Spec : Prop :=
  ∀ n, P5331158965660809409.a n = A134319 n

end A134319

/-! ## A134319.P9968611260785887123

`2*A082137(n)-A007318(n)`
-/

namespace A134319.P9968611260785887123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082137 n - A007318 n

end

end A134319.P9968611260785887123

namespace A134319

/-- `2*A082137(n)-A007318(n)` -/
def P9968611260785887123.Spec : Prop :=
  ∀ n, P9968611260785887123.a n = A134319 n

end A134319

/-! ## A134319.P10910299758755939092

`lcm(2, A013609(n))-A007318(n)`
-/

namespace A134319.P10910299758755939092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A013609 n) : ℤ) - A007318 n

end

end A134319.P10910299758755939092

namespace A134319

/-- `lcm(2, A013609(n))-A007318(n)` -/
def P10910299758755939092.Spec : Prop :=
  ∀ n, P10910299758755939092.a n = A134319 n

end A134319

/-! ## A134319.P13980042316830631804

`A007318(n)*A255047(A002262(n))`
-/

namespace A134319.P13980042316830631804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A255047 (A002262 n).toNat

end

end A134319.P13980042316830631804

namespace A134319

/-- `A007318(n)*A255047(A002262(n))` -/
def P13980042316830631804.Spec : Prop :=
  ∀ n, P13980042316830631804.a n = A134319 n

end A134319

/-! ## A134319.P17476979950422303336

`A000225(A144328(n+1))*A007318(n)`
-/

namespace A134319.P17476979950422303336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (A144328 (n + 1)).toNat * A007318 n

end

end A134319.P17476979950422303336

namespace A134319

/-- `A000225(A144328(n+1))*A007318(n)` -/
def P17476979950422303336.Spec : Prop :=
  ∀ n, P17476979950422303336.a n = A134319 n

end A134319

/-! ## A134319.P10929385011132845830

`A010054(n)+A182059(n)-A206735(n)`
-/

namespace A134319.P10929385011132845830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + (A182059 n - A206735 n)

end

end A134319.P10929385011132845830

namespace A134319

/-- `A010054(n)+A182059(n)-A206735(n)` -/
def P10929385011132845830.Spec : Prop :=
  ∀ n, P10929385011132845830.a n = A134319 n

end A134319

/-! ## A134319.P15333723968626124310

`A124929(n+1)+A010054(n)-A013609(n)`
-/

namespace A134319.P15333723968626124310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124929 (n + 1) + (A010054 n - A013609 n)

end

end A134319.P15333723968626124310

namespace A134319

/-- `A124929(n+1)+A010054(n)-A013609(n)` -/
def P15333723968626124310.Spec : Prop :=
  ∀ n, P15333723968626124310.a n = A134319 n

end A134319

/-! ## A134319.P1126416170302236614

`A035214(n)*A124929(n+1)-A013609(n)`
-/

namespace A134319.P1126416170302236614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n * A124929 (n + 1) - A013609 n

end

end A134319.P1126416170302236614

namespace A134319

/-- `A035214(n)*A124929(n+1)-A013609(n)` -/
def P1126416170302236614.Spec : Prop :=
  ∀ n, P1126416170302236614.a n = A134319 n

end A134319

/-! ## A134319.P5756844908264103163

`A134059(A028310(n))/3*A255047(A002262(n))`
-/

namespace A134319.P5756844908264103163
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A255047 (A002262 n).toNat : ℚ)

end

end A134319.P5756844908264103163

namespace A134319

/-- `A134059(A028310(n))/3*A255047(A002262(n))` -/
def P5756844908264103163.Spec : Prop :=
  ∀ n, P5756844908264103163.a n = (A134319 n : ℚ)

end A134319

/-! ## A134319.P10088075480430745881

`(A034852(n)+A034851(n))*A255047(A002262(n))`
-/

namespace A134319.P10088075480430745881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A034852 n + A034851 n) * A255047 (A002262 n).toNat

end

end A134319.P10088075480430745881

namespace A134319

/-- `(A034852(n)+A034851(n))*A255047(A002262(n))` -/
def P10088075480430745881.Spec : Prop :=
  ∀ n, P10088075480430745881.a n = A134319 n

end A134319

/-! ## A134319.P12294907060162181694

`A013609(n)-A097805(A080036(n))`
-/

namespace A134319.P12294907060162181694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 n - A097805 (A080036 n).toNat

end

end A134319.P12294907060162181694

namespace A134319

/-- `A013609(n)-A097805(A080036(n))` -/
def P12294907060162181694.Spec : Prop :=
  ∀ n, P12294907060162181694.a n = A134319 n

end A134319

/-! ## A134319.P1805263506775358632

`(Δ[A209492(n)]-1)*A007318(n)`
-/

namespace A134319.P1805263506775358632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209492 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - 1) * A007318 n

end

end A134319.P1805263506775358632

namespace A134319

/-- `(Δ[A209492(n)]-1)*A007318(n)` -/
def P1805263506775358632.Spec : Prop :=
  ∀ n, P1805263506775358632.a n = A134319 n

end A134319

/-! ## A134319.P17005977845301573597

`A013609(n)-A029578(A124927(n))`
-/

namespace A134319.P17005977845301573597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 n - A029578 (A124927 n).toNat

end

end A134319.P17005977845301573597

namespace A134319

/-- `A013609(n)-A029578(A124927(n))` -/
def P17005977845301573597.Spec : Prop :=
  ∀ n, P17005977845301573597.a n = A134319 n

end A134319

/-! ## A134319.P6104669081493548246

`A007318(n)*A047994(A059268(n))`
-/

namespace A134319.P6104669081493548246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A047994 (A059268 n).toNat

end

end A134319.P6104669081493548246

namespace A134319

/-- `A007318(n)*A047994(A059268(n))` -/
def P6104669081493548246.Spec : Prop :=
  ∀ n, P6104669081493548246.a n = A134319 n

end A134319

/-!
# A134321: Positive integers with the same number of non-isolated divisors as isolated divisors. A divisor k of n is non-isolated if k-1 and/or k+1 also divides n. A divisor k of n is isolated if neither k-1 nor k+1 divides n.

The programs for A134321, there is no canonical definition to state claims against.
-/

/-! ## A134321.P17265996752245736233

`eq[A132747(n+1), A132881(n+1)]+1`
-/

namespace A134321.P17265996752245736233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A134321.P17265996752245736233

/-! ## A134321.P14049058815352254102

`A014681(eq[A132747(n+1), A132881(n+1)])`
-/

namespace A134321.P14049058815352254102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A134321.P14049058815352254102

/-! ## A134321.P4450365752362787742

`A020725(eq[A132747(n+1), A132881(n+1)])`
-/

namespace A134321.P4450365752362787742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A134321.P4450365752362787742

/-! ## A134321.P1340958029587729061

`A065475(eq[A132747(n+1), A132881(n+1)])`
-/

namespace A134321.P1340958029587729061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A134321.P1340958029587729061

/-! ## A134321.P5902852593951964324

`A092486(eq[A132747(n+1), A132881(n+1)])`
-/

namespace A134321.P5902852593951964324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092486 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A134321.P5902852593951964324

/-! ## A134321.P16390584042942705004

`A133265(eq[A132747(n+1), A132881(n+1)])`
-/

namespace A134321.P16390584042942705004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133265 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A134321.P16390584042942705004

/-!
# A134322: Positive integers with fewer non-isolated divisors than isolated divisors. A divisor, k, of n is non-isolated if (k-1) or (k+1) also divides n. A divisor, k, of n is isolated if neither (k-1) nor (k+1) divides n.

The programs for A134322, there is no canonical definition to state claims against.
-/

/-! ## A134322.P4885307482086510591

`lt[A132747(n+1), A132881(n+1)]+1`
-/

namespace A134322.P4885307482086510591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134322.P4885307482086510591

/-! ## A134322.P976538643719123684

`lt[A132747(n+1), A000005(n+1)/2]+1`
-/

namespace A134322.P976538643719123684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A134322.P976538643719123684

/-! ## A134322.P387516704744022921

`lt[A000005(n+1)/2, A132881(n+1)]+1`
-/

namespace A134322.P387516704744022921
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132881 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n + 1

end

end A134322.P387516704744022921

/-! ## A134322.P1727530980018572325

`lt[(-1)^n, A257260(A077169(3*n))]`
-/

namespace A134322.P1727530980018572325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257260 (A077169 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134322.P1727530980018572325

/-! ## A134322.P8566441735140930314

`lt[A059253(n+3), A177886(n+1)]+1`
-/

namespace A134322.P8566441735140930314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059253 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177886 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134322.P8566441735140930314

/-!
# A134323: a(n) = Legendre(-3, prime(n)).

The programs for A134323, the canonical program `A134323.P7424403806849144746` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134323 has offset 1).

The definition of A134323 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134323.P7424403806849144746

`A102283(A000040(n+1))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134323

/-- `A102283(A000040(n+1))` -/
def P7424403806849144746.Spec : Prop :=
  ∀ n, P7424403806849144746.a n = A134323 (n + 1)

theorem P7424403806849144746.correct : P7424403806849144746.Spec := by
  intro n
  simp only [A134323, Nat.add_sub_cancel]

end A134323

/-! ## A134323.P17262964305105787077

`A008864(1+n)%3-1`
-/

namespace A134323.P17262964305105787077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008864 (1 + n)) 3 - 1

end

end A134323.P17262964305105787077

namespace A134323

/-- `A008864(1+n)%3-1` -/
def P17262964305105787077.Spec : Prop :=
  ∀ n, P17262964305105787077.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P328730570546055483

`A028815(n+1)%3-1`
-/

namespace A134323.P328730570546055483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028815 (n + 1)) 3 - 1

end

end A134323.P328730570546055483

namespace A134323

/-- `A028815(n+1)%3-1` -/
def P328730570546055483.Spec : Prop :=
  ∀ n, P328730570546055483.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P14968203922653557007

`A040976(1+n)%3-1`
-/

namespace A134323.P14968203922653557007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A040976 (1 + n)) 3 - 1

end

end A134323.P14968203922653557007

namespace A134323

/-- `A040976(1+n)%3-1` -/
def P14968203922653557007.Spec : Prop :=
  ∀ n, P14968203922653557007.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P10756715158206363164

`1-A072055(n+1)%3`
-/

namespace A134323.P10756715158206363164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod (A072055 (n + 1)) 3

end

end A134323.P10756715158206363164

namespace A134323

/-- `1-A072055(n+1)%3` -/
def P10756715158206363164.Spec : Prop :=
  ∀ n, P10756715158206363164.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P14141427908003202087

`A175221(n+1)%3-1`
-/

namespace A134323.P14141427908003202087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175221 (n + 1)) 3 - 1

end

end A134323.P14141427908003202087

namespace A134323

/-- `A175221(n+1)%3-1` -/
def P14141427908003202087.Spec : Prop :=
  ∀ n, P14141427908003202087.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P7024971206867207378

`A175225(n+1)%3-1`
-/

namespace A134323.P7024971206867207378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175225 (n + 1)) 3 - 1

end

end A134323.P7024971206867207378

namespace A134323

/-- `A175225(n+1)%3-1` -/
def P7024971206867207378.Spec : Prop :=
  ∀ n, P7024971206867207378.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P13897331838399719865

`dr(A030078(n+1)+2)-2`
-/

namespace A134323.P13897331838399719865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (A030078 (n + 1) + 2) : ℤ) - 2

end

end A134323.P13897331838399719865

namespace A134323

/-- `dr(A030078(n+1)+2)-2` -/
def P13897331838399719865.Spec : Prop :=
  ∀ n, P13897331838399719865.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P3882169695387255097

`dr(A179665(n+1)+2)-2`
-/

namespace A134323.P3882169695387255097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (A179665 (n + 1) + 2) : ℤ) - 2

end

end A134323.P3882169695387255097

namespace A134323

/-- `dr(A179665(n+1)+2)-2` -/
def P3882169695387255097.Spec : Prop :=
  ∀ n, P3882169695387255097.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P1657799219771876287

`A076452(A235398(n+1))`
-/

namespace A134323.P1657799219771876287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076452 (A235398 (n + 1)).toNat

end

end A134323.P1657799219771876287

namespace A134323

/-- `A076452(A235398(n+1))` -/
def P1657799219771876287.Spec : Prop :=
  ∀ n, P1657799219771876287.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P7786481097777546361

`A134668(A039710(n+1)-1)`
-/

namespace A134323.P7786481097777546361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134668 (A039710 (n + 1) - 1).toNat

end

end A134323.P7786481097777546361

namespace A134323

/-- `A134668(A039710(n+1)-1)` -/
def P7786481097777546361.Spec : Prop :=
  ∀ n, P7786481097777546361.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P413979361553197064

`A010872(A007605(n+1)+1)-1`
-/

namespace A134323.P413979361553197064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A007605 (n + 1) + 1).toNat - 1

end

end A134323.P413979361553197064

namespace A134323

/-- `A010872(A007605(n+1)+1)-1` -/
def P413979361553197064.Spec : Prop :=
  ∀ n, P413979361553197064.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P10680935347369233975

`A010872(A039710(n+1)+1)-1`
-/

namespace A134323.P10680935347369233975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A039710 (n + 1) + 1).toNat - 1

end

end A134323.P10680935347369233975

namespace A134323

/-- `A010872(A039710(n+1)+1)-1` -/
def P10680935347369233975.Spec : Prop :=
  ∀ n, P10680935347369233975.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P10512330137911542879

`A010872(A039713(n+1)+1)-1`
-/

namespace A134323.P10512330137911542879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010872 (A039713 (n + 1) + 1).toNat - 1

end

end A134323.P10512330137911542879

namespace A134323

/-- `A010872(A039713(n+1)+1)-1` -/
def P10512330137911542879.Spec : Prop :=
  ∀ n, P10512330137911542879.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P9815541648550529733

`A102283(n)-(A173950(n+1)+A106510(n))`
-/

namespace A134323.P9815541648550529733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 n - (A173950 (n + 1) + A106510 n)

end

end A134323.P9815541648550529733

namespace A134323

/-- `A102283(n)-(A173950(n+1)+A106510(n))` -/
def P9815541648550529733.Spec : Prop :=
  ∀ n, P9815541648550529733.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P549951128096397838

`A057078(n+1)-(A173950(n+1)+A163804(n))`
-/

namespace A134323.P549951128096397838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 (n + 1) - (A173950 (n + 1) + A163804 n)

end

end A134323.P549951128096397838

namespace A134323

/-- `A057078(n+1)-(A173950(n+1)+A163804(n))` -/
def P549951128096397838.Spec : Prop :=
  ∀ n, P549951128096397838.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P1918901816784915231

`A373253(A001748(n+1))`
-/

namespace A134323.P1918901816784915231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373253 (A001748 (n + 1)).toNat

end

end A134323.P1918901816784915231

namespace A134323

/-- `A373253(A001748(n+1))` -/
def P1918901816784915231.Spec : Prop :=
  ∀ n, P1918901816784915231.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P18074819857090951326

`A010892(A039915(n+1))`
-/

namespace A134323.P18074819857090951326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A039915 (n + 1)).toNat

end

end A134323.P18074819857090951326

namespace A134323

/-- `A010892(A039915(n+1))` -/
def P18074819857090951326.Spec : Prop :=
  ∀ n, P18074819857090951326.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P12897462586169008814

`A049347(A006093(n+1))`
-/

namespace A134323.P12897462586169008814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A006093 (n + 1)).toNat

end

end A134323.P12897462586169008814

namespace A134323

/-- `A049347(A006093(n+1))` -/
def P12897462586169008814.Spec : Prop :=
  ∀ n, P12897462586169008814.a n = A134323 (n + 1)

end A134323

/-! ## A134323.P4924945767870812371

`A106510(A004087(n+1))`
-/

namespace A134323.P4924945767870812371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106510 (A004087 (n + 1)).toNat

end

end A134323.P4924945767870812371

namespace A134323

/-- `A106510(A004087(n+1))` -/
def P4924945767870812371.Spec : Prop :=
  ∀ n, P4924945767870812371.a n = A134323 (n + 1)

end A134323

/-!
# A134324: Number of Eisenstein-Jacobi primes whose modulus is > n and <= n+1.

The programs for A134324, there is no canonical definition to state claims against.
-/

/-! ## A134324.P16087310972493061520

`∑{#}[(n+1)²-(n²+1), A055667(#+n²+1)]`
-/

namespace A134324.P16087310972493061520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - (n ^ 2 + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A055667 (k + (n ^ 2 + 1))

end

end A134324.P16087310972493061520

/-! ## A134324.P12073175785161722499

`Δ[A135462(n²)]`
-/

namespace A134324.P12073175785161722499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135462 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134324.P12073175785161722499

/-! ## A134324.P17148064823737147336

`∑{e}[A005139(2*n), A005101(#)]`
-/

namespace A134324.P17148064823737147336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005139 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A005101 (Nat.factorization (f1 n).natAbs p)

end

end A134324.P17148064823737147336

/-! ## A134324.P11853300072531878149

`∑{e}[A068932(2*(n+1)), A005101(#)]`
-/

namespace A134324.P11853300072531878149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068932 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A005101 (Nat.factorization (f1 n).natAbs p)

end

end A134324.P11853300072531878149

/-! ## A134324.P16551949993171727857

`lcm(A136575(n+1), A220845(A001175(3*(n+1))))`
-/

namespace A134324.P16551949993171727857
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A136575 (n + 1)) (A220845 (A001175 (3 * (n + 1))).toNat)

end

end A134324.P16551949993171727857

/-!
# A134325: a(n) = a(n) = +13*a(n-2) +7*a(n-3) -47*a(n-4) -38*a(n-5) +48*a(n-6) +43*a(n-7) -7*a(n-8) -1*a(n-9).

The programs for A134325, the canonical program `A134325.P15178385399001891930` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134325 has offset 1).

The definition of A134325 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134325.P15178385399001891930

`ogf((3+9x-10x^2-51x^3-18x^4+60x^5+40x^6-7x^7-x^8)/(1-13x^2-7x^3+47x^4+38x^5-48x^6-43x^7+7x^8+x^9))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134325

/-- `ogf((3+9x-10x^2-51x^3-18x^4+60x^5+40x^6-7x^7-x^8)/(1-13x^2-7x^3+47x^4+38x^5-48x^6-43x^7+7x^8+x^9))` -/
def P15178385399001891930.Spec : Prop :=
  ∀ n, P15178385399001891930.a n = A134325 (n + 1)

theorem P15178385399001891930.correct : P15178385399001891930.Spec := by
  intro n
  simp only [A134325, Nat.add_sub_cancel]

end A134325

/-! ## A134325.P14254655661606060300

`A115239(n+1)-A049310(A293840(n))`
-/

namespace A134325.P14254655661606060300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115239 (n + 1) - A049310 (A293840 n).toNat

end

end A134325.P14254655661606060300

namespace A134325

/-- `A115239(n+1)-A049310(A293840(n))` -/
def P14254655661606060300.Spec : Prop :=
  ∀ n, P14254655661606060300.a n = A134325 (n + 1)

end A134325

/-!
# A134326: The sum of the elements in the first, middle and last row of the n-th power of the 9-by-9 matrix defined in the Mathematica program.

The programs for A134326, the canonical program `A134326.P18221843100210866307` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134326 has offset 0).

The definition of A134326 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134326.P18221843100210866307

`ogf((3-x-25x^2-10x^3+51x^4+51x^5-10x^6-11x^7)/(1-4x-5x^2+23x^3+19x^4-37x^5-42x^6+8x^7+5x^8))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134326

/-- `ogf((3-x-25x^2-10x^3+51x^4+51x^5-10x^6-11x^7)/(1-4x-5x^2+23x^3+19x^4-37x^5-42x^6+8x^7+5x^8))` -/
def P18221843100210866307.Spec : Prop :=
  ∀ n, P18221843100210866307.a n = A134326 n

theorem P18221843100210866307.correct : P18221843100210866307.Spec := by
  intro n
  simp only [A134326]

end A134326

/-!
# A134327: a(n) = (n^5-n-5)/5.

The programs for A134327, the canonical program `A134327.P3801489675902615671` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134327 has offset 0).

The definition of A134327 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A134327.anchor (n : ℕ) : (A134327 n : ℚ) = ((n ^ 5 : ℤ) - (n : ℤ) - 5 : ℚ) / 5` in `Proof.A134.A134327`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134327.P3801489675902615671

`(n^5-n-5)/5`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134327

/-- `(n^5-n-5)/5` -/
def P3801489675902615671.Spec : Prop :=
  ∀ n, P3801489675902615671.a n = (A134327 n : ℚ)

end A134327

/-! ## A134327.P3341362696240688224

`ogf((-1+5x-4x^2+22x^3+x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A134327.P3341362696240688224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 5, -4, 22, 1, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A134327.P3341362696240688224

namespace A134327

/-- `ogf((-1+5x-4x^2+22x^3+x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3341362696240688224.Spec : Prop :=
  ∀ n, P3341362696240688224.a n = A134327 n

end A134327

/-! ## A134327.P12794273021705024129

`∑[C((1-n)², 2)+C(n², 2)]-1`
-/

namespace A134327.P12794273021705024129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((1 - (n : ℤ)) ^ 2).toNat 2 + Nat.choose (n ^ 2) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A134327.P12794273021705024129

namespace A134327

/-- `∑[C((1-n)², 2)+C(n², 2)]-1` -/
def P12794273021705024129.Spec : Prop :=
  ∀ n, P12794273021705024129.a n = A134327 n

end A134327

/-! ## A134327.P3691907666632361428

`∑[lcm(n²-n, (1-n)²+n)]-1`
-/

namespace A134327.P3691907666632361428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n ^ 2 : ℤ) - (n : ℤ)) ((1 - (n : ℤ)) ^ 2 + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A134327.P3691907666632361428

namespace A134327

/-- `∑[lcm(n²-n, (1-n)²+n)]-1` -/
def P3691907666632361428.Spec : Prop :=
  ∀ n, P3691907666632361428.a n = A134327 n

end A134327

/-! ## A134327.P18031468583536036255

`∑[(n²-n)*xor(1, n²-n)]-1`
-/

namespace A134327.P18031468583536036255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ)) * Int.xor 1 ((n ^ 2 : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A134327.P18031468583536036255

namespace A134327

/-- `∑[(n²-n)*xor(1, n²-n)]-1` -/
def P18031468583536036255.Spec : Prop :=
  ∀ n, P18031468583536036255.a n = A134327 n

end A134327

/-! ## A134327.P10092826572412875211

`∑[or(1, n²-n)²-or(1, n²-n)]-1`
-/

namespace A134327.P10092826572412875211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n ^ 2 : ℤ) - (n : ℤ)) ^ 2 - Int.lor 1 ((n ^ 2 : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A134327.P10092826572412875211

namespace A134327

/-- `∑[or(1, n²-n)²-or(1, n²-n)]-1` -/
def P10092826572412875211.Spec : Prop :=
  ∀ n, P10092826572412875211.a n = A134327 n

end A134327

/-! ## A134327.P5600278543579804970

`A208536(n+1)-1`
-/

namespace A134327.P5600278543579804970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208536 (n + 1) - 1

end

end A134327.P5600278543579804970

namespace A134327

/-- `A208536(n+1)-1` -/
def P5600278543579804970.Spec : Prop :=
  ∀ n, P5600278543579804970.a n = A134327 n

end A134327

/-! ## A134327.P10093861529430729162

`2*A131176(n)+1`
-/

namespace A134327.P10093861529430729162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131176 n + 1

end

end A134327.P10093861529430729162

namespace A134327

/-- `2*A131176(n)+1` -/
def P10093861529430729162.Spec : Prop :=
  ∀ n, P10093861529430729162.a n = A134327 n

end A134327

/-! ## A134327.P12998837640186290908

`A061167(n)/5-1`
-/

namespace A134327.P12998837640186290908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061167 n : ℚ) / 5 - 1

end

end A134327.P12998837640186290908

namespace A134327

/-- `A061167(n)/5-1` -/
def P12998837640186290908.Spec : Prop :=
  ∀ n, P12998837640186290908.a n = (A134327 n : ℚ)

end A134327

/-! ## A134327.P7463396843074466628

`A054620(n)-(n+1)`
-/

namespace A134327.P7463396843074466628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054620 n - (n + 1 : ℤ)

end

end A134327.P7463396843074466628

namespace A134327

/-- `A054620(n)-(n+1)` -/
def P7463396843074466628.Spec : Prop :=
  ∀ n, P7463396843074466628.a n = A134327 n

end A134327

/-! ## A134327.P11608021110406643508

`A054604(n)/5-(n+1)`
-/

namespace A134327.P11608021110406643508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054604 n : ℚ) / 5 - (n + 1 : ℚ)

end

end A134327.P11608021110406643508

namespace A134327

/-- `A054604(n)/5-(n+1)` -/
def P11608021110406643508.Spec : Prop :=
  ∀ n, P11608021110406643508.a n = (A134327 n : ℚ)

end A134327

/-! ## A134327.P10239153761210975083

`∑[(n-1)*A228398(n+1)]`
-/

namespace A134327.P10239153761210975083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A228398 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134327.P10239153761210975083

namespace A134327

/-- `∑[(n-1)*A228398(n+1)]` -/
def P10239153761210975083.Spec : Prop :=
  ∀ n, P10239153761210975083.a n = A134327 n

end A134327

/-!
# A134331: Sum of prime factors (counted with multiplicity) of the period numbers defined by A133900.

The programs for A134331, there is no canonical definition to state claims against.
-/

/-! ## A134331.P2611246409095466332

`A001414(n+1)+A001414(A064446(n+1))`
-/

namespace A134331.P2611246409095466332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) + A001414 (A064446 (n + 1)).toNat

end

end A134331.P2611246409095466332

/-! ## A134331.P14041866528109933494

`A001414((n+1)²)+A001414(A133910(n+1))`
-/

namespace A134331.P14041866528109933494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 ((n + 1) ^ 2) + A001414 (A133910 (n + 1)).toNat

end

end A134331.P14041866528109933494

/-! ## A134331.P14749175105898784174

`A001414(A133910(n+1))+2*A001414(n+1)`
-/

namespace A134331.P14749175105898784174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A133910 (n + 1)).toNat + 2 * A001414 (n + 1)

end

end A134331.P14749175105898784174

/-! ## A134331.P16506242800927239560

`A001414(n+1)+A001414(A133900(n+1)/(n+1))`
-/

namespace A134331.P16506242800927239560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) + A001414 (SequenceMachineLib.roundAway ((A133900 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A134331.P16506242800927239560

/-! ## A134331.P10203466992292381540

`A005843(A001414(n+1))+A001414(A133910(n+1))`
-/

namespace A134331.P10203466992292381540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A001414 (n + 1)).toNat + A001414 (A133910 (n + 1)).toNat

end

end A134331.P10203466992292381540

/-!
# A134332: Integer part of the arithmetic mean of the prime factors (counted with multiplicity) of the period numbers defined by A133900.

The programs for A134332, there is no canonical definition to state claims against.
-/

/-! ## A134332.P13696496268240937463

`A185238(A073138(A053278(n)))+A079866(n+1)`
-/

namespace A134332.P13696496268240937463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185238 (A073138 (A053278 n).toNat).toNat + A079866 (n + 1)

end

end A134332.P13696496268240937463

/-! ## A134332.P4433720250620112633

`A276632(A193679(n+1))`
-/

namespace A134332.P4433720250620112633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276632 (A193679 (n + 1)).toNat

end

end A134332.P4433720250620112633

/-! ## A134332.P331031154489283506

`A079868(A374431(n+1))`
-/

namespace A134332.P331031154489283506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079868 (A374431 (n + 1)).toNat

end

end A134332.P331031154489283506

/-!
# A134333: Numbers n whose number of prime factors (counted with multiplicity) is a prime factor of n.

The programs for A134333, there is no canonical definition to state claims against.
-/

/-! ## A134333.P15413585143377167535

`∩[A137230(n+1), A394569(n+1)]`
-/

namespace A134333.P15413585143377167535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137230 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134333.P15413585143377167535

/-! ## A134333.P8314067389765912195

`∩[A074946(n+1), A394569(n+1)]`
-/

namespace A134333.P8314067389765912195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134333.P8314067389765912195

/-! ## A134333.P451985880492177412

`∩[A063989(n+1), A074946(n+1)]`
-/

namespace A134333.P451985880492177412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134333.P451985880492177412

/-! ## A134333.P14452262129304714644

`∩[A063989(n+1), A137230(n+1)]`
-/

namespace A134333.P14452262129304714644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134333.P14452262129304714644

/-! ## A134333.P7250599608124999199

`∩[A063989(n+1), A394569(n+1)]`
-/

namespace A134333.P7250599608124999199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063989 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134333.P7250599608124999199

/-! ## A134333.P8168659280983661094

`∩[A063989(n+1), comp[A134334(n+1)]]`
-/

namespace A134333.P8168659280983661094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063989 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134334 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A134333.P8168659280983661094

/-! ## A134333.P2630083285827683390

`eq[2, A124331(∑{d}[∑{e}[n, #], (n+1)%#]+1)]`
-/

namespace A134333.P2630083285827683390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), Nat.factorization (f4 n) p

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124331 (∑ d ∈ Nat.divisors (f3 n), (n + 1) % d + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134333.P2630083285827683390

/-!
# A134334: Numbers which are not divisible by the number of their prime factors (counted with multiplicity).

The programs for A134334, the canonical program `A134334.P6810248192732462666` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134334 has offset 1).

The definition of A134334 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5702 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134334.P15248176078153068103

`comp[A074946(1+n)-2]+2`
-/

namespace A134334.P15248176078153068103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074946 (1 + n) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A134334.P15248176078153068103

namespace A134334

/-- `comp[A074946(1+n)-2]+2` -/
def P15248176078153068103.Spec : Prop :=
  ∀ n, (P15248176078153068103.a n : ℤ) = A134334 (n + 1)

end A134334

/-! ## A134334.P9778864559607931890

`lt[n+1, lcm(n+1, A001222(n+1))]+1`
-/

namespace A134334.P9778864559607931890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A001222 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134334.P9778864559607931890

namespace A134334

/-- `lt[n+1, lcm(n+1, A001222(n+1))]+1` -/
def P9778864559607931890.Spec : Prop :=
  ∀ n, (P9778864559607931890.a n : ℤ) = A134334 (n + 1)

end A134334

/-! ## A134334.P6810248192732462666

`lt[n, lcm(n, ∑{e}[n, #])]`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134334

/-- `lt[n, lcm(n, ∑{e}[n, #])]` -/
def P6810248192732462666.Spec : Prop :=
  ∀ n, (P6810248192732462666.a n : ℤ) = A134334 (n + 1)

theorem P6810248192732462666.correct : P6810248192732462666.Spec := by
  intro n
  simp only [A134334, Nat.add_sub_cancel]

end A134334

/-! ## A134334.P17541575985727331994

`lt[A161658(round(acot(n)+n)), n]`
-/

namespace A134334.P17541575985727331994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161658 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A134334.P17541575985727331994

namespace A134334

/-- `lt[A161658(round(acot(n)+n)), n]` -/
def P17541575985727331994.Spec : Prop :=
  ∀ n, (P17541575985727331994.a n : ℤ) = A134334 (n + 1)

end A134334

/-! ## A134334.P4440610910179971752

`lt[A161706(n+1), A161706(A161658(n+1))]+1`
-/

namespace A134334.P4440610910179971752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161706 (A161658 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134334.P4440610910179971752

namespace A134334

/-- `lt[A161706(n+1), A161706(A161658(n+1))]+1` -/
def P4440610910179971752.Spec : Prop :=
  ∀ n, (P4440610910179971752.a n : ℤ) = A134334 (n + 1)

end A134334

/-! ## A134334.P11638469561292889369

`lt[A161658(A233583(n+1)), n]`
-/

namespace A134334.P11638469561292889369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161658 (A233583 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A134334.P11638469561292889369

namespace A134334

/-- `lt[A161658(A233583(n+1)), n]` -/
def P11638469561292889369.Spec : Prop :=
  ∀ n, (P11638469561292889369.a n : ℤ) = A134334 (n + 1)

end A134334

/-!
# A134336: Nonnegative integers n containing each digit between n's smallest and largest decimal digits.

The programs for A134336, there is no canonical definition to state claims against.
-/

/-! ## A134336.P16914187298463035206

`lt[A090079(A086066(n)), 3]`
-/

namespace A134336.P16914187298463035206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090079 (A086066 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A134336.P16914187298463035206

/-! ## A134336.P672426626676524292

`eq[1, A033264(4*A086066(n)+1)]`
-/

namespace A134336.P672426626676524292
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033264 (4 * A086066 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134336.P672426626676524292

/-! ## A134336.P10210827462053049369

`lt[A228822(A227362(n)), A054054(n)]`
-/

namespace A134336.P10210827462053049369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228822 (A227362 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054054 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134336.P10210827462053049369

/-! ## A134336.P16055726389194460869

`lt[A228822(A227362(n)), A355221(n)%10]`
-/

namespace A134336.P16055726389194460869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228822 (A227362 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A355221 n) 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134336.P16055726389194460869

/-! ## A134336.P6789483045703637264

`∪[A010785(n), A108965(n+1)]`
-/

namespace A134336.P6789483045703637264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010785 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134336.P6789483045703637264

/-! ## A134336.P7445949943725796800

`∪[A064222(n), A108965(n+1)]`
-/

namespace A134336.P7445949943725796800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064222 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108965 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134336.P7445949943725796800

/-! ## A134336.P10603597709721632240

`∪[A108965(n+1), A244514(n+1)]`
-/

namespace A134336.P10603597709721632240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108965 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134336.P10603597709721632240

/-! ## A134336.P4038961159493121258

`∪[A108965(n+1), A344550(n+1)]`
-/

namespace A134336.P4038961159493121258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108965 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344550 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134336.P4038961159493121258

/-! ## A134336.P2627395727063731098

`∪[A108965(n+1), A379180(n+1)]`
-/

namespace A134336.P2627395727063731098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108965 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379180 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134336.P2627395727063731098

/-!
# A134337: Number of partitions into distinct odd squarefree parts.

The programs for A134337, there is no canonical definition to state claims against.
-/

/-! ## A134337.P16948183167041906100

`A280716(abs(1-n))+A280716(n)`
-/

namespace A134337.P16948183167041906100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280716 |1 - (n : ℤ)|.toNat + A280716 n

end

end A134337.P16948183167041906100

/-! ## A134337.P2450276670837056363

`abs(A261733(n)%A046002(n+1))`
-/

namespace A134337.P2450276670837056363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A261733 n) (A046002 (n + 1))|

end

end A134337.P2450276670837056363

/-!
# A134338: a(n) = product of the "isolated divisors" of n. A divisor k of n is isolated if neither k-1 nor k+1 divides n.

The programs for A134338, there is no canonical definition to state claims against.
-/

/-! ## A134338.P14968980879182032053

`A076934(∏{d}[n+1, #]%A235318(n+1))`
-/

namespace A134338.P14968980879182032053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076934 (Int.tmod ((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A235318 (n + 1))).toNat

end

end A134338.P14968980879182032053

/-!
# A134339: a(n) = product of the positive "non-isolated divisors" of (2n). A divisor, k, of n is non-isolated if (k-1) or (k+1) also divides n.

The programs for A134339, there is no canonical definition to state claims against.
-/

/-! ## A134339.P6178344319956269837

`A007955(2*(n+1))/A134338(2*(n+1))`
-/

namespace A134339.P6178344319956269837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (2 * (n + 1)) : ℚ) / (A134338 (2 * (n + 1)) : ℚ)

end

end A134339.P6178344319956269837

/-! ## A134339.P3355296546768595673

`A126342(A115017(n+1)%A291176(n+1))`
-/

namespace A134339.P3355296546768595673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126342 (Int.tmod (A115017 (n + 1)) (A291176 (n + 1))).toNat

end

end A134339.P3355296546768595673

/-! ## A134339.P6316474283304320106

`A344877(A174337(n+1))`
-/

namespace A134339.P6316474283304320106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344877 (A174337 (n + 1)).toNat

end

end A134339.P6316474283304320106

/-! ## A134339.P4239763805192878646

`gcd(A005843(A148669(n)), A239053(2*(n+1)))`
-/

namespace A134339.P4239763805192878646
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005843 (A148669 n).toNat) (A239053 (2 * (n + 1)))

end

end A134339.P4239763805192878646

/-!
# A134340: Expansion of psi(x)^3 * f(-x^3)^3 / chi(-x)^2 in powers of x where psi(), chi(), f() are Ramanujan theta functions.

The programs for A134340, the canonical program `A134340.P8323735923062830065` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134340 has offset 0).

The definition of A134340 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1666 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134340.P11517785227888571466

`A181977(6*n+5)/8`
-/

namespace A134340.P11517785227888571466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A181977 (6 * n + 5) : ℚ) / 8

end

end A134340.P11517785227888571466

namespace A134340

/-- `A181977(6*n+5)/8` -/
def P11517785227888571466.Spec : Prop :=
  ∀ n, P11517785227888571466.a n = (A134340 n : ℚ)

end A134340

/-! ## A134340.P8323735923062830065

`A214262(6*n+5)/24`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134340

/-- `A214262(6*n+5)/24` -/
def P8323735923062830065.Spec : Prop :=
  ∀ n, P8323735923062830065.a n = (A134340 n : ℚ)

end A134340

/-! ## A134340.P11224995496575486764

`A132000(A016969(n))/24`
-/

namespace A134340.P11224995496575486764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132000 (A016969 n).toNat : ℚ) / 24

end

end A134340.P11224995496575486764

namespace A134340

/-- `A132000(A016969(n))/24` -/
def P11224995496575486764.Spec : Prop :=
  ∀ n, P11224995496575486764.a n = (A134340 n : ℚ)

end A134340

/-! ## A134340.P10781389327289899458

`∑[3*n+1]-A088918(A061255(n))`
-/

namespace A134340.P10781389327289899458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A088918 (A061255 n).toNat

end

end A134340.P10781389327289899458

namespace A134340

/-- `∑[3*n+1]-A088918(A061255(n))` -/
def P10781389327289899458.Spec : Prop :=
  ∀ n, P10781389327289899458.a n = A134340 n

end A134340

/-! ## A134340.P4167730457241150110

`A000326(n+1)-A169674(A057775(n))`
-/

namespace A134340.P4167730457241150110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 (n + 1) - A169674 (A057775 n).toNat

end

end A134340.P4167730457241150110

namespace A134340

/-- `A000326(n+1)-A169674(A057775(n))` -/
def P4167730457241150110.Spec : Prop :=
  ∀ n, P4167730457241150110.a n = A134340 n

end A134340

/-!
# A134341: Numbers whose fifth powers have a partition as a sum of fifth powers of four positive integers.

The programs for A134341, there is no canonical definition to state claims against.
-/

/-! ## A134341.P3782318767502777640

`(1+n)*144`
-/

namespace A134341.P3782318767502777640
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * 144

end

end A134341.P3782318767502777640

/-!
# A134342: Accepted inputs by a certain adaptive automaton (number 4258072) with two adaptive functions and unary numbers as input.

The programs for A134342, there is no canonical definition to state claims against.
-/

/-! ## A134342.P9915063548277214453

`record[floor(3*T(n-1,k)/2)+2]` with `a(0)=0, a(1)=-1`
-/

namespace A134342.P9915063548277214453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n f1 =>
  ⌊(3 * SequenceMachineLib.triUp f1 n : ℚ) / 2⌋ + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134342.P9915063548277214453

/-! ## A134342.P16710085287599987837

`2+floor(3*a(n-1)/2)` with `a(0)=0`
-/

namespace A134342.P16710085287599987837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 + ⌊(3 * a (n - 1) : ℚ) / 2⌋

end

end A134342.P16710085287599987837

/-! ## A134342.P11735114121848542903

`ceil(3*(1+a(n-1))/2)` with `a(0)=0`
-/

namespace A134342.P11735114121848542903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌈3 * ((1 + a (n - 1) : ℚ) / 2)⌉

end

end A134342.P11735114121848542903

/-! ## A134342.P16969796750091131020

`round(3*(1+a(n-1))/2)` with `a(0)=0`
-/

namespace A134342.P16969796750091131020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.roundAway (3 * ((1 + a (n - 1) : ℚ) / 2))

end

end A134342.P16969796750091131020

/-! ## A134342.P17493248069915264626

`ceil(sinh(log(3*(a(n-1)+1))))` with `a(0)=0`
-/

namespace A134342.P17493248069915264626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌈Real.sinh (Real.log (3 * (a (n - 1) + 1) : ℝ))⌉

end

end A134342.P17493248069915264626

/-!
# A134343: Expansion of psi(-x)^2 in powers of x where psi() is a Ramanujan theta function.

The programs for A134343, the canonical program `A134343.P11380617863790759177` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134343 has offset 0).

The definition of A134343 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134343.P11380617863790759177

`(-1)^n*A008441(n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A134343

/-- `(-1)^n*A008441(n)` -/
def P11380617863790759177.Spec : Prop :=
  ∀ n, P11380617863790759177.a n = A134343 n

theorem P11380617863790759177.correct : P11380617863790759177.Spec := by
  intro n
  simp only [A134343]

end A134343

/-! ## A134343.P4267214750164358919

`A004020(n)*(-1)^n/2`
-/

namespace A134343.P4267214750164358919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004020 n * (-1) ^ n : ℚ) / 2

end

end A134343.P4267214750164358919

namespace A134343

/-- `A004020(n)*(-1)^n/2` -/
def P4267214750164358919.Spec : Prop :=
  ∀ n, P4267214750164358919.a n = (A134343 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4267214750164358919.correct : P4267214750164358919.Spec := by
  intro n
  simp only [A134343, Nat.add_sub_cancel, A134343.P4267214750164358919.a, A134343.P11380617863790759177.a, A004020, A004020.P12808183263529079992.a, A008441, A008441.P257068461411472066.a, A002654, A002654.P11574922253888480122.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A121262, A121262.P5808261376347758400.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134343

/-! ## A134343.P12373035669440659405

`A008441(n)*A033999(n)`
-/

namespace A134343.P12373035669440659405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 n * A033999 n

end

end A134343.P12373035669440659405

namespace A134343

/-- `A008441(n)*A033999(n)` -/
def P12373035669440659405.Spec : Prop :=
  ∀ n, P12373035669440659405.a n = A134343 n

/-- Found by the tactic `unfold_references`. -/
theorem P12373035669440659405.correct : P12373035669440659405.Spec := by
  intro n
  simp only [A134343, Nat.add_sub_cancel, A134343.P12373035669440659405.a, A134343.P11380617863790759177.a, A008441, A008441.P257068461411472066.a, A033999, A033999.P17703899380244199787.a, A002654, A002654.P11574922253888480122.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A121262, A121262.P5808261376347758400.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134343

/-! ## A134343.P2342543994889574793

`A008441(n)*A062157(n+1)`
-/

namespace A134343.P2342543994889574793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 n * A062157 (n + 1)

end

end A134343.P2342543994889574793

namespace A134343

/-- `A008441(n)*A062157(n+1)` -/
def P2342543994889574793.Spec : Prop :=
  ∀ n, P2342543994889574793.a n = A134343 n

/-- Found by the tactic `unfold_references`. -/
theorem P2342543994889574793.correct : P2342543994889574793.Spec := by
  intro n
  simp only [A134343, Nat.add_sub_cancel, A134343.P2342543994889574793.a, A134343.P11380617863790759177.a, A008441, A008441.P257068461411472066.a, A062157, A062157.P13834877263571195293.a, A002654, A002654.P11574922253888480122.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A121262, A121262.P5808261376347758400.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134343

/-! ## A134343.P6840643936562526087

`A008441(n)/A033999(n+2)`
-/

namespace A134343.P6840643936562526087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008441 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A134343.P6840643936562526087

namespace A134343

/-- `A008441(n)/A033999(n+2)` -/
def P6840643936562526087.Spec : Prop :=
  ∀ n, P6840643936562526087.a n = (A134343 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6840643936562526087.correct : P6840643936562526087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134343] [A134343.P6840643936562526087.a, A134343.P11380617863790759177.a] [A008441, A008441.P257068461411472066.a, A033999, A033999.P17703899380244199787.a, A002654, A002654.P11574922253888480122.a, A001826, A001826.P1518250824516108745.a, A001842, A001842.P7159875081872045936.f1, A001842.P7159875081872045936.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A121262, A121262.P5808261376347758400.a]

end A134343

/-! ## A134343.P7396741547931498909

`A008441(n)*A054354(A054353(n+1))`
-/

namespace A134343.P7396741547931498909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 n * A054354 (A054353 (n + 1)).toNat

end

end A134343.P7396741547931498909

namespace A134343

/-- `A008441(n)*A054354(A054353(n+1))` -/
def P7396741547931498909.Spec : Prop :=
  ∀ n, P7396741547931498909.a n = A134343 n

end A134343

/-! ## A134343.P474422373503537292

`A008441(n)/A273225(n)*A274621(n)`
-/

namespace A134343.P474422373503537292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008441 n : ℚ) / (A273225 n : ℚ) * (A274621 n : ℚ)

end

end A134343.P474422373503537292

namespace A134343

/-- `A008441(n)/A273225(n)*A274621(n)` -/
def P474422373503537292.Spec : Prop :=
  ∀ n, P474422373503537292.a n = (A134343 n : ℚ)

end A134343

/-! ## A134343.P12163342433810778067

`A008441(n)*A273225(n)/A274621(n)`
-/

namespace A134343.P12163342433810778067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008441 n * A273225 n : ℚ) / (A274621 n : ℚ)

end

end A134343.P12163342433810778067

namespace A134343

/-- `A008441(n)*A273225(n)/A274621(n)` -/
def P12163342433810778067.Spec : Prop :=
  ∀ n, P12163342433810778067.a n = (A134343 n : ℚ)

end A134343

/-! ## A134343.P6945401909034598701

`A125079(2*n)*(-1)^n`
-/

namespace A134343.P6945401909034598701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125079 (2 * n) * (-1) ^ n

end

end A134343.P6945401909034598701

namespace A134343

/-- `A125079(2*n)*(-1)^n` -/
def P6945401909034598701.Spec : Prop :=
  ∀ n, P6945401909034598701.a n = A134343 n

end A134343

/-! ## A134343.P14669971841350962211

`A033999(n)*A125079(2*n)`
-/

namespace A134343.P14669971841350962211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A125079 (2 * n)

end

end A134343.P14669971841350962211

namespace A134343

/-- `A033999(n)*A125079(2*n)` -/
def P14669971841350962211.Spec : Prop :=
  ∀ n, P14669971841350962211.a n = A134343 n

end A134343

/-! ## A134343.P340361609529555573

`(2-A010684(n))*A125079(2*n)`
-/

namespace A134343.P340361609529555573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A010684 n) * A125079 (2 * n)

end

end A134343.P340361609529555573

namespace A134343

/-- `(2-A010684(n))*A125079(2*n)` -/
def P340361609529555573.Spec : Prop :=
  ∀ n, P340361609529555573.a n = A134343 n

end A134343

/-! ## A134343.P9644988006026852695

`A033999(n)*A116604(2*n)`
-/

namespace A134343.P9644988006026852695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A116604 (2 * n)

end

end A134343.P9644988006026852695

namespace A134343

/-- `A033999(n)*A116604(2*n)` -/
def P9644988006026852695.Spec : Prop :=
  ∀ n, P9644988006026852695.a n = A134343 n

end A134343

/-! ## A134343.P9235524966530611649

`A033999(n)*A129447(2*n)`
-/

namespace A134343.P9235524966530611649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A129447 (2 * n)

end

end A134343.P9235524966530611649

namespace A134343

/-- `A033999(n)*A129447(2*n)` -/
def P9235524966530611649.Spec : Prop :=
  ∀ n, P9235524966530611649.a n = A134343 n

end A134343

/-! ## A134343.P10247188831133083288

`A033999(n)*A138741(2*n)`
-/

namespace A134343.P10247188831133083288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A138741 (2 * n)

end

end A134343.P10247188831133083288

namespace A134343

/-- `A033999(n)*A138741(2*n)` -/
def P10247188831133083288.Spec : Prop :=
  ∀ n, P10247188831133083288.a n = A134343 n

end A134343

/-! ## A134343.P5048750864417589787

`A008441(n)*A034947(2*n+1)`
-/

namespace A134343.P5048750864417589787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 n * A034947 (2 * n + 1)

end

end A134343.P5048750864417589787

namespace A134343

/-- `A008441(n)*A034947(2*n+1)` -/
def P5048750864417589787.Spec : Prop :=
  ∀ n, P5048750864417589787.a n = A134343 n

end A134343

/-! ## A134343.P1392629580652163

`(2-A010684(n))*A116604(2*n)`
-/

namespace A134343.P1392629580652163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A010684 n) * A116604 (2 * n)

end

end A134343.P1392629580652163

namespace A134343

/-- `(2-A010684(n))*A116604(2*n)` -/
def P1392629580652163.Spec : Prop :=
  ∀ n, P1392629580652163.a n = A134343 n

end A134343

/-! ## A134343.P15299203148857675768

`(2-A010684(n))*A129447(2*n)`
-/

namespace A134343.P15299203148857675768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A010684 n) * A129447 (2 * n)

end

end A134343.P15299203148857675768

namespace A134343

/-- `(2-A010684(n))*A129447(2*n)` -/
def P15299203148857675768.Spec : Prop :=
  ∀ n, P15299203148857675768.a n = A134343 n

end A134343

/-! ## A134343.P3956589824552231475

`(2-A010684(n))*A138741(2*n)`
-/

namespace A134343.P3956589824552231475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A010684 n) * A138741 (2 * n)

end

end A134343.P3956589824552231475

namespace A134343

/-- `(2-A010684(n))*A138741(2*n)` -/
def P3956589824552231475.Spec : Prop :=
  ∀ n, P3956589824552231475.a n = A134343 n

end A134343

/-! ## A134343.P17488309388740445183

`A034947(2*n+1)*A116604(2*n)`
-/

namespace A134343.P17488309388740445183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 (2 * n + 1) * A116604 (2 * n)

end

end A134343.P17488309388740445183

namespace A134343

/-- `A034947(2*n+1)*A116604(2*n)` -/
def P17488309388740445183.Spec : Prop :=
  ∀ n, P17488309388740445183.a n = A134343 n

end A134343

/-! ## A134343.P15827503431819000657

`(A057427(n)-2)^n*A138741(2*n)`
-/

namespace A134343.P15827503431819000657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A057427 n - 2) ^ n * A138741 (2 * n)

end

end A134343.P15827503431819000657

namespace A134343

/-- `(A057427(n)-2)^n*A138741(2*n)` -/
def P15827503431819000657.Spec : Prop :=
  ∀ n, P15827503431819000657.a n = A134343 n

end A134343

/-!
# A134344: Composite numbers such that the arithmetic mean of their prime factors (counted with multiplicity) is prime.

The programs for A134344, there is no canonical definition to state claims against.
-/

/-! ## A134344.P10744747501300705989

`filter[A316525(1+n), A005171(#)]`
-/

namespace A134344.P10744747501300705989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A134344.P10744747501300705989

/-! ## A134344.P15893778620030920011

`filter[A316525(n+1), A066247(#)]`
-/

namespace A134344.P15893778620030920011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A134344.P15893778620030920011

/-! ## A134344.P13736806948247734675

`∩[A002808(n+1), A316525(n+1)]`
-/

namespace A134344.P13736806948247734675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134344.P13736806948247734675

/-! ## A134344.P15490078480932480064

`∩[A018252(n+1), A316525(n+1)]`
-/

namespace A134344.P15490078480932480064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134344.P15490078480932480064

/-! ## A134344.P3444911764758508160

`∩[A078177(n+1), A316525(n+1)]`
-/

namespace A134344.P3444911764758508160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134344.P3444911764758508160

/-! ## A134344.P3882575596269035902

`∩[A134376(n+1), A316525(n+1)]`
-/

namespace A134344.P3882575596269035902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134344.P3882575596269035902

/-! ## A134344.P17959631112316628877

`∩[A141468(n+1), A316525(n+1)]`
-/

namespace A134344.P17959631112316628877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134344.P17959631112316628877

/-! ## A134344.P12517959589171556746

`lt[A339579(n+1), char[A316525(n+1)]]`
-/

namespace A134344.P12517959589171556746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339579 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316525 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A134344.P12517959589171556746

/-!
# A134345: Number of partitions of n into odd squarefree parts.

The programs for A134345, there is no canonical definition to state claims against.
-/

/-! ## A134345.P9038780257531076071

`∑[A280169(n)]`
-/

namespace A134345.P9038780257531076071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134345.P9038780257531076071

/-! ## A134345.P13461957492252995278

`A280169(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A134345.P13461957492252995278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A280169 n + a (A023443 n).toNat

end

end A134345.P13461957492252995278

/-! ## A134345.P10953400926205151822

`A112193(n)-A157928(A322308(n))`
-/

namespace A134345.P10953400926205151822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112193 n - A157928 (A322308 n).toNat

end

end A134345.P10953400926205151822

/-! ## A134345.P13131618462984394617

`A290307(A027379(n+7)-6)-A157928(A322308(n))`
-/

namespace A134345.P13131618462984394617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290307 (A027379 (n + 7) - 6).toNat - A157928 (A322308 n).toNat

end

end A134345.P13131618462984394617

/-! ## A134345.P2792376586408823327

`A112193(n)-∑[A011736(A054907(n))]`
-/

namespace A134345.P2792376586408823327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011736 (A054907 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112193 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134345.P2792376586408823327

/-!
# A134346: Triangle read by rows: T(n,k) = (2^(n+1)-1)*binomial(n,k).

The programs for A134346, the canonical program `A134346.P11709512761544925414` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134346 has offset 0).

The definition of A134346 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134346.P11709512761544925414

`2*(T(n-1,k)+T(n-1,k-1))+C(row(n), col(n))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134346

/-- `2*(T(n-1,k)+T(n-1,k-1))+C(row(n), col(n))` -/
def P11709512761544925414.Spec : Prop :=
  ∀ n, (P11709512761544925414.a n : ℤ) = A134346 n

theorem P11709512761544925414.correct : P11709512761544925414.Spec := by
  intro n
  simp only [A134346]

end A134346

/-! ## A134346.P2349826619229368993

`(2^(row(n)+1)-1)*C(row(n), col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A134346.P2349826619229368993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ (SequenceMachineLib.triRow n + 1) : ℤ) - 1) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A134346.P2349826619229368993

namespace A134346

/-- `(2^(row(n)+1)-1)*C(row(n), col(n))` -/
def P2349826619229368993.Spec : Prop :=
  ∀ n, P2349826619229368993.a n = A134346 n

end A134346

/-! ## A134346.P2930328525065868601

`A000225(row(n)+1)*A007318(C(row(n)+1, 2)+col(n))`
-/

namespace A134346.P2930328525065868601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (SequenceMachineLib.triRow n + 1) * A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A134346.P2930328525065868601

namespace A134346

/-- `A000225(row(n)+1)*A007318(C(row(n)+1, 2)+col(n))` -/
def P2930328525065868601.Spec : Prop :=
  ∀ n, P2930328525065868601.a n = A134346 n

end A134346

/-! ## A134346.P9392044178994221373

`∑[2*T(n-1,k)]*C(row(n), col(n))` with `a(0)=1`
-/

namespace A134346.P9392044178994221373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A134346.P9392044178994221373

namespace A134346

/-- `∑[2*T(n-1,k)]*C(row(n), col(n))` -/
def P9392044178994221373.Spec : Prop :=
  ∀ n, (P9392044178994221373.a n : ℤ) = A134346 n

end A134346

/-! ## A134346.P14595010707171175406

`T(n-1,k)+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)+C(row(n), col(n))` with `a(0)=1`
-/

namespace A134346.P14595010707171175406
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n))

end

end A134346.P14595010707171175406

namespace A134346

/-- `T(n-1,k)+T(n-1,k-1)+T(n-1,k)+T(n-1,k-1)+C(row(n), col(n))` -/
def P14595010707171175406.Spec : Prop :=
  ∀ n, (P14595010707171175406.a n : ℤ) = A134346 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14595010707171175406.correct : P14595010707171175406.Spec := by
  intro n
  simp only [A134346, Nat.add_sub_cancel, A134346.P14595010707171175406.a, A134346.P11709512761544925414.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134346

/-! ## A134346.P12585640809308734003

`3*T(n-1,k)+3*T(n-1,k-1)-2*T(n-2,k)-4*T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` with `a(0)=1`
-/

namespace A134346.P12585640809308734003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * SequenceMachineLib.triUp a n + 3 * SequenceMachineLib.triUpLeft a n - 2 * SequenceMachineLib.triUp2 a n - 4 * SequenceMachineLib.triUp2Left a n - 2 * SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A134346.P12585640809308734003

namespace A134346

/-- `3*T(n-1,k)+3*T(n-1,k-1)-2*T(n-2,k)-4*T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` -/
def P12585640809308734003.Spec : Prop :=
  ∀ n, P12585640809308734003.a n = A134346 n

end A134346

/-! ## A134346.P6230336666538220483

`A007318(n)+2*(T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A134346.P6230336666538220483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007318 n + 2 * (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A134346.P6230336666538220483

namespace A134346

/-- `A007318(n)+2*(T(n-1,k)+T(n-1,k-1))` -/
def P6230336666538220483.Spec : Prop :=
  ∀ n, P6230336666538220483.a n = A134346 n

end A134346

/-! ## A134346.P9207847013195505902

`A038208(n)+2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A134346.P9207847013195505902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A038208 n + (2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n))

end

end A134346.P9207847013195505902

namespace A134346

/-- `A038208(n)+2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P9207847013195505902.Spec : Prop :=
  ∀ n, P9207847013195505902.a n = A134346 n

end A134346

/-! ## A134346.P2688743778519927591

`A007318(n)*A126646(row(n))`
-/

namespace A134346.P2688743778519927591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A126646 (SequenceMachineLib.triRow n)

end

end A134346.P2688743778519927591

namespace A134346

/-- `A007318(n)*A126646(row(n))` -/
def P2688743778519927591.Spec : Prop :=
  ∀ n, P2688743778519927591.a n = A134346 n

end A134346

/-! ## A134346.P6609946835705553961

`2*A038208(n)-A007318(n)`
-/

namespace A134346.P6609946835705553961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038208 n - A007318 n

end

end A134346.P6609946835705553961

namespace A134346

/-- `2*A038208(n)-A007318(n)` -/
def P6609946835705553961.Spec : Prop :=
  ∀ n, P6609946835705553961.a n = A134346 n

end A134346

/-! ## A134346.P5744478784906209554

`(A140513(n)-1)*abs(A108086(n))`
-/

namespace A134346.P5744478784906209554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A140513 n - 1) * |A108086 n|

end

end A134346.P5744478784906209554

namespace A134346

/-- `(A140513(n)-1)*abs(A108086(n))` -/
def P5744478784906209554.Spec : Prop :=
  ∀ n, P5744478784906209554.a n = A134346 n

end A134346

/-! ## A134346.P17159888452186759776

`(A140513(n)-1)*lcm(2, A132046(n))/2`
-/

namespace A134346.P17159888452186759776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140513 n - 1 : ℚ) * ((Int.lcm 2 (A132046 n) : ℚ) / 2)

end

end A134346.P17159888452186759776

namespace A134346

/-- `(A140513(n)-1)*lcm(2, A132046(n))/2` -/
def P17159888452186759776.Spec : Prop :=
  ∀ n, P17159888452186759776.a n = (A134346 n : ℚ)

end A134346

/-! ## A134346.P7689929265171548069

`A007318(n)*A255047(A002024(n+1))`
-/

namespace A134346.P7689929265171548069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A255047 (A002024 (n + 1)).toNat

end

end A134346.P7689929265171548069

namespace A134346

/-- `A007318(n)*A255047(A002024(n+1))` -/
def P7689929265171548069.Spec : Prop :=
  ∀ n, P7689929265171548069.a n = A134346 n

end A134346

/-! ## A134346.P13773047509100828277

`A007318(n)*A140513(n)-A007318(n)`
-/

namespace A134346.P13773047509100828277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A140513 n - A007318 n

end

end A134346.P13773047509100828277

namespace A134346

/-- `A007318(n)*A140513(n)-A007318(n)` -/
def P13773047509100828277.Spec : Prop :=
  ∀ n, P13773047509100828277.a n = A134346 n

end A134346

/-! ## A134346.P1750275193016908159

`A308737(n+1)+A308737(n)-A007318(n+1)`
-/

namespace A134346.P1750275193016908159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308737 (n + 1) + (A308737 n - A007318 (n + 1))

end

end A134346.P1750275193016908159

namespace A134346

/-- `A308737(n+1)+A308737(n)-A007318(n+1)` -/
def P1750275193016908159.Spec : Prop :=
  ∀ n, P1750275193016908159.a n = A134346 n

end A134346

/-! ## A134346.P14153774111881720333

`A007318(n)*∑{d}[A137688(n), #]`
-/

namespace A134346.P14153774111881720333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137688 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℤ)

end

end A134346.P14153774111881720333

namespace A134346

/-- `A007318(n)*∑{d}[A137688(n), #]` -/
def P14153774111881720333.Spec : Prop :=
  ∀ n, P14153774111881720333.a n = A134346 n

end A134346

/-! ## A134346.P14694559250101327007

`A378959(A099627(n))`
-/

namespace A134346.P14694559250101327007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378959 (A099627 n).toNat

end

end A134346.P14694559250101327007

namespace A134346

/-- `A378959(A099627(n))` -/
def P14694559250101327007.Spec : Prop :=
  ∀ n, P14694559250101327007.a n = A134346 n

end A134346

/-!
# A134347: A007318^(-1) * A134346.

The programs for A134347, the canonical program `A134347.P5892652363670150920` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134347 has offset 0).

The definition of A134347 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134347.P11840309510680329273

`T(T(n-1,k+1), 2*T(n-1,k+1))+T(n-1,k)+2*T(n-1,k-1)` with `a(0)=1`
-/

namespace A134347.P11840309510680329273
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpRight a n : ℤ) + SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triUpLeft a n

end

end A134347.P11840309510680329273

namespace A134347

/-- `T(T(n-1,k+1), 2*T(n-1,k+1))+T(n-1,k)+2*T(n-1,k-1)` -/
def P11840309510680329273.Spec : Prop :=
  ∀ n, (P11840309510680329273.a n : ℤ) = A134347 n

end A134347

/-! ## A134347.P16788474629040564278

`T(n-1,k)+3*T(n-1,k-1)-T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=2`
-/

namespace A134347.P16788474629040564278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.triUp a n + 3 * SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2Left a n - 2 * SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) ((SequenceMachineLib.triCol n : ℤ) - 2)

end

end A134347.P16788474629040564278

namespace A134347

/-- `T(n-1,k)+3*T(n-1,k-1)-T(n-2,k-1)-2*T(row(n)-2, col(n)-2)` -/
def P16788474629040564278.Spec : Prop :=
  ∀ n, P16788474629040564278.a n = A134347 n

end A134347

/-! ## A134347.P13464006275373987785

`A208659(1+n)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A134347.P13464006275373987785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A208659 (1 + n) + SequenceMachineLib.triUpLeft a n

end

end A134347.P13464006275373987785

namespace A134347

/-- `A208659(1+n)+T(n-1,k-1)` -/
def P13464006275373987785.Spec : Prop :=
  ∀ n, P13464006275373987785.a n = A134347 n

end A134347

/-! ## A134347.P9825756405310686828

`2*A013609(n)-char[∑[n-1]]`
-/

namespace A134347.P9825756405310686828
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A013609 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A134347.P9825756405310686828

namespace A134347

/-- `2*A013609(n)-char[∑[n-1]]` -/
def P9825756405310686828.Spec : Prop :=
  ∀ n, P9825756405310686828.a n = A134347 n

end A134347

/-! ## A134347.P8126505705095139646

`abs(2*A303872(n)-char[∑[n-1]])`
-/

namespace A134347.P8126505705095139646
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A303872 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)|

end

end A134347.P8126505705095139646

namespace A134347

/-- `abs(2*A303872(n)-char[∑[n-1]])` -/
def P8126505705095139646.Spec : Prop :=
  ∀ n, P8126505705095139646.a n = A134347 n

end A134347

/-! ## A134347.P3135262764846401346

`A210196(n+1)+Δ[A238303(n)]`
-/

namespace A134347.P3135262764846401346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210196 (n + 1) + (f1 (n + 1) - f1 n)

end

end A134347.P3135262764846401346

namespace A134347

/-- `A210196(n+1)+Δ[A238303(n)]` -/
def P3135262764846401346.Spec : Prop :=
  ∀ n, P3135262764846401346.a n = A134347 n

end A134347

/-! ## A134347.P4425716680631138961

`A210196(n+1)-Δ[A010054(n)]`
-/

namespace A134347.P4425716680631138961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210196 (n + 1) - (f1 (n + 1) - f1 n)

end

end A134347.P4425716680631138961

namespace A134347

/-- `A210196(n+1)-Δ[A010054(n)]` -/
def P4425716680631138961.Spec : Prop :=
  ∀ n, P4425716680631138961.a n = A134347 n

end A134347

/-! ## A134347.P16298679692725883098

`A210196(n+1)-Δ[A035214(n)]`
-/

namespace A134347.P16298679692725883098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210196 (n + 1) - (f1 (n + 1) - f1 n)

end

end A134347.P16298679692725883098

namespace A134347

/-- `A210196(n+1)-Δ[A035214(n)]` -/
def P16298679692725883098.Spec : Prop :=
  ∀ n, P16298679692725883098.a n = A134347 n

end A134347

/-! ## A134347.P5892652363670150920

`A013609(n)+A013609(n)-A073424(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134347

/-- `A013609(n)+A013609(n)-A073424(n+1)` -/
def P5892652363670150920.Spec : Prop :=
  ∀ n, P5892652363670150920.a n = A134347 n

theorem P5892652363670150920.correct : P5892652363670150920.Spec := by
  intro n
  simp only [A134347]

end A134347

/-! ## A134347.P17356530115195861089

`A209757(n+1)-Δ[A013609(n)]`
-/

namespace A134347.P17356530115195861089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209757 (n + 1) - (f1 (n + 1) - f1 n)

end

end A134347.P17356530115195861089

namespace A134347

/-- `A209757(n+1)-Δ[A013609(n)]` -/
def P17356530115195861089.Spec : Prop :=
  ∀ n, P17356530115195861089.a n = A134347 n

end A134347

/-! ## A134347.P6565299296498055540

`A276985(n+1)-A013609(n+1)`
-/

namespace A134347.P6565299296498055540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276985 (n + 1) - A013609 (n + 1)

end

end A134347.P6565299296498055540

namespace A134347

/-- `A276985(n+1)-A013609(n+1)` -/
def P6565299296498055540.Spec : Prop :=
  ∀ n, P6565299296498055540.a n = A134347 n

end A134347

/-! ## A134347.P3259472893028589428

`A193862(n)+A193862(n)-A013609(n+1)`
-/

namespace A134347.P3259472893028589428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193862 n + (A193862 n - A013609 (n + 1))

end

end A134347.P3259472893028589428

namespace A134347

/-- `A193862(n)+A193862(n)-A013609(n+1)` -/
def P3259472893028589428.Spec : Prop :=
  ∀ n, P3259472893028589428.a n = A134347 n

end A134347

/-! ## A134347.P13799695953359742451

`A209757(n+1)+A013609(n)-A013609(n+1)`
-/

namespace A134347.P13799695953359742451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209757 (n + 1) + (A013609 n - A013609 (n + 1))

end

end A134347.P13799695953359742451

namespace A134347

/-- `A209757(n+1)+A013609(n)-A013609(n+1)` -/
def P13799695953359742451.Spec : Prop :=
  ∀ n, P13799695953359742451.a n = A134347 n

end A134347

/-! ## A134347.P1733260715968841772

`A210204(∑[char[∑[n]]]²-n)`
-/

namespace A134347.P1733260715968841772
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210204 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A134347.P1733260715968841772

namespace A134347

/-- `A210204(∑[char[∑[n]]]²-n)` -/
def P1733260715968841772.Spec : Prop :=
  ∀ n, P1733260715968841772.a n = A134347 n

end A134347

/-! ## A134347.P18118428643312284013

`A013609(comp[C(n, 2)])-A013609(n+1)`
-/

namespace A134347.P18118428643312284013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) - A013609 (n + 1)

end

end A134347.P18118428643312284013

namespace A134347

/-- `A013609(comp[C(n, 2)])-A013609(n+1)` -/
def P18118428643312284013.Spec : Prop :=
  ∀ n, P18118428643312284013.a n = A134347 n

end A134347

/-! ## A134347.P3041983810438058350

`abs(A185342(n))-A013609(n+1)`
-/

namespace A134347.P3041983810438058350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A185342 n| - A013609 (n + 1)

end

end A134347.P3041983810438058350

namespace A134347

/-- `abs(A185342(n))-A013609(n+1)` -/
def P3041983810438058350.Spec : Prop :=
  ∀ n, P3041983810438058350.a n = A134347 n

end A134347

/-!
# A134348: A007318^(-1) * A134347.

The programs for A134348, the canonical program `A134348.P202855012637188097` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134348 has offset 0).

The definition of A134348 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134348.P202855012637188097

`2*A130123(n)-A130595(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A134348

/-- `2*A130123(n)-A130595(n)` -/
def P202855012637188097.Spec : Prop :=
  ∀ n, P202855012637188097.a n = A134348 n

theorem P202855012637188097.correct : P202855012637188097.Spec := by
  intro n
  simp only [A134348]

end A134348

/-! ## A134348.P13559724598674375209

`A155559(A127648(n))-A130595(n)`
-/

namespace A134348.P13559724598674375209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 (A127648 n).toNat - A130595 n

end

end A134348.P13559724598674375209

namespace A134348

/-- `A155559(A127648(n))-A130595(n)` -/
def P13559724598674375209.Spec : Prop :=
  ∀ n, P13559724598674375209.a n = A134348 n

end A134348

/-! ## A134348.P2642361116408387569

`Δ[A140513(n)]-A130595(n)`
-/

namespace A134348.P2642361116408387569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140513 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A130595 n

end

end A134348.P2642361116408387569

namespace A134348

/-- `Δ[A140513(n)]-A130595(n)` -/
def P2642361116408387569.Spec : Prop :=
  ∀ n, P2642361116408387569.a n = A134348 n

end A134348

/-! ## A134348.P10462447478526962192

`Δ[A055248(n)]*A097807(n)`
-/

namespace A134348.P10462447478526962192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055248 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A097807 n

end

end A134348.P10462447478526962192

namespace A134348

/-- `Δ[A055248(n)]*A097807(n)` -/
def P10462447478526962192.Spec : Prop :=
  ∀ n, P10462447478526962192.a n = A134348 n

end A134348

/-! ## A134348.P17653542473281448086

`Δ[abs(A103316(n))]*A097807(n)`
-/

namespace A134348.P17653542473281448086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A103316 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A097807 n

end

end A134348.P17653542473281448086

namespace A134348

/-- `Δ[abs(A103316(n))]*A097807(n)` -/
def P17653542473281448086.Spec : Prop :=
  ∀ n, P17653542473281448086.a n = A134348 n

end A134348

/-! ## A134348.P15306100491352199365

`floor(ratio[A130321(n)]-A130595(n))`
-/

namespace A134348.P15306100491352199365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ) - (A130595 n : ℚ)⌋

end

end A134348.P15306100491352199365

namespace A134348

/-- `floor(ratio[A130321(n)]-A130595(n))` -/
def P15306100491352199365.Spec : Prop :=
  ∀ n, P15306100491352199365.a n = A134348 n

end A134348

/-! ## A134348.P5452948480674569318

`(A055248(n+1)-A055248(n))*A097807(n)`
-/

namespace A134348.P5452948480674569318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A055248 (n + 1) - A055248 n) * A097807 n

end

end A134348.P5452948480674569318

namespace A134348

/-- `(A055248(n+1)-A055248(n))*A097807(n)` -/
def P5452948480674569318.Spec : Prop :=
  ∀ n, P5452948480674569318.a n = A134348 n

end A134348

/-! ## A134348.P3853912403786309938

`Δ[A000203(A137688(n))]-A130595(n)`
-/

namespace A134348.P3853912403786309938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A137688 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A130595 n

end

end A134348.P3853912403786309938

namespace A134348

/-- `Δ[A000203(A137688(n))]-A130595(n)` -/
def P3853912403786309938.Spec : Prop :=
  ∀ n, P3853912403786309938.a n = A134348 n

end A134348

/-! ## A134348.P5248548134559180583

`Δ[A000203(2^A003056(n))]-A130595(n)`
-/

namespace A134348.P5248548134559180583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A003056 n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A130595 n

end

end A134348.P5248548134559180583

namespace A134348

/-- `Δ[A000203(2^A003056(n))]-A130595(n)` -/
def P5248548134559180583.Spec : Prop :=
  ∀ n, P5248548134559180583.a n = A134348 n

end A134348

/-! ## A134348.P12373974860019608991

`A005843(A130123(n))-A130595(n)`
-/

namespace A134348.P12373974860019608991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A130123 n).toNat - A130595 n

end

end A134348.P12373974860019608991

namespace A134348

/-- `A005843(A130123(n))-A130595(n)` -/
def P12373974860019608991.Spec : Prop :=
  ∀ n, P12373974860019608991.a n = A134348 n

end A134348

/-!
# A134349: Triangle read by rows: T(n,m) = 2^(m+1)*binomial(n,m) if m!=n, and T(n,n) = 2^(n+2)-3 .

The programs for A134349, there is no canonical definition to state claims against.
-/

/-! ## A134349.P9022477719478521791

`A114752(A134347(n))`
-/

namespace A134349.P9022477719478521791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114752 (A134347 n).toNat

end

end A134349.P9022477719478521791

/-!
# A134350: Row sums of triangle A134349.

The programs for A134350, the canonical program `A134350.P725072325556105248` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134350 has offset 0).

The definition of A134350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134350.P10807298661231977009

`ogf((1+x-8x^2)/(1-6x+11x^2-6x^3))`
-/

namespace A134350.P10807298661231977009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -8] [1, -6, 11, -6] n

end

end A134350.P10807298661231977009

namespace A134350

/-- `ogf((1+x-8x^2)/(1-6x+11x^2-6x^3))` -/
def P10807298661231977009.Spec : Prop :=
  ∀ n, P10807298661231977009.a n = A134350 n

/-- Found by the tactic `generating_function`. -/
theorem P10807298661231977009.correct : P10807298661231977009.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134350, Nat.add_sub_cancel, A134350.P10807298661231977009.a, A134350.P725072325556105248.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A134350

/-! ## A134350.P725072325556105248

`2^(n+1)+2*3^n-3`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134350

/-- `2^(n+1)+2*3^n-3` -/
def P725072325556105248.Spec : Prop :=
  ∀ n, P725072325556105248.a n = A134350 n

theorem P725072325556105248.correct : P725072325556105248.Spec := by
  intro n
  simp only [A134350]

end A134350

/-! ## A134350.P3480431641221420554

`6*a(n-1)-11*a(n-2)+6*a(n-3)` with `a(0)=1, a(1)=7, a(2)=23`
-/

namespace A134350.P3480431641221420554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 23] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3)

end

end A134350.P3480431641221420554

namespace A134350

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)` -/
def P3480431641221420554.Spec : Prop :=
  ∀ n, P3480431641221420554.a n = A134350 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3480431641221420554.correct : P3480431641221420554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A134350, Nat.add_sub_cancel, A134350.P3480431641221420554.a, A134350.P725072325556105248.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A134350, Nat.add_sub_cancel, A134350.P3480431641221420554.a, A134350.P725072325556105248.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A134350

/-! ## A134350.P5148293842449141314

`∑[ogf((1+x-8x^2)/(1-5x+6x^2))]`
-/

namespace A134350.P5148293842449141314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -8] [1, -5, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134350.P5148293842449141314

namespace A134350

/-- `∑[ogf((1+x-8x^2)/(1-5x+6x^2))]` -/
def P5148293842449141314.Spec : Prop :=
  ∀ n, P5148293842449141314.a n = A134350 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5148293842449141314.correct : P5148293842449141314.Spec := by
  sequence_tactic Tactics.keepers_merged [A134350] [A134350.P5148293842449141314.f1, A134350.P5148293842449141314.a, A134350.P725072325556105248.a] []

end A134350

/-! ## A134350.P11813676186712622861

`3*(2-(2^n/3-a(n-1)))` with `a(0)=1`
-/

namespace A134350.P11813676186712622861
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  3 * (2 - ((2 ^ n : ℚ) / 3 - a (n - 1)))

end

end A134350.P11813676186712622861

namespace A134350

/-- `3*(2-(2^n/3-a(n-1)))` -/
def P11813676186712622861.Spec : Prop :=
  ∀ n, P11813676186712622861.a n = (A134350 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11813676186712622861.correct : P11813676186712622861.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A134350, Nat.add_sub_cancel, A134350.P11813676186712622861.a, A134350.P725072325556105248.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A134350, Nat.add_sub_cancel, A134350.P11813676186712622861.a, A134350.P725072325556105248.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A134350

/-! ## A134350.P2456469241080057597

`Δ[A254028(n)-3*n]`
-/

namespace A134350.P2456469241080057597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254028 n - (3 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134350.P2456469241080057597

namespace A134350

/-- `Δ[A254028(n)-3*n]` -/
def P2456469241080057597.Spec : Prop :=
  ∀ n, P2456469241080057597.a n = A134350 n

/-- Found by the tactic `unfold_references`. -/
theorem P2456469241080057597.correct : P2456469241080057597.Spec := by
  intro n
  simp only [A134350, Nat.add_sub_cancel, A134350.P2456469241080057597.f1, A134350.P2456469241080057597.a, A134350.P725072325556105248.a, A254028, A254028.P7205106388263872069.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134350

/-! ## A134350.P8764721118655638207

`xor(1, 2*(A007689(n)-2))`
-/

namespace A134350.P8764721118655638207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * (A007689 n - 2))

end

end A134350.P8764721118655638207

namespace A134350

/-- `xor(1, 2*(A007689(n)-2))` -/
def P8764721118655638207.Spec : Prop :=
  ∀ n, P8764721118655638207.a n = A134350 n

end A134350

/-! ## A134350.P12213646504117131723

`∑{#}[n, C(n, #)*A134351(#)]`
-/

namespace A134350.P12213646504117131723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A134351 k

end

end A134350.P12213646504117131723

namespace A134350

/-- `∑{#}[n, C(n, #)*A134351(#)]` -/
def P12213646504117131723.Spec : Prop :=
  ∀ n, P12213646504117131723.a n = A134350 n

end A134350

/-! ## A134350.P5332284464442194265

`abs(2*(3-A001550(n))-1)`
-/

namespace A134350.P5332284464442194265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * (3 - A001550 n) - 1|

end

end A134350.P5332284464442194265

namespace A134350

/-- `abs(2*(3-A001550(n))-1)` -/
def P5332284464442194265.Spec : Prop :=
  ∀ n, P5332284464442194265.a n = A134350 n

end A134350

/-! ## A134350.P7263601041502306571

`Δ[A072674(n)-(3*n+1)]`
-/

namespace A134350.P7263601041502306571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072674 n - (3 * n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134350.P7263601041502306571

namespace A134350

/-- `Δ[A072674(n)-(3*n+1)]` -/
def P7263601041502306571.Spec : Prop :=
  ∀ n, P7263601041502306571.a n = A134350 n

/-- Found by the tactic `unfold_references`. -/
theorem P7263601041502306571.correct : P7263601041502306571.Spec := by
  intro n
  simp only [A134350, Nat.add_sub_cancel, A134350.P7263601041502306571.f1, A134350.P7263601041502306571.a, A134350.P725072325556105248.a, A072674, A072674.P1789877644114154906.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134350

/-! ## A134350.P4574846111310673921

`∑[A155559(n)+A003946(n)]`
-/

namespace A134350.P4574846111310673921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n + A003946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134350.P4574846111310673921

namespace A134350

/-- `∑[A155559(n)+A003946(n)]` -/
def P4574846111310673921.Spec : Prop :=
  ∀ n, P4574846111310673921.a n = A134350 n

end A134350

/-! ## A134350.P3627150893841717398

`Δ[A126646(n)+A107583(n)]`
-/

namespace A134350.P3627150893841717398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + A107583 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134350.P3627150893841717398

namespace A134350

/-- `Δ[A126646(n)+A107583(n)]` -/
def P3627150893841717398.Spec : Prop :=
  ∀ n, P3627150893841717398.a n = A134350 n

/-- Found by the tactic `unfold_references`. -/
theorem P3627150893841717398.correct : P3627150893841717398.Spec := by
  intro n
  simp only [A134350, Nat.add_sub_cancel, A134350.P3627150893841717398.f1, A134350.P3627150893841717398.a, A134350.P725072325556105248.a, A107583, A107583.P8707585772826993051.a, A126646, A126646.P3746310572697910447.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134350

/-! ## A134350.P2071460056848948046

`Δ[A107583(n)+A000079(n+1)]`
-/

namespace A134350.P2071460056848948046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107583 n + A000079 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134350.P2071460056848948046

namespace A134350

/-- `Δ[A107583(n)+A000079(n+1)]` -/
def P2071460056848948046.Spec : Prop :=
  ∀ n, P2071460056848948046.a n = A134350 n

/-- Found by the tactic `unfold_references`. -/
theorem P2071460056848948046.correct : P2071460056848948046.Spec := by
  intro n
  simp only [A134350, Nat.add_sub_cancel, A134350.P2071460056848948046.f1, A134350.P2071460056848948046.a, A134350.P725072325556105248.a, A000079, A000079.P10855139691139572931.a, A107583, A107583.P8707585772826993051.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134350

/-! ## A134350.P8891214467407044100

`∑[A003946(n)+A000079(n)-A000007(n)]`
-/

namespace A134350.P8891214467407044100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n + A000079 n - A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134350.P8891214467407044100

namespace A134350

/-- `∑[A003946(n)+A000079(n)-A000007(n)]` -/
def P8891214467407044100.Spec : Prop :=
  ∀ n, P8891214467407044100.a n = A134350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8891214467407044100.correct : P8891214467407044100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134350] [A134350.P8891214467407044100.f1, A134350.P8891214467407044100.a, A134350.P725072325556105248.a] [A000007, A000007.P6599383543502402472.a, A000079, A000079.P10855139691139572931.a, A003946, A003946.P16906267465822723131.a]

end A134350

/-! ## A134350.P8534043854317031202

`Δ[A000244(n)+A000225(n+1)-A016789(n)]`
-/

namespace A134350.P8534043854317031202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n + A000225 (n + 1) - A016789 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134350.P8534043854317031202

namespace A134350

/-- `Δ[A000244(n)+A000225(n+1)-A016789(n)]` -/
def P8534043854317031202.Spec : Prop :=
  ∀ n, P8534043854317031202.a n = A134350 n

/-- Found by the tactic `unfold_references`. -/
theorem P8534043854317031202.correct : P8534043854317031202.Spec := by
  intro n
  simp only [A134350, Nat.add_sub_cancel, A134350.P8534043854317031202.f1, A134350.P8534043854317031202.a, A134350.P725072325556105248.a, A000225, A000225.P6535533121115206393.a, A000244, A000244.P17162167222172810417.a, A016789, A016789.P8277564872725303677.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134350

/-! ## A134350.P2437068416732757966

`A199111(n)%A304167(n+1)`
-/

namespace A134350.P2437068416732757966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199111 n) (A304167 (n + 1))

end

end A134350.P2437068416732757966

namespace A134350

/-- `A199111(n)%A304167(n+1)` -/
def P2437068416732757966.Spec : Prop :=
  ∀ n, P2437068416732757966.a n = A134350 n

end A134350

/-!
# A134351: Binomial transform of [1, 5, -1, 5, -1, 5, ...]. Inverse binomial transform of A134350.

The programs for A134351, the canonical program `A134351.P13749998714769200385` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134351 has offset 0).

The definition of A134351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134351.P16855334711994205862

`ogf((1+3x-6x^2)/(1-3x+2x^2))`
-/

namespace A134351.P16855334711994205862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -6] [1, -3, 2] n

end

end A134351.P16855334711994205862

namespace A134351

/-- `ogf((1+3x-6x^2)/(1-3x+2x^2))` -/
def P16855334711994205862.Spec : Prop :=
  ∀ n, P16855334711994205862.a n = A134351 n

/-- Found by the tactic `generating_function`. -/
theorem P16855334711994205862.correct : P16855334711994205862.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134351, Nat.add_sub_cancel, A134351.P16855334711994205862.a, A134351.P13749998714769200385.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A134351

/-! ## A134351.P13749998714769200385

`3*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=6, a(2)=10`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134351

/-- `3*a(n-1)-2*a(n-2)` -/
def P13749998714769200385.Spec : Prop :=
  ∀ n, P13749998714769200385.a n = A134351 n

theorem P13749998714769200385.correct : P13749998714769200385.Spec := by
  intro n
  simp only [A134351]

end A134351

/-! ## A134351.P7990537439790115382

`record[xor(2^n+1, 3)]`
-/

namespace A134351.P7990537439790115382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 ^ n + 1) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134351.P7990537439790115382

namespace A134351

/-- `record[xor(2^n+1, 3)]` -/
def P7990537439790115382.Spec : Prop :=
  ∀ n, (P7990537439790115382.a n : ℤ) = A134351 n

end A134351

/-! ## A134351.P9477311748340734511

`record[xor(2^n, 3)]-1`
-/

namespace A134351.P9477311748340734511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 ^ n) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - 1

end

end A134351.P9477311748340734511

namespace A134351

/-- `record[xor(2^n, 3)]-1` -/
def P9477311748340734511.Spec : Prop :=
  ∀ n, P9477311748340734511.a n = A134351 n

end A134351

/-! ## A134351.P9573412276667688062

`∑[(char[1]*3+2)^n]`
-/

namespace A134351.P9573412276667688062
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0) * 3 + 2) ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134351.P9573412276667688062

namespace A134351

/-- `∑[(char[1]*3+2)^n]` -/
def P9573412276667688062.Spec : Prop :=
  ∀ n, (P9573412276667688062.a n : ℤ) = A134351 n

end A134351

/-! ## A134351.P17550922520625262454

`2*(a(n-1)-1)` with `a(0)=1, a(1)=6`
-/

namespace A134351.P17550922520625262454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  2 * (a (n - 1) - 1)

end

end A134351.P17550922520625262454

namespace A134351

/-- `2*(a(n-1)-1)` -/
def P17550922520625262454.Spec : Prop :=
  ∀ n, P17550922520625262454.a n = A134351 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17550922520625262454.correct : P17550922520625262454.Spec := by
  sequence_tactic Tactics.keepers_merged [A134351] [A134351.P17550922520625262454.a, A134351.P13749998714769200385.a] []

end A134351

/-! ## A134351.P15654202969750024583

`lcm(2, 1-a(n-1))` with `a(0)=1, a(1)=6`
-/

namespace A134351.P15654202969750024583
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  Int.lcm 2 (1 - (a (n - 1) : ℤ))

end

end A134351.P15654202969750024583

namespace A134351

/-- `lcm(2, 1-a(n-1))` -/
def P15654202969750024583.Spec : Prop :=
  ∀ n, (P15654202969750024583.a n : ℤ) = A134351 n

end A134351

/-! ## A134351.P4281106886736849785

`a(n-1)+2^n` with `a(0)=1, a(1)=6`
-/

namespace A134351.P4281106886736849785
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 1) + 2 ^ n

end

end A134351.P4281106886736849785

namespace A134351

/-- `a(n-1)+2^n` -/
def P4281106886736849785.Spec : Prop :=
  ∀ n, (P4281106886736849785.a n : ℤ) = A134351 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4281106886736849785.correct : P4281106886736849785.Spec := by
  sequence_tactic Tactics.keepers_merged [A134351] [A134351.P4281106886736849785.a, A134351.P13749998714769200385.a] []

end A134351

/-! ## A134351.P6880974099118530726

`∑[2^n]+3%(n+3)`
-/

namespace A134351.P6880974099118530726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3 % (n + 3)

end

end A134351.P6880974099118530726

namespace A134351

/-- `∑[2^n]+3%(n+3)` -/
def P6880974099118530726.Spec : Prop :=
  ∀ n, (P6880974099118530726.a n : ℤ) = A134351 n

end A134351

/-! ## A134351.P11305281226339588061

`∑{#}[2*n, C(2, #)^(n+1)]`
-/

namespace A134351.P11305281226339588061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose 2 k ^ (n + 1)

end

end A134351.P11305281226339588061

namespace A134351

/-- `∑{#}[2*n, C(2, #)^(n+1)]` -/
def P11305281226339588061.Spec : Prop :=
  ∀ n, (P11305281226339588061.a n : ℤ) = A134351 n

end A134351

/-! ## A134351.P6591498490647234953

`floor(a(n-1)+a(n-1)-2)` with `a(0)=1, a(1)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A134351.P6591498490647234953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 1) + (a (n - 1) - 2)

end

end A134351.P6591498490647234953

namespace A134351

/-- `floor(a(n-1)+a(n-1)-2)` -/
def P6591498490647234953.Spec : Prop :=
  ∀ n, P6591498490647234953.a n = A134351 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6591498490647234953.correct : P6591498490647234953.Spec := by
  sequence_tactic Tactics.keepers_merged [A134351] [A134351.P6591498490647234953.a, A134351.P13749998714769200385.a] []

end A134351

/-! ## A134351.P5141461038132975428

`floor(a(n-1)-(2-a(n-1)))` with `a(0)=1, a(1)=6`

`floor` is left out, it is the identity on integers.
-/

namespace A134351.P5141461038132975428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  a (n - 1) - (2 - a (n - 1))

end

end A134351.P5141461038132975428

namespace A134351

/-- `floor(a(n-1)-(2-a(n-1)))` -/
def P5141461038132975428.Spec : Prop :=
  ∀ n, P5141461038132975428.a n = A134351 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5141461038132975428.correct : P5141461038132975428.Spec := by
  sequence_tactic Tactics.keepers_merged [A134351] [A134351.P5141461038132975428.a, A134351.P13749998714769200385.a] []

end A134351

/-! ## A134351.P2924861026113687745

`xor(2^(n+1), ceil((n+3)/(n+1)))`
-/

namespace A134351.P2924861026113687745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 ^ (n + 1) : ℤ) ⌈(n + 3 : ℚ) / (n + 1 : ℚ)⌉

end

end A134351.P2924861026113687745

namespace A134351

/-- `xor(2^(n+1), ceil((n+3)/(n+1)))` -/
def P2924861026113687745.Spec : Prop :=
  ∀ n, P2924861026113687745.a n = A134351 n

end A134351

/-! ## A134351.P10620338856188710414

`xor(1, A151821(n+1))+1`
-/

namespace A134351.P10620338856188710414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A151821 (n + 1)) + 1

end

end A134351.P10620338856188710414

namespace A134351

/-- `xor(1, A151821(n+1))+1` -/
def P10620338856188710414.Spec : Prop :=
  ∀ n, P10620338856188710414.a n = A134351 n

end A134351

/-! ## A134351.P14972234969414413929

`xor(1, A063759(2*n))+1`
-/

namespace A134351.P14972234969414413929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A063759 (2 * n)) + 1

end

end A134351.P14972234969414413929

namespace A134351

/-- `xor(1, A063759(2*n))+1` -/
def P14972234969414413929.Spec : Prop :=
  ∀ n, P14972234969414413929.a n = A134351 n

end A134351

/-! ## A134351.P3869214745188550062

`record[2-A354866(2*n+1)]`
-/

namespace A134351.P3869214745188550062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A354866 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134351.P3869214745188550062

namespace A134351

/-- `record[2-A354866(2*n+1)]` -/
def P3869214745188550062.Spec : Prop :=
  ∀ n, P3869214745188550062.a n = A134351 n

end A134351

/-! ## A134351.P11482504766009065427

`A174316(A171463(n+1))`
-/

namespace A134351.P11482504766009065427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174316 (A171463 (n + 1)).toNat

end

end A134351.P11482504766009065427

namespace A134351

/-- `A174316(A171463(n+1))` -/
def P11482504766009065427.Spec : Prop :=
  ∀ n, P11482504766009065427.a n = A134351 n

end A134351

/-! ## A134351.P10643586530804095084

`A183155(n)+A062545(n)`
-/

namespace A134351.P10643586530804095084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183155 n + A062545 n

end

end A134351.P10643586530804095084

namespace A134351

/-- `A183155(n)+A062545(n)` -/
def P10643586530804095084.Spec : Prop :=
  ∀ n, P10643586530804095084.a n = A134351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10643586530804095084.correct : P10643586530804095084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134351] [A134351.P10643586530804095084.a, A134351.P13749998714769200385.a] [A062545, A062545.P6705614786321892376.a, A183155, A183155.P5859391603233512906.a]

end A134351

/-! ## A134351.P18091787607267222052

`A171449(n)+A133140(n)`
-/

namespace A134351.P18091787607267222052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171449 n + A133140 n

end

end A134351.P18091787607267222052

namespace A134351

/-- `A171449(n)+A133140(n)` -/
def P18091787607267222052.Spec : Prop :=
  ∀ n, P18091787607267222052.a n = A134351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18091787607267222052.correct : P18091787607267222052.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134351] [A134351.P18091787607267222052.a, A134351.P13749998714769200385.a] [A133140, A133140.P6737886990711371856.a, A171449, A171449.P7216295599149660589.a]

end A134351

/-! ## A134351.P14994400673953932473

`A040000(n)*A083318(n)`
-/

namespace A134351.P14994400673953932473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A083318 n

end

end A134351.P14994400673953932473

namespace A134351

/-- `A040000(n)*A083318(n)` -/
def P14994400673953932473.Spec : Prop :=
  ∀ n, P14994400673953932473.a n = A134351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14994400673953932473.correct : P14994400673953932473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134351] [A134351.P14994400673953932473.a, A134351.P13749998714769200385.a] [A040000, A040000.P13981935369101830614.a, A083318, A083318.P12261063635234226654.a]

end A134351

/-!
# A134352: A130123 * A128174.

The programs for A134352, the canonical program `A134352.P10374233049189694274` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134352 has offset 0).

The definition of A134352 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134352.P2060545743948435122

`2*gcd(T(n-1,k+1), T(n-1,k-1))` with `a(0)=1`
-/

namespace A134352.P2060545743948435122
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * Nat.gcd (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpLeft a n)

end

end A134352.P2060545743948435122

namespace A134352

/-- `2*gcd(T(n-1,k+1), T(n-1,k-1))` -/
def P2060545743948435122.Spec : Prop :=
  ∀ n, (P2060545743948435122.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P5471602158137579062

`2*or(T(n-1,k+1), T(n-1,k-1))` with `a(0)=1`
-/

namespace A134352.P5471602158137579062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * Nat.lor (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpLeft a n)

end

end A134352.P5471602158137579062

namespace A134352

/-- `2*or(T(n-1,k+1), T(n-1,k-1))` -/
def P5471602158137579062.Spec : Prop :=
  ∀ n, (P5471602158137579062.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P9735447781214982515

`or(T(n-1,k+1), T(n-1,k-1))+or(T(n-1,k+1), T(n-1,k-1))` with `a(0)=1`
-/

namespace A134352.P9735447781214982515
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpLeft a n) + Nat.lor (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpLeft a n)

end

end A134352.P9735447781214982515

namespace A134352

/-- `or(T(n-1,k+1), T(n-1,k-1))+or(T(n-1,k+1), T(n-1,k-1))` -/
def P9735447781214982515.Spec : Prop :=
  ∀ n, (P9735447781214982515.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P1482818273112975171

`2^row(n)-2*T(n-1,k)` with `a(0)=1`
-/

namespace A134352.P1482818273112975171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ SequenceMachineLib.triRow n : ℤ) - 2 * SequenceMachineLib.triUp a n

end

end A134352.P1482818273112975171

namespace A134352

/-- `2^row(n)-2*T(n-1,k)` -/
def P1482818273112975171.Spec : Prop :=
  ∀ n, P1482818273112975171.a n = A134352 n

end A134352

/-! ## A134352.P659315252268257838

`lcm(T(n-1,k-1)+T(n-1,k+1), 2^row(n))` with `a(0)=1`
-/

namespace A134352.P659315252268257838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUpRight a n) (2 ^ SequenceMachineLib.triRow n)

end

end A134352.P659315252268257838

namespace A134352

/-- `lcm(T(n-1,k-1)+T(n-1,k+1), 2^row(n))` -/
def P659315252268257838.Spec : Prop :=
  ∀ n, (P659315252268257838.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P14270701976392333533

`and(2, comp[∑[n]]+n)^row(n)`
-/

namespace A134352.P14270701976392333533
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) ^ SequenceMachineLib.triRow n

end

end A134352.P14270701976392333533

namespace A134352

/-- `and(2, comp[∑[n]]+n)^row(n)` -/
def P14270701976392333533.Spec : Prop :=
  ∀ n, (P14270701976392333533.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P9492944429263416787

`2*(T(n-1,k+1)+T(n-1,k-1)*T(T(n-1,k+1), 2*T(n-1,k+1)))` with `a(0)=1`
-/

namespace A134352.P9492944429263416787
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUpRight a n + SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpRight a n : ℤ))

end

end A134352.P9492944429263416787

namespace A134352

/-- `2*(T(n-1,k+1)+T(n-1,k-1)*T(T(n-1,k+1), 2*T(n-1,k+1)))` -/
def P9492944429263416787.Spec : Prop :=
  ∀ n, (P9492944429263416787.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P5400489367854990965

`2^row(n)-(T(n-1,k)-xor(T(n-1,k), -1))+1` with `a(0)=1`
-/

namespace A134352.P5400489367854990965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triUp a n - Int.xor (SequenceMachineLib.triUp a n) (-1)) + 1

end

end A134352.P5400489367854990965

namespace A134352

/-- `2^row(n)-(T(n-1,k)-xor(T(n-1,k), -1))+1` -/
def P5400489367854990965.Spec : Prop :=
  ∀ n, P5400489367854990965.a n = A134352 n

end A134352

/-! ## A134352.P5324298140170433639

`2*(T(col(n)-1, row(n)-1)+T(n-1,k+1))` with `a(0)=1`
-/

namespace A134352.P5324298140170433639
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - 1) ((SequenceMachineLib.triRow n : ℤ) - 1) + SequenceMachineLib.triUpRight a n)

end

end A134352.P5324298140170433639

namespace A134352

/-- `2*(T(col(n)-1, row(n)-1)+T(n-1,k+1))` -/
def P5324298140170433639.Spec : Prop :=
  ∀ n, (P5324298140170433639.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P17750706915282072811

`2*T(row(n)-1, row(n)-(T(n-1,k)+1))` with `a(0)=1`
-/

namespace A134352.P17750706915282072811
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triUp a n + 1 : ℤ))

end

end A134352.P17750706915282072811

namespace A134352

/-- `2*T(row(n)-1, row(n)-(T(n-1,k)+1))` -/
def P17750706915282072811.Spec : Prop :=
  ∀ n, (P17750706915282072811.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P7719549357149348263

`2*(T(row(n)-1, row(n)-1)-T(n-1,k))` with `a(0)=1`
-/

namespace A134352.P7719549357149348263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triRow n : ℤ) - 1) - SequenceMachineLib.triUp a n)

end

end A134352.P7719549357149348263

namespace A134352

/-- `2*(T(row(n)-1, row(n)-1)-T(n-1,k))` -/
def P7719549357149348263.Spec : Prop :=
  ∀ n, P7719549357149348263.a n = A134352 n

end A134352

/-! ## A134352.P5449936011150191670

`comp[2*(n²+n)]%2*∏[char[∑[n+1]]+1]`
-/

namespace A134352.P5449936011150191670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n ^ 2 + n)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f3 j = n then 1 else 0) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2 * (∏ j ∈ Finset.range (n + 1), f2 j)

end

end A134352.P5449936011150191670

namespace A134352

/-- `comp[2*(n²+n)]%2*∏[char[∑[n+1]]+1]` -/
def P5449936011150191670.Spec : Prop :=
  ∀ n, (P5449936011150191670.a n : ℤ) = A134352 n

end A134352

/-! ## A134352.P17844390080024396706

`floor(∏[char[∑[n+1]]+1]^(and(2, comp[∑[n]]+n)-1))`
-/

namespace A134352.P17844390080024396706
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n + n) : ℤ) - 1 : ℤ)⌋

end

end A134352.P17844390080024396706

namespace A134352

/-- `floor(∏[char[∑[n+1]]+1]^(and(2, comp[∑[n]]+n)-1))` -/
def P17844390080024396706.Spec : Prop :=
  ∀ n, P17844390080024396706.a n = A134352 n

end A134352

/-! ## A134352.P995634393184210069

`floor(root(∏[char[∑[n+1]]+1], and(2, comp[∑[n]]+n)-1))`
-/

namespace A134352.P995634393184210069
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ (1 / ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n + n) : ℤ) - 1 : ℝ))⌋

end

end A134352.P995634393184210069

namespace A134352

/-- `floor(root(∏[char[∑[n+1]]+1], and(2, comp[∑[n]]+n)-1))` -/
def P995634393184210069.Spec : Prop :=
  ∀ n, P995634393184210069.a n = A134352 n

end A134352

/-! ## A134352.P15897853551227663921

`and(-((1-C(∑[char[∑[n]]], 2)+n)*(and(2, comp[∑[n]]+n)-1)), ∏[char[∑[n+1]]+1])`
-/

namespace A134352.P15897853551227663921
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

def f8 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f8 j

open Classical in
def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f7 j = n then 1 else 0) + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-((1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)) * ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n + n) : ℤ) - 1))) ((∏ j ∈ Finset.range (n + 1), f6 j : ℕ) : ℤ)

end

end A134352.P15897853551227663921

namespace A134352

/-- `and(-((1-C(∑[char[∑[n]]], 2)+n)*(and(2, comp[∑[n]]+n)-1)), ∏[char[∑[n+1]]+1])` -/
def P15897853551227663921.Spec : Prop :=
  ∀ n, P15897853551227663921.a n = A134352 n

end A134352

/-! ## A134352.P14375383351361953617

`and(2, comp[∑[n]]+n)^A003056(n)`
-/

namespace A134352.P14375383351361953617
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℚ) ^ (A003056 n : ℤ)

end

end A134352.P14375383351361953617

namespace A134352

/-- `and(2, comp[∑[n]]+n)^A003056(n)` -/
def P14375383351361953617.Spec : Prop :=
  ∀ n, P14375383351361953617.a n = (A134352 n : ℚ)

end A134352

/-! ## A134352.P14836911854518151918

`(2-gcd(2, comp[∑[4*n]]))*A137688(n)`
-/

namespace A134352.P14836911854518151918
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.gcd 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℤ)) * A137688 n

end

end A134352.P14836911854518151918

namespace A134352

/-- `(2-gcd(2, comp[∑[4*n]]))*A137688(n)` -/
def P14836911854518151918.Spec : Prop :=
  ∀ n, P14836911854518151918.a n = A134352 n

end A134352

/-! ## A134352.P11217847882910420268

`∏[char[∑[n+1]]+1]*A128174(n+1)`
-/

namespace A134352.P11217847882910420268
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A128174 (n + 1)

end

end A134352.P11217847882910420268

namespace A134352

/-- `∏[char[∑[n+1]]+1]*A128174(n+1)` -/
def P11217847882910420268.Spec : Prop :=
  ∀ n, P11217847882910420268.a n = A134352 n

end A134352

/-! ## A134352.P10374233049189694274

`A131577(A128621(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A134352

/-- `A131577(A128621(n+1))` -/
def P10374233049189694274.Spec : Prop :=
  ∀ n, P10374233049189694274.a n = A134352 n

theorem P10374233049189694274.correct : P10374233049189694274.Spec := by
  intro n
  simp only [A134352]

end A134352

/-! ## A134352.P10875474353579213019

`A130125(n)*A130321(n)`
-/

namespace A134352.P10875474353579213019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130125 n * A130321 n

end

end A134352.P10875474353579213019

namespace A134352

/-- `A130125(n)*A130321(n)` -/
def P10875474353579213019.Spec : Prop :=
  ∀ n, P10875474353579213019.a n = A134352 n

end A134352

/-!
# A134353: Row sums of triangle A134352.

The programs for A134353, the canonical program `A134353.P3273860127715029704` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134353 has offset 0).

The definition of A134353 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134353.P3273860127715029704

`2^(n-2)*(2*n+3+(-1)^n)`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134353

/-- `2^(n-2)*(2*n+3+(-1)^n)` -/
def P3273860127715029704.Spec : Prop :=
  ∀ n, P3273860127715029704.a n = (A134353 n : ℚ)

end A134353

/-! ## A134353.P13386801724960182321

`ogf(1/(1-2x-4x^2+8x^3))`
-/

namespace A134353.P13386801724960182321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, -4, 8] n

end

end A134353.P13386801724960182321

namespace A134353

/-- `ogf(1/(1-2x-4x^2+8x^3))` -/
def P13386801724960182321.Spec : Prop :=
  ∀ n, P13386801724960182321.a n = A134353 n

end A134353

/-! ## A134353.P17387322608777884979

`2^n*∑[log2(gcd(2, n))]`
-/

namespace A134353.P17387322608777884979
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℝ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134353.P17387322608777884979

namespace A134353

/-- `2^n*∑[log2(gcd(2, n))]` -/
def P17387322608777884979.Spec : Prop :=
  ∀ n, P17387322608777884979.a n = (A134353 n : ℝ)

end A134353

/-! ## A134353.P1810620234007568442

`∑{#}[n, ((-1)^#+1)^n]`
-/

namespace A134353.P1810620234007568442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k + 1) ^ n

end

end A134353.P1810620234007568442

namespace A134353

/-- `∑{#}[n, ((-1)^#+1)^n]` -/
def P1810620234007568442.Spec : Prop :=
  ∀ n, P1810620234007568442.a n = A134353 n

end A134353

/-! ## A134353.P10586498510731372100

`∑[(1+n)%2]*2^n`
-/

namespace A134353.P10586498510731372100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * 2 ^ n

end

end A134353.P10586498510731372100

namespace A134353

/-- `∑[(1+n)%2]*2^n` -/
def P10586498510731372100.Spec : Prop :=
  ∀ n, (P10586498510731372100.a n : ℤ) = A134353 n

end A134353

/-! ## A134353.P1942207630577301954

`2^n*∑[and(1, n+1)]`
-/

namespace A134353.P1942207630577301954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134353.P1942207630577301954

namespace A134353

/-- `2^n*∑[and(1, n+1)]` -/
def P1942207630577301954.Spec : Prop :=
  ∀ n, (P1942207630577301954.a n : ℤ) = A134353 n

end A134353

/-! ## A134353.P596462189684676485

`2^n*∑[1-and(1, n)]`
-/

namespace A134353.P596462189684676485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134353.P596462189684676485

namespace A134353

/-- `2^n*∑[1-and(1, n)]` -/
def P596462189684676485.Spec : Prop :=
  ∀ n, P596462189684676485.a n = A134353 n

end A134353

/-! ## A134353.P7256913164883093758

`abs(2^n*∑[n%2-1])`
-/

namespace A134353.P7256913164883093758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A134353.P7256913164883093758

namespace A134353

/-- `abs(2^n*∑[n%2-1])` -/
def P7256913164883093758.Spec : Prop :=
  ∀ n, P7256913164883093758.a n = A134353 n

end A134353

/-! ## A134353.P8113060558168188155

`2^n+4*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A134353.P8113060558168188155
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 ^ n + 4 * a (n - 2)

end

end A134353.P8113060558168188155

namespace A134353

/-- `2^n+4*a(n-2)` -/
def P8113060558168188155.Spec : Prop :=
  ∀ n, (P8113060558168188155.a n : ℤ) = A134353 n

end A134353

/-! ## A134353.P8031952109023085218

`2^n*∑[1-a(n-1)]` with `a(0)=1`
-/

namespace A134353.P8031952109023085218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134353.P8031952109023085218

namespace A134353

/-- `2^n*∑[1-a(n-1)]` -/
def P8031952109023085218.Spec : Prop :=
  ∀ n, P8031952109023085218.a n = A134353 n

end A134353

/-! ## A134353.P14984468642050973820

`and((n+2)*2^(n-1), -2^n)`
-/

namespace A134353.P14984468642050973820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))) (-(2 ^ n : ℤ))

end

end A134353.P14984468642050973820

namespace A134353

/-- `and((n+2)*2^(n-1), -2^n)` -/
def P14984468642050973820.Spec : Prop :=
  ∀ n, P14984468642050973820.a n = A134353 n

end A134353

/-! ## A134353.P8439032936550536014

`A179608(n)-a(n-1)` with `a(0)=1`
-/

namespace A134353.P8439032936550536014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A179608 n - a (n - 1)

end

end A134353.P8439032936550536014

namespace A134353

/-- `A179608(n)-a(n-1)` -/
def P8439032936550536014.Spec : Prop :=
  ∀ n, P8439032936550536014.a n = A134353 n

end A134353

/-! ## A134353.P14531543044913878527

`(A008619(n)+1)*2^n-2^n`
-/

namespace A134353.P14531543044913878527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008619 n + 1) * (2 ^ n : ℤ) - (2 ^ n : ℤ)

end

end A134353.P14531543044913878527

namespace A134353

/-- `(A008619(n)+1)*2^n-2^n` -/
def P14531543044913878527.Spec : Prop :=
  ∀ n, P14531543044913878527.a n = A134353 n

end A134353

/-! ## A134353.P97412925948348576

`a(n-1)+A199572(n)+a(n-1)` with `a(0)=1`
-/

namespace A134353.P97412925948348576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A199572 n + a (n - 1))

end

end A134353.P97412925948348576

namespace A134353

/-- `a(n-1)+A199572(n)+a(n-1)` -/
def P97412925948348576.Spec : Prop :=
  ∀ n, P97412925948348576.a n = A134353 n

end A134353

/-! ## A134353.P3256038310463965116

`∑[(A028242(n)+1)*floor(2^(n-1))]+1`
-/

namespace A134353.P3256038310463965116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028242 n + 1) * ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A134353.P3256038310463965116

namespace A134353

/-- `∑[(A028242(n)+1)*floor(2^(n-1))]+1` -/
def P3256038310463965116.Spec : Prop :=
  ∀ n, P3256038310463965116.a n = A134353 n

end A134353

/-! ## A134353.P8969311398489466438

`A051049(n)+A005985(n)`
-/

namespace A134353.P8969311398489466438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051049 n + A005985 n

end

end A134353.P8969311398489466438

namespace A134353

/-- `A051049(n)+A005985(n)` -/
def P8969311398489466438.Spec : Prop :=
  ∀ n, P8969311398489466438.a n = A134353 n

end A134353

/-! ## A134353.P5546779422512641260

`A213173(n)+A001787(n)`
-/

namespace A134353.P5546779422512641260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213173 n + A001787 n

end

end A134353.P5546779422512641260

namespace A134353

/-- `A213173(n)+A001787(n)` -/
def P5546779422512641260.Spec : Prop :=
  ∀ n, P5546779422512641260.a n = A134353 n

end A134353

/-! ## A134353.P958297955246328106

`A001787(n)+A016116(n)²`
-/

namespace A134353.P958297955246328106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n + A016116 n ^ 2

end

end A134353.P958297955246328106

namespace A134353

/-- `A001787(n)+A016116(n)²` -/
def P958297955246328106.Spec : Prop :=
  ∀ n, P958297955246328106.a n = A134353 n

end A134353

/-! ## A134353.P10446769701965566070

`2*A274497(n)+A000079(n)`
-/

namespace A134353.P10446769701965566070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A274497 n + A000079 n

end

end A134353.P10446769701965566070

namespace A134353

/-- `2*A274497(n)+A000079(n)` -/
def P10446769701965566070.Spec : Prop :=
  ∀ n, P10446769701965566070.a n = A134353 n

end A134353

/-! ## A134353.P9138539246388427651

`A274497(n+2)/2`
-/

namespace A134353.P9138539246388427651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A274497 (n + 2) : ℚ) / 2

end

end A134353.P9138539246388427651

namespace A134353

/-- `A274497(n+2)/2` -/
def P9138539246388427651.Spec : Prop :=
  ∀ n, P9138539246388427651.a n = (A134353 n : ℚ)

end A134353

/-!
# A134355: A001044(n)-A134354(n).

The programs for A134355, there is no canonical definition to state claims against.
-/

/-! ## A134355.P8100039874161715857

`A008615(A181162(n))`
-/

namespace A134355.P8100039874161715857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A181162 n).toNat

end

end A134355.P8100039874161715857

/-!
# A134356: a(n) = Product_{k=1..n-1} (3k+1)!/(n+k)!.

The programs for A134356, there is no canonical definition to state claims against.
-/

/-! ## A134356.P13679851256903180698

`(1+n)!*A005130(n+1)`
-/

namespace A134356.P13679851256903180698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (1 + n) : ℤ) * A005130 (n + 1)

end

end A134356.P13679851256903180698

/-! ## A134356.P16734062072900090712

`∏[A045721(n)/A000108(n)]`
-/

namespace A134356.P16734062072900090712
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045721 n : ℚ) / (A000108 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A134356.P16734062072900090712

/-! ## A134356.P5542671343062540396

`∏[A090816(n)/A001700(n)]`
-/

namespace A134356.P5542671343062540396
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090816 n : ℚ) / (A001700 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A134356.P5542671343062540396

/-! ## A134356.P1906928605963253445

`∏[A090816(n)/A088218(n+1)]`
-/

namespace A134356.P1906928605963253445
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090816 n : ℚ) / (A088218 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A134356.P1906928605963253445

/-! ## A134356.P11440034104666090538

`record[A048601(n+1)*A098361(n)]`
-/

namespace A134356.P11440034104666090538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048601 (n + 1) * A098361 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134356.P11440034104666090538

/-!
# A134357: Denominator of binomial(6*n-2,2*n)/(2*binomial(4*n-1,2*n)).

The programs for A134357, there is no canonical definition to state claims against.
-/

/-! ## A134357.P13669223992474711528

`A151461(n)+A008683(A006125(n))`
-/

namespace A134357.P13669223992474711528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151461 n + A008683 (A006125 n).toNat

end

end A134357.P13669223992474711528

/-! ## A134357.P11025895017150805282

`A151461(n)+A010815(A213785(n))`
-/

namespace A134357.P11025895017150805282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151461 n + A010815 (A213785 n).toNat

end

end A134357.P11025895017150805282

/-! ## A134357.P14374153339312032044

`A151461(n)-A010815(A151490(n))`
-/

namespace A134357.P14374153339312032044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151461 n - A010815 (A151490 n).toNat

end

end A134357.P14374153339312032044

/-!
# A134358: Coefficient of y^(n-3) in expansion of (y+n!)^n.

The programs for A134358, there is no canonical definition to state claims against.
-/

/-! ## A134358.P12658524308245725513

`(n+3)!^3*C(n+3, 3)`
-/

namespace A134358.P12658524308245725513
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 3) ^ 3 * Nat.choose (n + 3) 3

end

end A134358.P12658524308245725513

/-! ## A134358.P4721725420617159815

`(n+3)!^3*∑[∑[n+1]]`
-/

namespace A134358.P4721725420617159815
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 3) ^ 3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134358.P4721725420617159815

/-! ## A134358.P8654950010451603621

`A001044(n+3)*A001805(n+3)`
-/

namespace A134358.P8654950010451603621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001044 (n + 3) * A001805 (n + 3)

end

end A134358.P8654950010451603621

/-!
# A134361: a(n) = smallest integer >= n which has only prime factors 2 and 3.

The programs for A134361, there is no canonical definition to state claims against.
-/

/-! ## A134361.P5816516690071423927

`fp[∑{p}[2*n, n*(3-#)]]`
-/

namespace A134361.P5816516690071423927
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), (n : ℤ) * (3 - (p : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A134361.P5816516690071423927

/-! ## A134361.P6054031566881091413

`fp[2*n/∏{p}[2*n, 4-#]]`
-/

namespace A134361.P6054031566881091413
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), (4 - (p : ℤ)) : ℤ) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A134361.P6054031566881091413

/-! ## A134361.P4823615627464778032

`min(2*a(floor(n/2)), 3*a(floor(n/3)))` with `a(0)=1`
-/

namespace A134361.P4823615627464778032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  min (2 * a ⌊(n : ℚ) / 2⌋.toNat) (3 * a ⌊(n : ℚ) / 3⌋.toNat)

end

end A134361.P4823615627464778032

/-! ## A134361.P17796154265598457222

`fp[A081328(n+1)]`
-/

namespace A134361.P17796154265598457222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081328 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A134361.P17796154265598457222

/-! ## A134361.P12989327143308092087

`fp[A003962(n+1)]+1`
-/

namespace A134361.P12989327143308092087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003962 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A134361.P12989327143308092087

/-! ## A134361.P6131230250380293686

`fp[A064553(n+1)]+1`
-/

namespace A134361.P6131230250380293686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064553 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A134361.P6131230250380293686

/-! ## A134361.P15645402271992662374

`fp[A064558(n+1)]+1`
-/

namespace A134361.P15645402271992662374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064558 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A134361.P15645402271992662374

/-! ## A134361.P12358034592931901599

`fp[A065331(n+1)]+1`
-/

namespace A134361.P12358034592931901599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065331 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A134361.P12358034592931901599

/-! ## A134361.P17542780652911885046

`fp[A065332(n+1)]+1`
-/

namespace A134361.P17542780652911885046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065332 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A134361.P17542780652911885046

/-! ## A134361.P7557118809968801416

`fp[A065338(n+1)]+1`
-/

namespace A134361.P7557118809968801416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065338 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A134361.P7557118809968801416

/-!
# A134362: a(n) is the number of functions f:X->X, where |X| = n, such that for every x in X, f(f(x)) != x (i.e., the square of the function has no fixed points; note this implies that the function has no fixed points).

The programs for A134362, there is no canonical definition to state claims against.
-/

/-! ## A134362.P10386805577800672877

`A334014(∑[n]+n)`
-/

namespace A134362.P10386805577800672877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334014 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A134362.P10386805577800672877

/-!
# A134363: Irregular triangle read by rows where n-th row (of A061395(n) terms, for n>=2) is such that n = Product_{j=1..A061395(n)} prime(j)^(Sum_{k=1..j} T(n,k)). Row 1 is {0}.

The programs for A134363, there is no canonical definition to state claims against.
-/

/-! ## A134363.P7327679915270258660

`A067255(n+1)-A295883(A067242(n+1))`
-/

namespace A134363.P7327679915270258660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067255 (n + 1) - A295883 (A067242 (n + 1)).toNat

end

end A134363.P7327679915270258660

/-! ## A134363.P3074606786526070856

`A067255(n+1)-A025466(A067247(n+1))`
-/

namespace A134363.P3074606786526070856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067255 (n + 1) - A025466 (A067247 (n + 1)).toNat

end

end A134363.P3074606786526070856

/-! ## A134363.P2329733944326305286

`A067255(n+1)-A276404(A285246(n))`
-/

namespace A134363.P2329733944326305286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067255 (n + 1) - A276404 (A285246 n).toNat

end

end A134363.P2329733944326305286

/-! ## A134363.P10178052424842419317

`A067255((n+1)*A143983(3*(n+1)))`
-/

namespace A134363.P10178052424842419317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067255 ((n + 1 : ℤ) * A143983 (3 * (n + 1))).toNat

end

end A134363.P10178052424842419317

/-! ## A134363.P7367695280156701663

`A345920(3*n+5)%2*A067255(n+1)`
-/

namespace A134363.P7367695280156701663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345920 (3 * n + 5)) 2 * A067255 (n + 1)

end

end A134363.P7367695280156701663

/-!
# A134366: a(n) = (n!)^(n-1).

The programs for A134366, the canonical program `A134366.P11769412504667635410` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134366 has offset 0).

The definition of A134366 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A134366.anchor (n : ℕ) : (A134366 n : ℚ) = (Nat.factorial n : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A134.A134366`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134366.P11769412504667635410

`n!^(n-1)`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134366

/-- `n!^(n-1)` -/
def P11769412504667635410.Spec : Prop :=
  ∀ n, P11769412504667635410.a n = (A134366 n : ℚ)

end A134366

/-! ## A134366.P2372600222993938507

`exp((n-1)*log(n!))`
-/

namespace A134366.P2372600222993938507
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (((n : ℤ) - 1 : ℝ) * Real.log (Nat.factorial n : ℝ))

end

end A134366.P2372600222993938507

namespace A134366

/-- `exp((n-1)*log(n!))` -/
def P2372600222993938507.Spec : Prop :=
  ∀ n, P2372600222993938507.a n = (A134366 n : ℝ)

end A134366

/-! ## A134366.P7717990587006565271

`(2^(n+1)/4)^log2(n!)`
-/

namespace A134366.P7717990587006565271
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) : ℚ) / 4 : ℝ) ^ (Real.logb 2 (Nat.factorial n : ℝ))

end

end A134366.P7717990587006565271

namespace A134366

/-- `(2^(n+1)/4)^log2(n!)` -/
def P7717990587006565271.Spec : Prop :=
  ∀ n, P7717990587006565271.a n = (A134366 n : ℝ)

end A134366

/-! ## A134366.P2121127685266479904

`(∏[1+n]/(n+1))^(n-1)`
-/

namespace A134366.P2121127685266479904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n + 1 : ℚ)) ^ ((n : ℤ) - 1 : ℤ)

end

end A134366.P2121127685266479904

namespace A134366

/-- `(∏[1+n]/(n+1))^(n-1)` -/
def P2121127685266479904.Spec : Prop :=
  ∀ n, P2121127685266479904.a n = (A134366 n : ℚ)

end A134366

/-! ## A134366.P17192076960322601495

`∏[a(n-1)+1]^(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A134366.P17192076960322601495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A134366.P17192076960322601495

namespace A134366

/-- `∏[a(n-1)+1]^(n-1)` -/
def P17192076960322601495.Spec : Prop :=
  ∀ n, P17192076960322601495.a n = (A134366 n : ℚ)

end A134366

/-!
# A134367: a(n) = (n!)^(n-2).

The programs for A134367, the canonical program `A134367.P13635289251914064919` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134367 has offset 0).

The definition of A134367 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A134367.anchor (n : ℕ) : (A134367 n : ℚ) = (Nat.factorial n : ℚ) ^ ((n : ℤ) - 2 : ℤ)` in `Proof.A134.A134367`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134367.P13635289251914064919

`n!^(n-2)`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134367

/-- `n!^(n-2)` -/
def P13635289251914064919.Spec : Prop :=
  ∀ n, P13635289251914064919.a n = (A134367 n : ℚ)

end A134367

/-! ## A134367.P7933195019292689194

`exp((n-2)*log(n!))`
-/

namespace A134367.P7933195019292689194
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (((n : ℤ) - 2 : ℝ) * Real.log (Nat.factorial n : ℝ))

end

end A134367.P7933195019292689194

namespace A134367

/-- `exp((n-2)*log(n!))` -/
def P7933195019292689194.Spec : Prop :=
  ∀ n, P7933195019292689194.a n = (A134367 n : ℝ)

end A134367

/-! ## A134367.P1429628860621995983

`((n+1)/∏[n+1])^(2-n)`
-/

namespace A134367.P1429628860621995983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)) ^ (2 - (n : ℤ) : ℤ)

end

end A134367.P1429628860621995983

namespace A134367

/-- `((n+1)/∏[n+1])^(2-n)` -/
def P1429628860621995983.Spec : Prop :=
  ∀ n, P1429628860621995983.a n = (A134367 n : ℚ)

end A134367

/-! ## A134367.P6564167084148069609

`abs(∑{#}[n, (-1)^#*(n-#)^n*C(n, #)]^(n-2))`
-/

namespace A134367.P6564167084148069609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |((∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * ((n : ℤ) - (k : ℤ)) ^ n * (Nat.choose n k : ℤ) : ℤ) : ℚ) ^ ((n : ℤ) - 2 : ℤ)|

end

end A134367.P6564167084148069609

namespace A134367

/-- `abs(∑{#}[n, (-1)^#*(n-#)^n*C(n, #)]^(n-2))` -/
def P6564167084148069609.Spec : Prop :=
  ∀ n, P6564167084148069609.a n = (A134367 n : ℚ)

end A134367

/-! ## A134367.P1692775519776424816

`A134366(n)/n!`
-/

namespace A134367.P1692775519776424816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134366 n : ℚ) / (Nat.factorial n : ℚ)

end

end A134367.P1692775519776424816

namespace A134367

/-- `A134366(n)/n!` -/
def P1692775519776424816.Spec : Prop :=
  ∀ n, P1692775519776424816.a n = (A134367 n : ℚ)

end A134367

/-!
# A134368: a(n) = ((2n)!)^(n+1).

The programs for A134368, there is no canonical definition to state claims against.
-/

/-! ## A134368.P12810131887262371253

`(2*n)!^(n+1)`
-/

namespace A134368.P12810131887262371253
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 * n) ^ (n + 1)

end

end A134368.P12810131887262371253

/-! ## A134368.P10326648126366577386

`record[(-sqrt(n!))^(n+2)]`
-/

namespace A134368.P10326648126366577386
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (-Real.sqrt (Nat.factorial n : ℝ)) ^ (n + 2)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134368.P10326648126366577386

/-! ## A134368.P8283575490632238369

`record[and(n, n+1)!]^(n+1)`
-/

namespace A134368.P8283575490632238369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.land n (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ (n + 1)

end

end A134368.P8283575490632238369

/-! ## A134368.P7073190747937040282

`A010050(n)^(n+1)`
-/

namespace A134368.P7073190747937040282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010050 n ^ (n + 1)

end

end A134368.P7073190747937040282

/-!
# A134369: a(n) = ((2n+1)!)^(n+1).

The programs for A134369, there is no canonical definition to state claims against.
-/

/-! ## A134369.P2128665622932387516

`Δ[n²]!^(n+1)`
-/

namespace A134369.P2128665622932387516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat ^ (n + 1)

end

end A134369.P2128665622932387516

/-! ## A134369.P6493386086257809534

`record[xor(1, n)!]^(n+1)`
-/

namespace A134369.P6493386086257809534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.xor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ (n + 1)

end

end A134369.P6493386086257809534

/-! ## A134369.P6610832488720337792

`record[(lcm(2, n)/2)!]^(n+1)`
-/

namespace A134369.P6610832488720337792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ (n + 1)

end

end A134369.P6610832488720337792

/-! ## A134369.P14854274438645516253

`A000142(A000027(2*n+1))^A000027(n+1)`
-/

namespace A134369.P14854274438645516253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (A000027 (2 * n + 1)).toNat : ℚ) ^ (A000027 (n + 1) : ℤ)

end

end A134369.P14854274438645516253

/-!
# A134370: a(n) = ((2n+1)!)^(n+2).

The programs for A134370, there is no canonical definition to state claims against.
-/

/-! ## A134370.P4105180895918657055

`A000142(A376342(n+1))^(n+2)`
-/

namespace A134370.P4105180895918657055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (A376342 (n + 1)).toNat ^ (n + 2)

end

end A134370.P4105180895918657055

/-! ## A134370.P5347204445894512873

`((2*n+1)!^(2*n+1))^((n+2)/(2*n+1))`
-/

namespace A134370.P5347204445894512873
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n + 1) ^ (2 * n + 1) : ℝ) ^ ((n + 2 : ℚ) / (2 * n + 1 : ℚ) : ℝ)

end

end A134370.P5347204445894512873

/-!
# A134371: a(n) = ((2n)!)^n.

The programs for A134371, there is no canonical definition to state claims against.
-/

/-! ## A134371.P17090047819668789376

`(2*n)!^n`
-/

namespace A134371.P17090047819668789376
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 * n) ^ n

end

end A134371.P17090047819668789376

/-! ## A134371.P8849017188694430588

`record[(-sqrt(n!))^n]`
-/

namespace A134371.P8849017188694430588
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (-Real.sqrt (Nat.factorial n : ℝ)) ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134371.P8849017188694430588

/-! ## A134371.P3260834475829329560

`record[∏[-(n+1)]]^n`
-/

namespace A134371.P3260834475829329560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ n

end

end A134371.P3260834475829329560

/-! ## A134371.P10490570234101830571

`A010050(n)^n`
-/

namespace A134371.P10490570234101830571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010050 n ^ n

end

end A134371.P10490570234101830571

/-!
# A134372: a(n) = ((2n)!)^2.

The programs for A134372, the canonical program `A134372.P2222257374500936923` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134372 has offset 0).

The definition of A134372 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n)!²` (program `A134372.P2222257374500936923`, by `A134372.P2222257374500936923.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134372.P2222257374500936923

`(2*n)!²`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134372

/-- `(2*n)!²` -/
def P2222257374500936923.Spec : Prop :=
  ∀ n, (P2222257374500936923.a n : ℤ) = A134372 n

theorem P2222257374500936923.correct : P2222257374500936923.Spec := by
  intro n
  simp only [A134372]

end A134372

/-! ## A134372.P14525627544760583843

`(2*n)!^2`
-/

namespace A134372.P14525627544760583843
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 * n) ^ 2

end

end A134372.P14525627544760583843

namespace A134372

/-- `(2*n)!^2` -/
def P14525627544760583843.Spec : Prop :=
  ∀ n, (P14525627544760583843.a n : ℤ) = A134372 n

/-- Found by the tactic `unfold`. -/
theorem P14525627544760583843.correct : P14525627544760583843.Spec := by
  intro n
  simp only [A134372, Nat.add_sub_cancel, A134372.P14525627544760583843.a, A134372.P2222257374500936923.a, SequenceMachineLib.memo_apply]

end A134372

/-! ## A134372.P15597827707431756415

`record[∏[-(n+1)]]²`
-/

namespace A134372.P15597827707431756415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A134372.P15597827707431756415

namespace A134372

/-- `record[∏[-(n+1)]]²` -/
def P15597827707431756415.Spec : Prop :=
  ∀ n, P15597827707431756415.a n = A134372 n

end A134372

/-! ## A134372.P10761868057676918930

`record[∏[xor(1, -n)]]^2`
-/

namespace A134372.P10761868057676918930
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A134372.P10761868057676918930

namespace A134372

/-- `record[∏[xor(1, -n)]]^2` -/
def P10761868057676918930.Spec : Prop :=
  ∀ n, P10761868057676918930.a n = A134372 n

end A134372

/-! ## A134372.P12807797775898459195

`record[(n%4+n)!²]`
-/

namespace A134372.P12807797775898459195
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n % 4 + n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134372.P12807797775898459195

namespace A134372

/-- `record[(n%4+n)!²]` -/
def P12807797775898459195.Spec : Prop :=
  ∀ n, (P12807797775898459195.a n : ℤ) = A134372 n

end A134372

/-!
# A134373: a(n) = ((2n)!)^3.

The programs for A134373, the canonical program `A134373.P17679661466835507883` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134373 has offset 0).

The definition of A134373 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n)!^3` (program `A134373.P17679661466835507883`, by `A134373.P17679661466835507883.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134373.P17679661466835507883

`(2*n)!^3`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134373

/-- `(2*n)!^3` -/
def P17679661466835507883.Spec : Prop :=
  ∀ n, (P17679661466835507883.a n : ℤ) = A134373 n

theorem P17679661466835507883.correct : P17679661466835507883.Spec := by
  intro n
  simp only [A134373]

end A134373

/-! ## A134373.P5252272881664088831

`root((2*n)!, 1/3)`
-/

namespace A134373.P5252272881664088831
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * n) : ℝ) ^ (1 / ((1 : ℚ) / 3 : ℝ))

end

end A134373.P5252272881664088831

namespace A134373

/-- `root((2*n)!, 1/3)` -/
def P5252272881664088831.Spec : Prop :=
  ∀ n, P5252272881664088831.a n = (A134373 n : ℝ)

/-- Found by the tactic `unfold_simp`. -/
theorem P5252272881664088831.correct : P5252272881664088831.Spec := by
  intro n
  simp only [A134373, Nat.add_sub_cancel, A134373.P5252272881664088831.a, A134373.P17679661466835507883.a, SequenceMachineLib.memo_apply]
  try simp

end A134373

/-! ## A134373.P9583725737013822006

`record[∏[xor(1, -n)]]^3`
-/

namespace A134373.P9583725737013822006
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 3

end

end A134373.P9583725737013822006

namespace A134373

/-- `record[∏[xor(1, -n)]]^3` -/
def P9583725737013822006.Spec : Prop :=
  ∀ n, P9583725737013822006.a n = A134373 n

end A134373

/-! ## A134373.P16138903151380897706

`record[(n%4+n)!]^3`
-/

namespace A134373.P16138903151380897706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n % 4 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 3

end

end A134373.P16138903151380897706

namespace A134373

/-- `record[(n%4+n)!]^3` -/
def P16138903151380897706.Spec : Prop :=
  ∀ n, (P16138903151380897706.a n : ℤ) = A134373 n

end A134373

/-! ## A134373.P1835351515778190493

`record[and(n, n+1)!]^3`
-/

namespace A134373.P1835351515778190493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.land n (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 3

end

end A134373.P1835351515778190493

namespace A134373

/-- `record[and(n, n+1)!]^3` -/
def P1835351515778190493.Spec : Prop :=
  ∀ n, (P1835351515778190493.a n : ℤ) = A134373 n

end A134373

/-!
# A134374: a(n) = ((2n+1)!)^2.

The programs for A134374, the canonical program `A134374.P24652467108535103` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134374 has offset 0).

The definition of A134374 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)!²` (program `A134374.P24652467108535103`, by `A134374.P24652467108535103.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134374.P24652467108535103

`(2*n+1)!²`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134374

/-- `(2*n+1)!²` -/
def P24652467108535103.Spec : Prop :=
  ∀ n, (P24652467108535103.a n : ℤ) = A134374 n

theorem P24652467108535103.correct : P24652467108535103.Spec := by
  intro n
  simp only [A134374]

end A134374

/-! ## A134374.P6782288078636270515

`Δ[n²]!^2`
-/

namespace A134374.P6782288078636270515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat ^ 2

end

end A134374.P6782288078636270515

namespace A134374

/-- `Δ[n²]!^2` -/
def P6782288078636270515.Spec : Prop :=
  ∀ n, (P6782288078636270515.a n : ℤ) = A134374 n

end A134374

/-! ## A134374.P5515456231671120140

`record[xor(1, n)!²]`
-/

namespace A134374.P5515456231671120140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.xor 1 n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134374.P5515456231671120140

namespace A134374

/-- `record[xor(1, n)!²]` -/
def P5515456231671120140.Spec : Prop :=
  ∀ n, (P5515456231671120140.a n : ℤ) = A134374 n

end A134374

/-! ## A134374.P12068645614149562398

`record[gcd(n, ∑[n])!²]`
-/

namespace A134374.P12068645614149562398
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134374.P12068645614149562398

namespace A134374

/-- `record[gcd(n, ∑[n])!²]` -/
def P12068645614149562398.Spec : Prop :=
  ∀ n, (P12068645614149562398.a n : ℤ) = A134374 n

end A134374

/-! ## A134374.P18219486966709056866

`root((2*n+1)!, 4)^8`
-/

namespace A134374.P18219486966709056866
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (2 * n + 1) : ℝ) ^ (1 / (4 : ℝ))) ^ 8

end

end A134374.P18219486966709056866

namespace A134374

/-- `root((2*n+1)!, 4)^8` -/
def P18219486966709056866.Spec : Prop :=
  ∀ n, P18219486966709056866.a n = (A134374 n : ℝ)

end A134374

/-!
# A134375: a(n) = (n!)^4.

The programs for A134375, the canonical program `A134375.P11007938509450649342` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134375 has offset 0).

The definition of A134375 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!^4` (program `A134375.P11007938509450649342`, by `A134375.P11007938509450649342.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134375.P11007938509450649342

`n!^4`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134375

/-- `n!^4` -/
def P11007938509450649342.Spec : Prop :=
  ∀ n, (P11007938509450649342.a n : ℤ) = A134375 n

theorem P11007938509450649342.correct : P11007938509450649342.Spec := by
  intro n
  simp only [A134375]

end A134375

/-! ## A134375.P5647796578495709594

`n!²²`
-/

namespace A134375.P5647796578495709594
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n ^ 2) ^ 2

end

end A134375.P5647796578495709594

namespace A134375

/-- `n!²²` -/
def P5647796578495709594.Spec : Prop :=
  ∀ n, (P5647796578495709594.a n : ℤ) = A134375 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5647796578495709594.correct : P5647796578495709594.Spec := by
  intro n
  simp only [A134375, Nat.add_sub_cancel, A134375.P5647796578495709594.a, A134375.P11007938509450649342.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134375

/-! ## A134375.P13288079156793261094

`root(n!, 1/4)`
-/

namespace A134375.P13288079156793261094
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℝ) ^ (1 / ((1 : ℚ) / 4 : ℝ))

end

end A134375.P13288079156793261094

namespace A134375

/-- `root(n!, 1/4)` -/
def P13288079156793261094.Spec : Prop :=
  ∀ n, P13288079156793261094.a n = (A134375 n : ℝ)

/-- Found by the tactic `unfold_simp`. -/
theorem P13288079156793261094.correct : P13288079156793261094.Spec := by
  intro n
  simp only [A134375, Nat.add_sub_cancel, A134375.P13288079156793261094.a, A134375.P11007938509450649342.a, SequenceMachineLib.memo_apply]
  try simp

end A134375

/-! ## A134375.P14466316655825380288

`exp(4*log(n!))`
-/

namespace A134375.P14466316655825380288
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (4 * Real.log (Nat.factorial n : ℝ))

end

end A134375.P14466316655825380288

namespace A134375

/-- `exp(4*log(n!))` -/
def P14466316655825380288.Spec : Prop :=
  ∀ n, P14466316655825380288.a n = (A134375 n : ℝ)

end A134375

/-! ## A134375.P16431339879437875131

`∏[n^ceil(atan(n))²]`
-/

namespace A134375.P16431339879437875131
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) ^ (⌈Real.arctan (n : ℝ)⌉ ^ 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A134375.P16431339879437875131

namespace A134375

/-- `∏[n^ceil(atan(n))²]` -/
def P16431339879437875131.Spec : Prop :=
  ∀ n, P16431339879437875131.a n = (A134375 n : ℚ)

end A134375

/-!
# A134376: Numbers whose sum of prime factors (counted with multiplicity) is not prime.

The programs for A134376, the canonical program `A134376.P14062561110673616678` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134376 has offset 1).

The definition of A134376 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134376.P14062561110673616678

`comp[A100118(1+n)-1]+1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134376

/-- `comp[A100118(1+n)-1]+1` -/
def P14062561110673616678.Spec : Prop :=
  ∀ n, (P14062561110673616678.a n : ℤ) = A134376 (n + 1)

theorem P14062561110673616678.correct : P14062561110673616678.Spec := by
  intro n
  simp only [A134376, Nat.add_sub_cancel]

end A134376

/-! ## A134376.P14328420322864835539

`lt[1, lcm(2, A274718(n+1))]+1`
-/

namespace A134376.P14328420322864835539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A274718 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A134376.P14328420322864835539

namespace A134376

/-- `lt[1, lcm(2, A274718(n+1))]+1` -/
def P14328420322864835539.Spec : Prop :=
  ∀ n, (P14328420322864835539.a n : ℤ) = A134376 (n + 1)

end A134376

/-! ## A134376.P13844887092072320929

`eq[0, A343016(n+1)]+1`
-/

namespace A134376.P13844887092072320929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343016 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A134376.P13844887092072320929

namespace A134376

/-- `eq[0, A343016(n+1)]+1` -/
def P13844887092072320929.Spec : Prop :=
  ∀ n, (P13844887092072320929.a n : ℤ) = A134376 (n + 1)

end A134376

/-! ## A134376.P11438002654391982022

`eq[0, A343016(A000038(n)+n)]`
-/

namespace A134376.P11438002654391982022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343016 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134376.P11438002654391982022

namespace A134376

/-- `eq[0, A343016(A000038(n)+n)]` -/
def P11438002654391982022.Spec : Prop :=
  ∀ n, (P11438002654391982022.a n : ℤ) = A134376 (n + 1)

end A134376

/-! ## A134376.P1344013600178230997

`lt[n*A343016(A028310(n)), n]`
-/

namespace A134376.P1344013600178230997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A343016 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A134376.P1344013600178230997

namespace A134376

/-- `lt[n*A343016(A028310(n)), n]` -/
def P1344013600178230997.Spec : Prop :=
  ∀ n, (P1344013600178230997.a n : ℤ) = A134376 (n + 1)

end A134376

/-! ## A134376.P8399830592607118379

`eq[A078442(n+1), A078442(A107463(n+1))]+1`
-/

namespace A134376.P8399830592607118379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078442 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078442 (A107463 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A134376.P8399830592607118379

namespace A134376

/-- `eq[A078442(n+1), A078442(A107463(n+1))]+1` -/
def P8399830592607118379.Spec : Prop :=
  ∀ n, (P8399830592607118379.a n : ℤ) = A134376 (n + 1)

end A134376

/-! ## A134376.P8585135848977608296

`eq[char[A100118(n+1)], A000007(n)]`
-/

namespace A134376.P8585135848977608296
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100118 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A134376.P8585135848977608296

namespace A134376

/-- `eq[char[A100118(n+1)], A000007(n)]` -/
def P8585135848977608296.Spec : Prop :=
  ∀ n, (P8585135848977608296.a n : ℤ) = A134376 (n + 1)

end A134376

/-! ## A134376.P1914253612346958152

`eq[char[A100118(n+1)], A000038(n)]`
-/

namespace A134376.P1914253612346958152
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100118 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A134376.P1914253612346958152

namespace A134376

/-- `eq[char[A100118(n+1)], A000038(n)]` -/
def P1914253612346958152.Spec : Prop :=
  ∀ n, (P1914253612346958152.a n : ℤ) = A134376 (n + 1)

end A134376

/-! ## A134376.P17899320250444878926

`lt[A060576(n), A107463(A107463(n))]`
-/

namespace A134376.P17899320250444878926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107463 (A107463 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134376.P17899320250444878926

namespace A134376

/-- `lt[A060576(n), A107463(A107463(n))]` -/
def P17899320250444878926.Spec : Prop :=
  ∀ n, (P17899320250444878926.a n : ℤ) = A134376 (n + 1)

end A134376

/-!
# A134377: Binomial transform of A045621.

The programs for A134377, the canonical program `A134377.P2898163112214543715` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134377 has offset 1).

The definition of A134377 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134377.P2898163112214543715

`A108863(n)+A055217(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A134377

/-- `A108863(n)+A055217(n)` -/
def P2898163112214543715.Spec : Prop :=
  ∀ n, P2898163112214543715.a n = A134377 (n + 1)

theorem P2898163112214543715.correct : P2898163112214543715.Spec := by
  intro n
  simp only [A134377, Nat.add_sub_cancel]

end A134377

/-! ## A134377.P18392656349881897503

`Δ[A330796(n)]`
-/

namespace A134377.P18392656349881897503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330796 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134377.P18392656349881897503

namespace A134377

/-- `Δ[A330796(n)]` -/
def P18392656349881897503.Spec : Prop :=
  ∀ n, P18392656349881897503.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P5426389600720424294

`Δ[3^n]-∑[A026135(n)]`
-/

namespace A134377.P5426389600720424294
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026135 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A134377.P5426389600720424294

namespace A134377

/-- `Δ[3^n]-∑[A026135(n)]` -/
def P5426389600720424294.Spec : Prop :=
  ∀ n, P5426389600720424294.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P149716915153121245

`A330796(n+1)-A330796(n)`
-/

namespace A134377.P149716915153121245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330796 (n + 1) - A330796 n

end

end A134377.P149716915153121245

namespace A134377

/-- `A330796(n+1)-A330796(n)` -/
def P149716915153121245.Spec : Prop :=
  ∀ n, P149716915153121245.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P15186984924739562936

`Δ[Δ[A027914(n)-A097893(n)]]`
-/

namespace A134377.P15186984924739562936
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027914 n - A097893 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134377.P15186984924739562936

namespace A134377

/-- `Δ[Δ[A027914(n)-A097893(n)]]` -/
def P15186984924739562936.Spec : Prop :=
  ∀ n, P15186984924739562936.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P7995562947090510721

`Δ[A133494(n+1)-A005773(n+1)]`
-/

namespace A134377.P7995562947090510721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133494 (n + 1) - A005773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134377.P7995562947090510721

namespace A134377

/-- `Δ[A133494(n+1)-A005773(n+1)]` -/
def P7995562947090510721.Spec : Prop :=
  ∀ n, P7995562947090510721.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P16513325105690001217

`Δ[A074324(2*n+1)-A005773(n+1)]`
-/

namespace A134377.P16513325105690001217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 (2 * n + 1) - A005773 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134377.P16513325105690001217

namespace A134377

/-- `Δ[A074324(2*n+1)-A005773(n+1)]` -/
def P16513325105690001217.Spec : Prop :=
  ∀ n, P16513325105690001217.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P10907249246058002849

`A055217(n+1)+A027914(n)-A000244(n+1)`
-/

namespace A134377.P10907249246058002849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055217 (n + 1) + (A027914 n - A000244 (n + 1))

end

end A134377.P10907249246058002849

namespace A134377

/-- `A055217(n+1)+A027914(n)-A000244(n+1)` -/
def P10907249246058002849.Spec : Prop :=
  ∀ n, P10907249246058002849.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P5919959567976369898

`A217536(∑[n+1]+n)`
-/

namespace A134377.P5919959567976369898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217536 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A134377.P5919959567976369898

namespace A134377

/-- `A217536(∑[n+1]+n)` -/
def P5919959567976369898.Spec : Prop :=
  ∀ n, P5919959567976369898.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P12631703029106961690

`Δ[3^n-A038622(∑[n])]`
-/

namespace A134377.P12631703029106961690
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A038622 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134377.P12631703029106961690

namespace A134377

/-- `Δ[3^n-A038622(∑[n])]` -/
def P12631703029106961690.Spec : Prop :=
  ∀ n, P12631703029106961690.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P6937295875413449587

`Δ[3^n-A171651(∑[n])]`
-/

namespace A134377.P6937295875413449587
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - A171651 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134377.P6937295875413449587

namespace A134377

/-- `Δ[3^n-A171651(∑[n])]` -/
def P6937295875413449587.Spec : Prop :=
  ∀ n, P6937295875413449587.a n = A134377 (n + 1)

end A134377

/-! ## A134377.P16989881618094711842

`Δ[3^n-record[A038622(n)]]`
-/

namespace A134377.P16989881618094711842
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038622 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) - f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134377.P16989881618094711842

namespace A134377

/-- `Δ[3^n-record[A038622(n)]]` -/
def P16989881618094711842.Spec : Prop :=
  ∀ n, P16989881618094711842.a n = A134377 (n + 1)

end A134377

/-!
# A134378: A084938 * [1,2,3,...], where A084938 is taken as lower triangular matrix.

The programs for A134378, there is no canonical definition to state claims against.
-/

/-! ## A134378.P6586746682816871781

`∑{#}[n, A051295(#)*A051295(n-#)]`
-/

namespace A134378.P6586746682816871781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A051295 k * A051295 (n - k)

end

end A134378.P6586746682816871781

/-! ## A134378.P1780091842881230642

`ceil(root(A147914(3*n+1), 5))`
-/

namespace A134378.P1780091842881230642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A147914 (3 * n + 1) : ℝ) ^ (1 / (5 : ℝ))⌉

end

end A134378.P1780091842881230642

/-!
# A134379: A084938 * A000012.

The programs for A134379, there is no canonical definition to state claims against.
-/

/-! ## A134379.P8556794217498067717

`A291784(A033184(n+1)%A002004(n+4))`
-/

namespace A134379.P8556794217498067717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291784 (Int.tmod (A033184 (n + 1)) (A002004 (n + 4))).toNat

end

end A134379.P8556794217498067717

/-! ## A134379.P16712952336521951792

`A298534(A033184(n+1)+A010893(3*n+2))`
-/

namespace A134379.P16712952336521951792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298534 (A033184 (n + 1) + A010893 (3 * n + 2 + 13)).toNat

end

end A134379.P16712952336521951792

/-! ## A134379.P13098772598080519652

`A104717(A094587(n))`
-/

namespace A134379.P13098772598080519652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104717 (A094587 n).toNat

end

end A134379.P13098772598080519652

/-! ## A134379.P12235349714993302612

`A373811(A039797(n))`
-/

namespace A134379.P12235349714993302612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373811 (A039797 n).toNat

end

end A134379.P12235349714993302612

/-!
# A134380: A007318 * A084938.

The programs for A134380, there is no canonical definition to state claims against.
-/

/-! ## A134380.P12357504065294284838

`A135579(A168216(n))`
-/

namespace A134380.P12357504065294284838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135579 (A168216 n).toNat

end

end A134380.P12357504065294284838

/-! ## A134380.P12785561106674725377

`A162344(abs(A091698(n)))`
-/

namespace A134380.P12785561106674725377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162344 |A091698 n|.toNat

end

end A134380.P12785561106674725377

/-! ## A134380.P8770785480921323954

`A347520(abs(A091698(n)))`
-/

namespace A134380.P8770785480921323954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347520 |A091698 n|.toNat

end

end A134380.P8770785480921323954

/-! ## A134380.P15337774871930310146

`A335524(A168216(n)+1)`
-/

namespace A134380.P15337774871930310146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335524 (A168216 n + 1).toNat

end

end A134380.P15337774871930310146

/-!
# A134381: Row sums of triangle A134380.

The programs for A134381, there is no canonical definition to state claims against.
-/

/-! ## A134381.P7834708384231972570

`∑{#}[n, C(n, #)*A051295(#)]`
-/

namespace A134381.P7834708384231972570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A051295 k

end

end A134381.P7834708384231972570

/-! ## A134381.P14612294417707851514

`A107589(((n+1)/∏{p}[n+1, #^val(n+1, #²)])^2^∑{e}[n+1, #-1])`
-/

namespace A134381.P14612294417707851514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107589 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ) : ℝ) ^ ((2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f2 n), ((Nat.factorization (f2 n) p : ℤ) - 1) : ℤ) : ℝ))).toNat

end

end A134381.P14612294417707851514

/-!
# A134383: Values of d(n) associated with A134382.

The programs for A134383, there is no canonical definition to state claims against.
-/

/-! ## A134383.P3125324140593477805

`A000005(A134382(n+1))`
-/

namespace A134383.P3125324140593477805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A134382 (n + 1)).toNat

end

end A134383.P3125324140593477805

/-! ## A134383.P8209764514415599927

`∏{e}[A134382(n+1), #+1]`
-/

namespace A134383.P8209764514415599927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A134383.P8209764514415599927

/-! ## A134383.P8881417212812567659

`A134385(n+1)/A134384(n+1)`
-/

namespace A134383.P8881417212812567659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134385 (n + 1) : ℚ) / (A134384 (n + 1) : ℚ)

end

end A134383.P8881417212812567659

/-! ## A134383.P1800697196986950759

`A134385(n+1)/∑{p}[A134382(n+1), #]`
-/

namespace A134383.P1800697196986950759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134385 (n + 1) : ℚ) / ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ)

end

end A134383.P1800697196986950759

/-! ## A134383.P11914976561198349298

`∑{d}[A134382(n+1), gcd(#, A073024(n+1))]`
-/

namespace A134383.P11914976561198349298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, Int.gcd (d : ℤ) (A073024 (n + 1))

end

end A134383.P11914976561198349298

/-!
# A134384: Values of sopf(n) associated with A134382.

The programs for A134384, there is no canonical definition to state claims against.
-/

/-! ## A134384.P7428779214131777274

`A008472(A134382(n+1))`
-/

namespace A134384.P7428779214131777274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A134382 (n + 1)).toNat

end

end A134384.P7428779214131777274

/-! ## A134384.P368242570497745655

`∑{p}[A134382(n+1), #]`
-/

namespace A134384.P368242570497745655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A134384.P368242570497745655

/-! ## A134384.P13132038211316394558

`A134385(n+1)/A134383(n+1)`
-/

namespace A134384.P13132038211316394558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134385 (n + 1) : ℚ) / (A134383 (n + 1) : ℚ)

end

end A134384.P13132038211316394558

/-! ## A134384.P12329445461797486454

`A134385(n+1)/∏{e}[A134382(n+1), #+1]`
-/

namespace A134384.P12329445461797486454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134385 (n + 1) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1) : ℕ) : ℚ)

end

end A134384.P12329445461797486454

/-! ## A134384.P17932188964532331799

`floor(A134386(n+1)/(n+1))/A134383(n+1)`
-/

namespace A134384.P17932188964532331799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A134386 (n + 1) : ℚ) / (n + 1 : ℚ)⌋ : ℚ) / (A134383 (n + 1) : ℚ)

end

end A134384.P17932188964532331799

/-!
# A134385: Values of product d(n)*sopf(n) associated with A134382.

The programs for A134385, there is no canonical definition to state claims against.
-/

/-! ## A134385.P10989149992182313316

`A134383(n+1)*A134384(n+1)`
-/

namespace A134385.P10989149992182313316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134383 (n + 1) * A134384 (n + 1)

end

end A134385.P10989149992182313316

/-! ## A134385.P13165520064638413070

`A000005(A134382(n+1))*A008472(A134382(n+1))`
-/

namespace A134385.P13165520064638413070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A134382 (n + 1)).toNat * A008472 (A134382 (n + 1)).toNat

end

end A134385.P13165520064638413070

/-! ## A134385.P17891843833994746778

`A134386(1+n)/(1+n)`
-/

namespace A134385.P17891843833994746778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134386 (1 + n) : ℚ) / (1 + n : ℚ)

end

end A134385.P17891843833994746778

/-! ## A134385.P13035577365749589747

`∑{d}[A134382(n+1), #/(n+1)]`
-/

namespace A134385.P13035577365749589747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d : ℚ) / (n + 1 : ℚ)

end

end A134385.P13035577365749589747

/-! ## A134385.P1650152857901478701

`∑{p}[A134382(n+1), #*A134383(n+1)]`
-/

namespace A134385.P1650152857901478701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (p : ℤ) * A134383 (n + 1)

end

end A134385.P1650152857901478701

/-!
# A134386: Values of n*d(k)*sopf(k) associated with A134382.

The programs for A134386, there is no canonical definition to state claims against.
-/

/-! ## A134386.P8077402311652002391

`A000203(A134382(n+1))`
-/

namespace A134386.P8077402311652002391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A134382 (n + 1)).toNat

end

end A134386.P8077402311652002391

/-! ## A134386.P5062993228664325633

`∑{d}[A134382(n+1), #]`
-/

namespace A134386.P5062993228664325633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134382 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A134386.P5062993228664325633

/-! ## A134386.P8451248693318166666

`(1+n)*A134385(n+1)`
-/

namespace A134386.P8451248693318166666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A134385 (n + 1)

end

end A134386.P8451248693318166666

/-! ## A134386.P4954663268658532954

`A134385(n+1)*A387051(n)`
-/

namespace A134386.P4954663268658532954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134385 (n + 1) * A387051 n

end

end A134386.P4954663268658532954

/-! ## A134386.P9936185940737225661

`(n+1)*A134383(n+1)*A134384(n+1)`
-/

namespace A134386.P9936185940737225661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A134383 (n + 1) * A134384 (n + 1))

end

end A134386.P9936185940737225661

/-!
# A134388: A generalized Riordan array related to Hankel and Toeplitz+Hankel transforms.

The programs for A134388, there is no canonical definition to state claims against.
-/

/-! ## A134388.P10812079243795254927

`T(n-1,k+1)+(T(1, col(n))+1)*T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A134388.P10812079243795254927
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triUpRight a n + (SequenceMachineLib.triAt a 1 (SequenceMachineLib.triCol n : ℤ) + 1) * SequenceMachineLib.triUpLeft a n

end

end A134388.P10812079243795254927

/-! ## A134388.P10443884686574531684

`A003045(round(sqrt(A059573(n+1))))`
-/

namespace A134388.P10443884686574531684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003045 (SequenceMachineLib.roundAway (Real.sqrt (A059573 (n + 1) : ℝ))).toNat

end

end A134388.P10443884686574531684

/-! ## A134388.P2551268119267533738

`A007095(round(sqrt(A059573(n+1))))`
-/

namespace A134388.P2551268119267533738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (SequenceMachineLib.roundAway (Real.sqrt (A059573 (n + 1) : ℝ))).toNat

end

end A134388.P2551268119267533738

/-! ## A134388.P34675935375168033

`A127273(round(sqrt(A059573(n+1))))`
-/

namespace A134388.P34675935375168033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127273 (SequenceMachineLib.roundAway (Real.sqrt (A059573 (n + 1) : ℝ))).toNat

end

end A134388.P34675935375168033

/-! ## A134388.P17930734061510867609

`A328369(round(sqrt(A059573(n+1))))`
-/

namespace A134388.P17930734061510867609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328369 (SequenceMachineLib.roundAway (Real.sqrt (A059573 (n + 1) : ℝ))).toNat

end

end A134388.P17930734061510867609

/-!
# A134389: A transform of floor((n+2)/2) with Hankel transform floor((n+2)/2)*(cos(Pi*n/2) + sin(Pi*n/2)).

The programs for A134389, the canonical program `A134389.P6535176777869362225` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134389 has offset 0).

The definition of A134389 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 330 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134389.P6535176777869362225

`A189391(log2(A011782(n)))+A000079(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134389

/-- `A189391(log2(A011782(n)))+A000079(n)` -/
def P6535176777869362225.Spec : Prop :=
  ∀ n, P6535176777869362225.a n = A134389 n

theorem P6535176777869362225.correct : P6535176777869362225.Spec := by
  intro n
  simp only [A134389]

end A134389

/-! ## A134389.P1470409754687934817

`A189391(log2(A011782(n)))+A011782(n+1)`
-/

namespace A134389.P1470409754687934817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189391 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat + A011782 (n + 1)

end

end A134389.P1470409754687934817

namespace A134389

/-- `A189391(log2(A011782(n)))+A011782(n+1)` -/
def P1470409754687934817.Spec : Prop :=
  ∀ n, P1470409754687934817.a n = A134389 n

end A134389

/-! ## A134389.P11923086498176954956

`A045623(n)-A206603(abs(1-n))`
-/

namespace A134389.P11923086498176954956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045623 n - A206603 |1 - (n : ℤ)|.toNat

end

end A134389.P11923086498176954956

namespace A134389

/-- `A045623(n)-A206603(abs(1-n))` -/
def P11923086498176954956.Spec : Prop :=
  ∀ n, P11923086498176954956.a n = A134389 n

end A134389

/-! ## A134389.P9907598089145384816

`A102363(A007590(n))+A100071(n)`
-/

namespace A134389.P9907598089145384816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 (A007590 n).toNat + A100071 n

end

end A134389.P9907598089145384816

namespace A134389

/-- `A102363(A007590(n))+A100071(n)` -/
def P9907598089145384816.Spec : Prop :=
  ∀ n, P9907598089145384816.a n = A134389 n

end A134389

/-! ## A134389.P15693491776709616406

`A189391(A342882(∑[n]))+A000079(n)`
-/

namespace A134389.P15693491776709616406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189391 (A342882 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat + A000079 n

end

end A134389.P15693491776709616406

namespace A134389

/-- `A189391(A342882(∑[n]))+A000079(n)` -/
def P15693491776709616406.Spec : Prop :=
  ∀ n, P15693491776709616406.a n = A134389 n

end A134389

/-!
# A134391: The sequence A_0, A_1, A_2, A_3, ..., where the A_k are defined in A064990.

The programs for A134391, there is no canonical definition to state claims against.
-/

/-! ## A134391.P1775962098699839482

`9%A134024(n+1)`
-/

namespace A134391.P1775962098699839482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 9 (A134024 (n + 1))

end

end A134391.P1775962098699839482

/-! ## A134391.P14872923385100604086

`and(1, A321783(n+82))`
-/

namespace A134391.P14872923385100604086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A321783 (n + 82))

end

end A134391.P14872923385100604086

/-! ## A134391.P8086380404274165139

`log2(gcd(2, A060372(n+1)))`
-/

namespace A134391.P8086380404274165139
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Int.gcd 2 (A060372 (n + 1)) : ℝ)

end

end A134391.P8086380404274165139

/-! ## A134391.P5927704886494971730

`char[A117966(2*n)-1]`
-/

namespace A134391.P5927704886494971730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117966 (2 * n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A134391.P5927704886494971730

/-! ## A134391.P2329015419923745629

`(A117967(n+1)+1)%2`
-/

namespace A134391.P2329015419923745629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117967 (n + 1) + 1) 2

end

end A134391.P2329015419923745629

/-! ## A134391.P5096987407573768681

`A140265(2*(n+1))%2`
-/

namespace A134391.P5096987407573768681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A140265 (2 * (n + 1))) 2

end

end A134391.P5096987407573768681

/-! ## A134391.P14676196560112553575

`A060372(3*n+4)%2`
-/

namespace A134391.P14676196560112553575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060372 (3 * n + 4)) 2

end

end A134391.P14676196560112553575

/-! ## A134391.P7634565888001435764

`(A060373(n+1)+n)%2`
-/

namespace A134391.P7634565888001435764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060373 (n + 1) + (n : ℤ)) 2

end

end A134391.P7634565888001435764

/-! ## A134391.P14731847677026897532

`(A117968(n+1)+n)%2`
-/

namespace A134391.P14731847677026897532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117968 (n + 1) + (n : ℤ)) 2

end

end A134391.P14731847677026897532

/-! ## A134391.P15109875786857420695

`and(1, A134022(n+1)+n)`
-/

namespace A134391.P15109875786857420695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A134022 (n + 1) + (n : ℤ))

end

end A134391.P15109875786857420695

/-!
# A134392: A077028 * A000012, that is Rascal's triangle (as matrix) multiplied by a lower triangular matrix of ones (main diagonal of ones included).

The programs for A134392, the canonical program `A134392.P16466045703416119313` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134392 has offset 1).

The definition of A134392 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134392.P2806103361771860602

`T(n-1,k)+((row(n)-col(n))*(row(n)+col(n)-1)+2)/2` with `a(0)=1`
-/

namespace A134392.P2806103361771860602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - 1) + 2 : ℚ) / 2

end

end A134392.P2806103361771860602

namespace A134392

/-- `T(n-1,k)+((row(n)-col(n))*(row(n)+col(n)-1)+2)/2` -/
def P2806103361771860602.Spec : Prop :=
  ∀ n, P2806103361771860602.a n = (A134392 (n + 1) : ℚ)

end A134392

/-! ## A134392.P2287391714688921202

`A329854(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A134392.P2287391714688921202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A329854 n + SequenceMachineLib.triUp a n

end

end A134392.P2287391714688921202

namespace A134392

/-- `A329854(n)+T(n-1,k)` -/
def P2287391714688921202.Spec : Prop :=
  ∀ n, P2287391714688921202.a n = A134392 (n + 1)

end A134392

/-! ## A134392.P7854017053102961160

`T(n-1,k)+A049777(n+1)-A294317(n)` with `a(0)=1`
-/

namespace A134392.P7854017053102961160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A049777 (n + 1) - A294317 n)

end

end A134392.P7854017053102961160

namespace A134392

/-- `T(n-1,k)+A049777(n+1)-A294317(n)` -/
def P7854017053102961160.Spec : Prop :=
  ∀ n, P7854017053102961160.a n = A134392 (n + 1)

end A134392

/-! ## A134392.P16466045703416119313

`A062707(n)+A000125(A025581(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134392

/-- `A062707(n)+A000125(A025581(n))` -/
def P16466045703416119313.Spec : Prop :=
  ∀ n, P16466045703416119313.a n = A134392 (n + 1)

theorem P16466045703416119313.correct : P16466045703416119313.Spec := by
  intro n
  simp only [A134392, Nat.add_sub_cancel]

end A134392

/-! ## A134392.P9511617268354326872

`A101321(n)+A004006(A025581(n))`
-/

namespace A134392.P9511617268354326872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101321 n + A004006 (A025581 n).toNat

end

end A134392.P9511617268354326872

namespace A134392

/-- `A101321(n)+A004006(A025581(n))` -/
def P9511617268354326872.Spec : Prop :=
  ∀ n, P9511617268354326872.a n = A134392 (n + 1)

end A134392

/-! ## A134392.P132886588069788366

`A062707(n)+A000125(log2(A130321(n)))`
-/

namespace A134392.P132886588069788366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062707 n + A000125 (SequenceMachineLib.roundAway (Real.logb 2 (A130321 n : ℝ))).toNat

end

end A134392.P132886588069788366

namespace A134392

/-- `A062707(n)+A000125(log2(A130321(n)))` -/
def P132886588069788366.Spec : Prop :=
  ∀ n, P132886588069788366.a n = A134392 (n + 1)

end A134392

/-! ## A134392.P12944978020190284447

`A062707(n)+A000125(A004736(n+1)-1)`
-/

namespace A134392.P12944978020190284447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062707 n + A000125 (A004736 (n + 1) - 1).toNat

end

end A134392.P12944978020190284447

namespace A134392

/-- `A062707(n)+A000125(A004736(n+1)-1)` -/
def P12944978020190284447.Spec : Prop :=
  ∀ n, P12944978020190284447.a n = A134392 (n + 1)

end A134392

/-!
# A134393: Row sums of triangle A134392.

The programs for A134393, the canonical program `A134393.P1935029761730703367` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134393 has offset 1).

The definition of A134393 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134393.P1828321997612098724

`ogf((1-2x+3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A134393.P1828321997612098724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 3] [1, -5, 10, -10, 5, -1] n

end

end A134393.P1828321997612098724

namespace A134393

/-- `ogf((1-2x+3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1828321997612098724.Spec : Prop :=
  ∀ n, P1828321997612098724.a n = A134393 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1828321997612098724.correct : P1828321997612098724.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134393, Nat.add_sub_cancel, A134393.P1828321997612098724.a, A134393.P1935029761730703367.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A134393

/-! ## A134393.P1935029761730703367

`C(n+4, 4)-2*C(n+3, 4)+3*C(n+2, 4)`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134393

/-- `C(n+4, 4)-2*C(n+3, 4)+3*C(n+2, 4)` -/
def P1935029761730703367.Spec : Prop :=
  ∀ n, P1935029761730703367.a n = A134393 (n + 1)

theorem P1935029761730703367.correct : P1935029761730703367.Spec := by
  intro n
  simp only [A134393, Nat.add_sub_cancel]

end A134393

/-! ## A134393.P5675880097735520610

`(n+1)*(n+2)*((n+1)²-3*(n+1)+8)/12`
-/

namespace A134393.P5675880097735520610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * (((n + 1) ^ 2 : ℤ) - (3 * (n + 1) : ℤ) + 8) : ℚ) / 12

end

end A134393.P5675880097735520610

namespace A134393

/-- `(n+1)*(n+2)*((n+1)²-3*(n+1)+8)/12` -/
def P5675880097735520610.Spec : Prop :=
  ∀ n, P5675880097735520610.a n = (A134393 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5675880097735520610.correct : P5675880097735520610.Spec := by
  intro n
  simp only [A134393, Nat.add_sub_cancel, A134393.P5675880097735520610.a, A134393.P1935029761730703367.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134393

/-! ## A134393.P14770577684971119286

`∑[∑[or(1, n²-n)]]`
-/

namespace A134393.P14770577684971119286
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n ^ 2 : ℤ) - (n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P14770577684971119286

namespace A134393

/-- `∑[∑[or(1, n²-n)]]` -/
def P14770577684971119286.Spec : Prop :=
  ∀ n, P14770577684971119286.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P2040723609831858583

`∑[∑[xor(1, n²-n)]]`
-/

namespace A134393.P2040723609831858583
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((n ^ 2 : ℤ) - (n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P2040723609831858583

namespace A134393

/-- `∑[∑[xor(1, n²-n)]]` -/
def P2040723609831858583.Spec : Prop :=
  ∀ n, P2040723609831858583.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P15244820483257209606

`∑[∑[-(xor(-1, n²)+n)]]`
-/

namespace A134393.P15244820483257209606
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Int.xor (-1) (n ^ 2 : ℤ) + (n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P15244820483257209606

namespace A134393

/-- `∑[∑[-(xor(-1, n²)+n)]]` -/
def P15244820483257209606.Spec : Prop :=
  ∀ n, P15244820483257209606.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P9525307262892823773

`∑[∑[∑[a(n-1)+2]]]` with `a(0)=1, a(1)=0`
-/

namespace A134393.P9525307262892823773
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f3 =>
  f3 (n - 1) + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P9525307262892823773

namespace A134393

/-- `∑[∑[∑[a(n-1)+2]]]` -/
def P9525307262892823773.Spec : Prop :=
  ∀ n, (P9525307262892823773.a n : ℤ) = A134393 (n + 1)

end A134393

/-! ## A134393.P747538578860087478

`∑[∑[∑[fo[n-a(n-1)]]]]` with `a(0)=1`
-/

namespace A134393.P747538578860087478
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f4 =>
  (n : ℤ) - f4 (n - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f4 j = (n : ℤ)) 0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P747538578860087478

namespace A134393

/-- `∑[∑[∑[fo[n-a(n-1)]]]]` -/
def P747538578860087478.Spec : Prop :=
  ∀ n, (P747538578860087478.a n : ℤ) = A134393 (n + 1)

end A134393

/-! ## A134393.P698416398886234099

`∑[n+1]+2*C(n+2, 4)`
-/

namespace A134393.P698416398886234099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * Nat.choose (n + 2) 4

end

end A134393.P698416398886234099

namespace A134393

/-- `∑[n+1]+2*C(n+2, 4)` -/
def P698416398886234099.Spec : Prop :=
  ∀ n, (P698416398886234099.a n : ℤ) = A134393 (n + 1)

end A134393

/-! ## A134393.P843467756819655626

`∑[∑[3-∑[a(n-1)-2]]]` with `a(0)=2`
-/

namespace A134393.P843467756819655626
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f3 =>
  f3 (n - 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P843467756819655626

namespace A134393

/-- `∑[∑[3-∑[a(n-1)-2]]]` -/
def P843467756819655626.Spec : Prop :=
  ∀ n, P843467756819655626.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P17248765467698421875

`∑[∑[n]+1]+C(n², 2)/6`
-/

namespace A134393.P17248765467698421875
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (Nat.choose (n ^ 2) 2 : ℚ) / 6

end

end A134393.P17248765467698421875

namespace A134393

/-- `∑[∑[n]+1]+C(n², 2)/6` -/
def P17248765467698421875.Spec : Prop :=
  ∀ n, P17248765467698421875.a n = (A134393 (n + 1) : ℚ)

end A134393

/-! ## A134393.P1461654135420077473

`∑[n+1]+∑[∑[lcm(n, n-1)]]`
-/

namespace A134393.P1461654135420077473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) ((n : ℤ) - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A134393.P1461654135420077473

namespace A134393

/-- `∑[n+1]+∑[∑[lcm(n, n-1)]]` -/
def P1461654135420077473.Spec : Prop :=
  ∀ n, (P1461654135420077473.a n : ℤ) = A134393 (n + 1)

end A134393

/-! ## A134393.P17304938311003934850

`∑[∑[A002061(n)]]`
-/

namespace A134393.P17304938311003934850
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P17304938311003934850

namespace A134393

/-- `∑[∑[A002061(n)]]` -/
def P17304938311003934850.Spec : Prop :=
  ∀ n, P17304938311003934850.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P1232583482953387486

`∑[A006527(n)+1]`
-/

namespace A134393.P1232583482953387486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006527 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P1232583482953387486

namespace A134393

/-- `∑[A006527(n)+1]` -/
def P1232583482953387486.Spec : Prop :=
  ∀ n, P1232583482953387486.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P12658465941840841689

`∑[A116731(n+1)]`
-/

namespace A134393.P12658465941840841689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116731 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P12658465941840841689

namespace A134393

/-- `∑[A116731(n+1)]` -/
def P12658465941840841689.Spec : Prop :=
  ∀ n, P12658465941840841689.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P11980472329545160468

`A006007(n)+1+n`
-/

namespace A134393.P11980472329545160468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006007 n + 1 + (n : ℤ)

end

end A134393.P11980472329545160468

namespace A134393

/-- `A006007(n)+1+n` -/
def P11980472329545160468.Spec : Prop :=
  ∀ n, P11980472329545160468.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P17438692382895038945

`∑[∑[A051890(n)/2]]`
-/

namespace A134393.P17438692382895038945
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051890 n : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P17438692382895038945

namespace A134393

/-- `∑[∑[A051890(n)/2]]` -/
def P17438692382895038945.Spec : Prop :=
  ∀ n, P17438692382895038945.a n = (A134393 (n + 1) : ℚ)

end A134393

/-! ## A134393.P17867803823665875993

`∑[A064999(n)-n²]`
-/

namespace A134393.P17867803823665875993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064999 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134393.P17867803823665875993

namespace A134393

/-- `∑[A064999(n)-n²]` -/
def P17867803823665875993.Spec : Prop :=
  ∀ n, P17867803823665875993.a n = A134393 (n + 1)

end A134393

/-! ## A134393.P9632498801942864743

`A061316(n)/3+n+1`
-/

namespace A134393.P9632498801942864743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061316 n : ℚ) / 3 + (n + 1 : ℚ)

end

end A134393.P9632498801942864743

namespace A134393

/-- `A061316(n)/3+n+1` -/
def P9632498801942864743.Spec : Prop :=
  ∀ n, P9632498801942864743.a n = (A134393 (n + 1) : ℚ)

end A134393

/-! ## A134393.P12437579988888883566

`A103290(n+1)/2+n+1`
-/

namespace A134393.P12437579988888883566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103290 (n + 1) : ℚ) / 2 + (n + 1 : ℚ)

end

end A134393.P12437579988888883566

namespace A134393

/-- `A103290(n+1)/2+n+1` -/
def P12437579988888883566.Spec : Prop :=
  ∀ n, P12437579988888883566.a n = (A134393 (n + 1) : ℚ)

end A134393

/-!
# A134394: Triangle T(n,k) = Sum_{j=k..n} A077028(j,k), read by rows.

The programs for A134394, the canonical program `A134394.P809792820569903223` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134394 has offset 1).

The definition of A134394 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134394.P809792820569903223

`(col(n)-row(n)-1)*(col(n)*(col(n)-row(n))-2)/2`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134394

/-- `(col(n)-row(n)-1)*(col(n)*(col(n)-row(n))-2)/2` -/
def P809792820569903223.Spec : Prop :=
  ∀ n, P809792820569903223.a n = (A134394 (n + 1) : ℚ)

end A134394

/-! ## A134394.P9913770726818047729

`col(n)*(row(n)-col(n))+1+T(n-1,k)` with `a(0)=1`
-/

namespace A134394.P9913770726818047729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + (1 + SequenceMachineLib.triUp a n)

end

end A134394.P9913770726818047729

namespace A134394

/-- `col(n)*(row(n)-col(n))+1+T(n-1,k)` -/
def P9913770726818047729.Spec : Prop :=
  ∀ n, P9913770726818047729.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P2197190119542033416

`col(n)*C(row(n)-col(n)+1, 2)+row(n)-col(n)+1`
-/

namespace A134394.P2197190119542033416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n * Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1).toNat 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)

end

end A134394.P2197190119542033416

namespace A134394

/-- `col(n)*C(row(n)-col(n)+1, 2)+row(n)-col(n)+1` -/
def P2197190119542033416.Spec : Prop :=
  ∀ n, P2197190119542033416.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P1516767993840176192

`A077028(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A134394.P1516767993840176192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A077028 n + SequenceMachineLib.triUp a n

end

end A134394.P1516767993840176192

namespace A134394

/-- `A077028(n)+T(n-1,k)` -/
def P1516767993840176192.Spec : Prop :=
  ∀ n, P1516767993840176192.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P10926659785680302024

`T(n-1,k)+sqrt(A082043(n))` with `a(0)=1`
-/

namespace A134394.P10926659785680302024
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + Real.sqrt (A082043 n : ℝ)

end

end A134394.P10926659785680302024

namespace A134394

/-- `T(n-1,k)+sqrt(A082043(n))` -/
def P10926659785680302024.Spec : Prop :=
  ∀ n, P10926659785680302024.a n = (A134394 (n + 1) : ℝ)

end A134394

/-! ## A134394.P2151234666127221552

`A004247(n)+1+T(n-1,k)` with `a(0)=1`
-/

namespace A134394.P2151234666127221552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A004247 n + (1 + SequenceMachineLib.triUp a n)

end

end A134394.P2151234666127221552

namespace A134394

/-- `A004247(n)+1+T(n-1,k)` -/
def P2151234666127221552.Spec : Prop :=
  ∀ n, P2151234666127221552.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P2085137236098759872

`T(n-1,k)+floor(sqrt(A082046(n)))` with `a(0)=1`
-/

namespace A134394.P2085137236098759872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + Int.sqrt (A082046 n)

end

end A134394.P2085137236098759872

namespace A134394

/-- `T(n-1,k)+floor(sqrt(A082046(n)))` -/
def P2085137236098759872.Spec : Prop :=
  ∀ n, P2085137236098759872.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P14824677716003308544

`A101321(n)+row(n)-col(n)`
-/

namespace A134394.P14824677716003308544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101321 n + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A134394.P14824677716003308544

namespace A134394

/-- `A101321(n)+row(n)-col(n)` -/
def P14824677716003308544.Spec : Prop :=
  ∀ n, P14824677716003308544.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P15469981771841313195

`T(n-1,k)+(A296180(n)+2)/3` with `a(0)=1`
-/

namespace A134394.P15469981771841313195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (A296180 n + 2 : ℚ) / 3

end

end A134394.P15469981771841313195

namespace A134394

/-- `T(n-1,k)+(A296180(n)+2)/3` -/
def P15469981771841313195.Spec : Prop :=
  ∀ n, P15469981771841313195.a n = (A134394 (n + 1) : ℚ)

end A134394

/-! ## A134394.P9288371841726955313

`T(n-1,k)+(4-A176625(n))/3` with `a(0)=1`
-/

namespace A134394.P9288371841726955313
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + (4 - A176625 n : ℚ) / 3

end

end A134394.P9288371841726955313

namespace A134394

/-- `T(n-1,k)+(4-A176625(n))/3` -/
def P9288371841726955313.Spec : Prop :=
  ∀ n, P9288371841726955313.a n = (A134394 (n + 1) : ℚ)

end A134394

/-! ## A134394.P15902857267579032584

`A062707(n)+C(comp[∑[n]]-n, 2)-n`
-/

namespace A134394.P15902857267579032584
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062707 n + ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ))

end

end A134394.P15902857267579032584

namespace A134394

/-- `A062707(n)+C(comp[∑[n]]-n, 2)-n` -/
def P15902857267579032584.Spec : Prop :=
  ∀ n, P15902857267579032584.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P9159856965034950725

`A086272(n+1)-(n+1-C(comp[∑[n]]-n, 2))²`
-/

namespace A134394.P9159856965034950725
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086272 (n + 1) - ((n + 1 : ℤ) - (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ)) ^ 2

end

end A134394.P9159856965034950725

namespace A134394

/-- `A086272(n+1)-(n+1-C(comp[∑[n]]-n, 2))²` -/
def P9159856965034950725.Spec : Prop :=
  ∀ n, P9159856965034950725.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P12565304534102440412

`A101321(n)+A025581(n)`
-/

namespace A134394.P12565304534102440412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101321 n + A025581 n

end

end A134394.P12565304534102440412

namespace A134394

/-- `A101321(n)+A025581(n)` -/
def P12565304534102440412.Spec : Prop :=
  ∀ n, P12565304534102440412.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P8976951324780946846

`A062707(n)+A004736(n+1)`
-/

namespace A134394.P8976951324780946846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062707 n + A004736 (n + 1)

end

end A134394.P8976951324780946846

namespace A134394

/-- `A062707(n)+A004736(n+1)` -/
def P8976951324780946846.Spec : Prop :=
  ∀ n, P8976951324780946846.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P17042866397084543315

`A025581(n)+A062707(n)+1`
-/

namespace A134394.P17042866397084543315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n + (A062707 n + 1)

end

end A134394.P17042866397084543315

namespace A134394

/-- `A025581(n)+A062707(n)+1` -/
def P17042866397084543315.Spec : Prop :=
  ∀ n, P17042866397084543315.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P224858824268253424

`A062707(n)+log2(A130321(n))+1`
-/

namespace A134394.P224858824268253424
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A062707 n : ℝ) + (Real.logb 2 (A130321 n : ℝ) + 1)

end

end A134394.P224858824268253424

namespace A134394

/-- `A062707(n)+log2(A130321(n))+1` -/
def P224858824268253424.Spec : Prop :=
  ∀ n, P224858824268253424.a n = (A134394 (n + 1) : ℝ)

end A134394

/-! ## A134394.P6749390196975890803

`A004736(n+1)+A101321(n)-1`
-/

namespace A134394.P6749390196975890803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) + (A101321 n - 1)

end

end A134394.P6749390196975890803

namespace A134394

/-- `A004736(n+1)+A101321(n)-1` -/
def P6749390196975890803.Spec : Prop :=
  ∀ n, P6749390196975890803.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P8788804760000254067

`A086272(n+1)-A095831(n+1)`
-/

namespace A134394.P8788804760000254067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086272 (n + 1) - A095831 (n + 1)

end

end A134394.P8788804760000254067

namespace A134394

/-- `A086272(n+1)-A095831(n+1)` -/
def P8788804760000254067.Spec : Prop :=
  ∀ n, P8788804760000254067.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P15385705730830410945

`A077028(n)+A300401(n)-A139600(n)`
-/

namespace A134394.P15385705730830410945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + (A300401 n - A139600 n)

end

end A134394.P15385705730830410945

namespace A134394

/-- `A077028(n)+A300401(n)-A139600(n)` -/
def P15385705730830410945.Spec : Prop :=
  ∀ n, P15385705730830410945.a n = A134394 (n + 1)

end A134394

/-! ## A134394.P10392466982854289287

`A062707(n)+A003991(n+1)/A002260(n+1)`
-/

namespace A134394.P10392466982854289287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062707 n : ℚ) + (A003991 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A134394.P10392466982854289287

namespace A134394

/-- `A062707(n)+A003991(n+1)/A002260(n+1)` -/
def P10392466982854289287.Spec : Prop :=
  ∀ n, P10392466982854289287.a n = (A134394 (n + 1) : ℚ)

end A134394

/-!
# A134395: A007318 * A077028.

The programs for A134395, there is no canonical definition to state claims against.
-/

/-! ## A134395.P2218621646555087003

`A038207(n)-A186745(A306100(n))`
-/

namespace A134395.P2218621646555087003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n - A186745 (A306100 n).toNat

end

end A134395.P2218621646555087003

/-! ## A134395.P6083586269039435453

`A007318(n)*A130321(n)-A186745(A306100(n))`
-/

namespace A134395.P6083586269039435453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A130321 n - A186745 (A306100 n).toNat

end

end A134395.P6083586269039435453

/-! ## A134395.P14656035464385244868

`A038207(n)+A016389(A022166(n))`
-/

namespace A134395.P14656035464385244868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n + A016389 (A022166 n).toNat

end

end A134395.P14656035464385244868

/-! ## A134395.P7803409048042443008

`A178798(A008459(n))+A038207(n)`
-/

namespace A134395.P7803409048042443008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178798 (A008459 n).toNat + A038207 n

end

end A134395.P7803409048042443008

/-! ## A134395.P532893006160576356

`A038207(n)+A016389(A176561(n))`
-/

namespace A134395.P532893006160576356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n + A016389 (A176561 n).toNat

end

end A134395.P532893006160576356

/-!
# A134396: A007318 * A000125.

The programs for A134396, the canonical program `A134396.P350790623616975987` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134396 has offset 0).

The definition of A134396 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134396.P10845665242968491129

`2^(n-4)*(48+20*n+3*n²+n^3)/3`
-/

namespace A134396.P10845665242968491129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 4 : ℤ) * (48 + 20 * n + 3 * n ^ 2 + n ^ 3 : ℚ) / 3

end

end A134396.P10845665242968491129

namespace A134396

/-- `2^(n-4)*(48+20*n+3*n²+n^3)/3` -/
def P10845665242968491129.Spec : Prop :=
  ∀ n, P10845665242968491129.a n = (A134396 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P10845665242968491129.correct : P10845665242968491129.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A134396, Nat.add_sub_cancel, A134396.P10845665242968491129.a, A134396.P350790623616975987.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A134396, Nat.add_sub_cancel, A134396.P10845665242968491129.a, A134396.P350790623616975987.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A134396

/-! ## A134396.P1117088527304851026

`ogf((1-5x+9x^2-5x^3)/(1-8x+24x^2-32x^3+16x^4))`
-/

namespace A134396.P1117088527304851026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 9, -5] [1, -8, 24, -32, 16] n

end

end A134396.P1117088527304851026

namespace A134396

/-- `ogf((1-5x+9x^2-5x^3)/(1-8x+24x^2-32x^3+16x^4))` -/
def P1117088527304851026.Spec : Prop :=
  ∀ n, P1117088527304851026.a n = A134396 n

/-- Found by the tactic `generating_function`. -/
theorem P1117088527304851026.correct : P1117088527304851026.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134396, Nat.add_sub_cancel, A134396.P1117088527304851026.a, A134396.P350790623616975987.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A134396

/-! ## A134396.P350790623616975987

`8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134396

/-- `8*a(n-1)-24*a(n-2)+32*a(n-3)-16*a(n-4)` -/
def P350790623616975987.Spec : Prop :=
  ∀ n, P350790623616975987.a n = A134396 n

theorem P350790623616975987.correct : P350790623616975987.Spec := by
  intro n
  simp only [A134396]

end A134396

/-! ## A134396.P9612048918372743471

`∑{#}[3, 2^(n-#)*C(n, #)]`
-/

namespace A134396.P9612048918372743471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ)

end

end A134396.P9612048918372743471

namespace A134396

/-- `∑{#}[3, 2^(n-#)*C(n, #)]` -/
def P9612048918372743471.Spec : Prop :=
  ∀ n, P9612048918372743471.a n = (A134396 n : ℚ)

end A134396

/-! ## A134396.P1301257084839821355

`2^n+n*2^(n-1)+C(n, 2)*2^(n-2)+C(n, 3)*2^(n-3)`
-/

namespace A134396.P1301257084839821355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) + ((n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (Nat.choose n 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + (Nat.choose n 3 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ))

end

end A134396.P1301257084839821355

namespace A134396

/-- `2^n+n*2^(n-1)+C(n, 2)*2^(n-2)+C(n, 3)*2^(n-3)` -/
def P1301257084839821355.Spec : Prop :=
  ∀ n, P1301257084839821355.a n = (A134396 n : ℚ)

end A134396

/-! ## A134396.P13145911422811954029

`A387185(n)+2^n`
-/

namespace A134396.P13145911422811954029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387185 n + (2 ^ n : ℤ)

end

end A134396.P13145911422811954029

namespace A134396

/-- `A387185(n)+2^n` -/
def P13145911422811954029.Spec : Prop :=
  ∀ n, P13145911422811954029.a n = A134396 n

end A134396

/-! ## A134396.P8021122335577773787

`A081913(n)+∑[A049611(n)]`
-/

namespace A134396.P8021122335577773787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081913 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134396.P8021122335577773787

namespace A134396

/-- `A081913(n)+∑[A049611(n)]` -/
def P8021122335577773787.Spec : Prop :=
  ∀ n, P8021122335577773787.a n = A134396 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8021122335577773787.correct : P8021122335577773787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134396] [A134396.P8021122335577773787.f1, A134396.P8021122335577773787.a, A134396.P350790623616975987.a] [A049611, A049611.P9845609520617594600.a, A081913, A081913.P11246823482006713368.a]

end A134396

/-! ## A134396.P2452674996479027829

`A081913(n)+A084851(n)-A001792(n)`
-/

namespace A134396.P2452674996479027829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081913 n + (A084851 n - A001792 n)

end

end A134396.P2452674996479027829

namespace A134396

/-- `A081913(n)+A084851(n)-A001792(n)` -/
def P2452674996479027829.Spec : Prop :=
  ∀ n, P2452674996479027829.a n = A134396 n

end A134396

/-! ## A134396.P16422131358794186968

`A001793(n+1)+A081913(n)-A084851(n)`
-/

namespace A134396.P16422131358794186968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001793 (n + 1) + (A081913 n - A084851 n)

end

end A134396.P16422131358794186968

namespace A134396

/-- `A001793(n+1)+A081913(n)-A084851(n)` -/
def P16422131358794186968.Spec : Prop :=
  ∀ n, P16422131358794186968.a n = A134396 n

end A134396

/-! ## A134396.P17149296255975187913

`A001793(n+1)+A387185(n)-A176027(n)`
-/

namespace A134396.P17149296255975187913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001793 (n + 1) + (A387185 n - A176027 n)

end

end A134396.P17149296255975187913

namespace A134396

/-- `A001793(n+1)+A387185(n)-A176027(n)` -/
def P17149296255975187913.Spec : Prop :=
  ∀ n, P17149296255975187913.a n = A134396 n

end A134396

/-! ## A134396.P10783334150463069019

`A049612(n+1)+A001792(n)-A001793(n+1)`
-/

namespace A134396.P10783334150463069019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049612 (n + 1) + (A001792 n - A001793 (n + 1))

end

end A134396.P10783334150463069019

namespace A134396

/-- `A049612(n+1)+A001792(n)-A001793(n+1)` -/
def P10783334150463069019.Spec : Prop :=
  ∀ n, P10783334150463069019.a n = A134396 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10783334150463069019.correct : P10783334150463069019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134396] [A134396.P10783334150463069019.a, A134396.P350790623616975987.a] [A001792, A001792.P8277491211121309808.a, A001793, A001793.P3369788768665076817.a, A049612, A049612.P5436652696848064683.a]

end A134396

/-! ## A134396.P18435027218771751913

`A001787(n)+Δ[A081913(n)]`
-/

namespace A134396.P18435027218771751913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081913 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 n + (f1 (n + 1) - f1 n)

end

end A134396.P18435027218771751913

namespace A134396

/-- `A001787(n)+Δ[A081913(n)]` -/
def P18435027218771751913.Spec : Prop :=
  ∀ n, P18435027218771751913.a n = A134396 n

end A134396

/-! ## A134396.P6572139496442250247

`∑{#}[n, C(n, #)*A000125(#)]`
-/

namespace A134396.P6572139496442250247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A000125 k

end

end A134396.P6572139496442250247

namespace A134396

/-- `∑{#}[n, C(n, #)*A000125(#)]` -/
def P6572139496442250247.Spec : Prop :=
  ∀ n, P6572139496442250247.a n = A134396 n

end A134396

/-!
# A134397: A077018 * A007318.

The programs for A134397, there is no canonical definition to state claims against.
-/

/-! ## A134397.P2193617392350994024

`A038207(n)-A033665(A104219(n))`
-/

namespace A134397.P2193617392350994024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n - A033665 (A104219 n).toNat

end

end A134397.P2193617392350994024

/-! ## A134397.P12523819176916669316

`A038207(n)-A025441(A319503(n))`
-/

namespace A134397.P12523819176916669316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n - A025441 (A319503 n).toNat

end

end A134397.P12523819176916669316

/-! ## A134397.P13330935628983486158

`A038207(n)-A262202(A173758(n))`
-/

namespace A134397.P13330935628983486158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n - A262202 (A173758 n).toNat

end

end A134397.P13330935628983486158

/-! ## A134397.P1015011973134083405

`A038207(n)-A001221(A309864(n))`
-/

namespace A134397.P1015011973134083405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 n - A001221 (A309864 n).toNat

end

end A134397.P1015011973134083405

/-!
# A134398: Triangle read by rows: T(n, k) = (k-1)*(n-k) + binomial(n-1,k-1).

The programs for A134398, the canonical program `A134398.P18413568476103833333` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134398 has offset 1).

The definition of A134398 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)*(row(n)+1-(col(n)+1))+C(row(n), col(n))` (program `A134398.P18413568476103833333`, by `A134398.P18413568476103833333.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134398.P18413568476103833333

`col(n)*(row(n)+1-(col(n)+1))+C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134398

/-- `col(n)*(row(n)+1-(col(n)+1))+C(row(n), col(n))` -/
def P18413568476103833333.Spec : Prop :=
  ∀ n, P18413568476103833333.a n = A134398 (n + 1)

theorem P18413568476103833333.correct : P18413568476103833333.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel]

end A134398

/-! ## A134398.P2034927458363722382

`A077028(C(row(n)+1, 2)+col(n))+A007318(C(row(n)+1, 2)+col(n))-1`
-/

namespace A134398.P2034927458363722382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) + A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) - 1

end

end A134398.P2034927458363722382

namespace A134398

/-- `A077028(C(row(n)+1, 2)+col(n))+A007318(C(row(n)+1, 2)+col(n))-1` -/
def P2034927458363722382.Spec : Prop :=
  ∀ n, P2034927458363722382.a n = A134398 (n + 1)

end A134398

/-! ## A134398.P10130520496831529868

`C(row(n), col(n))+(row(n)-col(n))*col(n)`
-/

namespace A134398.P10130520496831529868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ)

end

end A134398.P10130520496831529868

namespace A134398

/-- `C(row(n), col(n))+(row(n)-col(n))*col(n)` -/
def P10130520496831529868.Spec : Prop :=
  ∀ n, P10130520496831529868.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10130520496831529868.correct : P10130520496831529868.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P10130520496831529868.a, A134398.P18413568476103833333.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134398

/-! ## A134398.P4624270011172207664

`C(row(n), col(n))-(col(n)-row(n))*col(n)`
-/

namespace A134398.P4624270011172207664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) * (SequenceMachineLib.triCol n : ℤ)

end

end A134398.P4624270011172207664

namespace A134398

/-- `C(row(n), col(n))-(col(n)-row(n))*col(n)` -/
def P4624270011172207664.Spec : Prop :=
  ∀ n, P4624270011172207664.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P4624270011172207664.correct : P4624270011172207664.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P4624270011172207664.a, A134398.P18413568476103833333.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134398

/-! ## A134398.P256416290187662025

`A004247(n)+C(row(n), col(n))`
-/

namespace A134398.P256416290187662025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 n + (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A134398.P256416290187662025

namespace A134398

/-- `A004247(n)+C(row(n), col(n))` -/
def P256416290187662025.Spec : Prop :=
  ∀ n, P256416290187662025.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P256416290187662025.correct : P256416290187662025.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P256416290187662025.a, A134398.P18413568476103833333.a, A004247, A004247.P2751605162508615148.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P14997428987422160842

`A077028(n)+C(row(n), col(n))-1`
-/

namespace A134398.P14997428987422160842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - 1

end

end A134398.P14997428987422160842

namespace A134398

/-- `A077028(n)+C(row(n), col(n))-1` -/
def P14997428987422160842.Spec : Prop :=
  ∀ n, P14997428987422160842.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14997428987422160842.correct : P14997428987422160842.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P14997428987422160842.a, A134398.P18413568476103833333.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P4948556838970763530

`A007318(n)+col(n)*(row(n)-col(n))`
-/

namespace A134398.P4948556838970763530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (SequenceMachineLib.triCol n : ℤ) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A134398.P4948556838970763530

namespace A134398

/-- `A007318(n)+col(n)*(row(n)-col(n))` -/
def P4948556838970763530.Spec : Prop :=
  ∀ n, P4948556838970763530.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4948556838970763530.correct : P4948556838970763530.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P4948556838970763530.a, A134398.P18413568476103833333.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P15547992659748660228

`A007318(n)+A004247(n)`
-/

namespace A134398.P15547992659748660228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + A004247 n

end

end A134398.P15547992659748660228

namespace A134398

/-- `A007318(n)+A004247(n)` -/
def P15547992659748660228.Spec : Prop :=
  ∀ n, P15547992659748660228.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15547992659748660228.correct : P15547992659748660228.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P15547992659748660228.a, A134398.P18413568476103833333.a, A004247, A004247.P2751605162508615148.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P2472267750536673315

`A077028(n)+A014473(n)`
-/

namespace A134398.P2472267750536673315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + A014473 n

end

end A134398.P2472267750536673315

namespace A134398

/-- `A077028(n)+A014473(n)` -/
def P2472267750536673315.Spec : Prop :=
  ∀ n, P2472267750536673315.a n = A134398 (n + 1)

end A134398

/-! ## A134398.P18316915749106703359

`A007318(n)+A077028(n)-1`
-/

namespace A134398.P18316915749106703359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A077028 n - 1)

end

end A134398.P18316915749106703359

namespace A134398

/-- `A007318(n)+A077028(n)-1` -/
def P18316915749106703359.Spec : Prop :=
  ∀ n, P18316915749106703359.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18316915749106703359.correct : P18316915749106703359.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P18316915749106703359.a, A134398.P18413568476103833333.a, A007318, A007318.P11755526479805562006.a, A077028, A077028.P18404356772921913843.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P786871901548799930

`A007318(n)+1-A176270(n)`
-/

namespace A134398.P786871901548799930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (1 - A176270 n)

end

end A134398.P786871901548799930

namespace A134398

/-- `A007318(n)+1-A176270(n)` -/
def P786871901548799930.Spec : Prop :=
  ∀ n, P786871901548799930.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P786871901548799930.correct : P786871901548799930.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P786871901548799930.a, A134398.P18413568476103833333.a, A007318, A007318.P11755526479805562006.a, A176270, A176270.P15264438552937889960.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P5906126793713414113

`A004247(n)+A028326(n)/2`
-/

namespace A134398.P5906126793713414113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004247 n : ℚ) + (A028326 n : ℚ) / 2

end

end A134398.P5906126793713414113

namespace A134398

/-- `A004247(n)+A028326(n)/2` -/
def P5906126793713414113.Spec : Prop :=
  ∀ n, P5906126793713414113.a n = (A134398 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5906126793713414113.correct : P5906126793713414113.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P5906126793713414113.a, A134398.P18413568476103833333.a, A004247, A004247.P2751605162508615148.a, A028326, A028326.P7676793339942299677.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P11822952487294914709

`A007318(n)+sqrt(A082043(n))-1`
-/

namespace A134398.P11822952487294914709
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℝ) + (Real.sqrt (A082043 n : ℝ) - 1)

end

end A134398.P11822952487294914709

namespace A134398

/-- `A007318(n)+sqrt(A082043(n))-1` -/
def P11822952487294914709.Spec : Prop :=
  ∀ n, P11822952487294914709.a n = (A134398 (n + 1) : ℝ)

end A134398

/-! ## A134398.P17707574064668282815

`A014473(n)+2-ceil(A176625(n)/3)`
-/

namespace A134398.P17707574064668282815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + (2 - ⌈(A176625 n : ℚ) / 3⌉)

end

end A134398.P17707574064668282815

namespace A134398

/-- `A014473(n)+2-ceil(A176625(n)/3)` -/
def P17707574064668282815.Spec : Prop :=
  ∀ n, P17707574064668282815.a n = A134398 (n + 1)

end A134398

/-! ## A134398.P11275198336670230076

`A004524(A130154(n+1))+A007318(n)`
-/

namespace A134398.P11275198336670230076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A130154 (n + 1)).toNat + A007318 n

end

end A134398.P11275198336670230076

namespace A134398

/-- `A004524(A130154(n+1))+A007318(n)` -/
def P11275198336670230076.Spec : Prop :=
  ∀ n, P11275198336670230076.a n = A134398 (n + 1)

end A134398

/-! ## A134398.P5195731917479878445

`1-(A176270(A028310(n))-A007318(n))`
-/

namespace A134398.P5195731917479878445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A176270 (A028310 n).toNat - A007318 n)

end

end A134398.P5195731917479878445

namespace A134398

/-- `1-(A176270(A028310(n))-A007318(n))` -/
def P5195731917479878445.Spec : Prop :=
  ∀ n, P5195731917479878445.a n = A134398 (n + 1)

end A134398

/-! ## A134398.P9220958736938200439

`A007318(n)+A002262(n)*A025581(n)`
-/

namespace A134398.P9220958736938200439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + A002262 n * A025581 n

end

end A134398.P9220958736938200439

namespace A134398

/-- `A007318(n)+A002262(n)*A025581(n)` -/
def P9220958736938200439.Spec : Prop :=
  ∀ n, P9220958736938200439.a n = A134398 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9220958736938200439.correct : P9220958736938200439.Spec := by
  intro n
  simp only [A134398, Nat.add_sub_cancel, A134398.P9220958736938200439.a, A134398.P18413568476103833333.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a, A025581, A025581.P16112744757063613497.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134398

/-! ## A134398.P992667536211638437

`A003991(n+1)+A014473(n)-A003056(n)`
-/

namespace A134398.P992667536211638437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + (A014473 n - A003056 n)

end

end A134398.P992667536211638437

namespace A134398

/-- `A003991(n+1)+A014473(n)-A003056(n)` -/
def P992667536211638437.Spec : Prop :=
  ∀ n, P992667536211638437.a n = A134398 (n + 1)

end A134398

/-! ## A134398.P5333360875891968162

`A003991(n+1)+A007318(n)-A002024(n+1)`
-/

namespace A134398.P5333360875891968162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) + (A007318 n - A002024 (n + 1))

end

end A134398.P5333360875891968162

namespace A134398

/-- `A003991(n+1)+A007318(n)-A002024(n+1)` -/
def P5333360875891968162.Spec : Prop :=
  ∀ n, P5333360875891968162.a n = A134398 (n + 1)

end A134398

/-! ## A134398.P9596107412020915330

`A014473(n)+A003991(n+1)-(∑[A010054(n)]-1)`
-/

namespace A134398.P9596107412020915330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 n + (A003991 (n + 1) - (∑ j ∈ Finset.range (n + 1), f1 j - 1))

end

end A134398.P9596107412020915330

namespace A134398

/-- `A014473(n)+A003991(n+1)-(∑[A010054(n)]-1)` -/
def P9596107412020915330.Spec : Prop :=
  ∀ n, P9596107412020915330.a n = A134398 (n + 1)

end A134398

/-!
# A134399: Matrix product of Binomial triangle A007318 and triangle with (1, 1, 2, 3, 4, 5, ...) in the main diagonal and the rest zeros.

The programs for A134399, the canonical program `A134399.P11389715286082548429` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134399 has offset 0).

The definition of A134399 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134399.P17428700068936646775

`gcd(col(n), T(n-1,k))*A007318(n)` with `a(0)=1`
-/

namespace A134399.P17428700068936646775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.gcd (SequenceMachineLib.triCol n : ℤ) (SequenceMachineLib.triUp a n) : ℤ) * A007318 n

end

end A134399.P17428700068936646775

namespace A134399

/-- `gcd(col(n), T(n-1,k))*A007318(n)` -/
def P17428700068936646775.Spec : Prop :=
  ∀ n, P17428700068936646775.a n = A134399 n

end A134399

/-! ## A134399.P3916918660912347694

`A144328(n+1)*C(row(n), col(n))`
-/

namespace A134399.P3916918660912347694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144328 (n + 1) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A134399.P3916918660912347694

namespace A134399

/-- `A144328(n+1)*C(row(n), col(n))` -/
def P3916918660912347694.Spec : Prop :=
  ∀ n, P3916918660912347694.a n = A134399 n

end A134399

/-! ## A134399.P4549608017093625072

`A097805(n)+T(n-1,k)+T(n-1,k-1)-char[∑[char[1]+n]]` with `a(0)=1`
-/

namespace A134399.P4549608017093625072
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f3 j = n then 1 else 0) + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097805 n + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A134399.P4549608017093625072

namespace A134399

/-- `A097805(n)+T(n-1,k)+T(n-1,k-1)-char[∑[char[1]+n]]` -/
def P4549608017093625072.Spec : Prop :=
  ∀ n, P4549608017093625072.a n = A134399 n

end A134399

/-! ## A134399.P11389715286082548429

`A128710(n)-A124927(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134399

/-- `A128710(n)-A124927(n)` -/
def P11389715286082548429.Spec : Prop :=
  ∀ n, P11389715286082548429.a n = A134399 n

theorem P11389715286082548429.correct : P11389715286082548429.Spec := by
  intro n
  simp only [A134399]

end A134399

/-! ## A134399.P4346741380418801535

`A007318(n)*A144328(n+1)`
-/

namespace A134399.P4346741380418801535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A144328 (n + 1)

end

end A134399.P4346741380418801535

namespace A134399

/-- `A007318(n)*A144328(n+1)` -/
def P4346741380418801535.Spec : Prop :=
  ∀ n, P4346741380418801535.a n = A134399 n

end A134399

/-! ## A134399.P3977790508247666598

`abs(A108086(n)*A144328(n+1))`
-/

namespace A134399.P3977790508247666598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n * A144328 (n + 1)|

end

end A134399.P3977790508247666598

namespace A134399

/-- `abs(A108086(n)*A144328(n+1))` -/
def P3977790508247666598.Spec : Prop :=
  ∀ n, P3977790508247666598.a n = A134399 n

end A134399

/-! ## A134399.P6649047148296353672

`abs(A130595(n)*A144328(n+1))`
-/

namespace A134399.P6649047148296353672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n * A144328 (n + 1)|

end

end A134399.P6649047148296353672

namespace A134399

/-- `abs(A130595(n)*A144328(n+1))` -/
def P6649047148296353672.Spec : Prop :=
  ∀ n, P6649047148296353672.a n = A134399 n

end A134399

/-! ## A134399.P4806826160618031729

`A010054(n)+A103406(n)-A007318(n)`
-/

namespace A134399.P4806826160618031729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + (A103406 n - A007318 n)

end

end A134399.P4806826160618031729

namespace A134399

/-- `A010054(n)+A103406(n)-A007318(n)` -/
def P4806826160618031729.Spec : Prop :=
  ∀ n, P4806826160618031729.a n = A134399 n

end A134399

/-! ## A134399.P14520140131961801820

`A144333(n+1)/A055248(n)*A007318(n)`
-/

namespace A134399.P14520140131961801820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144333 (n + 1) : ℚ) / (A055248 n : ℚ) * (A007318 n : ℚ)

end

end A134399.P14520140131961801820

namespace A134399

/-- `A144333(n+1)/A055248(n)*A007318(n)` -/
def P14520140131961801820.Spec : Prop :=
  ∀ n, P14520140131961801820.a n = (A134399 n : ℚ)

end A134399

/-! ## A134399.P1899614084315069495

`A155865(comp[∑[n+1]])`
-/

namespace A134399.P1899614084315069495
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155865 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A134399.P1899614084315069495

namespace A134399

/-- `A155865(comp[∑[n+1]])` -/
def P1899614084315069495.Spec : Prop :=
  ∀ n, P1899614084315069495.a n = A134399 n

end A134399

/-! ## A134399.P9600252650238249730

`sqrt(A174126(comp[∑[n+1]]))`
-/

namespace A134399.P9600252650238249730
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A174126 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℝ)

end

end A134399.P9600252650238249730

namespace A134399

/-- `sqrt(A174126(comp[∑[n+1]]))` -/
def P9600252650238249730.Spec : Prop :=
  ∀ n, P9600252650238249730.a n = (A134399 n : ℝ)

end A134399

/-! ## A134399.P733434159346737915

`A008279(n)/A165680(n+1)`
-/

namespace A134399.P733434159346737915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008279 n : ℚ) / (A165680 (n + 1) : ℚ)

end

end A134399.P733434159346737915

namespace A134399

/-- `A008279(n)/A165680(n+1)` -/
def P733434159346737915.Spec : Prop :=
  ∀ n, P733434159346737915.a n = (A134399 n : ℚ)

end A134399

/-! ## A134399.P9269276039839922454

`A008279(n)/gcd(A008279(n), A177264(n+1))`
-/

namespace A134399.P9269276039839922454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008279 n : ℚ) / (Int.gcd (A008279 n) (A177264 (n + 1)) : ℚ)

end

end A134399.P9269276039839922454

namespace A134399

/-- `A008279(n)/gcd(A008279(n), A177264(n+1))` -/
def P9269276039839922454.Spec : Prop :=
  ∀ n, P9269276039839922454.a n = (A134399 n : ℚ)

end A134399

/-! ## A134399.P13618312249806653335

`gcd(A244143(n), A395701(n))`
-/

namespace A134399.P13618312249806653335
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A244143 n) (A395701 n)

end

end A134399.P13618312249806653335

namespace A134399

/-- `gcd(A244143(n), A395701(n))` -/
def P13618312249806653335.Spec : Prop :=
  ∀ n, (P13618312249806653335.a n : ℤ) = A134399 n

end A134399

/-! ## A134399.P16267850406520528893

`log2(Δ[A209492(n)])*A007318(n)`
-/

namespace A134399.P16267850406520528893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209492 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (f1 (n + 1) - f1 n : ℝ) * (A007318 n : ℝ)

end

end A134399.P16267850406520528893

namespace A134399

/-- `log2(Δ[A209492(n)])*A007318(n)` -/
def P16267850406520528893.Spec : Prop :=
  ∀ n, P16267850406520528893.a n = (A134399 n : ℝ)

end A134399

/-! ## A134399.P9971773280088182539

`A007318(n)*∏{e}[A059268(n), #]`
-/

namespace A134399.P9971773280088182539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ)

end

end A134399.P9971773280088182539

namespace A134399

/-- `A007318(n)*∏{e}[A059268(n), #]` -/
def P9971773280088182539.Spec : Prop :=
  ∀ n, P9971773280088182539.a n = A134399 n

end A134399

