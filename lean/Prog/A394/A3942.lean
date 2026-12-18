import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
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
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A394200: Expansion of Product_{k>=1} (1 + x^(k*(k+2))) / (1 - x^(k*(k+2))).

The programs for A394200, there is no canonical definition to state claims against.
-/

/-! ## A394200.P1194299635104340352

`and(A096958(A127658(n+1)), A328929(3*n+2))`
-/

namespace A394200.P1194299635104340352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A096958 (A127658 (n + 1)).toNat) (A328929 (3 * n + 2))

end

end A394200.P1194299635104340352

/-! ## A394200.P1206297521510955326

`A350871(A006739(n))`
-/

namespace A394200.P1206297521510955326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350871 (A006739 n).toNat

end

end A394200.P1206297521510955326

/-! ## A394200.P11805920560858182117

`A390256(A392312(n))`
-/

namespace A394200.P11805920560858182117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390256 (A392312 n).toNat

end

end A394200.P11805920560858182117

/-! ## A394200.P9244090701161544136

`A102669(A307050(n+1))`
-/

namespace A394200.P9244090701161544136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102669 (A307050 (n + 1)).toNat

end

end A394200.P9244090701161544136

/-! ## A394200.P2114796820548661201

`A038540(A367222(n)+A326123(n+1))`
-/

namespace A394200.P2114796820548661201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038540 (A367222 n + A326123 (n + 1)).toNat

end

end A394200.P2114796820548661201

/-!
# A394201: Expansion of Product_{k>=1} (1 + x^(k*(k+5)/2)) / (1 - x^(k*(k+5)/2)).

The programs for A394201, there is no canonical definition to state claims against.
-/

/-! ## A394201.P16828612436536692449

`A083912(A357870(n+1)+A357847(n))`
-/

namespace A394201.P16828612436536692449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083912 (A357870 (n + 1) + A357847 n).toNat

end

end A394201.P16828612436536692449

/-! ## A394201.P9660560671260308073

`A394203(A067595(3*n+4))+A359288(A067929(n+2))`
-/

namespace A394201.P9660560671260308073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394203 (A067595 (3 * n + 4)).toNat + A359288 (A067929 (n + 2)).toNat

end

end A394201.P9660560671260308073

/-! ## A394201.P10589117294777882186

`A124767(A391961(n))`
-/

namespace A394201.P10589117294777882186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124767 (A391961 n).toNat

end

end A394201.P10589117294777882186

/-! ## A394201.P13483458855196874731

`A363887(A068360(n+1)+A056450(n))`
-/

namespace A394201.P13483458855196874731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363887 (A068360 (n + 1) + A056450 n).toNat

end

end A394201.P13483458855196874731

/-! ## A394201.P15912972759045265577

`and(A127237(A092927(n+1)), A127238(n))`
-/

namespace A394201.P15912972759045265577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127237 (A092927 (n + 1)).toNat) (A127238 n)

end

end A394201.P15912972759045265577

/-!
# A394202: Expansion of Product_{k>=1} (1 + x^(k*(2*k+1))) / (1 - x^(k*(2*k+1))).

The programs for A394202, there is no canonical definition to state claims against.
-/

/-! ## A394202.P5695192897643041769

`A280456(2*n+1)*A317994(A304686(3*n+1))`
-/

namespace A394202.P5695192897643041769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280456 (2 * n + 1) * A317994 (A304686 (3 * n + 1)).toNat

end

end A394202.P5695192897643041769

/-! ## A394202.P56851110326968228

`A299090(A335573(2*n+5)^A392273(n))`
-/

namespace A394202.P56851110326968228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299090 (SequenceMachineLib.roundAway ((A335573 (2 * n + 5) : ℚ) ^ (A392273 n : ℤ))).toNat

end

end A394202.P56851110326968228

/-! ## A394202.P13123948983603095225

`A000035(A017996(n))*A320011(n+1)`
-/

namespace A394202.P13123948983603095225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A017996 n).toNat * A320011 (n + 1)

end

end A394202.P13123948983603095225

/-! ## A394202.P12142630570837422912

`A354582(A025854(n)*A342095(2*n+1))`
-/

namespace A394202.P12142630570837422912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354582 (A025854 n * A342095 (2 * n + 1)).toNat

end

end A394202.P12142630570837422912

/-! ## A394202.P15696684175605644249

`A359288(A067929(n+2))`
-/

namespace A394202.P15696684175605644249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359288 (A067929 (n + 2)).toNat

end

end A394202.P15696684175605644249

/-!
# A394204: Expansion of Product_{k>=1} (1 + x^(k*(2*k-1))) / (1 - x^(k*(2*k-1))).

The programs for A394204, there is no canonical definition to state claims against.
-/

/-! ## A394204.P7896641312037077256

`A394262(lt[A351031(3*n+2), A001359(n+1)])`
-/

namespace A394204.P7896641312037077256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351031 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394262 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A394204.P7896641312037077256

/-!
# A394205: Expansion of Product_{k>=1} (1 + x^(k*(3*k+1)/2)) / (1 - x^(k*(3*k+1)/2)).

The programs for A394205, there is no canonical definition to state claims against.
-/

/-! ## A394205.P4697866203420388167

`A034444(n+1)%A239676(A027306(n))`
-/

namespace A394205.P4697866203420388167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A034444 (n + 1)) (A239676 (A027306 n).toNat)

end

end A394205.P4697866203420388167

/-! ## A394205.P9121134875776522984

`A318465(n+1)%A073751(A005578(n))`
-/

namespace A394205.P9121134875776522984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A318465 (n + 1)) (A073751 (A005578 n).toNat)

end

end A394205.P9121134875776522984

/-! ## A394205.P2361667334002548839

`A365491(n+1)%A305694(A307683(n+3))`
-/

namespace A394205.P2361667334002548839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365491 (n + 1)) (A305694 (A307683 (n + 3)).toNat)

end

end A394205.P2361667334002548839

/-! ## A394205.P4685272707281170219

`and(A007310(A020342(n+1)), A034444(n+1))`
-/

namespace A394205.P4685272707281170219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007310 (A020342 (n + 1)).toNat) (A034444 (n + 1))

end

end A394205.P4685272707281170219

/-! ## A394205.P11822062996403278803

`and(A007310(A020342(n+1)), A318465(n+1))`
-/

namespace A394205.P11822062996403278803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A007310 (A020342 (n + 1)).toNat) (A318465 (n + 1))

end

end A394205.P11822062996403278803

/-!
# A394209: Number of primes p such that 3^(n-1) <= p < 3^n.

The programs for A394209, there is no canonical definition to state claims against.
-/

/-! ## A394209.P14413814358518916974

`Δ[A000720(A104081(n))]`
-/

namespace A394209.P14413814358518916974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A104081 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394209.P14413814358518916974

/-! ## A394209.P3543311082781288478

`Δ[A000720(Δ[A152011(n)])]`
-/

namespace A394209.P3543311082781288478
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152011 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394209.P3543311082781288478

/-! ## A394209.P10316207370750180908

`Δ[A000720(3^n-A072453(n))]`
-/

namespace A394209.P10316207370750180908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 ((3 ^ n : ℤ) - A072453 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394209.P10316207370750180908

/-! ## A394209.P17124786238843726636

`Δ[A000720(abs(A209229(n)-3^n))]`
-/

namespace A394209.P17124786238843726636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 |A209229 n - (3 ^ n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394209.P17124786238843726636

/-! ## A394209.P7437621728365957156

`Δ[A000720(A129950(n+1)+3^n)]`
-/

namespace A394209.P7437621728365957156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A129950 (n + 1) + (3 ^ n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394209.P7437621728365957156

/-!
# A394212: Difference set of Mian-Chowla sequence in order of appearance.

The programs for A394212, there is no canonical definition to state claims against.
-/

/-! ## A394212.P11679754330482709082

`A394213(n)+a(n-1)` with `a(0)=1`
-/

namespace A394212.P11679754330482709082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A394213 n + a (n - 1)

end

end A394212.P11679754330482709082

/-!
# A394213: First differences of A394212.

The programs for A394213, there is no canonical definition to state claims against.
-/

/-! ## A394213.P8072745604389163014

`Δ[A394212(n+1)]`
-/

namespace A394213.P8072745604389163014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394212 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394213.P8072745604389163014

/-! ## A394213.P10137325913957198931

`A394212(2+n)-A394212(n+1)`
-/

namespace A394213.P10137325913957198931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394212 (2 + n) - A394212 (n + 1)

end

end A394213.P10137325913957198931

/-!
# A394214: Positive elements of A394213.

The programs for A394214, there is no canonical definition to state claims against.
-/

/-! ## A394214.P6266211664734563586

`A025582(n+1)+Δ[A005282(n+2)]`
-/

namespace A394214.P6266211664734563586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005282 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025582 (n + 1) + (f1 (n + 1) - f1 n)

end

end A394214.P6266211664734563586

/-! ## A394214.P9917237002303604335

`A025582(1+n)+Δ[A025582(n+2)]`
-/

namespace A394214.P9917237002303604335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025582 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025582 (1 + n) + (f1 (n + 1) - f1 n)

end

end A394214.P9917237002303604335

/-! ## A394214.P6630977097666407665

`A005282(1+n)+Δ[A284917(n+2)]`
-/

namespace A394214.P6630977097666407665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284917 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005282 (1 + n) + (f1 (n + 1) - f1 n)

end

end A394214.P6630977097666407665

/-! ## A394214.P664852376185075798

`Δ[A284917(n+2)]+A284917(n+1)+n`
-/

namespace A394214.P664852376185075798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284917 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A284917 (n + 1) + (n : ℤ))

end

end A394214.P664852376185075798

/-! ## A394214.P10867651595691706040

`A101274(n+2)+A025582(n+1)`
-/

namespace A394214.P10867651595691706040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101274 (n + 2) + A025582 (n + 1)

end

end A394214.P10867651595691706040

/-! ## A394214.P11002933401073748842

`A025582(n+1)+A004525(A287178(n+3))`
-/

namespace A394214.P11002933401073748842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025582 (n + 1) + A004525 (A287178 (n + 3)).toNat

end

end A394214.P11002933401073748842

/-! ## A394214.P17060338220870548728

`A394213(∑[1+n])`
-/

namespace A394214.P17060338220870548728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394213 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A394214.P17060338220870548728

/-!
# A394215: Irregular triangle read by rows: a(n,k) is the number of graphs on n nodes with genus k, 0 <= k <= A000933(n).

The programs for A394215, there is no canonical definition to state claims against.
-/

/-! ## A394215.P10402020319872054288

`A294224(A024647(n+1))`
-/

namespace A394215.P10402020319872054288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294224 (A024647 (n + 1)).toNat

end

end A394215.P10402020319872054288

/-!
# A394217: Earliest monotonic sequence satisfying a(1)=1 and a(a(n)+a(n-1))=n for n>=1 (with a(k)=0 for k<=0).

The programs for A394217, the canonical program `A394217.P17364854151603139210` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394217 has offset 1).

The definition of A394217 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A394217.P9434376327876605000

`∑[char[comp[A004761(2*n+3)]]]`
-/

namespace A394217.P9434376327876605000
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004761 (2 * n + 3)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394217.P9434376327876605000

namespace A394217

/-- `∑[char[comp[A004761(2*n+3)]]]` -/
def P9434376327876605000.Spec : Prop :=
  ∀ n, (P9434376327876605000.a n : ℤ) = A394217 (n + 1)

end A394217

/-! ## A394217.P17364854151603139210

`n+1-A060973(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A394217

/-- `n+1-A060973(a(n-1))` -/
def P17364854151603139210.Spec : Prop :=
  ∀ n, P17364854151603139210.a n = A394217 (n + 1)

theorem P17364854151603139210.correct : P17364854151603139210.Spec := by
  intro n
  simp only [A394217, Nat.add_sub_cancel]

end A394217

/-! ## A394217.P1959506857769541700

`n+1-floor(A006165(n+1)/2)`
-/

namespace A394217.P1959506857769541700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ⌊(A006165 (n + 1) : ℚ) / 2⌋

end

end A394217.P1959506857769541700

namespace A394217

/-- `n+1-floor(A006165(n+1)/2)` -/
def P1959506857769541700.Spec : Prop :=
  ∀ n, P1959506857769541700.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P11514141323312351267

`floor((A166079(n+2)+n+1)/2)`
-/

namespace A394217.P11514141323312351267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A166079 (n + 2) + (n + 1 : ℤ) : ℚ) / 2⌋

end

end A394217.P11514141323312351267

namespace A394217

/-- `floor((A166079(n+2)+n+1)/2)` -/
def P11514141323312351267.Spec : Prop :=
  ∀ n, P11514141323312351267.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P2426787173446139841

`∑[char[comp[A004761(n+1+n)]]]+1`
-/

namespace A394217.P2426787173446139841
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004761 (n + 1 + n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A394217.P2426787173446139841

namespace A394217

/-- `∑[char[comp[A004761(n+1+n)]]]+1` -/
def P2426787173446139841.Spec : Prop :=
  ∀ n, (P2426787173446139841.a n : ℤ) = A394217 (n + 1)

end A394217

/-! ## A394217.P3657387410882009990

`∑[char[n+1-A190609(n+1)%2]]`
-/

namespace A394217.P3657387410882009990
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - Int.tmod (A190609 (n + 1)) 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394217.P3657387410882009990

namespace A394217

/-- `∑[char[n+1-A190609(n+1)%2]]` -/
def P3657387410882009990.Spec : Prop :=
  ∀ n, (P3657387410882009990.a n : ℤ) = A394217 (n + 1)

end A394217

/-! ## A394217.P13953409248747140083

`A275202(n+1)-A032766(A006165(n+1))`
-/

namespace A394217.P13953409248747140083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275202 (n + 1) - A032766 (A006165 (n + 1)).toNat

end

end A394217.P13953409248747140083

namespace A394217

/-- `A275202(n+1)-A032766(A006165(n+1))` -/
def P13953409248747140083.Spec : Prop :=
  ∀ n, P13953409248747140083.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P3993436603459018687

`A263997(A080645(n+1))`
-/

namespace A394217.P3993436603459018687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263997 (A080645 (n + 1)).toNat

end

end A394217.P3993436603459018687

namespace A394217

/-- `A263997(A080645(n+1))` -/
def P3993436603459018687.Spec : Prop :=
  ∀ n, P3993436603459018687.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P8859784443526386343

`A110654(A166079(n+2)+n)`
-/

namespace A394217.P8859784443526386343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A166079 (n + 2) + (n : ℤ)).toNat

end

end A394217.P8859784443526386343

namespace A394217

/-- `A110654(A166079(n+2)+n)` -/
def P8859784443526386343.Spec : Prop :=
  ∀ n, P8859784443526386343.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P10902926564312107724

`A004526(A016777(n+1)-A275202(n+1))`
-/

namespace A394217.P10902926564312107724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A016777 (n + 1) - A275202 (n + 1)).toNat

end

end A394217.P10902926564312107724

namespace A394217

/-- `A004526(A016777(n+1)-A275202(n+1))` -/
def P10902926564312107724.Spec : Prop :=
  ∀ n, P10902926564312107724.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P14244162339334032924

`ceil((A007378(2*n+3)-2)/4)`
-/

namespace A394217.P14244162339334032924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007378 (2 * n + 3) - 2 : ℚ) / 4⌉

end

end A394217.P14244162339334032924

namespace A394217

/-- `ceil((A007378(2*n+3)-2)/4)` -/
def P14244162339334032924.Spec : Prop :=
  ∀ n, P14244162339334032924.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P15262355540157923854

`A060973(n+1)+A006165(A246552(2*(n+1)))`
-/

namespace A394217.P15262355540157923854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060973 (n + 1) + A006165 (A246552 (2 * (n + 1))).toNat

end

end A394217.P15262355540157923854

namespace A394217

/-- `A060973(n+1)+A006165(A246552(2*(n+1)))` -/
def P15262355540157923854.Spec : Prop :=
  ∀ n, P15262355540157923854.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P16663569606153665536

`A065033(lt[2, A342242(2*n)])`
-/

namespace A394217.P16663569606153665536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A394217.P16663569606153665536

namespace A394217

/-- `A065033(lt[2, A342242(2*n)])` -/
def P16663569606153665536.Spec : Prop :=
  ∀ n, P16663569606153665536.a n = A394217 (n + 1)

end A394217

/-! ## A394217.P7366695735436400136

`A008615(A079000(3*n+2))`
-/

namespace A394217.P7366695735436400136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (A079000 (3 * n + 2)).toNat

end

end A394217.P7366695735436400136

namespace A394217

/-- `A008615(A079000(3*n+2))` -/
def P7366695735436400136.Spec : Prop :=
  ∀ n, P7366695735436400136.a n = A394217 (n + 1)

end A394217

/-!
# A394218: Earliest monotonic sequence satisfying a(1)=1 and a(a(n)+a(n-1)+a(n-2)) = n for n>=1 (with a(k)=0 for k<=0).

The programs for A394218, there is no canonical definition to state claims against.
-/

/-! ## A394218.P5675185501114574985

`∑[A008966(∑[A231891(n)])]`
-/

namespace A394218.P5675185501114574985
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231891 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394218.P5675185501114574985

/-! ## A394218.P553048089964757330

`∑[A033778(A181295(n)²)]`
-/

namespace A394218.P553048089964757330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033778 (A181295 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394218.P553048089964757330

/-! ## A394218.P5893461553177551920

`∑[char[A133314(n)-A214810(n+3)]]`
-/

namespace A394218.P5893461553177551920
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133314 n - A214810 (n + 3)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394218.P5893461553177551920

/-! ## A394218.P3675782538969653888

`∑[A322829(A379736(2*n))²]`
-/

namespace A394218.P3675782538969653888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322829 (A379736 (2 * n)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394218.P3675782538969653888

/-! ## A394218.P14976933435319874165

`∑[A135136(Δ[A248478(n+2)²+n])]`
-/

namespace A394218.P14976933435319874165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248478 (n + 2) ^ 2 + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135136 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394218.P14976933435319874165

/-!
# A394219: Earliest monotonic sequence satisfying a(1)=1 and a(a(n)+a(n-1)+a(n-2)+a(n-3)) = n for n>=1 (with a(k)=0 for k<=0).

The programs for A394219, there is no canonical definition to state claims against.
-/

/-! ## A394219.P7824916046385994343

`A000523(A222048(n)+A152206(n+3))`
-/

namespace A394219.P7824916046385994343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A222048 n + A152206 (n + 3)).toNat

end

end A394219.P7824916046385994343

/-! ## A394219.P17847415610050521746

`∑[A000035(∑[A091239(n+1)])]`
-/

namespace A394219.P17847415610050521746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091239 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394219.P17847415610050521746

/-! ## A394219.P11813617165191839081

`A110656(A360556(3*(n+1))+A010060(n))`
-/

namespace A394219.P11813617165191839081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110656 (A360556 (3 * (n + 1)) + A010060 n).toNat

end

end A394219.P11813617165191839081

/-! ## A394219.P10881090223438733611

`A276798(lt[A000203(n+1), A352873(n+1)])`
-/

namespace A394219.P10881090223438733611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352873 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276798 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A394219.P10881090223438733611

/-! ## A394219.P173176903204235077

`A108229(A001462(A332576(2*n)))`
-/

namespace A394219.P173176903204235077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108229 (A001462 (A332576 (2 * n)).toNat).toNat

end

end A394219.P173176903204235077

/-!
# A394221: a(n) is the maximum size of a set family F on {1, 2, ..., n} such that for any pair of distinct sets S, T in F, there exists s in S and t in T such that |s - t| = 1.

The programs for A394221, there is no canonical definition to state claims against.
-/

/-! ## A394221.P3361287520287613699

`row(A150134(n+1))`
-/

namespace A394221.P3361287520287613699
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A150134 (n + 1)).toNat

end

end A394221.P3361287520287613699

/-! ## A394221.P14085242353794785912

`row(A348351(n+2))`
-/

namespace A394221.P14085242353794785912
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A348351 (n + 2)).toNat

end

end A394221.P14085242353794785912

/-! ## A394221.P7769215445198381650

`round(sqrt(A350473(n+1)))`
-/

namespace A394221.P7769215445198381650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A350473 (n + 1) : ℝ))

end

end A394221.P7769215445198381650

/-!
# A394222: a(n) = n * gcd(5, n).

The programs for A394222, the canonical program `A394222.P9982478139255054001` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394222 has offset 1).

The definition of A394222 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*gcd(5, n+1)` (program `A394222.P9982478139255054001`, by `A394222.P9982478139255054001.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A394222.P9982478139255054001

`(n+1)*gcd(5, n+1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394222

/-- `(n+1)*gcd(5, n+1)` -/
def P9982478139255054001.Spec : Prop :=
  ∀ n, (P9982478139255054001.a n : ℤ) = A394222 (n + 1)

theorem P9982478139255054001.correct : P9982478139255054001.Spec := by
  intro n
  simp only [A394222, Nat.add_sub_cancel]

end A394222

/-! ## A394222.P14277409261161987368

`(n+1)*A109009(n+1)`
-/

namespace A394222.P14277409261161987368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A109009 (n + 1)

end

end A394222.P14277409261161987368

namespace A394222

/-- `(n+1)*A109009(n+1)` -/
def P14277409261161987368.Spec : Prop :=
  ∀ n, P14277409261161987368.a n = A394222 (n + 1)

end A394222

/-! ## A394222.P7720867570851442438

`fo[lcm(5, n)/5-1]`
-/

namespace A394222.P7720867570851442438
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 5 n : ℚ) / 5 - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℚ)) 0

end

end A394222.P7720867570851442438

namespace A394222

/-- `fo[lcm(5, n)/5-1]` -/
def P7720867570851442438.Spec : Prop :=
  ∀ n, (P7720867570851442438.a n : ℤ) = A394222 (n + 1)

end A394222

/-! ## A394222.P17213844713941885168

`gcd(n^5+1, (n+1)²)`
-/

namespace A394222.P17213844713941885168
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n ^ 5 + 1) ((n + 1) ^ 2)

end

end A394222.P17213844713941885168

namespace A394222

/-- `gcd(n^5+1, (n+1)²)` -/
def P17213844713941885168.Spec : Prop :=
  ∀ n, (P17213844713941885168.a n : ℤ) = A394222 (n + 1)

end A394222

/-! ## A394222.P653019142502646537

`(n+1)²/A060791(n+1)`
-/

namespace A394222.P653019142502646537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A060791 (n + 1) : ℚ)

end

end A394222.P653019142502646537

namespace A394222

/-- `(n+1)²/A060791(n+1)` -/
def P653019142502646537.Spec : Prop :=
  ∀ n, P653019142502646537.a n = (A394222 (n + 1) : ℚ)

end A394222

/-! ## A394222.P9515599082025309685

`(n+1)*(2-A291568(n+1))`
-/

namespace A394222.P9515599082025309685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (2 - A291568 (n + 1))

end

end A394222.P9515599082025309685

namespace A394222

/-- `(n+1)*(2-A291568(n+1))` -/
def P9515599082025309685.Spec : Prop :=
  ∀ n, P9515599082025309685.a n = A394222 (n + 1)

end A394222

/-! ## A394222.P2654560288797455236

`(n+1)*A355582(A170825(n+1))`
-/

namespace A394222.P2654560288797455236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A355582 (A170825 (n + 1)).toNat

end

end A394222.P2654560288797455236

namespace A394222

/-- `(n+1)*A355582(A170825(n+1))` -/
def P2654560288797455236.Spec : Prop :=
  ∀ n, P2654560288797455236.a n = A394222 (n + 1)

end A394222

/-! ## A394222.P4534422149027238723

`fo[A060791(n+1)-1]+1`
-/

namespace A394222.P4534422149027238723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060791 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A394222.P4534422149027238723

namespace A394222

/-- `fo[A060791(n+1)-1]+1` -/
def P4534422149027238723.Spec : Prop :=
  ∀ n, (P4534422149027238723.a n : ℤ) = A394222 (n + 1)

end A394222

/-! ## A394222.P2736894035769943384

`(n+1)*A089086(2*(n+1))`
-/

namespace A394222.P2736894035769943384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A089086 (2 * (n + 1))

end

end A394222.P2736894035769943384

namespace A394222

/-- `(n+1)*A089086(2*(n+1))` -/
def P2736894035769943384.Spec : Prop :=
  ∀ n, P2736894035769943384.a n = A394222 (n + 1)

end A394222

/-! ## A394222.P1717971994226565319

`A051724(A385557(n+1))`
-/

namespace A394222.P1717971994226565319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051724 (A385557 (n + 1)).toNat

end

end A394222.P1717971994226565319

namespace A394222

/-- `A051724(A385557(n+1))` -/
def P1717971994226565319.Spec : Prop :=
  ∀ n, P1717971994226565319.a n = A394222 (n + 1)

end A394222

/-!
# A394223: a(n) = n * gcd(7, n).

The programs for A394223, the canonical program `A394223.P6208972729423307326` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394223 has offset 1).

The definition of A394223 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*gcd(7, n+1)` (program `A394223.P6208972729423307326`, by `A394223.P6208972729423307326.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A394223.P6208972729423307326

`(n+1)*gcd(7, n+1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394223

/-- `(n+1)*gcd(7, n+1)` -/
def P6208972729423307326.Spec : Prop :=
  ∀ n, (P6208972729423307326.a n : ℤ) = A394223 (n + 1)

theorem P6208972729423307326.correct : P6208972729423307326.Spec := by
  intro n
  simp only [A394223, Nat.add_sub_cancel]

end A394223

/-! ## A394223.P17035833959299900754

`(n+1)*A109010(n+1)`
-/

namespace A394223.P17035833959299900754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A109010 (n + 1)

end

end A394223.P17035833959299900754

namespace A394223

/-- `(n+1)*A109010(n+1)` -/
def P17035833959299900754.Spec : Prop :=
  ∀ n, P17035833959299900754.a n = A394223 (n + 1)

end A394223

/-! ## A394223.P13068176388419688302

`8*(n+1)-lcm(7, n+1)`
-/

namespace A394223.P13068176388419688302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * (n + 1) : ℤ) - (Nat.lcm 7 (n + 1) : ℤ)

end

end A394223.P13068176388419688302

namespace A394223

/-- `8*(n+1)-lcm(7, n+1)` -/
def P13068176388419688302.Spec : Prop :=
  ∀ n, P13068176388419688302.a n = A394223 (n + 1)

end A394223

/-! ## A394223.P8892301370560676841

`gcd(n²²²+n, (n+1)²)`
-/

namespace A394223.P8892301370560676841
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (((n ^ 2) ^ 2) ^ 2 + n) ((n + 1) ^ 2)

end

end A394223.P8892301370560676841

namespace A394223

/-- `gcd(n²²²+n, (n+1)²)` -/
def P8892301370560676841.Spec : Prop :=
  ∀ n, (P8892301370560676841.a n : ℤ) = A394223 (n + 1)

end A394223

/-! ## A394223.P15718719715594193098

`(n+1)²/A106608(n+1)`
-/

namespace A394223.P15718719715594193098
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A106608 (n + 1) : ℚ)

end

end A394223.P15718719715594193098

namespace A394223

/-- `(n+1)²/A106608(n+1)` -/
def P15718719715594193098.Spec : Prop :=
  ∀ n, P15718719715594193098.a n = (A394223 (n + 1) : ℚ)

end A394223

/-! ## A394223.P7749015578213223976

`(n+1)*(2-A291578(n+1))`
-/

namespace A394223.P7749015578213223976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (2 - A291578 (n + 1))

end

end A394223.P7749015578213223976

namespace A394223

/-- `(n+1)*(2-A291578(n+1))` -/
def P7749015578213223976.Spec : Prop :=
  ∀ n, P7749015578213223976.a n = A394223 (n + 1)

end A394223

/-! ## A394223.P17433955907305372704

`(n+1)*A089129(2*(n+1))`
-/

namespace A394223.P17433955907305372704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A089129 (2 * (n + 1))

end

end A394223.P17433955907305372704

namespace A394223

/-- `(n+1)*A089129(2*(n+1))` -/
def P17433955907305372704.Spec : Prop :=
  ∀ n, P17433955907305372704.a n = A394223 (n + 1)

end A394223

/-! ## A394223.P14891605320714483498

`fo[A106608(n)-1]`
-/

namespace A394223.P14891605320714483498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106608 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A394223.P14891605320714483498

namespace A394223

/-- `fo[A106608(n)-1]` -/
def P14891605320714483498.Spec : Prop :=
  ∀ n, (P14891605320714483498.a n : ℤ) = A394223 (n + 1)

end A394223

/-!
# A394224: Achilles numbers with more than 2 distinct prime factors, whose prime power factor exponents are pairwise coprime.

The programs for A394224, there is no canonical definition to state claims against.
-/

/-! ## A394224.P8649060981307443693

`∩[A378769(n+1), A393999(n+1)]`
-/

namespace A394224.P8649060981307443693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378769 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393999 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A394224.P8649060981307443693

/-! ## A394224.P12640059394529351480

`∩[A393999(n+1), A394050(n+1)]`
-/

namespace A394224.P12640059394529351480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A394224.P12640059394529351480

/-! ## A394224.P10771405454692685486

`∩[A393708(n+1), A393999(n+1)]`
-/

namespace A394224.P10771405454692685486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393999 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A394224.P10771405454692685486

/-! ## A394224.P1484472667733854922

`∩[A393999(n+1), A395197(n+1)]`
-/

namespace A394224.P1484472667733854922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395197 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A394224.P1484472667733854922

/-! ## A394224.P12719710241178839095

`∩[A390950(n+1), A393999(n+1)]`
-/

namespace A394224.P12719710241178839095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390950 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393999 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A394224.P12719710241178839095

/-!
# A394225: a(n) is the number of new, distinct point-like intersections created after the n-th step of the process described at A394915.

The programs for A394225, there is no canonical definition to state claims against.
-/

/-! ## A394225.P1271240943246290469

`Δ[A394915(log2(A011782(n))+1)]`
-/

namespace A394225.P1271240943246290469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394915 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ) + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394225.P1271240943246290469

/-!
# A394227: Positive integers whose decimal digits are 2, 3, or 6, and that are divisible by the product of their digits.

The programs for A394227, there is no canonical definition to state claims against.
-/

/-! ## A394227.P8287131245889526768

`A003991(A380475(n)+A070871(n+1))`
-/

namespace A394227.P8287131245889526768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (A380475 n + A070871 (n + 1)).toNat

end

end A394227.P8287131245889526768

/-!
# A394231: Expansion of 1 / sqrt(1 - 10*x + 17*x^2).

The programs for A394231, the canonical program `A394231.P1695926774520394941` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394231 has offset 0).

The definition of A394231 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394231.P6807906642911136305

`∑{#}[floor(n/2), C(n, 2*#)*C(2*#, #)*2^#*5^(n-2*#)]`
-/

namespace A394231.P6807906642911136305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) * Nat.choose (2 * k) k * 2 ^ k : ℚ) * (5 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A394231.P6807906642911136305

namespace A394231

/-- `∑{#}[floor(n/2), C(n, 2*#)*C(2*#, #)*2^#*5^(n-2*#)]` -/
def P6807906642911136305.Spec : Prop :=
  ∀ n, P6807906642911136305.a n = (A394231 n : ℚ)

end A394231

/-! ## A394231.P1695926774520394941

`(5*(2*n-1)*a(n-1)-17*(n-1)*a(n-2))/n` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394231

/-- `(5*(2*n-1)*a(n-1)-17*(n-1)*a(n-2))/n` -/
def P1695926774520394941.Spec : Prop :=
  ∀ n, P1695926774520394941.a n = (A394231 n : ℚ)

end A394231

/-! ## A394231.P5504974058805451196

`∑{#}[n, C(n, #)*A080609(#)]`
-/

namespace A394231.P5504974058805451196
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A080609 k

end

end A394231.P5504974058805451196

namespace A394231

/-- `∑{#}[n, C(n, #)*A080609(#)]` -/
def P5504974058805451196.Spec : Prop :=
  ∀ n, P5504974058805451196.a n = A394231 n

end A394231

/-!
# A394232: Expansion of 1 / sqrt(1 - 12*x + 28*x^2).

The programs for A394232, the canonical program `A394232.P9178413718657827253` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394232 has offset 0).

The definition of A394232 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394232.P15795176919820143084

`∑{#}[floor(n/2), C(n, 2*#)*C(2*#, #)*2^(n-#)*3^(n-2*#)]`
-/

namespace A394232.P15795176919820143084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) * Nat.choose (2 * k) k : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (3 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A394232.P15795176919820143084

namespace A394232

/-- `∑{#}[floor(n/2), C(n, 2*#)*C(2*#, #)*2^(n-#)*3^(n-2*#)]` -/
def P15795176919820143084.Spec : Prop :=
  ∀ n, P15795176919820143084.a n = (A394232 n : ℚ)

end A394232

/-! ## A394232.P9178413718657827253

`(6*(2*n-1)*a(n-1)-28*(n-1)*a(n-2))/n` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394232

/-- `(6*(2*n-1)*a(n-1)-28*(n-1)*a(n-2))/n` -/
def P9178413718657827253.Spec : Prop :=
  ∀ n, P9178413718657827253.a n = (A394232 n : ℚ)

end A394232

/-!
# A394233: Expansion of 1 / sqrt(1 - 14*x + 41*x^2).

The programs for A394233, the canonical program `A394233.P1193346871535408783` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394233 has offset 0).

The definition of A394233 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394233.P17244821896902702105

`∑{#}[floor(n/2), C(n, 2*#)*C(2*#, #)*2^#*7^(n-2*#)]`
-/

namespace A394233.P17244821896902702105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) * Nat.choose (2 * k) k * 2 ^ k : ℚ) * (7 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ)

end

end A394233.P17244821896902702105

namespace A394233

/-- `∑{#}[floor(n/2), C(n, 2*#)*C(2*#, #)*2^#*7^(n-2*#)]` -/
def P17244821896902702105.Spec : Prop :=
  ∀ n, P17244821896902702105.a n = (A394233 n : ℚ)

end A394233

/-! ## A394233.P1193346871535408783

`(7*(2*n-1)*a(n-1)-41*(n-1)*a(n-2))/n` with `a(0)=1, a(1)=7`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394233

/-- `(7*(2*n-1)*a(n-1)-41*(n-1)*a(n-2))/n` -/
def P1193346871535408783.Spec : Prop :=
  ∀ n, P1193346871535408783.a n = (A394233 n : ℚ)

end A394233

/-!
# A394235: Triangle read by rows: T(n,k) is the number of equivalence classes of trees with n nodes whose labels cover [k], under the adjacency monomial E.

The programs for A394235, there is no canonical definition to state claims against.
-/

/-! ## A394235.P12919921762203633240

`A117707(or(A352067(n+1), A368486(n)))`
-/

namespace A394235.P12919921762203633240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (Int.lor (A352067 (n + 1)) (A368486 n)).toNat

end

end A394235.P12919921762203633240

/-! ## A394235.P16018397056462722412

`A256103(3*n+1)%A282443(A029635(n))`
-/

namespace A394235.P16018397056462722412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A256103 (3 * n + 1)) (A282443 (A029635 n).toNat)

end

end A394235.P16018397056462722412

/-! ## A394235.P11397978303438626747

`A153246(A022776(n+1))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A394235.P11397978303438626747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A153246 (A022776 (n + 1)).toNat * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A394235.P11397978303438626747

/-! ## A394235.P16286182365271769263

`∑{d}[A354794(n), A028242(A354794(#))]`
-/

namespace A394235.P16286182365271769263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A028242 (A354794 d).toNat

end

end A394235.P16286182365271769263

/-! ## A394235.P391783853649423558

`A341520(A264428(n)%A063769(n+1))`
-/

namespace A394235.P391783853649423558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341520 (Int.tmod (A264428 n) (A063769 (n + 1))).toNat

end

end A394235.P391783853649423558

/-!
# A394236: Number of circular parking functions of length n avoiding the pattern 123.

The programs for A394236, there is no canonical definition to state claims against.
-/

/-! ## A394236.P3543450350536571954

`A023190(A363109(n))`
-/

namespace A394236.P3543450350536571954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023190 (A363109 n).toNat

end

end A394236.P3543450350536571954

/-! ## A394236.P12834509418901163648

`∑[A287732(A067336(n+1)+1)]`
-/

namespace A394236.P12834509418901163648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287732 (A067336 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394236.P12834509418901163648

/-!
# A394237: Number of circular parking functions of length n avoiding the pattern 122.

The programs for A394237, there is no canonical definition to state claims against.
-/

/-! ## A394237.P5084906366384223807

`ceil(A000262(n)/A028310(n))`
-/

namespace A394237.P5084906366384223807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000262 n : ℚ) / (A028310 n : ℚ)⌉

end

end A394237.P5084906366384223807

/-! ## A394237.P11570032965534888620

`ceil(A000262(n)/A233583(n+1))`
-/

namespace A394237.P11570032965534888620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000262 n : ℚ) / (A233583 (n + 1) : ℚ)⌉

end

end A394237.P11570032965534888620

/-! ## A394237.P17561812943374654409

`ceil(A000262(n)/(A329679(3*n)+n))`
-/

namespace A394237.P17561812943374654409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000262 n : ℚ) / (A329679 (3 * n) + (n : ℤ) : ℚ)⌉

end

end A394237.P17561812943374654409

/-! ## A394237.P15852407905336753001

`A350267(A346698(ceil(2^(2*n-1))))+1`
-/

namespace A394237.P15852407905336753001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350267 (A346698 ⌈(2 : ℚ) ^ ((2 * n : ℤ) - 1 : ℤ)⌉.toNat).toNat + 1

end

end A394237.P15852407905336753001

/-!
# A394238: Number of circular parking functions of length n avoiding the pattern 111.

The programs for A394238, there is no canonical definition to state claims against.
-/

/-! ## A394238.P8068407508911151424

`A365591(a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A394238.P8068407508911151424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A365591 (a (n - 1)).toNat

end

end A394238.P8068407508911151424

/-!
# A394239: Expansion of e.g.f. exp(-LambertW(LambertW(-LambertW(x)))).

The programs for A394239, there is no canonical definition to state claims against.
-/

/-! ## A394239.P10612757144733996511

`A260432(n!²)`
-/

namespace A394239.P10612757144733996511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260432 (Nat.factorial n ^ 2)

end

end A394239.P10612757144733996511

/-!
# A394240: Number of regions formed by extending the faces of a regular n-gonal pyramid.

The programs for A394240, the canonical program `A394240.P15634924062511509081` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394240 has offset 3).

The definition of A394240 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A394240.P15634924062511509081

`A241199(n+1)+A194073(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A394240

/-- `A241199(n+1)+A194073(n+1)` -/
def P15634924062511509081.Spec : Prop :=
  ∀ n, P15634924062511509081.a n = A394240 (n + 3)

theorem P15634924062511509081.correct : P15634924062511509081.Spec := by
  intro n
  simp only [A394240, Nat.add_sub_cancel]

end A394240

/-! ## A394240.P9598870769258897509

`(n+3)*A001651(n+3)+3`
-/

namespace A394240.P9598870769258897509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * A001651 (n + 3) + 3

end

end A394240.P9598870769258897509

namespace A394240

/-- `(n+3)*A001651(n+3)+3` -/
def P9598870769258897509.Spec : Prop :=
  ∀ n, P9598870769258897509.a n = A394240 (n + 3)

end A394240

/-! ## A394240.P6145637588793794501

`((n+3)*A047235(n+3)+6)/2`
-/

namespace A394240.P6145637588793794501
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℤ) * A047235 (n + 3) + 6 : ℚ) / 2

end

end A394240.P6145637588793794501

namespace A394240

/-- `((n+3)*A047235(n+3)+6)/2` -/
def P6145637588793794501.Spec : Prop :=
  ∀ n, P6145637588793794501.a n = (A394240 (n + 3) : ℚ)

end A394240

/-! ## A394240.P15797242954305791349

`A191967(3+n)+3`
-/

namespace A394240.P15797242954305791349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191967 (3 + n) + 3

end

end A394240.P15797242954305791349

namespace A394240

/-- `A191967(3+n)+3` -/
def P15797242954305791349.Spec : Prop :=
  ∀ n, P15797242954305791349.a n = A394240 (n + 3)

end A394240

/-! ## A394240.P5754978983163593386

`A045943(n+3)-(A080512(n+3)+n)`
-/

namespace A394240.P5754978983163593386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 (n + 3) - (A080512 (n + 3) + (n : ℤ))

end

end A394240.P5754978983163593386

namespace A394240

/-- `A045943(n+3)-(A080512(n+3)+n)` -/
def P5754978983163593386.Spec : Prop :=
  ∀ n, P5754978983163593386.a n = A394240 (n + 3)

end A394240

/-! ## A394240.P5709168368601830550

`A008619(3*(n+2))*(n+3)+3`
-/

namespace A394240.P5709168368601830550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (3 * (n + 2)) * (n + 3 : ℤ) + 3

end

end A394240.P5709168368601830550

namespace A394240

/-- `A008619(3*(n+2))*(n+3)+3` -/
def P5709168368601830550.Spec : Prop :=
  ∀ n, P5709168368601830550.a n = A394240 (n + 3)

end A394240

/-!
# A394241: Minimal value of Sum_{i=1..n-1} p(i)*p(i+1), as p ranges over all permutations of odd numbers {1,3,...,2*n-1}.

The programs for A394241, the canonical program `A394241.P2425524818343299478` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394241 has offset 0).

The definition of A394241 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394241.P2425524818343299478

`ogf((3x^2-x^3+7x^4-3x^5+2x^6)/(1-3x+2x^2+2x^3-3x^4+x^5))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394241

/-- `ogf((3x^2-x^3+7x^4-3x^5+2x^6)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P2425524818343299478.Spec : Prop :=
  ∀ n, P2425524818343299478.a n = A394241 n

theorem P2425524818343299478.correct : P2425524818343299478.Spec := by
  intro n
  simp only [A394241]

end A394241

/-! ## A394241.P15706851659207816597

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=0, a(1)=0, a(2)=3, a(3)=8, a(4)=25, a(5)=50, a(6)=95`
-/

namespace A394241.P15706851659207816597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 3, 8, 25, 50, 95] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A394241.P15706851659207816597

namespace A394241

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P15706851659207816597.Spec : Prop :=
  ∀ n, P15706851659207816597.a n = A394241 n

/-- Found by the tactic `generating_function`. -/
theorem P15706851659207816597.correct : P15706851659207816597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394241, Nat.add_sub_cancel, A394241.P15706851659207816597.a, A394241.P2425524818343299478.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A394241

/-!
# A394245: a(n) = a(n-1) + a(n-3) + a(n-4), a(0) = 1, a(1) = 10, a(2) = 100, a(3) = 110.

The programs for A394245, the canonical program `A394245.P1804355167414229738` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394245 has offset 0).

The definition of A394245 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A394245.P1804355167414229738`, by `A394245.P1804355167414229738.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A394245.P1079957980391888363

`ogf((1+9x+90x^2+9x^3)/(1-x-x^3-x^4))`
-/

namespace A394245.P1079957980391888363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 9, 90, 9] [1, -1, 0, -1, -1] n

end

end A394245.P1079957980391888363

namespace A394245

/-- `ogf((1+9x+90x^2+9x^3)/(1-x-x^3-x^4))` -/
def P1079957980391888363.Spec : Prop :=
  ∀ n, P1079957980391888363.a n = A394245 n

/-- Found by the tactic `generating_function`. -/
theorem P1079957980391888363.correct : P1079957980391888363.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394245, Nat.add_sub_cancel, A394245.P1079957980391888363.a, A394245.P1804355167414229738.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A394245

/-! ## A394245.P1804355167414229738

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=10, a(2)=100, a(3)=110`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394245

/-- `a(n-1)+a(n-3)+a(n-4)` -/
def P1804355167414229738.Spec : Prop :=
  ∀ n, (P1804355167414229738.a n : ℤ) = A394245 n

theorem P1804355167414229738.correct : P1804355167414229738.Spec := by
  intro n
  simp only [A394245]

end A394245

/-!
# A394246: Upper (1/3,2/3) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

The programs for A394246, the canonical program `A394246.P12266151491075365849` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394246 has offset 0).

The definition of A394246 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394246.P12266151491075365849

`ogf((x+x^3+x^4+2x^5+x^8)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394246

/-- `ogf((x+x^3+x^4+2x^5+x^8)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))` -/
def P12266151491075365849.Spec : Prop :=
  ∀ n, P12266151491075365849.a n = A394246 n

theorem P12266151491075365849.correct : P12266151491075365849.Spec := by
  intro n
  simp only [A394246]

end A394246

/-! ## A394246.P2927189990557948102

`floor(((floor((n+1)/2)+n)²+8)/9)`
-/

namespace A394246.P2927189990557948102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((⌊(n + 1 : ℚ) / 2⌋ + (n : ℤ)) ^ 2 + 8 : ℚ) / 9⌋

end

end A394246.P2927189990557948102

namespace A394246

/-- `floor(((floor((n+1)/2)+n)²+8)/9)` -/
def P2927189990557948102.Spec : Prop :=
  ∀ n, P2927189990557948102.a n = A394246 n

end A394246

/-! ## A394246.P12221301581339972486

`ceil(A397107(n)/3)`
-/

namespace A394246.P12221301581339972486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A397107 n : ℚ) / 3⌉

end

end A394246.P12221301581339972486

namespace A394246

/-- `ceil(A397107(n)/3)` -/
def P12221301581339972486.Spec : Prop :=
  ∀ n, P12221301581339972486.a n = A394246 n

end A394246

/-! ## A394246.P7939454251174065285

`A000982(n)-A396834(n)`
-/

namespace A394246.P7939454251174065285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000982 n - A396834 n

end

end A394246.P7939454251174065285

namespace A394246

/-- `A000982(n)-A396834(n)` -/
def P7939454251174065285.Spec : Prop :=
  ∀ n, P7939454251174065285.a n = A394246 n

end A394246

/-! ## A394246.P9285044886099592931

`A260708(n)-A198442(n+1)`
-/

namespace A394246.P9285044886099592931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260708 n - A198442 (n + 1)

end

end A394246.P9285044886099592931

namespace A394246

/-- `A260708(n)-A198442(n+1)` -/
def P9285044886099592931.Spec : Prop :=
  ∀ n, P9285044886099592931.a n = A394246 n

end A394246

/-! ## A394246.P14097562348745141027

`A008794(n+1)+A008794(n)-A396834(n)`
-/

namespace A394246.P14097562348745141027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008794 (n + 1) + (A008794 n - A396834 n)

end

end A394246.P14097562348745141027

namespace A394246

/-- `A008794(n+1)+A008794(n)-A396834(n)` -/
def P14097562348745141027.Spec : Prop :=
  ∀ n, P14097562348745141027.a n = A394246 n

end A394246

/-! ## A394246.P18182118845916732146

`A036407(A007494(n))`
-/

namespace A394246.P18182118845916732146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036407 (A007494 n).toNat

end

end A394246.P18182118845916732146

namespace A394246

/-- `A036407(A007494(n))` -/
def P18182118845916732146.Spec : Prop :=
  ∀ n, P18182118845916732146.a n = A394246 n

end A394246

/-! ## A394246.P10068454843111454338

`ceil((A110654(3*n)/3)²)`
-/

namespace A394246.P10068454843111454338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A110654 (3 * n) : ℚ) / 3) ^ 2⌉

end

end A394246.P10068454843111454338

namespace A394246

/-- `ceil((A110654(3*n)/3)²)` -/
def P10068454843111454338.Spec : Prop :=
  ∀ n, P10068454843111454338.a n = A394246 n

end A394246

/-! ## A394246.P5320675915040330777

`ceil(A008794(3*n+1)/9)`
-/

namespace A394246.P5320675915040330777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A008794 (3 * n + 1) : ℚ) / 9⌉

end

end A394246.P5320675915040330777

namespace A394246

/-- `ceil(A008794(3*n+1)/9)` -/
def P5320675915040330777.Spec : Prop :=
  ∀ n, P5320675915040330777.a n = A394246 n

end A394246

/-!
# A394247: Maximum number of parts i with multiplicity i possible in a partition of n.

The programs for A394247, the canonical program `A394247.P15100105498780897883` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394247 has offset 0).

The definition of A394247 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A328806, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A394247.P15100105498780897883

`A328806(n)-1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A394247

/-- `A328806(n)-1` -/
def P15100105498780897883.Spec : Prop :=
  ∀ n, P15100105498780897883.a n = A394247 n

theorem P15100105498780897883.correct : P15100105498780897883.Spec := by
  intro n
  simp only [A394247]

end A394247

/-! ## A394247.P5006500783609269095

`A213088(A328806(n)²)`
-/

namespace A394247.P5006500783609269095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213088 (A328806 n ^ 2).toNat

end

end A394247.P5006500783609269095

namespace A394247

/-- `A213088(A328806(n)²)` -/
def P5006500783609269095.Spec : Prop :=
  ∀ n, P5006500783609269095.a n = A394247 n

end A394247

/-! ## A394247.P15607615631193537851

`(A328806(A028310(n))+n)%(n+1)`
-/

namespace A394247.P15607615631193537851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A328806 (A028310 n).toNat + (n : ℤ)) (n + 1 : ℤ)

end

end A394247.P15607615631193537851

namespace A394247

/-- `(A328806(A028310(n))+n)%(n+1)` -/
def P15607615631193537851.Spec : Prop :=
  ∀ n, P15607615631193537851.a n = A394247 n

end A394247

/-! ## A394247.P9198950091307553125

`A200748(n)%A328806(n)`
-/

namespace A394247.P9198950091307553125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200748 n) (A328806 n)

end

end A394247.P9198950091307553125

namespace A394247

/-- `A200748(n)%A328806(n)` -/
def P9198950091307553125.Spec : Prop :=
  ∀ n, P9198950091307553125.a n = A394247 n

end A394247

/-! ## A394247.P10537175638484557534

`A058197(1+n)%A328806(n)`
-/

namespace A394247.P10537175638484557534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058197 (1 + n)) (A328806 n)

end

end A394247.P10537175638484557534

namespace A394247

/-- `A058197(1+n)%A328806(n)` -/
def P10537175638484557534.Spec : Prop :=
  ∀ n, P10537175638484557534.a n = A394247 n

end A394247

/-! ## A394247.P5309486701452384622

`A182660(2^A328806(n))`
-/

namespace A394247.P5309486701452384622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182660 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A328806 n : ℤ))).toNat

end

end A394247.P5309486701452384622

namespace A394247

/-- `A182660(2^A328806(n))` -/
def P5309486701452384622.Spec : Prop :=
  ∀ n, P5309486701452384622.a n = A394247 n

end A394247

/-! ## A394247.P12138003325051066366

`A117010(n+1)%A328806(n)`
-/

namespace A394247.P12138003325051066366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117010 (n + 1)) (A328806 n)

end

end A394247.P12138003325051066366

namespace A394247

/-- `A117010(n+1)%A328806(n)` -/
def P12138003325051066366.Spec : Prop :=
  ∀ n, P12138003325051066366.a n = A394247 n

end A394247

/-! ## A394247.P4110347891460927503

`A083800(n+1)%A328806(n)`
-/

namespace A394247.P4110347891460927503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083800 (n + 1)) (A328806 n)

end

end A394247.P4110347891460927503

namespace A394247

/-- `A083800(n+1)%A328806(n)` -/
def P4110347891460927503.Spec : Prop :=
  ∀ n, P4110347891460927503.a n = A394247 n

end A394247

/-! ## A394247.P4393424839573536196

`A070198(n)%A328806(n)`
-/

namespace A394247.P4393424839573536196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070198 n) (A328806 n)

end

end A394247.P4393424839573536196

namespace A394247

/-- `A070198(n)%A328806(n)` -/
def P4393424839573536196.Spec : Prop :=
  ∀ n, P4393424839573536196.a n = A394247 n

end A394247

/-! ## A394247.P11055694425218904493

`A079782(n+1)%A328806(n)`
-/

namespace A394247.P11055694425218904493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079782 (n + 1)) (A328806 n)

end

end A394247.P11055694425218904493

namespace A394247

/-- `A079782(n+1)%A328806(n)` -/
def P11055694425218904493.Spec : Prop :=
  ∀ n, P11055694425218904493.a n = A394247 n

end A394247

/-! ## A394247.P12161854608133201728

`A083685(n+1)%A328806(n)`
-/

namespace A394247.P12161854608133201728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A083685 (n + 1)) (A328806 n)

end

end A394247.P12161854608133201728

namespace A394247

/-- `A083685(n+1)%A328806(n)` -/
def P12161854608133201728.Spec : Prop :=
  ∀ n, P12161854608133201728.a n = A394247 n

end A394247

/-! ## A394247.P16980679985356949021

`A121934(n+1)%A328806(n)`
-/

namespace A394247.P16980679985356949021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A121934 (n + 1)) (A328806 n)

end

end A394247.P16980679985356949021

namespace A394247

/-- `A121934(n+1)%A328806(n)` -/
def P16980679985356949021.Spec : Prop :=
  ∀ n, P16980679985356949021.a n = A394247 n

end A394247

/-! ## A394247.P12269064464468095747

`A030494(n+1)%A328806(n)`
-/

namespace A394247.P12269064464468095747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030494 (n + 1)) (A328806 n)

end

end A394247.P12269064464468095747

namespace A394247

/-- `A030494(n+1)%A328806(n)` -/
def P12269064464468095747.Spec : Prop :=
  ∀ n, P12269064464468095747.a n = A394247 n

end A394247

/-! ## A394247.P5433965627067099188

`A072828(n+1)%A328806(n)`
-/

namespace A394247.P5433965627067099188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A328806 n)

end

end A394247.P5433965627067099188

namespace A394247

/-- `A072828(n+1)%A328806(n)` -/
def P5433965627067099188.Spec : Prop :=
  ∀ n, P5433965627067099188.a n = A394247 n

end A394247

/-! ## A394247.P918738261538387027

`A198277(n)%A328806(n)`
-/

namespace A394247.P918738261538387027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198277 n) (A328806 n)

end

end A394247.P918738261538387027

namespace A394247

/-- `A198277(n)%A328806(n)` -/
def P918738261538387027.Spec : Prop :=
  ∀ n, P918738261538387027.a n = A394247 n

end A394247

/-!
# A394250: Number of partitions p of n such that (maximal multiplicity of the parts of p) <= 2 * (number of distinct parts of p).

The programs for A394250, there is no canonical definition to state claims against.
-/

/-! ## A394250.P14394774700899720267

`A251629(A173599(n))`
-/

namespace A394250.P14394774700899720267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251629 (A173599 n).toNat

end

end A394250.P14394774700899720267

/-! ## A394250.P1432459186365334229

`A039843(n)-A060952(A027961(n+1))`
-/

namespace A394250.P1432459186365334229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039843 n - A060952 (A027961 (n + 1)).toNat

end

end A394250.P1432459186365334229

/-! ## A394250.P5318480350648239579

`A024936(A309728(n)+A112798(3*n+2))`
-/

namespace A394250.P5318480350648239579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024936 (A309728 n + A112798 (3 * n + 2)).toNat

end

end A394250.P5318480350648239579

/-! ## A394250.P16600707818726273623

`xor(A054923(A156077(n+1)), A381996(n+1))`
-/

namespace A394250.P16600707818726273623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A054923 (A156077 (n + 1)).toNat) (A381996 (n + 1))

end

end A394250.P16600707818726273623

/-! ## A394250.P9141193853553553996

`A003002(A024367(n+1))`
-/

namespace A394250.P9141193853553553996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003002 (A024367 (n + 1)).toNat

end

end A394250.P9141193853553553996

/-!
# A394251: Number of partitions p of n such that (maximal multiplicity of the parts of p) <= 3 * (number of distinct parts of p).

The programs for A394251, there is no canonical definition to state claims against.
-/

/-! ## A394251.P8575053134063519974

`A111654(A091360(n))`
-/

namespace A394251.P8575053134063519974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111654 (A091360 n).toNat

end

end A394251.P8575053134063519974

/-! ## A394251.P2757056340280040702

`A204164(A202086(n+2))`
-/

namespace A394251.P2757056340280040702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204164 (A202086 (n + 2)).toNat

end

end A394251.P2757056340280040702

/-! ## A394251.P17229556584093592963

`A380693(A382523(n))`
-/

namespace A394251.P17229556584093592963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380693 (A382523 n).toNat

end

end A394251.P17229556584093592963

/-! ## A394251.P10427783436609979495

`A000041(n)-A001221(A146790(n+1))`
-/

namespace A394251.P10427783436609979495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A001221 (A146790 (n + 1)).toNat

end

end A394251.P10427783436609979495

/-!
# A394252: a(1)=1; for n>1, a(n) is the smallest integer greater than a(n-1) that cannot be written as the sum of exactly n-1 elements from {a(1),...,a(n-1)}, repetition allowed.

The programs for A394252, there is no canonical definition to state claims against.
-/

/-! ## A394252.P8686550503761382618

`A277121(A217730(n))`
-/

namespace A394252.P8686550503761382618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277121 (A217730 n).toNat

end

end A394252.P8686550503761382618

/-! ## A394252.P2874022721040935298

`A326669(A006330(n)+A004525(n))`
-/

namespace A394252.P2874022721040935298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326669 (A006330 n + A004525 n).toNat

end

end A394252.P2874022721040935298

/-! ## A394252.P14243380218564546979

`record[A206424(A057427(n)*A176962(n))]`
-/

namespace A394252.P14243380218564546979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206424 (A057427 n * A176962 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A394252.P14243380218564546979

/-!
# A394255: The sum of infinitary divisors of n that are numbers whose prime factorization exponents are all powers of 2 (A138302).

The programs for A394255, there is no canonical definition to state claims against.
-/

/-! ## A394255.P1005834649706292075

`A034448(n+1)-A000122(A241619(2*n+3))`
-/

namespace A394255.P1005834649706292075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - A000122 (A241619 (2 * n + 3)).toNat

end

end A394255.P1005834649706292075

/-! ## A394255.P3288518167481658310

`A049417(n+1)%A000010(A139204(n+1))`
-/

namespace A394255.P3288518167481658310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049417 (n + 1)) (A000010 (A139204 (n + 1)).toNat)

end

end A394255.P3288518167481658310

/-! ## A394255.P3948271821559947164

`A369762(n+1)%A195770(A356192(n+1))`
-/

namespace A394255.P3948271821559947164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A369762 (n + 1)) (A195770 (A356192 (n + 1)).toNat)

end

end A394255.P3948271821559947164

/-! ## A394255.P15196271911611720206

`A034448(n+1)-A000122(A210040(3*n+4))`
-/

namespace A394255.P15196271911611720206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - A000122 (A210040 (3 * n + 4)).toNat

end

end A394255.P15196271911611720206

/-! ## A394255.P15321905448846249827

`A034448(n+1)-A064287(A303555(n+1))`
-/

namespace A394255.P15321905448846249827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034448 (n + 1) - A064287 (A303555 (n + 1)).toNat

end

end A394255.P15321905448846249827

/-!
# A394256: Exponentially odd numbers whose maximum exponent in their prime factorization is congruent to 1 mod 4.

The programs for A394256, there is no canonical definition to state claims against.
-/

/-! ## A394256.P8230654741916509678

`eq[24, A000118(∑{d}[n^3, ceil(1/#)])]`
-/

namespace A394256.P8230654741916509678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  24

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (∑ d ∈ Nat.divisors (f3 n), ⌈1 / (d : ℚ)⌉).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A394256.P8230654741916509678

/-! ## A394256.P8801315538922584410

`∪[A005117(n+2), A368290(A000108(n+4))]`
-/

namespace A394256.P8801315538922584410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368290 (A000108 (n + 4)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A394256.P8801315538922584410

/-! ## A394256.P12022016987615101072

`eq[1, A003557(3+a(A383104(n+1)))]+1` with `a(0)=4`
-/

namespace A394256.P12022016987615101072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A003557 (3 + f2 (A383104 (n + 1)).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A394256.P12022016987615101072

/-! ## A394256.P7888811487916155995

`filter[A333638(n+2), A353519(#)]`
-/

namespace A394256.P7888811487916155995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333638 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353519 (f1 j).toNat = 1) n)

end

end A394256.P7888811487916155995

/-!
# A394258: Largest prime less than the n-th prime-complete number.

The programs for A394258, there is no canonical definition to state claims against.
-/

/-! ## A394258.P1606240068745070122

`A151799(A055932(n+3))`
-/

namespace A394258.P1606240068745070122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A055932 (n + 3)).toNat

end

end A394258.P1606240068745070122

/-! ## A394258.P7819837421791575299

`A151799(A396456(2+n))`
-/

namespace A394258.P7819837421791575299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A396456 (2 + n)).toNat

end

end A394258.P7819837421791575299

/-! ## A394258.P491711344517584961

`A064989(A396456(2+n))`
-/

namespace A394258.P491711344517584961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A396456 (2 + n)).toNat

end

end A394258.P491711344517584961

/-! ## A394258.P16261510891567419567

`A334194(A396456(n+2)-1)`
-/

namespace A394258.P16261510891567419567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334194 (A396456 (n + 2) - 1).toNat

end

end A394258.P16261510891567419567

/-! ## A394258.P14507871596296284498

`A342654(A396456(n+2))`
-/

namespace A394258.P14507871596296284498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342654 (A396456 (n + 2)).toNat

end

end A394258.P14507871596296284498

/-!
# A394261: Expansion of Product_{k>=1} (1 + x^(2*k^2+1)) / (1 - x^(2*k^2+1)).

The programs for A394261, there is no canonical definition to state claims against.
-/

/-! ## A394261.P2003717435632149975

`A113971(A267318(n+1))`
-/

namespace A394261.P2003717435632149975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113971 (A267318 (n + 1)).toNat

end

end A394261.P2003717435632149975

/-! ## A394261.P5068232148668290746

`A265745(A047073(n)*A079978(n))`
-/

namespace A394261.P5068232148668290746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265745 (A047073 n * A079978 n).toNat

end

end A394261.P5068232148668290746

/-! ## A394261.P408952626568308510

`A000120(A035377(n)*(A000045(n)+1))`
-/

namespace A394261.P408952626568308510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A035377 n * (A000045 n + 1)).toNat

end

end A394261.P408952626568308510

/-! ## A394261.P5350869891089230803

`A001221(A325860(n+2))*A341793(n)`
-/

namespace A394261.P5350869891089230803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A325860 (n + 2)).toNat * A341793 (n + 10)

end

end A394261.P5350869891089230803

/-! ## A394261.P14708654579778953303

`A132399(A075082(n+1))*A341775(n+4)`
-/

namespace A394261.P14708654579778953303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132399 (A075082 (n + 1)).toNat * A341775 (n + 4)

end

end A394261.P14708654579778953303

/-!
# A394265: Positive integers k for which the Chebyshev distance between the vector of proportions of the first k decimal digits of Pi and the uniform distribution (1/10, ..., 1/10) sets a new minimum.

The programs for A394265, there is no canonical definition to state claims against.
-/

/-! ## A394265.P9919042727496634920

`∑[A005176(A376418(n+5)²)]`
-/

namespace A394265.P9919042727496634920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005176 (A376418 (n + 5) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394265.P9919042727496634920

/-! ## A394265.P1341588652006549215

`∑[A139605(A061356(n+2)^(n%2))]`
-/

namespace A394265.P1341588652006549215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139605 (A061356 (n + 2) ^ (n % 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394265.P1341588652006549215

/-! ## A394265.P15943893798815206104

`∑[A100236(A126343(3*n+4)%A327913(n+1))]`
-/

namespace A394265.P15943893798815206104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100236 (Int.tmod (A126343 (3 * n + 4)) (A327913 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394265.P15943893798815206104

/-! ## A394265.P12796524209046958377

`∑[A379004(A008776(n)+1)]`
-/

namespace A394265.P12796524209046958377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379004 (A008776 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394265.P12796524209046958377

/-! ## A394265.P6653786852897492593

`∑[A366798(A309954(n)^n)]`
-/

namespace A394265.P6653786852897492593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366798 (A309954 n ^ n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394265.P6653786852897492593

/-!
# A394266: Number of induced cubes in the n-odd graph.

The programs for A394266, the canonical program `A394266.P11615888605151437702` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394266 has offset 1).

The definition of A394266 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A394266.P11615888605151437702

`Δ[n²]*A189176(n)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A394266

/-- `Δ[n²]*A189176(n)` -/
def P11615888605151437702.Spec : Prop :=
  ∀ n, P11615888605151437702.a n = A394266 (n + 1)

theorem P11615888605151437702.correct : P11615888605151437702.Spec := by
  intro n
  simp only [A394266, Nat.add_sub_cancel]

end A394266

/-! ## A394266.P6783659174285462911

`floor(A092443(1+n)/2)`
-/

namespace A394266.P6783659174285462911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A092443 (1 + n) : ℚ) / 2⌋

end

end A394266.P6783659174285462911

namespace A394266

/-- `floor(A092443(1+n)/2)` -/
def P6783659174285462911.Spec : Prop :=
  ∀ n, P6783659174285462911.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P4982315431712467902

`floor((n+3)*A001700(n)/2)`
-/

namespace A394266.P4982315431712467902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 3 : ℤ) * A001700 n : ℚ) / 2⌋

end

end A394266.P4982315431712467902

namespace A394266

/-- `floor((n+3)*A001700(n)/2)` -/
def P4982315431712467902.Spec : Prop :=
  ∀ n, P4982315431712467902.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P4141504033436432883

`floor((3+n)*A088218(1+n)/2)`
-/

namespace A394266.P4141504033436432883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 + n : ℤ) * A088218 (1 + n) : ℚ) / 2⌋

end

end A394266.P4141504033436432883

namespace A394266

/-- `floor((3+n)*A088218(1+n)/2)` -/
def P4141504033436432883.Spec : Prop :=
  ∀ n, P4141504033436432883.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P12964867946681360095

`A165205(n)+A005430(n)`
-/

namespace A394266.P12964867946681360095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165205 n + A005430 n

end

end A394266.P12964867946681360095

namespace A394266

/-- `A165205(n)+A005430(n)` -/
def P12964867946681360095.Spec : Prop :=
  ∀ n, P12964867946681360095.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P15371255825536332576

`A110609(n)+A026619(n+1)`
-/

namespace A394266.P15371255825536332576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110609 n + A026619 (n + 1)

end

end A394266.P15371255825536332576

namespace A394266

/-- `A110609(n)+A026619(n+1)` -/
def P15371255825536332576.Spec : Prop :=
  ∀ n, P15371255825536332576.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P12810698775825567746

`A295934(n+1)-A373565(n)`
-/

namespace A394266.P12810698775825567746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295934 (n + 1) - A373565 n

end

end A394266.P12810698775825567746

namespace A394266

/-- `A295934(n+1)-A373565(n)` -/
def P12810698775825567746.Spec : Prop :=
  ∀ n, P12810698775825567746.a n = A394266 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12810698775825567746.correct : P12810698775825567746.Spec := by
  intro n
  simp only [A394266, Nat.add_sub_cancel, A394266.P12810698775825567746.a, A394266.P11615888605151437702.f1, A394266.P11615888605151437702.a, A189176, A189176.P15685918275723916547.f1, A189176.P15685918275723916547.a, A295934, A295934.P14483957444416556349.a, A373565, A373565.P16782235386161217431.a, A090181, A090181.P13882170627177889434.a, A131198, A131198.P17134115705625064705.a, A128227, A128227.P856051388498017565.a, A367270, A367270.P16788633298638665148.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A394266

/-! ## A394266.P5650420231159799876

`A189176(n)*A247328(n+1)`
-/

namespace A394266.P5650420231159799876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189176 n * A247328 (n + 1)

end

end A394266.P5650420231159799876

namespace A394266

/-- `A189176(n)*A247328(n+1)` -/
def P5650420231159799876.Spec : Prop :=
  ∀ n, P5650420231159799876.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P1303988114607401420

`A189176(n)*A317107(n+1)`
-/

namespace A394266.P1303988114607401420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189176 n * A317107 (n + 1)

end

end A394266.P1303988114607401420

namespace A394266

/-- `A189176(n)*A317107(n+1)` -/
def P1303988114607401420.Spec : Prop :=
  ∀ n, P1303988114607401420.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P13907154116266586002

`A189176(n)*A317439(n+1)`
-/

namespace A394266.P13907154116266586002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189176 n * A317439 (n + 1)

end

end A394266.P13907154116266586002

namespace A394266

/-- `A189176(n)*A317439(n+1)` -/
def P13907154116266586002.Spec : Prop :=
  ∀ n, P13907154116266586002.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P3943626108483176671

`A001700(n+1)/A230585(n+1)*A001700(n)`
-/

namespace A394266.P3943626108483176671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001700 (n + 1) : ℚ) / (A230585 (n + 1) : ℚ) * (A001700 n : ℚ)

end

end A394266.P3943626108483176671

namespace A394266

/-- `A001700(n+1)/A230585(n+1)*A001700(n)` -/
def P3943626108483176671.Spec : Prop :=
  ∀ n, P3943626108483176671.a n = (A394266 (n + 1) : ℚ)

end A394266

/-! ## A394266.P6280898732295489113

`floor((n+3)*C(2*n+1, n)/2)`
-/

namespace A394266.P6280898732295489113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℚ) * ((Nat.choose (2 * n + 1) n : ℚ) / 2)⌋

end

end A394266.P6280898732295489113

namespace A394266

/-- `floor((n+3)*C(2*n+1, n)/2)` -/
def P6280898732295489113.Spec : Prop :=
  ∀ n, P6280898732295489113.a n = A394266 (n + 1)

end A394266

/-! ## A394266.P8792852966928674198

`A092443(n+1)/A178815(n+1)`
-/

namespace A394266.P8792852966928674198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092443 (n + 1) : ℚ) / (A178815 (n + 1) : ℚ)

end

end A394266.P8792852966928674198

namespace A394266

/-- `A092443(n+1)/A178815(n+1)` -/
def P8792852966928674198.Spec : Prop :=
  ∀ n, P8792852966928674198.a n = (A394266 (n + 1) : ℚ)

end A394266

/-!
# A394268: a(0) = 1; a(n) = Sum_{k=0..n-1} (-1)^(n-k-1) * binomial(n,k) * (k+2)^(2*(n-k)) * a(k).

The programs for A394268, there is no canonical definition to state claims against.
-/

/-! ## A394268.P6162896123003982114

`A082169(∑[n+1]+n)`
-/

namespace A394268.P6162896123003982114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082169 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A394268.P6162896123003982114

/-! ## A394268.P3235122867715350638

`record[root(A082169(n), A156653(n+2))]`
-/

namespace A394268.P3235122867715350638
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A082169 n : ℝ) ^ (1 / (A156653 (n + 2) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A394268.P3235122867715350638

/-! ## A394268.P14217440174903612246

`A103240(∑[n+1]+2)`
-/

namespace A394268.P14217440174903612246
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103240 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A394268.P14217440174903612246

/-! ## A394268.P15210904466738528490

`record[A010054(n)*A103240(n+2)]`
-/

namespace A394268.P15210904466738528490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A103240 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A394268.P15210904466738528490

/-!
# A394269: Number of induced cubes in the n-polygon diagonal intersection graph.

The programs for A394269, there is no canonical definition to state claims against.
-/

/-! ## A394269.P16947169891956483982

`A055086(3*A260746(n+2))`
-/

namespace A394269.P16947169891956483982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (3 * A260746 (n + 2)).toNat

end

end A394269.P16947169891956483982

/-!
# A394270: a(n) = binomial(5*n+2,n).

The programs for A394270, the canonical program `A394270.P250688662164372602` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394270 has offset 0).

The definition of A394270 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(5*n+2, n)` (program `A394270.P250688662164372602`, by `A394270.P250688662164372602.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A394270.P250688662164372602

`C(5*n+2, n)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394270

/-- `C(5*n+2, n)` -/
def P250688662164372602.Spec : Prop :=
  ∀ n, (P250688662164372602.a n : ℤ) = A394270 n

theorem P250688662164372602.correct : P250688662164372602.Spec := by
  intro n
  simp only [A394270]

end A394270

/-! ## A394270.P9037976201287142283

`A051052(A016873(n))`
-/

namespace A394270.P9037976201287142283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051052 (A016873 n).toNat

end

end A394270.P9037976201287142283

namespace A394270

/-- `A051052(A016873(n))` -/
def P9037976201287142283.Spec : Prop :=
  ∀ n, P9037976201287142283.a n = A394270 n

end A394270

/-! ## A394270.P17686797186440230461

`A338995(∑[4*n])`
-/

namespace A394270.P17686797186440230461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338995 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A394270.P17686797186440230461

namespace A394270

/-- `A338995(∑[4*n])` -/
def P17686797186440230461.Spec : Prop :=
  ∀ n, P17686797186440230461.a n = A394270 n

end A394270

/-! ## A394270.P1316683724788030052

`A119301(2*(n+1)²)`
-/

namespace A394270.P1316683724788030052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119301 (2 * (n + 1) ^ 2)

end

end A394270.P1316683724788030052

namespace A394270

/-- `A119301(2*(n+1)²)` -/
def P1316683724788030052.Spec : Prop :=
  ∀ n, P1316683724788030052.a n = A394270 n

end A394270

/-! ## A394270.P538171207599563342

`A264773(A001844(n+1))`
-/

namespace A394270.P538171207599563342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264773 (A001844 (n + 1)).toNat

end

end A394270.P538171207599563342

namespace A394270

/-- `A264773(A001844(n+1))` -/
def P538171207599563342.Spec : Prop :=
  ∀ n, P538171207599563342.a n = A394270 n

end A394270

/-!
# A394272: Number of induced cubes in the n-Menger sponge graph.

The programs for A394272, the canonical program `A394272.P4420291000613241711` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394272 has offset 1).

The definition of A394272 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394272.P4420291000613241711

`ogf((1+13x+144x^2)/(1-31x+244x^2-480x^3))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394272

/-- `ogf((1+13x+144x^2)/(1-31x+244x^2-480x^3))` -/
def P4420291000613241711.Spec : Prop :=
  ∀ n, P4420291000613241711.a n = A394272 (n + 1)

theorem P4420291000613241711.correct : P4420291000613241711.Spec := by
  intro n
  simp only [A394272, Nat.add_sub_cancel]

end A394272

/-!
# A394274: Number of induced cubes in the n-Sierpinski carpet graph.

The programs for A394274, the canonical program `A394274.P1363637198758073110` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394274 has offset 1).

The definition of A394274 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394274.P14613296632545225599

`ogf((1+4x+11x^2)/(1-12x+35x^2-24x^3))`
-/

namespace A394274.P14613296632545225599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 11] [1, -12, 35, -24] n

end

end A394274.P14613296632545225599

namespace A394274

/-- `ogf((1+4x+11x^2)/(1-12x+35x^2-24x^3))` -/
def P14613296632545225599.Spec : Prop :=
  ∀ n, P14613296632545225599.a n = A394274 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14613296632545225599.correct : P14613296632545225599.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394274, Nat.add_sub_cancel, A394274.P14613296632545225599.a, A394274.P1363637198758073110.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A394274

/-! ## A394274.P1363637198758073110

`12*a(n-1)-35*a(n-2)+24*a(n-3)` with `a(0)=1, a(1)=16, a(2)=168`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394274

/-- `12*a(n-1)-35*a(n-2)+24*a(n-3)` -/
def P1363637198758073110.Spec : Prop :=
  ∀ n, P1363637198758073110.a n = A394274 (n + 1)

theorem P1363637198758073110.correct : P1363637198758073110.Spec := by
  intro n
  simp only [A394274, Nat.add_sub_cancel]

end A394274

/-! ## A394274.P753883501082029293

`(40-112*3^n+107*8^n)/35`
-/

namespace A394274.P753883501082029293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (40 - (112 * 3 ^ n : ℤ) + (107 * 8 ^ n : ℤ) : ℚ) / 35

end

end A394274.P753883501082029293

namespace A394274

/-- `(40-112*3^n+107*8^n)/35` -/
def P753883501082029293.Spec : Prop :=
  ∀ n, P753883501082029293.a n = (A394274 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P753883501082029293.correct : P753883501082029293.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A394274, Nat.add_sub_cancel, A394274.P753883501082029293.a, A394274.P1363637198758073110.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A394274, Nat.add_sub_cancel, A394274.P753883501082029293.a, A394274.P1363637198758073110.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A394274

/-!
# A394275: Number of induced cubes in the n-Sierpinski tetrahedron graph.

The programs for A394275, the canonical program `A394275.P7956179940845381263` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394275 has offset 1).

The definition of A394275 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394275.P13453329923979738137

`ogf((10-13x-3x^2)/(1-5x+4x^2))`
-/

namespace A394275.P13453329923979738137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -13, -3] [1, -5, 4] n

end

end A394275.P13453329923979738137

namespace A394275

/-- `ogf((10-13x-3x^2)/(1-5x+4x^2))` -/
def P13453329923979738137.Spec : Prop :=
  ∀ n, P13453329923979738137.a n = A394275 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13453329923979738137.correct : P13453329923979738137.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394275, Nat.add_sub_cancel, A394275.P13453329923979738137.a, A394275.P7956179940845381263.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A394275

/-! ## A394275.P7956179940845381263

`5*a(n-1)-4*a(n-2)` with `a(0)=10, a(1)=37, a(2)=142`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394275

/-- `5*a(n-1)-4*a(n-2)` -/
def P7956179940845381263.Spec : Prop :=
  ∀ n, P7956179940845381263.a n = A394275 (n + 1)

theorem P7956179940845381263.correct : P7956179940845381263.Spec := by
  intro n
  simp only [A394275, Nat.add_sub_cancel]

end A394275

/-! ## A394275.P14162876857593137022

`∑[ogf((-10+13x+3x^2)/(-1+4x))]`
-/

namespace A394275.P14162876857593137022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -13, -3] [1, -4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394275.P14162876857593137022

namespace A394275

/-- `∑[ogf((-10+13x+3x^2)/(-1+4x))]` -/
def P14162876857593137022.Spec : Prop :=
  ∀ n, P14162876857593137022.a n = A394275 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14162876857593137022.correct : P14162876857593137022.Spec := by
  sequence_tactic Tactics.keepers_merged [A394275] [A394275.P14162876857593137022.f1, A394275.P14162876857593137022.a, A394275.P7956179940845381263.a] []

end A394275

/-! ## A394275.P8381079870932662092

`A048297(A001906(n))+A000051(2*n+3)`
-/

namespace A394275.P8381079870932662092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048297 (A001906 n).toNat + A000051 (2 * n + 3)

end

end A394275.P8381079870932662092

namespace A394275

/-- `A048297(A001906(n))+A000051(2*n+3)` -/
def P8381079870932662092.Spec : Prop :=
  ∀ n, P8381079870932662092.a n = A394275 (n + 1)

end A394275

/-!
# A394276: Number of induced cubes in the n-triangular honeycomb queen graph.

The programs for A394276, the canonical program `A394276.P14517145404979264635` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394276 has offset 1).

The definition of A394276 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394276.P14517145404979264635

`ogf((1+6x+14x^2+25x^3+42x^4+26x^5-37x^6-36x^7+25x^8-13x^9-60x^10+7x^11+15x^12-30x^13)/(1-7x^2+21x^4-35x^6+35x^8-21x^10+7x^12-x^14))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394276

/-- `ogf((1+6x+14x^2+25x^3+42x^4+26x^5-37x^6-36x^7+25x^8-13x^9-60x^10+7x^11+15x^12-30x^13)/(1-7x^2+21x^4-35x^6+35x^8-21x^10+7x^12-x^14))` -/
def P14517145404979264635.Spec : Prop :=
  ∀ n, P14517145404979264635.a n = A394276 (n + 1)

theorem P14517145404979264635.correct : P14517145404979264635.Spec := by
  intro n
  simp only [A394276, Nat.add_sub_cancel]

end A394276

/-!
# A394278: Number of induced cubes in the n X n fiveleaper graph.

The programs for A394278, the canonical program `A394278.P12910530010615437865` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394278 has offset 1).

The definition of A394278 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394278.P12910530010615437865

`ogf((1+x+8x^4+13x^5-7x^6+4x^7+30x^8+22x^9-20x^10+16x^11+48x^12-6x^13-13x^14+21x^15+24x^16-20x^17+13x^19-7x^20)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394278

/-- `ogf((1+x+8x^4+13x^5-7x^6+4x^7+30x^8+22x^9-20x^10+16x^11+48x^12-6x^13-13x^14+21x^15+24x^16-20x^17+13x^19-7x^20)/(1-3x+3x^2-x^3))` -/
def P12910530010615437865.Spec : Prop :=
  ∀ n, P12910530010615437865.a n = A394278 (n + 1)

theorem P12910530010615437865.correct : P12910530010615437865.Spec := by
  intro n
  simp only [A394278, Nat.add_sub_cancel]

end A394278

/-!
# A394279: Number of induced cubes in the n X n black bishop graph.

The programs for A394279, the canonical program `A394279.P3204589954781632407` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394279 has offset 1).

The definition of A394279 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394279.P3204589954781632407

`ogf((1+3x^2)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394279

/-- `ogf((1+3x^2)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))` -/
def P3204589954781632407.Spec : Prop :=
  ∀ n, P3204589954781632407.a n = A394279 (n + 1)

theorem P3204589954781632407.correct : P3204589954781632407.Spec := by
  intro n
  simp only [A394279, Nat.add_sub_cancel]

end A394279

/-! ## A394279.P5667834372275693597

`(n+2)*(3-3*(-1)^(n+1)+(n+1)*(n+2)*(n+3))/24`
-/

namespace A394279.P5667834372275693597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * (3 - 3 * (-1) ^ (n + 1) + ((n + 1) * (n + 2) * (n + 3) : ℤ)) : ℚ) / 24

end

end A394279.P5667834372275693597

namespace A394279

/-- `(n+2)*(3-3*(-1)^(n+1)+(n+1)*(n+2)*(n+3))/24` -/
def P5667834372275693597.Spec : Prop :=
  ∀ n, P5667834372275693597.a n = (A394279 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5667834372275693597.correct : P5667834372275693597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394279, Nat.add_sub_cancel, A394279.P5667834372275693597.a, A394279.P3204589954781632407.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A394279

/-! ## A394279.P18128511394423129846

`∑[∑[C(or(1, n)+1, 2)]]`
-/

namespace A394279.P18128511394423129846
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 n + 1) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P18128511394423129846

namespace A394279

/-- `∑[∑[C(or(1, n)+1, 2)]]` -/
def P18128511394423129846.Spec : Prop :=
  ∀ n, (P18128511394423129846.a n : ℤ) = A394279 (n + 1)

end A394279

/-! ## A394279.P17338097258927136843

`∑[∑[C(gcd(2, n)+n, 2)]]`
-/

namespace A394279.P17338097258927136843
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.gcd 2 n + n) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P17338097258927136843

namespace A394279

/-- `∑[∑[C(gcd(2, n)+n, 2)]]` -/
def P17338097258927136843.Spec : Prop :=
  ∀ n, (P17338097258927136843.a n : ℤ) = A394279 (n + 1)

end A394279

/-! ## A394279.P7854682333446459518

`∑[∑[C(and(n+2, -2), 2)]]`
-/

namespace A394279.P7854682333446459518
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.land (n + 2 : ℤ) (-2)).toNat 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P7854682333446459518

namespace A394279

/-- `∑[∑[C(and(n+2, -2), 2)]]` -/
def P7854682333446459518.Spec : Prop :=
  ∀ n, (P7854682333446459518.a n : ℤ) = A394279 (n + 1)

end A394279

/-! ## A394279.P8664019652590738342

`∑[∑[∑[or(1, n)²-n²]]]`
-/

namespace A394279.P8664019652590738342
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n ^ 2 : ℤ) - (n ^ 2 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P8664019652590738342

namespace A394279

/-- `∑[∑[∑[or(1, n)²-n²]]]` -/
def P8664019652590738342.Spec : Prop :=
  ∀ n, P8664019652590738342.a n = A394279 (n + 1)

end A394279

/-! ## A394279.P5665346166341084984

`∑[∑[C(∑[1+(-1)^n], 2)]]`
-/

namespace A394279.P5665346166341084984
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (-1) ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f3 j).toNat 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P5665346166341084984

namespace A394279

/-- `∑[∑[C(∑[1+(-1)^n], 2)]]` -/
def P5665346166341084984.Spec : Prop :=
  ∀ n, (P5665346166341084984.a n : ℤ) = A394279 (n + 1)

end A394279

/-! ## A394279.P9290340718652114057

`∑[∑[∑[n-1]+lcm(2, n+1)]]`
-/

namespace A394279.P9290340718652114057
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + (Nat.lcm 2 (n + 1) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P9290340718652114057

namespace A394279

/-- `∑[∑[∑[n-1]+lcm(2, n+1)]]` -/
def P9290340718652114057.Spec : Prop :=
  ∀ n, P9290340718652114057.a n = A394279 (n + 1)

end A394279

/-! ## A394279.P15835895966920439513

`∑[∑[∑[(2*n+1)*(n+1)%2]]]`
-/

namespace A394279.P15835895966920439513
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * ((n + 1) % 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P15835895966920439513

namespace A394279

/-- `∑[∑[∑[(2*n+1)*(n+1)%2]]]` -/
def P15835895966920439513.Spec : Prop :=
  ∀ n, (P15835895966920439513.a n : ℤ) = A394279 (n + 1)

end A394279

/-! ## A394279.P2721868063472355414

`∑[∑[∑[(2*n+1)*and(1, n+1)]]]`
-/

namespace A394279.P2721868063472355414
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.land 1 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P2721868063472355414

namespace A394279

/-- `∑[∑[∑[(2*n+1)*and(1, n+1)]]]` -/
def P2721868063472355414.Spec : Prop :=
  ∀ n, (P2721868063472355414.a n : ℤ) = A394279 (n + 1)

end A394279

/-! ## A394279.P14496212447990365435

`∑[∑[∑[a(n-2)+4]-a(n-1)]]` with `a(0)=1, a(1)=1`
-/

namespace A394279.P14496212447990365435
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f3 =>
  f3 (n - 2) + 4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f2 =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394279.P14496212447990365435

namespace A394279

/-- `∑[∑[∑[a(n-2)+4]-a(n-1)]]` -/
def P14496212447990365435.Spec : Prop :=
  ∀ n, P14496212447990365435.a n = A394279 (n + 1)

end A394279

/-! ## A394279.P7342309026627531777

`A394293(n+1)+A027656(n)`
-/

namespace A394279.P7342309026627531777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394293 (n + 1) + A027656 n

end

end A394279.P7342309026627531777

namespace A394279

/-- `A394293(n+1)+A027656(n)` -/
def P7342309026627531777.Spec : Prop :=
  ∀ n, P7342309026627531777.a n = A394279 (n + 1)

end A394279

/-! ## A394279.P17181446653645465659

`A206806(n+2)-A006918(n)`
-/

namespace A394279.P17181446653645465659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206806 (n + 2) - A006918 n

end

end A394279.P17181446653645465659

namespace A394279

/-- `A206806(n+2)-A006918(n)` -/
def P17181446653645465659.Spec : Prop :=
  ∀ n, P17181446653645465659.a n = A394279 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17181446653645465659.correct : P17181446653645465659.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394279, Nat.add_sub_cancel, A394279.P17181446653645465659.a, A394279.P3204589954781632407.a, A006918, A006918.P15968856841439663541.a, A206806, A206806.P3429056851838489197.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 3] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1] [1, -2, -1, 4, -1, -2, 1] [1, -1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A394279

/-! ## A394279.P13512435468685746867

`A338429(n+1)-A024862(n+2)`
-/

namespace A394279.P13512435468685746867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338429 (n + 1) - A024862 (n + 2)

end

end A394279.P13512435468685746867

namespace A394279

/-- `A338429(n+1)-A024862(n+2)` -/
def P13512435468685746867.Spec : Prop :=
  ∀ n, P13512435468685746867.a n = A394279 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13512435468685746867.correct : P13512435468685746867.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394279, Nat.add_sub_cancel, A394279.P13512435468685746867.a, A394279.P3204589954781632407.a, A024862, A024862.P17473357783353871558.a, A338429, A338429.P3880280820866491057.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 14 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1, 0, 3] [1, -3, 1, 5, -5, -1, 3, -1] [1, -1, -3, 3, 3, -3, -1, 1] [1, -4, 1, 16, -19, -20, 45, 0, -45, 20, 19, -16, -1, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega, show m + 14 - 14 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega, show m + 10 - 2 = m + 8 by omega, show m + 11 - 2 = m + 9 by omega, show m + 12 - 2 = m + 10 by omega, show m + 13 - 2 = m + 11 by omega, show m + 14 - 2 = m + 12 by omega, show m + 15 - 2 = m + 13 by omega, show m + 16 - 2 = m + 14 by omega, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega, show m + 12 - 1 = m + 11 by omega, show m + 13 - 1 = m + 12 by omega, show m + 14 - 1 = m + 13 by omega, show m + 15 - 1 = m + 14 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [4, 0, 4] [1, -2, -2, 6, 0, -6, 2, 2, -1] [1, -2, -1, 4, -1, -2, 1] [1, -4, 1, 16, -19, -20, 45, 0, -45, 20, 19, -16, -1, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega, show m + 14 - 14 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [3, 2, 3] [1, -1, -3, 3, 3, -3, -1, 1] [1, -3, 1, 5, -5, -1, 3, -1] [1, -4, 1, 16, -19, -20, 45, 0, -45, 20, 19, -16, -1, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega, show m + 14 - 14 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A394279

/-! ## A394279.P11129128372410530825

`A005997(n+1)+A000332(n+2)`
-/

namespace A394279.P11129128372410530825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005997 (n + 1) + A000332 (n + 2)

end

end A394279.P11129128372410530825

namespace A394279

/-- `A005997(n+1)+A000332(n+2)` -/
def P11129128372410530825.Spec : Prop :=
  ∀ n, P11129128372410530825.a n = A394279 (n + 1)

end A394279

/-!
# A394281: Number of partitions of [n] whose set of block sizes equals [k] for k = A003056(n).

The programs for A394281, there is no canonical definition to state claims against.
-/

/-! ## A394281.P13265420303352684275

`A387082(n+∑[A003056(n)])`
-/

namespace A394281.P13265420303352684275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387082 ((n : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A394281.P13265420303352684275

/-!
# A394282: a(n) is the largest prime p such that A284665(n) = p^i + p^j with i, j > 0.

The programs for A394282, there is no canonical definition to state claims against.
-/

/-! ## A394282.P9638312907241940121

`A067629(A067629(n+2)%A262253(n+2))`
-/

namespace A394282.P9638312907241940121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067629 (Int.tmod (A067629 (n + 2)) (A262253 (n + 2))).toNat

end

end A394282.P9638312907241940121

/-! ## A394282.P11560506760513634757

`A067629(A067629(n+2)%A054859(n+2))`
-/

namespace A394282.P11560506760513634757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067629 (Int.tmod (A067629 (n + 2)) (A054859 (n + 2))).toNat

end

end A394282.P11560506760513634757

/-! ## A394282.P12548130660066197874

`A197861(A072941(n+2))`
-/

namespace A394282.P12548130660066197874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197861 (A072941 (n + 2)).toNat

end

end A394282.P12548130660066197874

/-! ## A394282.P5177961489115960322

`A361632(A162657(n+2))`
-/

namespace A394282.P5177961489115960322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361632 (A162657 (n + 2)).toNat

end

end A394282.P5177961489115960322

/-!
# A394283: Number of rectangular plane partitions of n with exactly 2 rows and with rows and columns strictly decreasing.

The programs for A394283, there is no canonical definition to state claims against.
-/

/-! ## A394283.P8152670693333729471

`Δ[A001522(n)]`
-/

namespace A394283.P8152670693333729471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394283.P8152670693333729471

/-! ## A394283.P10256954468470470457

`Δ[A300788(record[lcm(2, n)/2])]`
-/

namespace A394283.P10256954468470470457
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300788 (SequenceMachineLib.roundAway (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394283.P10256954468470470457

/-! ## A394283.P12777065052668250474

`Δ[A300788(A004273(n))]`
-/

namespace A394283.P12777065052668250474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300788 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394283.P12777065052668250474

/-! ## A394283.P9311558191901571344

`Δ[A114088(Δ[A005894(n)])]`
-/

namespace A394283.P9311558191901571344
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005894 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114088 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394283.P9311558191901571344

/-! ## A394283.P13402992977748939522

`Δ[A352833(A103517(n)-1)]`
-/

namespace A394283.P13402992977748939522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352833 (A103517 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394283.P13402992977748939522

/-! ## A394283.P10849140836988263420

`Δ[A352833(Δ[A028310(n²)])]`
-/

namespace A394283.P10849140836988263420
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (n ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352833 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A394283.P10849140836988263420

/-! ## A394283.P9826119972634618418

`A001522(1+n)-A001522(n)`
-/

namespace A394283.P9826119972634618418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001522 (1 + n) - A001522 n

end

end A394283.P9826119972634618418

/-! ## A394283.P17685061407153229116

`Δ[A352833(2*n+1)]%A000041(n)`
-/

namespace A394283.P17685061407153229116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352833 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A000041 n)

end

end A394283.P17685061407153229116

/-!
# A394284: Triangle read by rows: T(n,k) is the number of ordered rooted trees with non-root node weights summing to n that have k non-root nodes; such that the root has weight 0, non-root nodes have positive integer weights, and only nodes of even weight can have branches.

The programs for A394284, there is no canonical definition to state claims against.
-/

/-! ## A394284.P7296038961956562570

`A307301(A269955(n))`
-/

namespace A394284.P7296038961956562570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307301 (A269955 n).toNat

end

end A394284.P7296038961956562570

/-! ## A394284.P16681252932295681081

`∑{e}[A036291(A358575(n+1)), #]`
-/

namespace A394284.P16681252932295681081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036291 (A358575 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A394284.P16681252932295681081

/-! ## A394284.P6372514470532046465

`A280880(lt[n+1, A023835(n+1)])`
-/

namespace A394284.P6372514470532046465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023835 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280880 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A394284.P6372514470532046465

/-! ## A394284.P7874465088989345546

`A280880(n)%A057853(A050680(n+1))`
-/

namespace A394284.P7874465088989345546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A280880 n) (A057853 (A050680 (n + 1)).toNat)

end

end A394284.P7874465088989345546

/-! ## A394284.P6712883493630623849

`A374758(A291883(n)^A001227(2*(n+2)))`
-/

namespace A394284.P6712883493630623849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374758 (SequenceMachineLib.roundAway ((A291883 n : ℚ) ^ (A001227 (2 * (n + 2)) : ℤ))).toNat

end

end A394284.P6712883493630623849

/-!
# A394285: Number of ordered rooted trees with node weights summing to n; such that the root has weight 0, non-root nodes have positive integer weights, and only nodes of even weight can have branches.

The programs for A394285, there is no canonical definition to state claims against.
-/

/-! ## A394285.P5406391357711554813

`A351094(n+1)+A058488(n)`
-/

namespace A394285.P5406391357711554813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351094 (n + 1) + A058488 n

end

end A394285.P5406391357711554813

/-! ## A394285.P12299224135114155489

`A005041(or(n, A393727(n+1)))`
-/

namespace A394285.P12299224135114155489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005041 (Int.lor (n : ℤ) (A393727 (n + 1))).toNat

end

end A394285.P12299224135114155489

/-! ## A394285.P15138992937775402709

`A101211(A003242(n))+A058488(n)`
-/

namespace A394285.P15138992937775402709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101211 (A003242 n).toNat + A058488 n

end

end A394285.P15138992937775402709

/-!
# A394288: Values taken by the analog of Euler's totient function for Gaussian integers.

The programs for A394288, there is no canonical definition to state claims against.
-/

/-! ## A394288.P9783984758868765541

`lt[A000463(A000463(3*n+1)), A257918(2*n+5)]`
-/

namespace A394288.P9783984758868765541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A000463 (3 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257918 (2 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A394288.P9783984758868765541

/-! ## A394288.P13974965061470381628

`lt[A160120(n), A368523(n+1)^A007814(n+1)]+1`
-/

namespace A394288.P13974965061470381628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160120 n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A368523 (n + 1) : ℚ) ^ (A007814 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A394288.P13974965061470381628

/-! ## A394288.P12429044494039789890

`lt[A046151(n+1), A368523(n+1)^A007814(n+1)]+1`
-/

namespace A394288.P12429044494039789890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046151 (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A368523 (n + 1) : ℚ) ^ (A007814 (n + 1) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n + 1

end

end A394288.P12429044494039789890

/-! ## A394288.P12749130988906912342

`∑[A034444(A080014(n+1))]`
-/

namespace A394288.P12749130988906912342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A080014 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394288.P12749130988906912342

/-! ## A394288.P3409145357067877631

`lt[A001065(n+1), A396009(A174401(n))]`
-/

namespace A394288.P3409145357067877631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396009 (A174401 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A394288.P3409145357067877631

/-!
# A394290: Number of partitions of n such that the multiplicity m of the greatest part g is a part of the partition and m < g.

The programs for A394290, there is no canonical definition to state claims against.
-/

/-! ## A394290.P12889270675681064994

`A240494(n+1)-A006141(n+1)`
-/

namespace A394290.P12889270675681064994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240494 (n + 1) - A006141 (n + 1)

end

end A394290.P12889270675681064994

/-! ## A394290.P13961638086303073034

`A108950(n+1)-A237593(A034386(n))`
-/

namespace A394290.P13961638086303073034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108950 (n + 1) - A237593 (A034386 n).toNat

end

end A394290.P13961638086303073034

/-! ## A394290.P7707514911293070542

`A000837(n)-A364387(A122405(n+4))`
-/

namespace A394290.P7707514911293070542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000837 n - A364387 (A122405 (n + 4)).toNat

end

end A394290.P7707514911293070542

/-!
# A394291: Number of partitions of n such that the multiplicity m of the least part s is a part of the partition and m > s.

The programs for A394291, there is no canonical definition to state claims against.
-/

/-! ## A394291.P13004552864159265925

`A240493(n+1)-A096403(n+1)`
-/

namespace A394291.P13004552864159265925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240493 (n + 1) - A096403 (n + 1)

end

end A394291.P13004552864159265925

/-! ## A394291.P5704425425359321938

`A240175(n+1)+A240493(n+1)-A188216(n+1)`
-/

namespace A394291.P5704425425359321938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240175 (n + 1) + (A240493 (n + 1) - A188216 (n + 1))

end

end A394291.P5704425425359321938

/-! ## A394291.P700414042851537035

`A240176(n+1)+A240493(n+1)-A240177(n+1)`
-/

namespace A394291.P700414042851537035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240176 (n + 1) + (A240493 (n + 1) - A240177 (n + 1))

end

end A394291.P700414042851537035

/-!
# A394292: Number of induced cubes in the n X n giraffe graph.

The programs for A394292, the canonical program `A394292.P756940595347120147` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394292 has offset 1).

The definition of A394292 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394292.P756940595347120147

`ogf((1+x+16x^4-4x^5+4x^6+14x^8+6x^9-7x^10+x^11)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394292

/-- `ogf((1+x+16x^4-4x^5+4x^6+14x^8+6x^9-7x^10+x^11)/(1-3x+3x^2-x^3))` -/
def P756940595347120147.Spec : Prop :=
  ∀ n, P756940595347120147.a n = A394292 (n + 1)

theorem P756940595347120147.correct : P756940595347120147.Spec := by
  intro n
  simp only [A394292, Nat.add_sub_cancel]

end A394292

/-!
# A394293: Number of induced cubes in the n X n white bishop graph.

The programs for A394293, the canonical program `A394293.P13869461825174401717` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A394293 has offset 1).

The definition of A394293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A394293.P13869461825174401717

`ogf((3x+x^3)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A394293

/-- `ogf((3x+x^3)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))` -/
def P13869461825174401717.Spec : Prop :=
  ∀ n, P13869461825174401717.a n = A394293 (n + 1)

theorem P13869461825174401717.correct : P13869461825174401717.Spec := by
  intro n
  simp only [A394293, Nat.add_sub_cancel]

end A394293

/-! ## A394293.P15844129642221276303

`(n+2)*(3*((-1)^(n+1)-1)+(n+1)*(n+2)*(n+3))/24`
-/

namespace A394293.P15844129642221276303
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * (3 * ((-1) ^ (n + 1) - 1) + ((n + 1) * (n + 2) * (n + 3) : ℤ)) : ℚ) / 24

end

end A394293.P15844129642221276303

namespace A394293

/-- `(n+2)*(3*((-1)^(n+1)-1)+(n+1)*(n+2)*(n+3))/24` -/
def P15844129642221276303.Spec : Prop :=
  ∀ n, P15844129642221276303.a n = (A394293 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15844129642221276303.correct : P15844129642221276303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394293, Nat.add_sub_cancel, A394293.P15844129642221276303.a, A394293.P13869461825174401717.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A394293

/-! ## A394293.P12973849661824338727

`∑[∑[C(or(1, n+1), 2)]]`
-/

namespace A394293.P12973849661824338727
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 (n + 1)) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394293.P12973849661824338727

namespace A394293

/-- `∑[∑[C(or(1, n+1), 2)]]` -/
def P12973849661824338727.Spec : Prop :=
  ∀ n, (P12973849661824338727.a n : ℤ) = A394293 (n + 1)

end A394293

/-! ## A394293.P15202370618946247685

`∑[∑[∑[n%2*Δ[n²]]]]`
-/

namespace A394293.P15202370618946247685
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * ((f4 (n + 1) : ℤ) - (f4 n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394293.P15202370618946247685

namespace A394293

/-- `∑[∑[∑[n%2*Δ[n²]]]]` -/
def P15202370618946247685.Spec : Prop :=
  ∀ n, P15202370618946247685.a n = A394293 (n + 1)

end A394293

/-! ## A394293.P1039210161278712927

`∑[∑[C(and(1, n)+n+1, 2)]]`
-/

namespace A394293.P1039210161278712927
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.land 1 n + n + 1) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394293.P1039210161278712927

namespace A394293

/-- `∑[∑[C(and(1, n)+n+1, 2)]]` -/
def P1039210161278712927.Spec : Prop :=
  ∀ n, (P1039210161278712927.a n : ℤ) = A394293 (n + 1)

end A394293

/-! ## A394293.P2213336592265565147

`∑[∑[∑[n+2]-lcm(2, n+1)]]`
-/

namespace A394293.P2213336592265565147
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) - (Nat.lcm 2 (n + 1) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394293.P2213336592265565147

namespace A394293

/-- `∑[∑[∑[n+2]-lcm(2, n+1)]]` -/
def P2213336592265565147.Spec : Prop :=
  ∀ n, P2213336592265565147.a n = A394293 (n + 1)

end A394293

/-! ## A394293.P2271662337272431558

`∑[∑[∑[(2*n+1)*and(1, n)]]]`
-/

namespace A394293.P2271662337272431558
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.land 1 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394293.P2271662337272431558

namespace A394293

/-- `∑[∑[∑[(2*n+1)*and(1, n)]]]` -/
def P2271662337272431558.Spec : Prop :=
  ∀ n, (P2271662337272431558.a n : ℤ) = A394293 (n + 1)

end A394293

/-! ## A394293.P10230669629355395935

`A363256(n)-A109622(n)`
-/

namespace A394293.P10230669629355395935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363256 n - A109622 n

end

end A394293.P10230669629355395935

namespace A394293

/-- `A363256(n)-A109622(n)` -/
def P10230669629355395935.Spec : Prop :=
  ∀ n, P10230669629355395935.a n = A394293 (n + 1)

end A394293

/-! ## A394293.P11624593531504158089

`∪[A180324(n), A330805(n)]`
-/

namespace A394293.P11624593531504158089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180324 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330805 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A394293.P11624593531504158089

namespace A394293

/-- `∪[A180324(n), A330805(n)]` -/
def P11624593531504158089.Spec : Prop :=
  ∀ n, (P11624593531504158089.a n : ℤ) = A394293 (n + 1)

end A394293

/-! ## A394293.P468759541032279464

`A394279(n+1)-A027656(n)`
-/

namespace A394293.P468759541032279464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394279 (n + 1) - A027656 n

end

end A394293.P468759541032279464

namespace A394293

/-- `A394279(n+1)-A027656(n)` -/
def P468759541032279464.Spec : Prop :=
  ∀ n, P468759541032279464.a n = A394293 (n + 1)

end A394293

/-! ## A394293.P2623033938735803125

`A206806(n+2)-A053307(n)`
-/

namespace A394293.P2623033938735803125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206806 (n + 2) - A053307 n

end

end A394293.P2623033938735803125

namespace A394293

/-- `A206806(n+2)-A053307(n)` -/
def P2623033938735803125.Spec : Prop :=
  ∀ n, P2623033938735803125.a n = A394293 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2623033938735803125.correct : P2623033938735803125.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394293, Nat.add_sub_cancel, A394293.P2623033938735803125.a, A394293.P13869461825174401717.a, A053307, A053307.P14944530814893750879.a, A206806, A206806.P3429056851838489197.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 3, 0, 1] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 2] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, 1] [1, -2, -1, 4, -1, -2, 1] [1, -1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A394293

/-! ## A394293.P8786509557051601599

`A005712(n+2)-A005997(n+1)`
-/

namespace A394293.P8786509557051601599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005712 (n + 2) - A005997 (n + 1)

end

end A394293.P8786509557051601599

namespace A394293

/-- `A005712(n+2)-A005997(n+1)` -/
def P8786509557051601599.Spec : Prop :=
  ∀ n, P8786509557051601599.a n = A394293 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8786509557051601599.correct : P8786509557051601599.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A394293, Nat.add_sub_cancel, A394293.P8786509557051601599.a, A394293.P13869461825174401717.a, A005712, A005712.P7755511830153947435.a, A005997, A005997.P14310424157802441569.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 3, 0, 1] [1, -3, 1, 5, -5, -1, 3, -1] [1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 8 - 2 = m + 6 by omega, show m + 9 - 2 = m + 7 by omega, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 1, 3, 1] [1, -2, -1, 4, -1, -2, 1] [1, -1] [1, -3, 1, 5, -5, -1, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A394293

/-!
# A394299: a(n) is the numerator of the expected absolute difference of two primes p1, p2 drawn randomly from the interval 2^n <= p < 2^(n+1) without replacement.

The programs for A394299, there is no canonical definition to state claims against.
-/

/-! ## A394299.P7233207614433965205

`A345430(A133602(n))`
-/

namespace A394299.P7233207614433965205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345430 (A133602 n).toNat

end

end A394299.P7233207614433965205

