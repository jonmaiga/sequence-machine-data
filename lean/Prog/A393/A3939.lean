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
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C012
import Seq.B001.C013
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
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A393901: Triangle read by rows: T(n,k) = (2*n + k - 1) * 2^(k-2).

The programs for A393901, the canonical program `A393901.P5729677441842478698` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393901 has offset 1).

The definition of A393901 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393901.P5729677441842478698

`(2*(row(n)+1)+col(n)+1-1)*2^(col(n)-1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393901

/-- `(2*(row(n)+1)+col(n)+1-1)*2^(col(n)-1)` -/
def P5729677441842478698.Spec : Prop :=
  ∀ n, P5729677441842478698.a n = (A393901 (n + 1) : ℚ)

end A393901

/-! ## A393901.P12485630952122330653

`2^(col(n)-1)*(col(n)+2*(row(n)+1))`
-/

namespace A393901.P12485630952122330653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - 1 : ℤ) * (SequenceMachineLib.triCol n + 2 * (SequenceMachineLib.triRow n + 1) : ℚ)

end

end A393901.P12485630952122330653

namespace A393901

/-- `2^(col(n)-1)*(col(n)+2*(row(n)+1))` -/
def P12485630952122330653.Spec : Prop :=
  ∀ n, P12485630952122330653.a n = (A393901 (n + 1) : ℚ)

end A393901

/-! ## A393901.P12902210509525301831

`(row(n)+col(n)/2+1)*A059268(n)`
-/

namespace A393901.P12902210509525301831
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℚ) + (SequenceMachineLib.triCol n : ℚ) / 2 + 1) * (A059268 n : ℚ)

end

end A393901.P12902210509525301831

namespace A393901

/-- `(row(n)+col(n)/2+1)*A059268(n)` -/
def P12902210509525301831.Spec : Prop :=
  ∀ n, P12902210509525301831.a n = (A393901 (n + 1) : ℚ)

end A393901

/-! ## A393901.P10483831104199346391

`A118413(1+n)-A152920(n)`
-/

namespace A393901.P10483831104199346391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118413 (1 + n) - A152920 n

end

end A393901.P10483831104199346391

namespace A393901

/-- `A118413(1+n)-A152920(n)` -/
def P10483831104199346391.Spec : Prop :=
  ∀ n, P10483831104199346391.a n = A393901 (n + 1)

end A393901

/-! ## A393901.P14428757103477658365

`A053218(A245300(n)+1)`
-/

namespace A393901.P14428757103477658365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053218 (A245300 n + 1).toNat

end

end A393901.P14428757103477658365

namespace A393901

/-- `A053218(A245300(n)+1)` -/
def P14428757103477658365.Spec : Prop :=
  ∀ n, P14428757103477658365.a n = A393901 (n + 1)

end A393901

/-!
# A393906: Equivalence classes of clusters of n connected lozenges in the triangular grid.

The programs for A393906, there is no canonical definition to state claims against.
-/

/-! ## A393906.P1041153593113586971

`row(row(A076467(A082579(n))))`
-/

namespace A393906.P1041153593113586971
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (SequenceMachineLib.triRow (A076467 (A082579 n).toNat).toNat)

end

end A393906.P1041153593113586971

/-! ## A393906.P10303875939640254576

`A380377(A000081(2*n+1)-n)`
-/

namespace A393906.P10303875939640254576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380377 (A000081 (2 * n + 1) - (n : ℤ)).toNat

end

end A393906.P10303875939640254576

/-!
# A393907: Number of planar embedding isomorphism classes of the n-Hanoi graph.

The programs for A393907, the canonical program `A393907.P16316879088530982332` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393907 has offset 1).

The definition of A393907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393907.P16316879088530982332

`ogf((1-12x+38x^2-32x^3)/(1-14x+56x^2-64x^3))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393907

/-- `ogf((1-12x+38x^2-32x^3)/(1-14x+56x^2-64x^3))` -/
def P16316879088530982332.Spec : Prop :=
  ∀ n, P16316879088530982332.a n = A393907 (n + 1)

theorem P16316879088530982332.correct : P16316879088530982332.Spec := by
  intro n
  simp only [A393907, Nat.add_sub_cancel]

end A393907

/-! ## A393907.P46058478367440021

`(2^n+1)*(2^n+2)/6*round(2^(n-1))`
-/

namespace A393907.P46058478367440021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n + 1 : ℚ) * ((2 ^ n + 2 : ℚ) / 6) * (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)) : ℚ)

end

end A393907.P46058478367440021

namespace A393907

/-- `(2^n+1)*(2^n+2)/6*round(2^(n-1))` -/
def P46058478367440021.Spec : Prop :=
  ∀ n, P46058478367440021.a n = (A393907 (n + 1) : ℚ)

end A393907

/-! ## A393907.P1274272951275403411

`ceil(A092055(n)/2)`
-/

namespace A393907.P1274272951275403411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A092055 n : ℚ) / 2⌉

end

end A393907.P1274272951275403411

namespace A393907

/-- `ceil(A092055(n)/2)` -/
def P1274272951275403411.Spec : Prop :=
  ∀ n, P1274272951275403411.a n = A393907 (n + 1)

end A393907

/-! ## A393907.P14472552642075224306

`floor((2^n*A007581(n)+1)/2)`
-/

namespace A393907.P14472552642075224306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 ^ n : ℤ) * A007581 n + 1 : ℚ) / 2⌋

end

end A393907.P14472552642075224306

namespace A393907

/-- `floor((2^n*A007581(n)+1)/2)` -/
def P14472552642075224306.Spec : Prop :=
  ∀ n, P14472552642075224306.a n = A393907 (n + 1)

end A393907

/-! ## A393907.P764129973169313177

`lcm(A007581(n), A011782(n))`
-/

namespace A393907.P764129973169313177
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007581 n) (A011782 n)

end

end A393907.P764129973169313177

namespace A393907

/-- `lcm(A007581(n), A011782(n))` -/
def P764129973169313177.Spec : Prop :=
  ∀ n, (P764129973169313177.a n : ℤ) = A393907 (n + 1)

end A393907

/-! ## A393907.P15092545735395177032

`A092055(n)/A001227(A379784(n+1))`
-/

namespace A393907.P15092545735395177032
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092055 n : ℚ) / (A001227 (A379784 (n + 1)).toNat : ℚ)

end

end A393907.P15092545735395177032

namespace A393907

/-- `A092055(n)/A001227(A379784(n+1))` -/
def P15092545735395177032.Spec : Prop :=
  ∀ n, P15092545735395177032.a n = (A393907 (n + 1) : ℚ)

end A393907

/-! ## A393907.P9790472978570679825

`A092055(n)/A020639(A000010(n+2))`
-/

namespace A393907.P9790472978570679825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092055 n : ℚ) / (A020639 (A000010 (n + 2)).toNat : ℚ)

end

end A393907.P9790472978570679825

namespace A393907

/-- `A092055(n)/A020639(A000010(n+2))` -/
def P9790472978570679825.Spec : Prop :=
  ∀ n, P9790472978570679825.a n = (A393907 (n + 1) : ℚ)

end A393907

/-! ## A393907.P3928599781704419319

`A000079(n)*A007581(n)/A040000(n)`
-/

namespace A393907.P3928599781704419319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n * A007581 n : ℚ) / (A040000 n : ℚ)

end

end A393907.P3928599781704419319

namespace A393907

/-- `A000079(n)*A007581(n)/A040000(n)` -/
def P3928599781704419319.Spec : Prop :=
  ∀ n, P3928599781704419319.a n = (A393907 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P3928599781704419319.correct : P3928599781704419319.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A393907] [A393907.P3928599781704419319.a, A393907.P16316879088530982332.a] [A000079, A000079.P10855139691139572931.a, A007581, A007581.P15232168184730947590.a, A040000, A040000.P13981935369101830614.a]

end A393907

/-! ## A393907.P1659688965411968115

`ceil(C(2^n+2, 3)/2)`
-/

namespace A393907.P1659688965411968115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (2 ^ n + 2) 3 : ℚ) / 2⌉

end

end A393907.P1659688965411968115

namespace A393907

/-- `ceil(C(2^n+2, 3)/2)` -/
def P1659688965411968115.Spec : Prop :=
  ∀ n, P1659688965411968115.a n = A393907 (n + 1)

end A393907

/-! ## A393907.P8511297502312285394

`C(2+2^n, 3)/A040000(n)`
-/

namespace A393907.P8511297502312285394
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 + 2 ^ n) 3 : ℚ) / (A040000 n : ℚ)

end

end A393907.P8511297502312285394

namespace A393907

/-- `C(2+2^n, 3)/A040000(n)` -/
def P8511297502312285394.Spec : Prop :=
  ∀ n, P8511297502312285394.a n = (A393907 (n + 1) : ℚ)

end A393907

/-! ## A393907.P7944427724043008435

`A092055(n)/A001227(A333542(n+1))`
-/

namespace A393907.P7944427724043008435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092055 n : ℚ) / (A001227 (A333542 (n + 1)).toNat : ℚ)

end

end A393907.P7944427724043008435

namespace A393907

/-- `A092055(n)/A001227(A333542(n+1))` -/
def P7944427724043008435.Spec : Prop :=
  ∀ n, P7944427724043008435.a n = (A393907 (n + 1) : ℚ)

end A393907

/-!
# A393908: a(n) = Sum_{i=0..n} Sum_{j=0..i} binomial(n+2*i,3*i) * binomial(i+2*j,3*j).

The programs for A393908, the canonical program `A393908.P2408239654743318482` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393908 has offset 0).

The definition of A393908 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393908.P2408239654743318482

`ogf((1-10x+39x^2-78x^3+91x^4-66x^5+30x^6-8x^7+x^8)/(1-13x+63x^2-154x^3+215x^4-189x^5+108x^6-40x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393908

/-- `ogf((1-10x+39x^2-78x^3+91x^4-66x^5+30x^6-8x^7+x^8)/(1-13x+63x^2-154x^3+215x^4-189x^5+108x^6-40x^7+9x^8-x^9))` -/
def P2408239654743318482.Spec : Prop :=
  ∀ n, P2408239654743318482.a n = A393908 n

theorem P2408239654743318482.correct : P2408239654743318482.Spec := by
  intro n
  simp only [A393908]

end A393908

/-! ## A393908.P8754075972268564533

`A314257(a(n-1))-3` with `a(0)=1, a(1)=3`
-/

namespace A393908.P8754075972268564533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A314257 (a (n - 1)).toNat - 3

end

end A393908.P8754075972268564533

namespace A393908

/-- `A314257(a(n-1))-3` -/
def P8754075972268564533.Spec : Prop :=
  ∀ n, P8754075972268564533.a n = A393908 n

end A393908

/-!
# A393911: a(n) = 1 + n*(n+1)/2 + Sum_{k=0..n-1} a(k) * a(n-1-k).

The programs for A393911, there is no canonical definition to state claims against.
-/

/-! ## A393911.P5208993951737768990

`A398691(A151164(n))`
-/

namespace A393911.P5208993951737768990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398691 (A151164 n).toNat

end

end A393911.P5208993951737768990

/-! ## A393911.P16188302659021185836

`A008616(A016269(n))+A000069(n+1)`
-/

namespace A393911.P16188302659021185836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A016269 n).toNat + A000069 (n + 1)

end

end A393911.P16188302659021185836

/-!
# A393912: a(n) = 1 + binomial(n+2,3) + Sum_{k=0..n-1} a(k) * a(n-1-k).

The programs for A393912, there is no canonical definition to state claims against.
-/

/-! ## A393912.P6400295232045101241

`or(A020988(n), A111900(A006880(n)))`
-/

namespace A393912.P6400295232045101241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A020988 n) (A111900 (A006880 n).toNat)

end

end A393912.P6400295232045101241

/-!
# A393913: a(n) = 1 + n^2 + Sum_{k=0..n-1} a(k) * a(n-1-k).

The programs for A393913, there is no canonical definition to state claims against.
-/

/-! ## A393913.P12289500546105907870

`A130371(A149066(n+1))`
-/

namespace A393913.P12289500546105907870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130371 (A149066 (n + 1)).toNat

end

end A393913.P12289500546105907870

/-! ## A393913.P8016093123543365152

`A226535(A322843(2*n+2))²+A001077(A001096(n))+n`
-/

namespace A393913.P8016093123543365152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226535 (A322843 (2 * n + 2)).toNat ^ 2 + (A001077 (A001096 n).toNat + (n : ℤ))

end

end A393913.P8016093123543365152

/-!
# A393914: Numbers k such that A008472(k) is coprime to A001414(k).

The programs for A393914, there is no canonical definition to state claims against.
-/

/-! ## A393914.P9729090685970967397

`filter[A362618(n+1), A355447(#)]`
-/

namespace A393914.P9729090685970967397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362618 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A393914.P9729090685970967397

/-! ## A393914.P8547831608974680310

`∩[A059404(n+1), A362618(n+1)]`
-/

namespace A393914.P8547831608974680310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393914.P8547831608974680310

/-! ## A393914.P4437545126718940045

`∩[A126706(n+1), A362618(n+1)]`
-/

namespace A393914.P4437545126718940045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126706 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393914.P4437545126718940045

/-! ## A393914.P11316506940158254649

`∩[A303946(n+1), A362618(n+1)]`
-/

namespace A393914.P11316506940158254649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393914.P11316506940158254649

/-! ## A393914.P10090564317734288179

`∩[A323055(n+1), A362618(n+1)]`
-/

namespace A393914.P10090564317734288179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323055 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362618 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393914.P10090564317734288179

/-!
# A393915: a(n) = Sum_{k=0..n} binomial(n,k)^2 * binomial(2*k,k) * k!.

The programs for A393915, the canonical program `A393915.P2780476472627507345` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393915 has offset 0).

The definition of A393915 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)²*C(2*#, #)*#!]` (program `A393915.P2780476472627507345`, by `A393915.P2780476472627507345.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393915.P2780476472627507345

`∑{#}[n, C(n, #)²*C(2*#, #)*#!]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393915

/-- `∑{#}[n, C(n, #)²*C(2*#, #)*#!]` -/
def P2780476472627507345.Spec : Prop :=
  ∀ n, (P2780476472627507345.a n : ℤ) = A393915 n

theorem P2780476472627507345.correct : P2780476472627507345.Spec := by
  intro n
  simp only [A393915]

end A393915

/-!
# A393917: Number of primes strictly between (prime(n) + prime(n+1)) and (prime(n) * prime(n+1)).

The programs for A393917, the canonical program `A393917.P7977796838059119531` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393917 has offset 1).

The definition of A393917 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393917.P7977796838059119531

`A000720(A006094(n+1))-A000720(A001043(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A393917

/-- `A000720(A006094(n+1))-A000720(A001043(n+1))` -/
def P7977796838059119531.Spec : Prop :=
  ∀ n, P7977796838059119531.a n = A393917 (n + 1)

theorem P7977796838059119531.correct : P7977796838059119531.Spec := by
  intro n
  simp only [A393917, Nat.add_sub_cancel]

end A393917

/-! ## A393917.P14923226935163139265

`A000720(A000040(n+1)*A000040(n+2))-A000720(A000040(n+1)+A000040(n+2))`
-/

namespace A393917.P14923226935163139265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A000040 (n + 1) * A000040 (n + 2)).toNat - A000720 (A000040 (n + 1) + A000040 (n + 2)).toNat

end

end A393917.P14923226935163139265

namespace A393917

/-- `A000720(A000040(n+1)*A000040(n+2))-A000720(A000040(n+1)+A000040(n+2))` -/
def P14923226935163139265.Spec : Prop :=
  ∀ n, P14923226935163139265.a n = A393917 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14923226935163139265.correct : P14923226935163139265.Spec := by
  sequence_tactic Tactics.offset_window_closers [A393917] [A393917.P14923226935163139265.a, A393917.P7977796838059119531.a] []

end A393917

/-!
# A393918: Triangle read by rows: T(n, k) is the number of compositions of n into parts at least k.

The programs for A393918, there is no canonical definition to state claims against.
-/

/-! ## A393918.P9268759667005371468

`A099238(∑[2*n]%comp[∑[n]])`
-/

namespace A393918.P9268759667005371468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099238 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A393918.P9268759667005371468

/-! ## A393918.P5650706529543887736

`A025482(A176088(n))`
-/

namespace A393918.P5650706529543887736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025482 (A176088 n).toNat

end

end A393918.P5650706529543887736

/-! ## A393918.P3247316050404789912

`A328368(A282988(n+1))`
-/

namespace A393918.P3247316050404789912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328368 (A282988 (n + 1)).toNat

end

end A393918.P3247316050404789912

/-!
# A393920: Number of full subcategories of the category of finite dimensional linear representations of a totally ordered set with n elements (over any field) that are closed under extensions and direct summands.

The programs for A393920, there is no canonical definition to state claims against.
-/

/-! ## A393920.P16584369454217746458

`A356118(n+2)+A293959(A000578(n))`
-/

namespace A393920.P16584369454217746458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356118 (n + 2) + A293959 (A000578 n).toNat

end

end A393920.P16584369454217746458

/-!
# A393921: Number of ordered set partitions of [n] whose set of block sizes covers an initial interval.

The programs for A393921, there is no canonical definition to state claims against.
-/

/-! ## A393921.P4926590380861482748

`A004277(A000009(n)*A059838(n))`
-/

namespace A393921.P4926590380861482748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A000009 n * A059838 n).toNat

end

end A393921.P4926590380861482748

/-! ## A393921.P15365944355621894935

`A129314(A001006(n))`
-/

namespace A393921.P15365944355621894935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129314 (A001006 n).toNat

end

end A393921.P15365944355621894935

/-!
# A393923: Product of numbers k <= n that have the same squarefree kernel as n.

The programs for A393923, there is no canonical definition to state claims against.
-/

/-! ## A393923.P9879859570566337687

`(n+1)*a(A285328(n+1)-1)` with `a(0)=1`
-/

namespace A393923.P9879859570566337687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (A285328 (n + 1) - 1).toNat

end

end A393923.P9879859570566337687

/-!
# A393924: Numbers that are either squarefree or squareful.

The programs for A393924, the canonical program `A393924.P7342010753863818337` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393924 has offset 1).

The definition of A393924 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393924.P7342010753863818337

`eq[0, A389905(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A393924

/-- `eq[0, A389905(n+1)]+1` -/
def P7342010753863818337.Spec : Prop :=
  ∀ n, (P7342010753863818337.a n : ℤ) = A393924 (n + 1)

theorem P7342010753863818337.correct : P7342010753863818337.Spec := by
  intro n
  simp only [A393924, Nat.add_sub_cancel]

end A393924

/-! ## A393924.P6662919419440981592

`lt[A389905(1+n), 1]+1`
-/

namespace A393924.P6662919419440981592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389905 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A393924.P6662919419440981592

namespace A393924

/-- `lt[A389905(1+n), 1]+1` -/
def P6662919419440981592.Spec : Prop :=
  ∀ n, (P6662919419440981592.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P5923429905376833252

`1+comp[A332785(n+1)-1]`
-/

namespace A393924.P5923429905376833252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A393924.P5923429905376833252

namespace A393924

/-- `1+comp[A332785(n+1)-1]` -/
def P5923429905376833252.Spec : Prop :=
  ∀ n, (P5923429905376833252.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P610792003943423343

`record[gcd(n, A326186(1+n))+1]`
-/

namespace A393924.P610792003943423343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A326186 (1 + n)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393924.P610792003943423343

namespace A393924

/-- `record[gcd(n, A326186(1+n))+1]` -/
def P610792003943423343.Spec : Prop :=
  ∀ n, (P610792003943423343.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P14440759718927249313

`∪[comp[A105570(n)], A001694(n+1)]`
-/

namespace A393924.P14440759718927249313
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A393924.P14440759718927249313

namespace A393924

/-- `∪[comp[A105570(n)], A001694(n+1)]` -/
def P14440759718927249313.Spec : Prop :=
  ∀ n, (P14440759718927249313.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P4800319645649177867

`∪[A001694(n+1), A005117(n+1)]`
-/

namespace A393924.P4800319645649177867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A393924.P4800319645649177867

namespace A393924

/-- `∪[A001694(n+1), A005117(n+1)]` -/
def P4800319645649177867.Spec : Prop :=
  ∀ n, (P4800319645649177867.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P11586286860711327585

`∪[A001694(n+1), A303554(n+1)]`
-/

namespace A393924.P11586286860711327585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303554 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A393924.P11586286860711327585

namespace A393924

/-- `∪[A001694(n+1), A303554(n+1)]` -/
def P11586286860711327585.Spec : Prop :=
  ∀ n, (P11586286860711327585.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P11021692712126126655

`comp[A397128(n+1)-1]+1`
-/

namespace A393924.P11021692712126126655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397128 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A393924.P11021692712126126655

namespace A393924

/-- `comp[A397128(n+1)-1]+1` -/
def P11021692712126126655.Spec : Prop :=
  ∀ n, (P11021692712126126655.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P12350235505453720954

`lt[col(A086971(n+1))-2, -1]+1`
-/

namespace A393924.P12350235505453720954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol (A086971 (n + 1)).toNat : ℤ) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A393924.P12350235505453720954

namespace A393924

/-- `lt[col(A086971(n+1))-2, -1]+1` -/
def P12350235505453720954.Spec : Prop :=
  ∀ n, (P12350235505453720954.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P17217790299486087934

`lt[A003557(n+1)²%(n+1), 2]+1`
-/

namespace A393924.P17217790299486087934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003557 (n + 1) ^ 2) (n + 1 : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A393924.P17217790299486087934

namespace A393924

/-- `lt[A003557(n+1)²%(n+1), 2]+1` -/
def P17217790299486087934.Spec : Prop :=
  ∀ n, (P17217790299486087934.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P188155519867473050

`lt[A001221(A073184(n+1)), 2]+1`
-/

namespace A393924.P188155519867473050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A073184 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A393924.P188155519867473050

namespace A393924

/-- `lt[A001221(A073184(n+1)), 2]+1` -/
def P188155519867473050.Spec : Prop :=
  ∀ n, (P188155519867473050.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P5732733489387129115

`comp[A105570(A052485(n+1))]`
-/

namespace A393924.P5732733489387129115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A052485 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A393924.P5732733489387129115

namespace A393924

/-- `comp[A105570(A052485(n+1))]` -/
def P5732733489387129115.Spec : Prop :=
  ∀ n, (P5732733489387129115.a n : ℤ) = A393924 (n + 1)

end A393924

/-! ## A393924.P18436002508773274569

`comp[A105570(A352793(n+1))]`
-/

namespace A393924.P18436002508773274569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A352793 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A393924.P18436002508773274569

namespace A393924

/-- `comp[A105570(A352793(n+1))]` -/
def P18436002508773274569.Spec : Prop :=
  ∀ n, (P18436002508773274569.a n : ℤ) = A393924 (n + 1)

end A393924

/-!
# A393925: Number of transitive relations on an n-set with exactly eight ordered pairs.

The programs for A393925, there is no canonical definition to state claims against.
-/

/-! ## A393925.P1447469730151231452

`A395544(n)-A395093(n)`
-/

namespace A393925.P1447469730151231452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395544 n - A395093 n

end

end A393925.P1447469730151231452

/-! ## A393925.P8205842311368753343

`A395544(n)-(A394769(n)+A392460(n))`
-/

namespace A393925.P8205842311368753343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395544 n - (A394769 n + A392460 n)

end

end A393925.P8205842311368753343

/-!
# A393926: a(0) = 1; a(n) = 3 - 2*n + Sum_{k=0..n-1} a(k) * a(n-1-k).

The programs for A393926, there is no canonical definition to state claims against.
-/

/-! ## A393926.P9311964283828937871

`A156562(A086613(n))`
-/

namespace A393926.P9311964283828937871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156562 (A086613 n).toNat

end

end A393926.P9311964283828937871

/-! ## A393926.P5929253225012007311

`A154099(A150773(n))`
-/

namespace A393926.P5929253225012007311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154099 (A150773 n).toNat

end

end A393926.P5929253225012007311

/-! ## A393926.P5745641033897557834

`A089610(A149474(n+1))`
-/

namespace A393926.P5745641033897557834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089610 (A149474 (n + 1)).toNat

end

end A393926.P5745641033897557834

/-!
# A393929: a(n) is the sum of divisors of n whose decimal representation is not a substring of the decimal representation of n.

The programs for A393929, there is no canonical definition to state claims against.
-/

/-! ## A393929.P5515882912701136020

`A000203(n+1)-A355620(n+1)`
-/

namespace A393929.P5515882912701136020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A355620 (n + 1)

end

end A393929.P5515882912701136020

/-! ## A393929.P9478413838499933131

`abs(A143348(n+1))-A355620(n+1)`
-/

namespace A393929.P9478413838499933131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A143348 (n + 1)| - A355620 (n + 1)

end

end A393929.P9478413838499933131

/-! ## A393929.P8488359826734932683

`A245092(A005408(n))-A355620(n+1)`
-/

namespace A393929.P8488359826734932683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A005408 n).toNat - A355620 (n + 1)

end

end A393929.P8488359826734932683

/-! ## A393929.P7795635525495882301

`A000203(n+1)-record[A202205(2*n+1)]`
-/

namespace A393929.P7795635525495882301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202205 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393929.P7795635525495882301

/-! ## A393929.P3717514157606457784

`A000203(n+1)-A357630(A341660(n+1))`
-/

namespace A393929.P3717514157606457784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) - A357630 (A341660 (n + 1)).toNat

end

end A393929.P3717514157606457784

/-!
# A393930: a(0) = 0, a(1) = 1; a(n) = n! * [x^n] (1/n)^2 * exp(n*x) * Sum_{k=1..n-1} a(k)*x^k/k!.

The programs for A393930, there is no canonical definition to state claims against.
-/

/-! ## A393930.P8027831541011334314

`A071840(∑{#}[A176006(n), #])`
-/

namespace A393930.P8027831541011334314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176006 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071840 (∑ k ∈ Finset.range (f1 n + 1).toNat, k)

end

end A393930.P8027831541011334314

/-! ## A393930.P1033229696751895027

`A165190(∑[∑[A006882(2*n)]])`
-/

namespace A393930.P1033229696751895027
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A393930.P1033229696751895027

/-!
# A393932: Start with a point at (0,0). At each iteration, add a new point by going one step up or to the right from the current point, choosing the option that gives the least maximum number of points on a line through the new point. In case of ties, compare the number of points on the line with the next largest number of points, etc. If there is still a tie, go to the right. a(n) is 0 if the n-th step is to the right, 1 if the step is upwards.

The programs for A393932, there is no canonical definition to state claims against.
-/

/-! ## A393932.P10137966706220211779

`A288600(A090568(3*n+1)+A031215(n+1))`
-/

namespace A393932.P10137966706220211779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288600 (A090568 (3 * n + 1) + A031215 (n + 1)).toNat

end

end A393932.P10137966706220211779

/-! ## A393932.P2669819202955654609

`A190198(or(A013929(n+1), A356851(3*n+5)))`
-/

namespace A393932.P2669819202955654609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190198 (Int.lor (A013929 (n + 1)) (A356851 (3 * n + 5))).toNat

end

end A393932.P2669819202955654609

/-! ## A393932.P9829149819769031354

`A030190(A161680(2*n+1)+A119894(2*n+5))`
-/

namespace A393932.P9829149819769031354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030190 (A161680 (2 * n + 1) + A119894 (2 * n + 5)).toNat

end

end A393932.P9829149819769031354

/-! ## A393932.P8463746807302724962

`A266716(A116503(n+2))`
-/

namespace A393932.P8463746807302724962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266716 (A116503 (n + 2)).toNat

end

end A393932.P8463746807302724962

/-! ## A393932.P8434660523710331281

`A392736(A003144(3*n+2)*A129594(3*n+4))`
-/

namespace A393932.P8434660523710331281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392736 (A003144 (3 * n + 2) * A129594 (3 * n + 4)).toNat

end

end A393932.P8434660523710331281

/-!
# A393933: Start with a point at (0,0,0). At each iteration, add a new point by increasing one of the coordinates of the current point by 1, choosing the option that gives the least maximum number of points on a line through the new point. In case of ties, compare the number of points on the line with the next largest number of points, etc. If there is still a tie, choose the first among the optimal coordinates. a(n) is the zero-based index of the coordinate that is increased in the n-th step.

The programs for A393933, there is no canonical definition to state claims against.
-/

/-! ## A393933.P2463582056299380275

`A383004(n+1)+char[A383026(2*(n+2))]`
-/

namespace A393933.P2463582056299380275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383026 (2 * (n + 2))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383004 (n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A393933.P2463582056299380275

/-! ## A393933.P15310454242538994242

`A383004(n+1)+A070109(A015623(2*n+5))`
-/

namespace A393933.P15310454242538994242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383004 (n + 1) + A070109 (A015623 (2 * n + 5)).toNat

end

end A393933.P15310454242538994242

/-!
# A393934: Array T(n,k) read by antidiagonals, n,k >= 1: Start with a point at the origin of the n-dimensional grid. At each iteration, add a new point by increasing one of the coordinates of the current point by 1, choosing the option that gives the least maximum number of points on a line through the new point. In case of ties, compare the number of points on the line with the next largest number of points, etc. If there is still a tie, choose the first among the optimal coordinates. T(n,k) is the zero-based index of the coordinate that is increased in the k-th step.

The programs for A393934, there is no canonical definition to state claims against.
-/

/-! ## A393934.P612275827699589683

`A330166(A378112(n+1))`
-/

namespace A393934.P612275827699589683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330166 (A378112 (n + 1)).toNat

end

end A393934.P612275827699589683

/-! ## A393934.P4603609439270842206

`val(A134033(n+1), 2)`
-/

namespace A393934.P4603609439270842206
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A134033 (n + 1)).toNat 2

end

end A393934.P4603609439270842206

/-! ## A393934.P15803238939446502917

`A007814(A134033(n+1))`
-/

namespace A393934.P15803238939446502917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A134033 (n + 1)).toNat

end

end A393934.P15803238939446502917

/-! ## A393934.P7529896311387820766

`A000073(gcd(A011782(n), A134033(n+1)))`
-/

namespace A393934.P7529896311387820766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (Int.gcd (A011782 n) (A134033 (n + 1)))

end

end A393934.P7529896311387820766

/-! ## A393934.P16750932172249368423

`(A379298(n+1)%A195962(3*n+2))%A001227(n+1)`
-/

namespace A393934.P16750932172249368423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A379298 (n + 1)) (A195962 (3 * n + 2))) (A001227 (n + 1))

end

end A393934.P16750932172249368423

/-!
# A393936: a(n) is the number of points that have been added when n collinear points first appear in the path defined in A393933.

The programs for A393936, there is no canonical definition to state claims against.
-/

/-! ## A393936.P7122898076331492883

`A378307(A088052(n))`
-/

namespace A393936.P7122898076331492883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378307 (A088052 n).toNat

end

end A393936.P7122898076331492883

/-!
# A393938: Triangle read by rows: T(n,k) is the number of free polycubes with n cells, where the maximum number of collinear cell centers is k; 1 <= k <= n.

The programs for A393938, there is no canonical definition to state claims against.
-/

/-! ## A393938.P5718880266408315111

`lcm(A106566(n), A118668(A279623(n)))`
-/

namespace A393938.P5718880266408315111
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A106566 n) (A118668 (A279623 n).toNat)

end

end A393938.P5718880266408315111

/-! ## A393938.P288299700441060817

`A066099(A318763(n+1))*A106566(n)`
-/

namespace A393938.P288299700441060817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A318763 (n + 1)).toNat * A106566 n

end

end A393938.P288299700441060817

/-! ## A393938.P4464863080945308292

`A066099(A318763(n+1))*A147746(n)`
-/

namespace A393938.P4464863080945308292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A318763 (n + 1)).toNat * A147746 n

end

end A393938.P4464863080945308292

/-! ## A393938.P7965995471147937329

`∑{e}[A031973(A256130(n)), #]`
-/

namespace A393938.P7965995471147937329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031973 (A256130 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A393938.P7965995471147937329

/-! ## A393938.P15680201594144234200

`A380841(n)%(A048373(2*n+1)%22)`
-/

namespace A393938.P15680201594144234200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A380841 n) (Int.tmod (A048373 (2 * n + 1)) 22)

end

end A393938.P15680201594144234200

/-!
# A393939: Number of free polycubes with n cells such that pairs of cell centers determine the largest possible number (A394394(n)) of distinct lines.

The programs for A393939, there is no canonical definition to state claims against.
-/

/-! ## A393939.P1125159405416086359

`A393938(C(n+1, 2)+1)+A393938(C(n+1, 2)+2)`
-/

namespace A393939.P1125159405416086359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393938 (Nat.choose (n + 1) 2 + 1) + A393938 (Nat.choose (n + 1) 2 + 2)

end

end A393939.P1125159405416086359

/-! ## A393939.P9666310926532965561

`A393938(A133263(n))`
-/

namespace A393939.P9666310926532965561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393938 (A133263 n).toNat

end

end A393939.P9666310926532965561

/-!
# A393941: Achilles numbers whose prime power factors have distinct exponents.

The programs for A393941, there is no canonical definition to state claims against.
-/

/-! ## A393941.P15223954864696895508

`filter[A052486(n+1), A327500(#)]`
-/

namespace A393941.P15223954864696895508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327500 (f1 j).toNat = 1) n)

end

end A393941.P15223954864696895508

/-! ## A393941.P12073719105979207156

`filter[A052486(1+n), A351564(#)]`
-/

namespace A393941.P12073719105979207156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A351564 (f1 j).toNat = 1) n)

end

end A393941.P12073719105979207156

/-!
# A393944: Number of subsets of [n] in which exactly one third of the elements are primes and one third of the elements are squares.

The programs for A393944, there is no canonical definition to state claims against.
-/

/-! ## A393944.P1681833052140324049

`A132075(A146131(n+1))`
-/

namespace A393944.P1681833052140324049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132075 (A146131 (n + 1)).toNat

end

end A393944.P1681833052140324049

/-!
# A393945: Number of binary words of length n with an even number of occurrences of subword 101.

The programs for A393945, the canonical program `A393945.P3874364795812403129` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393945 has offset 0).

The definition of A393945 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393945.P3874364795812403129

`ogf((1-2x+2x^2-3x^3)/(1-4x+6x^2-6x^3+4x^4))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393945

/-- `ogf((1-2x+2x^2-3x^3)/(1-4x+6x^2-6x^3+4x^4))` -/
def P3874364795812403129.Spec : Prop :=
  ∀ n, P3874364795812403129.a n = A393945 n

theorem P3874364795812403129.correct : P3874364795812403129.Spec := by
  intro n
  simp only [A393945]

end A393945

/-! ## A393945.P2240198450366095358

`A104767(n)+A011782(n)`
-/

namespace A393945.P2240198450366095358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104767 n + A011782 n

end

end A393945.P2240198450366095358

namespace A393945

/-- `A104767(n)+A011782(n)` -/
def P2240198450366095358.Spec : Prop :=
  ∀ n, P2240198450366095358.a n = A393945 n

end A393945

/-! ## A393945.P9144481944881889312

`A216256(A148403(n+1))`
-/

namespace A393945.P9144481944881889312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216256 (A148403 (n + 1)).toNat

end

end A393945.P9144481944881889312

namespace A393945

/-- `A216256(A148403(n+1))` -/
def P9144481944881889312.Spec : Prop :=
  ∀ n, P9144481944881889312.a n = A393945 n

end A393945

/-! ## A393945.P16555023952762478095

`A172471(A050383(n+2))`
-/

namespace A393945.P16555023952762478095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172471 (A050383 (n + 2)).toNat

end

end A393945.P16555023952762478095

namespace A393945

/-- `A172471(A050383(n+2))` -/
def P16555023952762478095.Spec : Prop :=
  ∀ n, P16555023952762478095.a n = A393945 n

end A393945

/-!
# A393946: Numbers that are neither squarefree nor squareful, with prime power factor exponents that are pairwise coprime.

The programs for A393946, there is no canonical definition to state claims against.
-/

/-! ## A393946.P5572170558396493381

`A052410(A392069(1+n))`
-/

namespace A393946.P5572170558396493381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A392069 (1 + n)).toNat

end

end A393946.P5572170558396493381

/-! ## A393946.P7597043520948927641

`filter[A359470(1+n), A132350(#)]`
-/

namespace A393946.P7597043520948927641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359470 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A132350 (f1 j).toNat = 1) n)

end

end A393946.P7597043520948927641

/-! ## A393946.P9539592420722515645

`filter[A359470(1+n), A389905(#)]`
-/

namespace A393946.P9539592420722515645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359470 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A389905 (f1 j).toNat = 1) n)

end

end A393946.P9539592420722515645

/-! ## A393946.P8530325826895290725

`∩[A007916(n+1), A359470(n+1)]`
-/

namespace A393946.P8530325826895290725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007916 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359470 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393946.P8530325826895290725

/-! ## A393946.P11161680531852906868

`∩[A303946(n+1), A359470(n+1)]`
-/

namespace A393946.P11161680531852906868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359470 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393946.P11161680531852906868

/-!
# A393947: Numbers that are neither squarefree nor squareful with prime power factor exponents that are not all pairwise coprime.

The programs for A393947, the canonical program `A393947.P11959120361459312155` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393947 has offset 1).

The definition of A393947 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2056 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393947.P11959120361459312155

`filter[A072413(n+1), A389905(#)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A393947

/-- `filter[A072413(n+1), A389905(#)]` -/
def P11959120361459312155.Spec : Prop :=
  ∀ n, P11959120361459312155.a n = A393947 (n + 1)

theorem P11959120361459312155.correct : P11959120361459312155.Spec := by
  intro n
  simp only [A393947, Nat.add_sub_cancel]

end A393947

/-! ## A393947.P7322134433563890580

`∩[A072413(n+1), A390949(n+1)]`
-/

namespace A393947.P7322134433563890580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390949 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393947.P7322134433563890580

namespace A393947

/-- `∩[A072413(n+1), A390949(n+1)]` -/
def P7322134433563890580.Spec : Prop :=
  ∀ n, (P7322134433563890580.a n : ℤ) = A393947 (n + 1)

end A393947

/-! ## A393947.P1251776909796496506

`∩[A072413(n+1), A332785(n+1)]`
-/

namespace A393947.P1251776909796496506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393947.P1251776909796496506

namespace A393947

/-- `∩[A072413(n+1), A332785(n+1)]` -/
def P1251776909796496506.Spec : Prop :=
  ∀ n, (P1251776909796496506.a n : ℤ) = A393947 (n + 1)

end A393947

/-!
# A393954: Expansion of ( 1 + Series_Reversion( x*(1-2*x-x^2) ) )^2.

The programs for A393954, there is no canonical definition to state claims against.
-/

/-! ## A393954.P7589098937213835890

`∑{#}[n, A192945(#)*A192945(n-#)]`
-/

namespace A393954.P7589098937213835890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A192945 k * A192945 (n - k)

end

end A393954.P7589098937213835890

/-! ## A393954.P1156174516365937479

`A030530(3^A278453(n+1))`
-/

namespace A393954.P1156174516365937479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030530 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A278453 (n + 1) : ℤ))).toNat

end

end A393954.P1156174516365937479

/-!
# A393955: Expansion of e.g.f. ( 1 + Series_Reversion( x*exp(-x*(2+x)) ) )^2.

The programs for A393955, there is no canonical definition to state claims against.
-/

/-! ## A393955.P4805990421414336246

`A249818(A248471(n))+n`
-/

namespace A393955.P4805990421414336246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249818 (A248471 n).toNat + (n : ℤ)

end

end A393955.P4805990421414336246

/-!
# A393957: Number of bipartite non-complete simple games with a maximal number of minimal winning pairs.

The programs for A393957, the canonical program `A393957.P14878393042655647116` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393957 has offset 1).

The definition of A393957 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393957.P14878393042655647116

`ogf((x^3+4x^4-x^5-x^8)/(1-4x^2+6x^4-4x^6+x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393957

/-- `ogf((x^3+4x^4-x^5-x^8)/(1-4x^2+6x^4-4x^6+x^8))` -/
def P14878393042655647116.Spec : Prop :=
  ∀ n, P14878393042655647116.a n = A393957 (n + 1)

theorem P14878393042655647116.correct : P14878393042655647116.Spec := by
  intro n
  simp only [A393957, Nat.add_sub_cancel]

end A393957

/-!
# A393959: G.f. A(x) satisfies A(x) = 1 - E^2(log(1 - x*A(x))), where E is the Euler operator x*d/dx.

The programs for A393959, there is no canonical definition to state claims against.
-/

/-! ## A393959.P12263994473436769953

`((2^n)%2+n)*A393136(n)`
-/

namespace A393959.P12263994473436769953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n % 2 + n : ℕ) : ℤ) * A393136 n

end

end A393959.P12263994473436769953

/-! ## A393959.P5029997667984213710

`A123108(2*n)*A393136(n)`
-/

namespace A393959.P5029997667984213710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (2 * n) * A393136 n

end

end A393959.P5029997667984213710

/-! ## A393959.P13168539344977421451

`A070939(A006210(n+1))*A393136(n)`
-/

namespace A393959.P13168539344977421451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A006210 (n + 1)).toNat * A393136 n

end

end A393959.P13168539344977421451

/-! ## A393959.P6973717487777328318

`A050431(A000244(n))*A393136(n)`
-/

namespace A393959.P6973717487777328318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050431 (A000244 n).toNat * A393136 n

end

end A393959.P6973717487777328318

/-!
# A393966: Numbers k which are not divisible by their digital root A010888(k).

The programs for A393966, the canonical program `A393966.P17334113040274682572` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393966 has offset 1).

The definition of A393966 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393966.P17334113040274682572

`lt[n, lcm(n, dr(n))]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393966

/-- `lt[n, lcm(n, dr(n))]` -/
def P17334113040274682572.Spec : Prop :=
  ∀ n, (P17334113040274682572.a n : ℤ) = A393966 (n + 1)

theorem P17334113040274682572.correct : P17334113040274682572.Spec := by
  intro n
  simp only [A393966, Nat.add_sub_cancel]

end A393966

/-! ## A393966.P3981923392072041873

`comp[A064807(n+1)-1]+1`
-/

namespace A393966.P3981923392072041873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064807 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A393966.P3981923392072041873

namespace A393966

/-- `comp[A064807(n+1)-1]+1` -/
def P3981923392072041873.Spec : Prop :=
  ∀ n, (P3981923392072041873.a n : ℤ) = A393966 (n + 1)

end A393966

/-!
# A393970: Number of partitions p of n into distinct parts such that max(p) < 3*min(p).

The programs for A393970, there is no canonical definition to state claims against.
-/

/-! ## A393970.P10811745058513146913

`A393971(n+1)-A241063(n+1)`
-/

namespace A393970.P10811745058513146913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393971 (n + 1) - A241063 (n + 1)

end

end A393970.P10811745058513146913

/-! ## A393970.P17947542602473460942

`A000009(n+1)-A393986(n+1)`
-/

namespace A393970.P17947542602473460942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (n + 1) - A393986 (n + 1)

end

end A393970.P17947542602473460942

/-! ## A393970.P5297381279006743846

`A240874(n+1)+A241036(n+1)-A393986(n+1)`
-/

namespace A393970.P5297381279006743846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240874 (n + 1) + (A241036 (n + 1) - A393986 (n + 1))

end

end A393970.P5297381279006743846

/-! ## A393970.P1677290451711349803

`A393971(n+1)+A393985(n+1)-A393986(n+1)`
-/

namespace A393970.P1677290451711349803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393971 (n + 1) + (A393985 (n + 1) - A393986 (n + 1))

end

end A393970.P1677290451711349803

/-! ## A393970.P9586088960203450809

`A216763(A288338(n))`
-/

namespace A393970.P9586088960203450809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216763 (A288338 n).toNat

end

end A393970.P9586088960203450809

/-!
# A393971: Number of partitions p of n into distinct parts such that max(p) <= 3*min(p).

The programs for A393971, there is no canonical definition to state claims against.
-/

/-! ## A393971.P8120028752022452587

`A393970(n+1)+A241063(n+1)`
-/

namespace A393971.P8120028752022452587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393970 (n + 1) + A241063 (n + 1)

end

end A393971.P8120028752022452587

/-! ## A393971.P18334291538169406921

`A000009(1+n)-A393985(n+1)`
-/

namespace A393971.P18334291538169406921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (1 + n) - A393985 (n + 1)

end

end A393971.P18334291538169406921

/-! ## A393971.P646219943911594435

`A240874(n+1)+A241036(n+1)-A393985(n+1)`
-/

namespace A393971.P646219943911594435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240874 (n + 1) + (A241036 (n + 1) - A393985 (n + 1))

end

end A393971.P646219943911594435

/-! ## A393971.P14632311821977689598

`A241037(n+1)+A241061(n+1)-A393985(n+1)`
-/

namespace A393971.P14632311821977689598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241037 (n + 1) + (A241061 (n + 1) - A393985 (n + 1))

end

end A393971.P14632311821977689598

/-! ## A393971.P6956049692275372018

`A393970(n+1)+A393986(n+1)-A393985(n+1)`
-/

namespace A393971.P6956049692275372018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393970 (n + 1) + (A393986 (n + 1) - A393985 (n + 1))

end

end A393971.P6956049692275372018

/-!
# A393972: Number of partitions p of n such that max(p) < 3*min(p).

The programs for A393972, there is no canonical definition to state claims against.
-/

/-! ## A393972.P1521282516171880367

`Δ[A000070(n)]-A363211(n+1)`
-/

namespace A393972.P1521282516171880367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A363211 (n + 1)

end

end A393972.P1521282516171880367

/-! ## A393972.P14853307946450476395

`record[A035363(n)]-A363211(n+1)`
-/

namespace A393972.P14853307946450476395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A363211 (n + 1)

end

end A393972.P14853307946450476395

/-! ## A393972.P9077898271878881293

`record[A035377(n)]-A363211(n+1)`
-/

namespace A393972.P9077898271878881293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A363211 (n + 1)

end

end A393972.P9077898271878881293

/-! ## A393972.P13489180091630340266

`A000041(1+n)-A363211(n+1)`
-/

namespace A393972.P13489180091630340266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (1 + n) - A363211 (n + 1)

end

end A393972.P13489180091630340266

/-! ## A393972.P8137140312785675087

`A393973(n+1)-A237825(n+1)`
-/

namespace A393972.P8137140312785675087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393973 (n + 1) - A237825 (n + 1)

end

end A393972.P8137140312785675087

/-! ## A393972.P14124700806847765569

`∑[A187219(n+1)]-A363211(n+1)`
-/

namespace A393972.P14124700806847765569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A363211 (n + 1)

end

end A393972.P14124700806847765569

/-! ## A393972.P16358837037087218343

`A035377(A047273(2*n+3))-A363211(n+1)`
-/

namespace A393972.P16358837037087218343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 (A047273 (2 * n + 3)).toNat - A363211 (n + 1)

end

end A393972.P16358837037087218343

/-! ## A393972.P17878823732602637178

`A237821(n+1)+A053263(n)-A363211(n+1)`
-/

namespace A393972.P17878823732602637178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237821 (n + 1) + A053263 n - A363211 (n + 1)

end

end A393972.P17878823732602637178

/-! ## A393972.P308189029302396901

`Δ[A000070(n)]-(A393097(n+1)+A237825(n+1))`
-/

namespace A393972.P308189029302396901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A393097 (n + 1) + A237825 (n + 1))

end

end A393972.P308189029302396901

/-! ## A393972.P12658965893570295935

`A393097(n+1)+A393973(n+1)-A363211(n+1)`
-/

namespace A393972.P12658965893570295935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393097 (n + 1) + (A393973 (n + 1) - A363211 (n + 1))

end

end A393972.P12658965893570295935

/-!
# A393973: Number of partitions p of n such that max(p) <= 3*min(p).

The programs for A393973, there is no canonical definition to state claims against.
-/

/-! ## A393973.P1624308685057947453

`A393972(1+n)+A237825(n+1)`
-/

namespace A393973.P1624308685057947453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393972 (1 + n) + A237825 (n + 1)

end

end A393973.P1624308685057947453

/-! ## A393973.P1062471351980551529

`Δ[A000070(n)]-A393097(n+1)`
-/

namespace A393973.P1062471351980551529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A393097 (n + 1)

end

end A393973.P1062471351980551529

/-! ## A393973.P1908715181331591737

`record[A035363(n)]-A393097(n+1)`
-/

namespace A393973.P1908715181331591737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A393097 (n + 1)

end

end A393973.P1908715181331591737

/-! ## A393973.P17618067391352115210

`record[A035377(n)]-A393097(n+1)`
-/

namespace A393973.P17618067391352115210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A393097 (n + 1)

end

end A393973.P17618067391352115210

/-! ## A393973.P2213733349703142753

`A000041(n+1)-A393097(n+1)`
-/

namespace A393973.P2213733349703142753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A393097 (n + 1)

end

end A393973.P2213733349703142753

/-! ## A393973.P15699192525898443753

`A237821(n+1)+A053263(n)-A393097(n+1)`
-/

namespace A393973.P15699192525898443753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237821 (n + 1) + A053263 n - A393097 (n + 1)

end

end A393973.P15699192525898443753

/-! ## A393973.P5402150030330618651

`A363211(n+1)+A393972(n+1)-A393097(n+1)`
-/

namespace A393973.P5402150030330618651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363211 (n + 1) + (A393972 (n + 1) - A393097 (n + 1))

end

end A393973.P5402150030330618651

/-!
# A393974: Number of transitive relations on an n-set with exactly nine ordered pairs.

The programs for A393974, there is no canonical definition to state claims against.
-/

/-! ## A393974.P16131972976345007524

`C(n*3^a(n-1), 3)` with `a(0)=0`
-/

namespace A393974.P16131972976345007524
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.choose (n * 3 ^ a (n - 1)) 3

end

end A393974.P16131972976345007524

/-!
# A393975: Primes that can be written as p + r where p is a prime and r is an anagram of p.

The programs for A393975, there is no canonical definition to state claims against.
-/

/-! ## A393975.P6945574392980460566

`p?[A394667(n+1)]`
-/

namespace A393975.P6945574392980460566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A393975.P6945574392980460566

/-! ## A393975.P14772771212065218363

`filter[A394667(n+1), A001222(#)]`
-/

namespace A393975.P14772771212065218363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A393975.P14772771212065218363

/-! ## A393975.P9101351278423318203

`filter[A394667(1+n), A010051(#)]`
-/

namespace A393975.P9101351278423318203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A393975.P9101351278423318203

/-! ## A393975.P4934581282203018388

`∩[A000040(n+1), A394667(n+1)]`
-/

namespace A393975.P4934581282203018388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P4934581282203018388

/-! ## A393975.P2622860317045820052

`∩[A004139(n+1), A394667(n+1)]`
-/

namespace A393975.P2622860317045820052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P2622860317045820052

/-! ## A393975.P9199808364159515124

`∩[A006005(n+1), A394667(n+1)]`
-/

namespace A393975.P9199808364159515124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P9199808364159515124

/-! ## A393975.P11851096132582534248

`∩[A008578(n+1), A394667(n+1)]`
-/

namespace A393975.P11851096132582534248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P11851096132582534248

/-! ## A393975.P17524090778834482415

`∩[A045319(n+1), A394667(n+1)]`
-/

namespace A393975.P17524090778834482415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P17524090778834482415

/-! ## A393975.P15155249646927957195

`∩[A045344(n+1), A394667(n+1)]`
-/

namespace A393975.P15155249646927957195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P15155249646927957195

/-! ## A393975.P14838582308860956202

`∩[A065091(n+1), A394667(n+1)]`
-/

namespace A393975.P14838582308860956202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P14838582308860956202

/-! ## A393975.P18443034006296414140

`∩[A071621(n+1), A394667(n+1)]`
-/

namespace A393975.P18443034006296414140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P18443034006296414140

/-! ## A393975.P3699849222681076806

`∩[A078132(n+1), A394667(n+1)]`
-/

namespace A393975.P3699849222681076806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P3699849222681076806

/-! ## A393975.P5669272402076447631

`∩[A078138(n+1), A394667(n+1)]`
-/

namespace A393975.P5669272402076447631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078138 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P5669272402076447631

/-! ## A393975.P8029275683186969971

`∩[A083249(n+1), A394667(n+1)]`
-/

namespace A393975.P8029275683186969971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P8029275683186969971

/-! ## A393975.P12488296272182574341

`filter[A394667(n+1), A032742(#)]`
-/

namespace A393975.P12488296272182574341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A032742 (f1 j).toNat = 1) n)

end

end A393975.P12488296272182574341

/-! ## A393975.P7811331556808556493

`filter[A394667(n+1), A080339(#)]`
-/

namespace A393975.P7811331556808556493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A393975.P7811331556808556493

/-! ## A393975.P10573267248562556867

`filter[A394667(n+1), A080545(#)]`
-/

namespace A393975.P10573267248562556867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A393975.P10573267248562556867

/-! ## A393975.P17515384989413237704

`filter[A394667(n+1), A171387(#)]`
-/

namespace A393975.P17515384989413237704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A393975.P17515384989413237704

/-! ## A393975.P3768269043122126000

`∩[A005180(n+1), A394667(n+1)]`
-/

namespace A393975.P3768269043122126000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005180 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394667 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393975.P3768269043122126000

/-!
# A393976: a(n) = phi(n)^2 + phi(n) + 1, where phi is Euler's totient function.

The programs for A393976, the canonical program `A393976.P13235993701100155495` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393976 has offset 1).

The definition of A393976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000010(n+1)²+A000010(n+1)+1` (program `A393976.P13235993701100155495`, by `A393976.P13235993701100155495.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393976.P11083541113519582612

`A127473(n+1)+A000010(n+1)+1`
-/

namespace A393976.P11083541113519582612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127473 (n + 1) + A000010 (n + 1) + 1

end

end A393976.P11083541113519582612

namespace A393976

/-- `A127473(n+1)+A000010(n+1)+1` -/
def P11083541113519582612.Spec : Prop :=
  ∀ n, P11083541113519582612.a n = A393976 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11083541113519582612.correct : P11083541113519582612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393976] [A393976.P11083541113519582612.a, A393976.P13235993701100155495.a] [A000010, A000010.P4673923239450215316.a, A127473, A127473.P9698007400369304439.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A393976

/-! ## A393976.P13235993701100155495

`A000010(n+1)²+A000010(n+1)+1`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A393976

/-- `A000010(n+1)²+A000010(n+1)+1` -/
def P13235993701100155495.Spec : Prop :=
  ∀ n, P13235993701100155495.a n = A393976 (n + 1)

theorem P13235993701100155495.correct : P13235993701100155495.Spec := by
  intro n
  simp only [A393976, Nat.add_sub_cancel]

end A393976

/-! ## A393976.P1163150735243423793

`((n+1)/∏{p}[n+1, #]*∏{p}[1+n, #-1])²+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1`
-/

namespace A393976.P1163150735243423793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) ^ 2 + ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f4 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1)

end

end A393976.P1163150735243423793

namespace A393976

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[1+n, #-1])²+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1` -/
def P1163150735243423793.Spec : Prop :=
  ∀ n, P1163150735243423793.a n = (A393976 (n + 1) : ℚ)

end A393976

/-! ## A393976.P453769455242634542

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]*((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1)+1`
-/

namespace A393976.P453769455242634542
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
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) * ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f4 n), ((p : ℤ) - 1) : ℤ) : ℚ) + 1) + 1

end

end A393976.P453769455242634542

namespace A393976

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]*((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+1)+1` -/
def P453769455242634542.Spec : Prop :=
  ∀ n, P453769455242634542.a n = (A393976 (n + 1) : ℚ)

end A393976

/-! ## A393976.P1905475730787572298

`∑{#}[2, A000010(n+1)^#]`
-/

namespace A393976.P1905475730787572298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000010 (n + 1) ^ k

end

end A393976.P1905475730787572298

namespace A393976

/-- `∑{#}[2, A000010(n+1)^#]` -/
def P1905475730787572298.Spec : Prop :=
  ∀ n, P1905475730787572298.a n = A393976 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1905475730787572298.correct : P1905475730787572298.Spec := by
  sequence_tactic Tactics.window7_closers_references [A393976] [A393976.P1905475730787572298.f1, A393976.P1905475730787572298.a, A393976.P13235993701100155495.a] [A000010, A000010.P4673923239450215316.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A393976

/-! ## A393976.P17120853054920422252

`∑{#}[2, (-A039649(n+1))^#]`
-/

namespace A393976.P17120853054920422252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-A039649 (n + 1)) ^ k

end

end A393976.P17120853054920422252

namespace A393976

/-- `∑{#}[2, (-A039649(n+1))^#]` -/
def P17120853054920422252.Spec : Prop :=
  ∀ n, P17120853054920422252.a n = A393976 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17120853054920422252.correct : P17120853054920422252.Spec := by
  sequence_tactic Tactics.window7_closers_references [A393976] [A393976.P17120853054920422252.f1, A393976.P17120853054920422252.a, A393976.P13235993701100155495.a] [A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A393976

/-! ## A393976.P12993323076345872183

`1+2*C(Δ[A002088(n)]+1, 2)`
-/

namespace A393976.P12993323076345872183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * Nat.choose (f1 (n + 1) - f1 n + 1).toNat 2

end

end A393976.P12993323076345872183

namespace A393976

/-- `1+2*C(Δ[A002088(n)]+1, 2)` -/
def P12993323076345872183.Spec : Prop :=
  ∀ n, (P12993323076345872183.a n : ℤ) = A393976 (n + 1)

end A393976

/-! ## A393976.P6218723298815188719

`2*C(1+Δ[A100449(n)/4], 2)+1`
-/

namespace A393976.P6218723298815188719
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100449 n : ℚ) / 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (SequenceMachineLib.roundAway (1 + (f1 (n + 1) - f1 n))).toNat 2 + 1

end

end A393976.P6218723298815188719

namespace A393976

/-- `2*C(1+Δ[A100449(n)/4], 2)+1` -/
def P6218723298815188719.Spec : Prop :=
  ∀ n, (P6218723298815188719.a n : ℤ) = A393976 (n + 1)

end A393976

/-! ## A393976.P248048973496635434

`2*C(1+sqrt(sqrt(A361148(n+1))), 2)+1`
-/

namespace A393976.P248048973496635434
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (SequenceMachineLib.roundAway (1 + Real.sqrt (Real.sqrt (A361148 (n + 1) : ℝ)))).toNat 2 + 1

end

end A393976.P248048973496635434

namespace A393976

/-- `2*C(1+sqrt(sqrt(A361148(n+1))), 2)+1` -/
def P248048973496635434.Spec : Prop :=
  ∀ n, (P248048973496635434.a n : ℤ) = A393976 (n + 1)

end A393976

/-! ## A393976.P10631855227300974384

`A002061(A039649(n+1))`
-/

namespace A393976.P10631855227300974384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A039649 (n + 1)).toNat

end

end A393976.P10631855227300974384

namespace A393976

/-- `A002061(A039649(n+1))` -/
def P10631855227300974384.Spec : Prop :=
  ∀ n, P10631855227300974384.a n = A393976 (n + 1)

end A393976

/-! ## A393976.P998687767704649649

`A127473(n+1)+A039649(n+1)`
-/

namespace A393976.P998687767704649649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127473 (n + 1) + A039649 (n + 1)

end

end A393976.P998687767704649649

namespace A393976

/-- `A127473(n+1)+A039649(n+1)` -/
def P998687767704649649.Spec : Prop :=
  ∀ n, P998687767704649649.a n = A393976 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P998687767704649649.correct : P998687767704649649.Spec := by
  intro n
  simp only [A393976, Nat.add_sub_cancel, A393976.P998687767704649649.a, A393976.P13235993701100155495.a, A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A127473, A127473.P9698007400369304439.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A393976

/-! ## A393976.P3931720818035561458

`A039649(n+1)+A000010(n+1)*A000010(n+1)`
-/

namespace A393976.P3931720818035561458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1) + A000010 (n + 1) * A000010 (n + 1)

end

end A393976.P3931720818035561458

namespace A393976

/-- `A039649(n+1)+A000010(n+1)*A000010(n+1)` -/
def P3931720818035561458.Spec : Prop :=
  ∀ n, P3931720818035561458.a n = A393976 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3931720818035561458.correct : P3931720818035561458.Spec := by
  intro n
  simp only [A393976, Nat.add_sub_cancel, A393976.P3931720818035561458.a, A393976.P13235993701100155495.a, A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A393976

/-! ## A393976.P18348216341056781594

`A200975(2*A000010(n+1))`
-/

namespace A393976.P18348216341056781594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200975 (2 * A000010 (n + 1)).toNat

end

end A393976.P18348216341056781594

namespace A393976

/-- `A200975(2*A000010(n+1))` -/
def P18348216341056781594.Spec : Prop :=
  ∀ n, P18348216341056781594.a n = A393976 (n + 1)

end A393976

/-! ## A393976.P1954503283725071114

`A000037(A069806(A000010(n+1)²))`
-/

namespace A393976.P1954503283725071114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000037 (A069806 (A000010 (n + 1) ^ 2).toNat).toNat

end

end A393976.P1954503283725071114

namespace A393976

/-- `A000037(A069806(A000010(n+1)²))` -/
def P1954503283725071114.Spec : Prop :=
  ∀ n, P1954503283725071114.a n = A393976 (n + 1)

end A393976

/-!
# A393977: G.f. A(x) satisfies A(x) = 1 - E^3(log(1 - x*A(x))), where E is the Euler operator x*d/dx.

The programs for A393977, there is no canonical definition to state claims against.
-/

/-! ## A393977.P1334989095075693197

`A000010(A364299(n)+A325862(n))`
-/

namespace A393977.P1334989095075693197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A364299 n + A325862 n).toNat

end

end A393977.P1334989095075693197

/-!
# A393980: On the nonnegative integer number line, go to the first next unused power of 2 minus 1, then spiral back to pick up any skipped numbers, and repeat.

The programs for A393980, the canonical program `A393980.P14400587957278650939` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393980 has offset 0).

The definition of A393980 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393980.P14400587957278650939

`A153154(A233280(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A393980

/-- `A153154(A233280(n))` -/
def P14400587957278650939.Spec : Prop :=
  ∀ n, P14400587957278650939.a n = A393980 n

theorem P14400587957278650939.correct : P14400587957278650939.Spec := by
  intro n
  simp only [A393980]

end A393980

/-! ## A393980.P709433089931763439

`A153150(A056539(2*n)/2)`
-/

namespace A393980.P709433089931763439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153150 (SequenceMachineLib.roundAway ((A056539 (2 * n) : ℚ) / 2)).toNat

end

end A393980.P709433089931763439

namespace A393980

/-- `A153150(A056539(2*n)/2)` -/
def P709433089931763439.Spec : Prop :=
  ∀ n, P709433089931763439.a n = A393980 n

end A393980

/-! ## A393980.P7924548234360884046

`A154437(A154436(A231550(A153154(n))))`
-/

namespace A393980.P7924548234360884046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154437 (A154436 (A231550 (A153154 n).toNat).toNat).toNat

end

end A393980.P7924548234360884046

namespace A393980

/-- `A154437(A154436(A231550(A153154(n))))` -/
def P7924548234360884046.Spec : Prop :=
  ∀ n, P7924548234360884046.a n = A393980 n

end A393980

/-! ## A393980.P7649591818481752761

`A231550(A154437(A154437(A154436(n))))`
-/

namespace A393980.P7649591818481752761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231550 (A154437 (A154437 (A154436 n).toNat).toNat).toNat

end

end A393980.P7649591818481752761

namespace A393980

/-- `A231550(A154437(A154437(A154436(n))))` -/
def P7649591818481752761.Spec : Prop :=
  ∀ n, P7649591818481752761.a n = A393980 n

end A393980

/-!
# A393981: Numbers k such that A003557(k) < A053669(k).

The programs for A393981, the canonical program `A393981.P9621053353220262288` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393981 has offset 1).

The definition of A393981 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7428 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393981.P4675983400182128026

`eq[0, A360543(n+1)]+1`
-/

namespace A393981.P4675983400182128026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360543 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A393981.P4675983400182128026

namespace A393981

/-- `eq[0, A360543(n+1)]+1` -/
def P4675983400182128026.Spec : Prop :=
  ∀ n, (P4675983400182128026.a n : ℤ) = A393981 (n + 1)

end A393981

/-! ## A393981.P16876333487874685411

`comp[A393869(1+n)-1]+1`
-/

namespace A393981.P16876333487874685411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393869 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A393981.P16876333487874685411

namespace A393981

/-- `comp[A393869(1+n)-1]+1` -/
def P16876333487874685411.Spec : Prop :=
  ∀ n, (P16876333487874685411.a n : ℤ) = A393981 (n + 1)

end A393981

/-! ## A393981.P5005123979186584309

`comp[A393869(A028310(n))%A393869(n+1)]`
-/

namespace A393981.P5005123979186584309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A393869 (A028310 n).toNat) (A393869 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A393981.P5005123979186584309

namespace A393981

/-- `comp[A393869(A028310(n))%A393869(n+1)]` -/
def P5005123979186584309.Spec : Prop :=
  ∀ n, (P5005123979186584309.a n : ℤ) = A393981 (n + 1)

end A393981

/-! ## A393981.P5255503304627965314

`filter[A068937(n+1), A401714(#)]`
-/

namespace A393981.P5255503304627965314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068937 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401714 (f1 j).toNat = 1) n)

end

end A393981.P5255503304627965314

namespace A393981

/-- `filter[A068937(n+1), A401714(#)]` -/
def P5255503304627965314.Spec : Prop :=
  ∀ n, P5255503304627965314.a n = A393981 (n + 1)

end A393981

/-! ## A393981.P9004193282836942578

`filter[A069782(n+1), A401714(#)]`
-/

namespace A393981.P9004193282836942578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401714 (f1 j).toNat = 1) n)

end

end A393981.P9004193282836942578

namespace A393981

/-- `filter[A069782(n+1), A401714(#)]` -/
def P9004193282836942578.Spec : Prop :=
  ∀ n, P9004193282836942578.a n = A393981 (n + 1)

end A393981

/-! ## A393981.P17970800427177447576

`lt[1, 2-A360543(A028310(n)+1)]+1`
-/

namespace A393981.P17970800427177447576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A360543 (A028310 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A393981.P17970800427177447576

namespace A393981

/-- `lt[1, 2-A360543(A028310(n)+1)]+1` -/
def P17970800427177447576.Spec : Prop :=
  ∀ n, (P17970800427177447576.a n : ℤ) = A393981 (n + 1)

end A393981

/-! ## A393981.P11030646085012951799

`record[A007947(n+1)*A008479(n+1)]`
-/

namespace A393981.P11030646085012951799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (n + 1) * A008479 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393981.P11030646085012951799

namespace A393981

/-- `record[A007947(n+1)*A008479(n+1)]` -/
def P11030646085012951799.Spec : Prop :=
  ∀ n, P11030646085012951799.a n = A393981 (n + 1)

end A393981

/-! ## A393981.P12996287459056734439

`eq[A003557(n+1), A008479(n+1)]+1`
-/

namespace A393981.P12996287459056734439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008479 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A393981.P12996287459056734439

namespace A393981

/-- `eq[A003557(n+1), A008479(n+1)]+1` -/
def P12996287459056734439.Spec : Prop :=
  ∀ n, (P12996287459056734439.a n : ℤ) = A393981 (n + 1)

end A393981

/-! ## A393981.P9621053353220262288

`lt[A003557(n+1), A053669(n+1)]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A393981

/-- `lt[A003557(n+1), A053669(n+1)]+1` -/
def P9621053353220262288.Spec : Prop :=
  ∀ n, (P9621053353220262288.a n : ℤ) = A393981 (n + 1)

theorem P9621053353220262288.correct : P9621053353220262288.Spec := by
  intro n
  simp only [A393981, Nat.add_sub_cancel]

end A393981

/-! ## A393981.P3613594850655986169

`comp[A393869(A318516(n+1))%A393869(n+1)]`
-/

namespace A393981.P3613594850655986169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A393869 (A318516 (n + 1)).toNat) (A393869 (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A393981.P3613594850655986169

namespace A393981

/-- `comp[A393869(A318516(n+1))%A393869(n+1)]` -/
def P3613594850655986169.Spec : Prop :=
  ∀ n, (P3613594850655986169.a n : ℤ) = A393981 (n + 1)

end A393981

/-! ## A393981.P5935705232808521184

`filter[A038459(n+1), A401714(#)]`
-/

namespace A393981.P5935705232808521184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038459 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401714 (f1 j).toNat = 1) n)

end

end A393981.P5935705232808521184

namespace A393981

/-- `filter[A038459(n+1), A401714(#)]` -/
def P5935705232808521184.Spec : Prop :=
  ∀ n, P5935705232808521184.a n = A393981 (n + 1)

end A393981

/-!
# A393982: a(n) = a(n-1) + a(n-3) + a(n-4), a(0) = 1, a(1) = 7, a(2) = 49, a(3) = 56.

The programs for A393982, the canonical program `A393982.P12248329740450704825` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393982 has offset 0).

The definition of A393982 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A393982.P12248329740450704825`, by `A393982.P12248329740450704825.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393982.P1789253550386589814

`ogf((1+6x+42x^2+6x^3)/(1-x-x^3-x^4))`
-/

namespace A393982.P1789253550386589814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 42, 6] [1, -1, 0, -1, -1] n

end

end A393982.P1789253550386589814

namespace A393982

/-- `ogf((1+6x+42x^2+6x^3)/(1-x-x^3-x^4))` -/
def P1789253550386589814.Spec : Prop :=
  ∀ n, P1789253550386589814.a n = A393982 n

/-- Found by the tactic `generating_function`. -/
theorem P1789253550386589814.correct : P1789253550386589814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393982, Nat.add_sub_cancel, A393982.P1789253550386589814.a, A393982.P12248329740450704825.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A393982

/-! ## A393982.P12248329740450704825

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=7, a(2)=49, a(3)=56`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393982

/-- `a(n-1)+a(n-3)+a(n-4)` -/
def P12248329740450704825.Spec : Prop :=
  ∀ n, (P12248329740450704825.a n : ℤ) = A393982 n

theorem P12248329740450704825.correct : P12248329740450704825.Spec := by
  intro n
  simp only [A393982]

end A393982

/-!
# A393984: a(n) = (n!)^4 * Sum_{1<=i<=j<=n} 1/(i*j)^2.

The programs for A393984, there is no canonical definition to state claims against.
-/

/-! ## A393984.P16945959318772840722

`A163928(n+1)*A321312(A000051(n))`
-/

namespace A393984.P16945959318772840722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163928 (n + 1) * A321312 (A000051 n).toNat

end

end A393984.P16945959318772840722

/-!
# A393985: Number of partitions p of n into distinct parts such that max(p) > 3*min(p).

The programs for A393985, there is no canonical definition to state claims against.
-/

/-! ## A393985.P8099205313497402708

`A000009(1+n)-A393971(n+1)`
-/

namespace A393985.P8099205313497402708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (1 + n) - A393971 (n + 1)

end

end A393985.P8099205313497402708

/-! ## A393985.P8029507441081160600

`A240874(n+1)+A241036(n+1)-A393971(n+1)`
-/

namespace A393985.P8029507441081160600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240874 (n + 1) + (A241036 (n + 1) - A393971 (n + 1))

end

end A393985.P8029507441081160600

/-! ## A393985.P10031628055075152396

`A241037(n+1)+A241061(n+1)-A393971(n+1)`
-/

namespace A393985.P10031628055075152396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241037 (n + 1) + (A241061 (n + 1) - A393971 (n + 1))

end

end A393985.P10031628055075152396

/-! ## A393985.P17039934595829230364

`A240874(n+1)+A241036(n+1)-A393970(n+1)-A241063(n+1)`
-/

namespace A393985.P17039934595829230364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240874 (n + 1) + (A241036 (n + 1) - A393970 (n + 1)) - A241063 (n + 1)

end

end A393985.P17039934595829230364

/-! ## A393985.P774767847864481406

`A393986(n+1)-A241063(n+1)`
-/

namespace A393985.P774767847864481406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393986 (n + 1) - A241063 (n + 1)

end

end A393985.P774767847864481406

/-! ## A393985.P256774134917283190

`A393970(n+1)+A393986(n+1)-A393971(n+1)`
-/

namespace A393985.P256774134917283190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393970 (n + 1) + (A393986 (n + 1) - A393971 (n + 1))

end

end A393985.P256774134917283190

/-!
# A393986: Number of partitions p of n into distinct parts such that max(p) >= 3*min(p).

The programs for A393986, there is no canonical definition to state claims against.
-/

/-! ## A393986.P2291581297104823653

`A393985(n+1)+A241063(n+1)`
-/

namespace A393986.P2291581297104823653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393985 (n + 1) + A241063 (n + 1)

end

end A393986.P2291581297104823653

/-! ## A393986.P5831103463376149488

`A000009(n+1)-A393970(n+1)`
-/

namespace A393986.P5831103463376149488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (n + 1) - A393970 (n + 1)

end

end A393986.P5831103463376149488

/-! ## A393986.P6456841653199450350

`A241063(n+1)+A000009(n+1)-A393971(n+1)`
-/

namespace A393986.P6456841653199450350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241063 (n + 1) + (A000009 (n + 1) - A393971 (n + 1))

end

end A393986.P6456841653199450350

/-! ## A393986.P17492720240158302165

`A240874(n+1)+A241036(n+1)-A393970(n+1)`
-/

namespace A393986.P17492720240158302165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240874 (n + 1) + (A241036 (n + 1) - A393970 (n + 1))

end

end A393986.P17492720240158302165

/-! ## A393986.P4793778289796363123

`A393971(n+1)+A393985(n+1)-A393970(n+1)`
-/

namespace A393986.P4793778289796363123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393971 (n + 1) + (A393985 (n + 1) - A393970 (n + 1))

end

end A393986.P4793778289796363123

/-!
# A393987: Expansion of g.f.: Product_{k>=1} (1 + x^(k*(k+3)/2)).

The programs for A393987, there is no canonical definition to state claims against.
-/

/-! ## A393987.P11006715110989509865

`A260736(A253283(n))`
-/

namespace A393987.P11006715110989509865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260736 (A253283 n).toNat

end

end A393987.P11006715110989509865

/-! ## A393987.P5689799383265888583

`A179010(A313434(n+1))`
-/

namespace A393987.P5689799383265888583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179010 (A313434 (n + 1)).toNat

end

end A393987.P5689799383265888583

/-! ## A393987.P2684045727396521625

`A060396(A171272(n))`
-/

namespace A393987.P2684045727396521625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060396 (A171272 n).toNat

end

end A393987.P2684045727396521625

/-! ## A393987.P17153251576290354581

`A176451(A093439(n+1))`
-/

namespace A393987.P17153251576290354581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176451 (A093439 (n + 1)).toNat

end

end A393987.P17153251576290354581

/-!
# A393988: Expansion of g.f.: Product_{k>=1} 1 / (1 - x^(k*(k+5)/2)).

The programs for A393988, there is no canonical definition to state claims against.
-/

/-! ## A393988.P3714584994309130557

`A104637(A213548(n+1))`
-/

namespace A393988.P3714584994309130557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104637 (A213548 (n + 1)).toNat

end

end A393988.P3714584994309130557

/-! ## A393988.P5628618801540333819

`A344739(A138985(n+2))`
-/

namespace A393988.P5628618801540333819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344739 (A138985 (n + 2)).toNat

end

end A393988.P5628618801540333819

/-! ## A393988.P15988047503364676202

`A352516(A390917(n+2))`
-/

namespace A393988.P15988047503364676202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352516 (A390917 (n + 2)).toNat

end

end A393988.P15988047503364676202

/-!
# A393989: Expansion of g.f.: Product_{k>=1} (1 + x^(k*(k+5)/2)).

The programs for A393989, there is no canonical definition to state claims against.
-/

/-! ## A393989.P15539987615592345835

`A387379(A090348(2*(n+2)))%2`
-/

namespace A393989.P15539987615592345835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A387379 (A090348 (2 * (n + 2))).toNat) 2

end

end A393989.P15539987615592345835

/-! ## A393989.P6511206566968643716

`A167614(A376665(n+1)+2)%A370820(3*(n+1))`
-/

namespace A393989.P6511206566968643716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A167614 (A376665 (n + 1) + 2).toNat) (A370820 (3 * (n + 1)))

end

end A393989.P6511206566968643716

/-! ## A393989.P6859310408188588648

`A026409(A048375(3*n+4))%2`
-/

namespace A393989.P6859310408188588648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026409 (A048375 (3 * n + 4)).toNat) 2

end

end A393989.P6859310408188588648

/-! ## A393989.P4549074971287093576

`A116178((n+1)*A202679(n+1))`
-/

namespace A393989.P4549074971287093576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116178 ((n + 1 : ℤ) * A202679 (n + 1)).toNat

end

end A393989.P4549074971287093576

/-!
# A393990: Expansion of g.f.: Product_{k>=1} 1 / (1 - x^(k^2 + 1)).

The programs for A393990, there is no canonical definition to state claims against.
-/

/-! ## A393990.P695877692204134298

`A070471(A001753(n))`
-/

namespace A393990.P695877692204134298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070471 (A001753 n).toNat

end

end A393990.P695877692204134298

/-! ## A393990.P1362184727010643825

`A321436(A321430(A321431(n)²))`
-/

namespace A393990.P1362184727010643825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321436 (A321430 (A321431 n ^ 2).toNat).toNat

end

end A393990.P1362184727010643825

/-! ## A393990.P8578450914975235721

`A321435(A321435(A321431(n)²))`
-/

namespace A393990.P8578450914975235721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321435 (A321435 (A321431 n ^ 2).toNat).toNat

end

end A393990.P8578450914975235721

/-!
# A393991: Expansion of g.f.: Product_{k>=1} (1 + x^(k^2 + 1)).

The programs for A393991, there is no canonical definition to state claims against.
-/

/-! ## A393991.P14643904980398025143

`A281274(lt[A331926(n+3), A201018(n+1)])`
-/

namespace A393991.P14643904980398025143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331926 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201018 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281274 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A393991.P14643904980398025143

/-!
# A393992: Largest number of distinct lines determined by pairs of cell centers of a polyomino with n cells.

The programs for A393992, there is no canonical definition to state claims against.
-/

/-! ## A393992.P16196572874196214314

`A131138(A052115(n))`
-/

namespace A393992.P16196572874196214314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131138 (A052115 n).toNat

end

end A393992.P16196572874196214314

/-! ## A393992.P15025748702511361339

`A004137(n+1)-val(A004137(2*n+5), 2)`
-/

namespace A393992.P15025748702511361339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004137 (n + 1) - (SequenceMachineLib.valuation (A004137 (2 * n + 5)).toNat 2 : ℤ)

end

end A393992.P15025748702511361339

/-! ## A393992.P12897129463748515833

`A385129(A210671(n))+A001318(n)`
-/

namespace A393992.P12897129463748515833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385129 (A210671 n).toNat + A001318 n

end

end A393992.P12897129463748515833

/-! ## A393992.P14879763606356240631

`A121373(A083705(n))+A004137(n+1)`
-/

namespace A393992.P14879763606356240631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A083705 n).toNat + A004137 (n + 1)

end

end A393992.P14879763606356240631

/-! ## A393992.P1341177819671985244

`A004137(n+1)-A244465(A072850(n))`
-/

namespace A393992.P1341177819671985244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004137 (n + 1) - A244465 (A072850 n).toNat

end

end A393992.P1341177819671985244

/-!
# A393994: Largest number of distinct directions of lines determined by pairs of cell centers of a polycube with n cells.

The programs for A393994, there is no canonical definition to state claims against.
-/

/-! ## A393994.P15981779000021397743

`record[floor(n²/3)-comp[2*n+7]]`
-/

namespace A393994.P15981779000021397743
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 7

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 : ℚ) / 3⌋ - (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393994.P15981779000021397743

/-! ## A393994.P5480442522964082134

`∑[A262519(n)-1]`
-/

namespace A393994.P5480442522964082134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262519 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393994.P5480442522964082134

/-! ## A393994.P5492908888983413615

`fp[log(A003405(n+2))]`
-/

namespace A393994.P5492908888983413615
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (A003405 (n + 2) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A393994.P5492908888983413615

/-! ## A393994.P7054741157842546979

`∑[∑[A294080(Δ[n²])]]`
-/

namespace A393994.P7054741157842546979
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294080 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393994.P7054741157842546979

/-! ## A393994.P2121003791819667206

`∑[∑[A349396(Δ[n²])]]`
-/

namespace A393994.P2121003791819667206
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349396 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393994.P2121003791819667206

/-!
# A393995: Difference between the numbers of binary words of length n with an even and with an odd number of occurrences of subword 101.

The programs for A393995, the canonical program `A393995.P5611640221726888957` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393995 has offset 0).

The definition of A393995 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393995.P566208187134282364

`ogf((1+2x^2)/(1-2x+2x^2-2x^3))`
-/

namespace A393995.P566208187134282364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2] [1, -2, 2, -2] n

end

end A393995.P566208187134282364

namespace A393995

/-- `ogf((1+2x^2)/(1-2x+2x^2-2x^3))` -/
def P566208187134282364.Spec : Prop :=
  ∀ n, P566208187134282364.a n = A393995 n

/-- Found by the tactic `common_recurrence`. -/
theorem P566208187134282364.correct : P566208187134282364.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393995, Nat.add_sub_cancel, A393995.P566208187134282364.a, A393995.P5611640221726888957.a, A393945, A393945.P3874364795812403129.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 2] [1, -2, 2, -2] [1, -4, 6, -6, 4] [1, -6, 16, -28, 36, -32, 20, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -2, 2, -3] [1, -4, 6, -6, 4] [1, -2, 2, -2] [1, -6, 16, -28, 36, -32, 20, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A393995

/-! ## A393995.P5611640221726888957

`2*A393945(n)-2^n`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A393995

/-- `2*A393945(n)-2^n` -/
def P5611640221726888957.Spec : Prop :=
  ∀ n, P5611640221726888957.a n = A393995 n

theorem P5611640221726888957.correct : P5611640221726888957.Spec := by
  intro n
  simp only [A393995]

end A393995

/-! ## A393995.P9938794271421368025

`a(n-1)+2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=6`
-/

namespace A393995.P9938794271421368025
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 6] fun n a =>
  a (n - 1) + 2 * a (n - 4)

end

end A393995.P9938794271421368025

namespace A393995

/-- `a(n-1)+2*a(n-4)` -/
def P9938794271421368025.Spec : Prop :=
  ∀ n, (P9938794271421368025.a n : ℤ) = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9938794271421368025.correct : P9938794271421368025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P9938794271421368025.a, A393995.P5611640221726888957.a] [A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P17752434933674131690

`a(n-1)+a(n-4)+a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=6`
-/

namespace A393995.P17752434933674131690
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 6] fun n a =>
  a (n - 1) + a (n - 4) + a (n - 4)

end

end A393995.P17752434933674131690

namespace A393995

/-- `a(n-1)+a(n-4)+a(n-4)` -/
def P17752434933674131690.Spec : Prop :=
  ∀ n, (P17752434933674131690.a n : ℤ) = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17752434933674131690.correct : P17752434933674131690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P17752434933674131690.a, A393995.P5611640221726888957.a] [A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P4443848395459830063

`2*(a(n-1)-(a(n-2)-a(n-3)))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A393995.P4443848395459830063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  2 * (a (n - 1) - (a (n - 2) - a (n - 3)))

end

end A393995.P4443848395459830063

namespace A393995

/-- `2*(a(n-1)-(a(n-2)-a(n-3)))` -/
def P4443848395459830063.Spec : Prop :=
  ∀ n, P4443848395459830063.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4443848395459830063.correct : P4443848395459830063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P4443848395459830063.a, A393995.P5611640221726888957.a] [A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P1742430776747834764

`A078003(n+2)+A077943(n)`
-/

namespace A393995.P1742430776747834764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078003 (n + 2) + A077943 n

end

end A393995.P1742430776747834764

namespace A393995

/-- `A078003(n+2)+A077943(n)` -/
def P1742430776747834764.Spec : Prop :=
  ∀ n, P1742430776747834764.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1742430776747834764.correct : P1742430776747834764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P1742430776747834764.a, A393995.P5611640221726888957.a] [A077943, A077943.P10892086496653283819.a, A078003, A078003.P1927851915364966778.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P14105169852640218915

`A104767(n+2)-A078003(n)`
-/

namespace A393995.P14105169852640218915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104767 (n + 2) - A078003 n

end

end A393995.P14105169852640218915

namespace A393995

/-- `A104767(n+2)-A078003(n)` -/
def P14105169852640218915.Spec : Prop :=
  ∀ n, P14105169852640218915.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14105169852640218915.correct : P14105169852640218915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P14105169852640218915.a, A393995.P5611640221726888957.a] [A078003, A078003.P1927851915364966778.a, A104767, A104767.P3105381102247423062.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P8825476552901632196

`A104767(n+2)-A122788(n+1)`
-/

namespace A393995.P8825476552901632196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104767 (n + 2) - A122788 (n + 1)

end

end A393995.P8825476552901632196

namespace A393995

/-- `A104767(n+2)-A122788(n+1)` -/
def P8825476552901632196.Spec : Prop :=
  ∀ n, P8825476552901632196.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8825476552901632196.correct : P8825476552901632196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P8825476552901632196.a, A393995.P5611640221726888957.a] [A104767, A104767.P3105381102247423062.a, A122788, A122788.P6107605111448105120.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P4683454062109371771

`A077943(n+1)+A077943(n+1)-A075115(n)`
-/

namespace A393995.P4683454062109371771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077943 (n + 1) + (A077943 (n + 1) - A075115 n)

end

end A393995.P4683454062109371771

namespace A393995

/-- `A077943(n+1)+A077943(n+1)-A075115(n)` -/
def P4683454062109371771.Spec : Prop :=
  ∀ n, P4683454062109371771.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4683454062109371771.correct : P4683454062109371771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P4683454062109371771.a, A393995.P5611640221726888957.a] [A075115, A075115.P13278251548491079224.a, A077943, A077943.P10892086496653283819.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P7188436405765088843

`A104767(n+1)+A104767(n+1)-A077943(n)`
-/

namespace A393995.P7188436405765088843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104767 (n + 1) + (A104767 (n + 1) - A077943 n)

end

end A393995.P7188436405765088843

namespace A393995

/-- `A104767(n+1)+A104767(n+1)-A077943(n)` -/
def P7188436405765088843.Spec : Prop :=
  ∀ n, P7188436405765088843.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7188436405765088843.correct : P7188436405765088843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P7188436405765088843.a, A393995.P5611640221726888957.a] [A077943, A077943.P10892086496653283819.a, A104767, A104767.P3105381102247423062.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P13832201139479134628

`A077943(n+2)-A122788(n+2)`
-/

namespace A393995.P13832201139479134628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077943 (n + 2) - A122788 (n + 2)

end

end A393995.P13832201139479134628

namespace A393995

/-- `A077943(n+2)-A122788(n+2)` -/
def P13832201139479134628.Spec : Prop :=
  ∀ n, P13832201139479134628.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13832201139479134628.correct : P13832201139479134628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P13832201139479134628.a, A393995.P5611640221726888957.a] [A077943, A077943.P10892086496653283819.a, A122788, A122788.P6107605111448105120.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P4846780827768577594

`Δ[A104767(n+3)]`
-/

namespace A393995.P4846780827768577594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104767 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A393995.P4846780827768577594

namespace A393995

/-- `Δ[A104767(n+3)]` -/
def P4846780827768577594.Spec : Prop :=
  ∀ n, P4846780827768577594.a n = A393995 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4846780827768577594.correct : P4846780827768577594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P4846780827768577594.f1, A393995.P4846780827768577594.a, A393995.P5611640221726888957.a] [A104767, A104767.P3105381102247423062.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P5533898104729507982

`A077943(n+3)/2`
-/

namespace A393995.P5533898104729507982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077943 (n + 3) : ℚ) / 2

end

end A393995.P5533898104729507982

namespace A393995

/-- `A077943(n+3)/2` -/
def P5533898104729507982.Spec : Prop :=
  ∀ n, P5533898104729507982.a n = (A393995 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5533898104729507982.correct : P5533898104729507982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393995] [A393995.P5533898104729507982.a, A393995.P5611640221726888957.a] [A077943, A077943.P10892086496653283819.a, A393945, A393945.P3874364795812403129.a]

end A393995

/-! ## A393995.P8384864339020853687

`A393945(n)+A393945(n)-A000079(n)`
-/

namespace A393995.P8384864339020853687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393945 n + (A393945 n - A000079 n)

end

end A393995.P8384864339020853687

namespace A393995

/-- `A393945(n)+A393945(n)-A000079(n)` -/
def P8384864339020853687.Spec : Prop :=
  ∀ n, P8384864339020853687.a n = A393995 n

/-- Found by the tactic `unfold_references`. -/
theorem P8384864339020853687.correct : P8384864339020853687.Spec := by
  intro n
  simp only [A393995, Nat.add_sub_cancel, A393995.P8384864339020853687.a, A393995.P5611640221726888957.a, A000079, A000079.P10855139691139572931.a, A393945, A393945.P3874364795812403129.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A393995

/-!
# A393996: Number of integer partitions of 2*n with reverse-alternating sum 4.

The programs for A393996, there is no canonical definition to state claims against.
-/

/-! ## A393996.P11533635526560865785

`∑{#}[n, A343941(#)*A000041(n-#)]`
-/

namespace A393996.P11533635526560865785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A343941 k * A000041 (n - k)

end

end A393996.P11533635526560865785

/-! ## A393996.P4960905978451582897

`A344610(A133263(n))%A026632(n)`
-/

namespace A393996.P4960905978451582897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A344610 (A133263 n).toNat) (A026632 n)

end

end A393996.P4960905978451582897

/-! ## A393996.P10555149008908567685

`A344612(A132209(n)+3)`
-/

namespace A393996.P10555149008908567685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344612 (A132209 n + 3).toNat

end

end A393996.P10555149008908567685

/-! ## A393996.P9841214797770751935

`A303206(A087431(n))`
-/

namespace A393996.P9841214797770751935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303206 (A087431 n).toNat

end

end A393996.P9841214797770751935

/-! ## A393996.P17286245466393264774

`A213259(A239425(n))`
-/

namespace A393996.P17286245466393264774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213259 (A239425 n).toNat

end

end A393996.P17286245466393264774

/-!
# A393998: a(n) is the least y such that A393978(n)^2 - y^2 is an anagram of y^2.

The programs for A393998, there is no canonical definition to state claims against.
-/

/-! ## A393998.P12062979387934701844

`A394001(A292125(n+1))`
-/

namespace A393998.P12062979387934701844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394001 (A292125 (n + 1)).toNat

end

end A393998.P12062979387934701844

/-! ## A393998.P5010371774568108584

`A394001(n+1)%A097464(n+1)`
-/

namespace A393998.P5010371774568108584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A394001 (n + 1)) (A097464 (n + 1))

end

end A393998.P5010371774568108584

