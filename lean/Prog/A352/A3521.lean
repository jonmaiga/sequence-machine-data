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
import Seq.B000.C024
import Seq.B000.C029
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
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
import Seq.B006.C002
import Seq.B007.C000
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A352100: Number of partitions of 2n into two odd parts that are not both prime.

The programs for A352100, there is no canonical definition to state claims against.
-/

/-! ## A352100.P10073047838128535031

`1+A234537(n+1)`
-/

namespace A352100.P10073047838128535031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A234537 (n + 1)

end

end A352100.P10073047838128535031

/-! ## A352100.P12657784586706085233

`∑[log2(gcd(2, n))]-A002375(n+1)`
-/

namespace A352100.P12657784586706085233
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A002375 (n + 1) : ℝ)

end

end A352100.P12657784586706085233

/-! ## A352100.P6613263050643221790

`∑[char[2*n]]-A240708(n+1)`
-/

namespace A352100.P6613263050643221790
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A240708 (n + 1)

end

end A352100.P6613263050643221790

/-! ## A352100.P15986972277069125620

`floor((n-A002372(n+1))/2)+1`
-/

namespace A352100.P15986972277069125620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - A002372 (n + 1) : ℚ) / 2⌋ + 1

end

end A352100.P15986972277069125620

/-! ## A352100.P14871501364876242876

`floor((n-A035026(n+1))/2)+1`
-/

namespace A352100.P14871501364876242876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - A035026 (n + 1) : ℚ) / 2⌋ + 1

end

end A352100.P14871501364876242876

/-! ## A352100.P3702574001053820919

`floor(n/2)+1-A190353(2*(n+1))`
-/

namespace A352100.P3702574001053820919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + (1 - A190353 (2 * (n + 1)))

end

end A352100.P3702574001053820919

/-! ## A352100.P640415850268577979

`A008619(n-A002372(n+1))`
-/

namespace A352100.P640415850268577979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ((n : ℤ) - A002372 (n + 1)).toNat

end

end A352100.P640415850268577979

/-! ## A352100.P12737400629275931847

`A008619(n)-A002375(n+1)`
-/

namespace A352100.P12737400629275931847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n - A002375 (n + 1)

end

end A352100.P12737400629275931847

/-! ## A352100.P4372294261692557500

`A004526(n-A002372(n+1))+1`
-/

namespace A352100.P4372294261692557500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 ((n : ℤ) - A002372 (n + 1)).toNat + 1

end

end A352100.P4372294261692557500

/-! ## A352100.P5784147754623340995

`A263997(n+1)-A045917(n+1)`
-/

namespace A352100.P5784147754623340995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263997 (n + 1) - A045917 (n + 1)

end

end A352100.P5784147754623340995

/-!
# A352101: The numbers formed by removing the required prime factors to form the number from a set which is initially empty and that has primes added via the addition of the missing prime factors of numbers which cannot be created from those currently in the set. Start by trying to create the number 2.

The programs for A352101, there is no canonical definition to state claims against.
-/

/-! ## A352101.P2961894002823546718

`lt[A283241(A008287(n)), A078898(n)]`
-/

namespace A352101.P2961894002823546718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283241 (A008287 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352101.P2961894002823546718

/-! ## A352101.P1513737826945629350

`eq[A049825(n+1), A225662(n)]`
-/

namespace A352101.P1513737826945629350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049825 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225662 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A352101.P1513737826945629350

/-! ## A352101.P15232931199048194232

`eq[A121885(n+3), A131636(n+1)]`
-/

namespace A352101.P15232931199048194232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121885 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131636 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A352101.P15232931199048194232

/-! ## A352101.P18213095177223366693

`A361102(lt[A070548(n+3), A255668(3*n)]+1)`
-/

namespace A352101.P18213095177223366693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070548 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255668 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361102 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)

end

end A352101.P18213095177223366693

/-!
# A352102: Number of graph minors of the n-centipede graph.

The programs for A352102, there is no canonical definition to state claims against.
-/

/-! ## A352102.P3646774584229405405

`A291766(∑[∑[A156989(n+1)]])`
-/

namespace A352102.P3646774584229405405
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156989 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291766 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A352102.P3646774584229405405

/-! ## A352102.P1094434114054633804

`A037568(n+1)+A003056(A037562(n+1))`
-/

namespace A352102.P1094434114054633804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037568 (n + 1) + A003056 (A037562 (n + 1)).toNat

end

end A352102.P1094434114054633804

/-!
# A352103: a(n) is the maximal (or lazy) tribonacci representation of n using a binary system of vectors not containing three consecutive 0's.

The programs for A352103, the canonical program `A352103.P9753175658429631275` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352103 has offset 0).

The definition of A352103 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003796, A007088, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A352103.P9753175658429631275

`A007088(A003796(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A352103

/-- `A007088(A003796(n+1))` -/
def P9753175658429631275.Spec : Prop :=
  ∀ n, P9753175658429631275.a n = A352103 n

theorem P9753175658429631275.correct : P9753175658429631275.Spec := by
  intro n
  simp only [A352103]

end A352103

/-! ## A352103.P12951277286041300136

`record[A000007(A056974(2*n+1))*A007088(n)]`
-/

namespace A352103.P12951277286041300136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A056974 (2 * n + 1)).toNat * A007088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352103.P12951277286041300136

namespace A352103

/-- `record[A000007(A056974(2*n+1))*A007088(n)]` -/
def P12951277286041300136.Spec : Prop :=
  ∀ n, P12951277286041300136.a n = A352103 n

end A352103

/-! ## A352103.P7037755250159515246

`A185544(2*A003796(n+1))`
-/

namespace A352103.P7037755250159515246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185544 (2 * A003796 (n + 1)).toNat

end

end A352103.P7037755250159515246

namespace A352103

/-- `A185544(2*A003796(n+1))` -/
def P7037755250159515246.Spec : Prop :=
  ∀ n, P7037755250159515246.a n = A352103 n

end A352103

/-! ## A352103.P9264495617326355090

`A225237(A087027(n+1))`
-/

namespace A352103.P9264495617326355090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225237 (A087027 (n + 1)).toNat

end

end A352103.P9264495617326355090

namespace A352103

/-- `A225237(A087027(n+1))` -/
def P9264495617326355090.Spec : Prop :=
  ∀ n, P9264495617326355090.a n = A352103 n

end A352103

/-! ## A352103.P6209140691566508692

`filter[A038102(n+1), A168030(#)]`
-/

namespace A352103.P6209140691566508692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038102 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168030 (f1 j).toNat = 1) n)

end

end A352103.P6209140691566508692

namespace A352103

/-- `filter[A038102(n+1), A168030(#)]` -/
def P6209140691566508692.Spec : Prop :=
  ∀ n, P6209140691566508692.a n = A352103 n

end A352103

/-!
# A352104: a(n) is the number of 1's in the maximal tribonacci representation of n (A352103).

The programs for A352104, the canonical program `A352104.P4259153123948201544` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352104 has offset 0).

The definition of A352104 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A352103, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A352104.P4259153123948201544

`A007953(A352103(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A352104

/-- `A007953(A352103(n))` -/
def P4259153123948201544.Spec : Prop :=
  ∀ n, P4259153123948201544.a n = A352104 n

theorem P4259153123948201544.correct : P4259153123948201544.Spec := by
  intro n
  simp only [A352104]

end A352104

/-! ## A352104.P5136093213588841922

`∑{digits}[A352103(n), #]`
-/

namespace A352104.P5136093213588841922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A352104.P5136093213588841922

namespace A352104

/-- `∑{digits}[A352103(n), #]` -/
def P5136093213588841922.Spec : Prop :=
  ∀ n, (P5136093213588841922.a n : ℤ) = A352104 n

end A352104

/-! ## A352104.P15508340101043041630

`A356895(n)-A356894(n)`
-/

namespace A352104.P15508340101043041630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356895 n - A356894 n

end

end A352104.P15508340101043041630

namespace A352104

/-- `A356895(n)-A356894(n)` -/
def P15508340101043041630.Spec : Prop :=
  ∀ n, P15508340101043041630.a n = A352104 n

/-- Found by the tactic `unfold_references`. -/
theorem P15508340101043041630.correct : P15508340101043041630.Spec := by
  intro n
  simp only [A352104, Nat.add_sub_cancel, A352104.P15508340101043041630.a, A352104.P4259153123948201544.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A352103, A352103.P9753175658429631275.a, A356894, A356894.P3548736647204316849.f1, A356894.P3548736647204316849.a, A356895, A356895.P6293809667426970279.a, A003796, A003796.P430726989961333611.f1, A003796.P430726989961333611.f2, A003796.P430726989961333611.a, A007088, A007088.P12432121332583687413.a, A056974, A056974.P14269005406388105579.a, A097256, A097256.P15554420871632320681.a, A014082, A014082.P16446960074050354385.a, A035327, A035327.P258997810375859489.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A352104

/-! ## A352104.P15373510705996161422

`∑{digits}[A007088(A003796(n+1)), A005206(#)]`
-/

namespace A352104.P15373510705996161422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A003796 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A005206 x).sum

end

end A352104.P15373510705996161422

namespace A352104

/-- `∑{digits}[A007088(A003796(n+1)), A005206(#)]` -/
def P15373510705996161422.Spec : Prop :=
  ∀ n, P15373510705996161422.a n = A352104 n

end A352104

/-! ## A352104.P10392264076060315028

`∑{digits}[A007088(A003796(n+1)), A007088(#)]`
-/

namespace A352104.P10392264076060315028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A003796 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A007088 x).sum

end

end A352104.P10392264076060315028

namespace A352104

/-- `∑{digits}[A007088(A003796(n+1)), A007088(#)]` -/
def P10392264076060315028.Spec : Prop :=
  ∀ n, P10392264076060315028.a n = A352104 n

end A352104

/-! ## A352104.P1634880051571580755

`A000120(comp[A004779(n)])`
-/

namespace A352104.P1634880051571580755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004779 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A352104.P1634880051571580755

namespace A352104

/-- `A000120(comp[A004779(n)])` -/
def P1634880051571580755.Spec : Prop :=
  ∀ n, P1634880051571580755.a n = A352104 n

end A352104

/-! ## A352104.P10151442079915324402

`record[A352103(A002262(n))]%9`
-/

namespace A352104.P10151442079915324402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 (A002262 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 9

end

end A352104.P10151442079915324402

namespace A352104

/-- `record[A352103(A002262(n))]%9` -/
def P10151442079915324402.Spec : Prop :=
  ∀ n, P10151442079915324402.a n = A352104 n

end A352104

/-!
# A352105: Numbers whose maximal tribonacci representation (A352103) is palindromic.

The programs for A352105, the canonical program `A352105.P912367162564622228` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352105 has offset 1).

The definition of A352105 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 161 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A352105.P912367162564622228

`eq[0, A175919(A003796(n+1))]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A352105

/-- `eq[0, A175919(A003796(n+1))]` -/
def P912367162564622228.Spec : Prop :=
  ∀ n, (P912367162564622228.a n : ℤ) = A352105 (n + 1)

theorem P912367162564622228.correct : P912367162564622228.Spec := by
  intro n
  simp only [A352105, Nat.add_sub_cancel]

end A352105

/-! ## A352105.P14210504529522848669

`lt[A175919(A003796(n+1)), A000119(n)]`
-/

namespace A352105.P14210504529522848669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 (A003796 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000119 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352105.P14210504529522848669

namespace A352105

/-- `lt[A175919(A003796(n+1)), A000119(n)]` -/
def P14210504529522848669.Spec : Prop :=
  ∀ n, (P14210504529522848669.a n : ℤ) = A352105 (n + 1)

end A352105

/-! ## A352105.P13951020845365208383

`lt[A175919(A003796(n+1)), A050603(n)]`
-/

namespace A352105.P13951020845365208383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 (A003796 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352105.P13951020845365208383

namespace A352105

/-- `lt[A175919(A003796(n+1)), A050603(n)]` -/
def P13951020845365208383.Spec : Prop :=
  ∀ n, (P13951020845365208383.a n : ℤ) = A352105 (n + 1)

end A352105

/-! ## A352105.P6251531232499316107

`lt[A175919(A003796(n+1)), A167489(n)]`
-/

namespace A352105.P6251531232499316107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 (A003796 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167489 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352105.P6251531232499316107

namespace A352105

/-- `lt[A175919(A003796(n+1)), A167489(n)]` -/
def P6251531232499316107.Spec : Prop :=
  ∀ n, (P6251531232499316107.a n : ℤ) = A352105 (n + 1)

end A352105

/-! ## A352105.P10081420943297513449

`lt[A175919(A003796(n+1)), A227349(n)]`
-/

namespace A352105.P10081420943297513449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 (A003796 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227349 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352105.P10081420943297513449

namespace A352105

/-- `lt[A175919(A003796(n+1)), A227349(n)]` -/
def P10081420943297513449.Spec : Prop :=
  ∀ n, (P10081420943297513449.a n : ℤ) = A352105 (n + 1)

end A352105

/-! ## A352105.P9592307071111045697

`lt[A175919(A003796(n+1)), A284559(n)]`
-/

namespace A352105.P9592307071111045697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 (A003796 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284559 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352105.P9592307071111045697

namespace A352105

/-- `lt[A175919(A003796(n+1)), A284559(n)]` -/
def P9592307071111045697.Spec : Prop :=
  ∀ n, (P9592307071111045697.a n : ℤ) = A352105 (n + 1)

end A352105

/-! ## A352105.P5058186055778066916

`lt[A175919(A003796(n+1)), A349520(n+1)]`
-/

namespace A352105.P5058186055778066916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 (A003796 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349520 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352105.P5058186055778066916

namespace A352105

/-- `lt[A175919(A003796(n+1)), A349520(n+1)]` -/
def P5058186055778066916.Spec : Prop :=
  ∀ n, (P5058186055778066916.a n : ℤ) = A352105 (n + 1)

end A352105

/-!
# A352106: Numbers whose binary and maximal tribonacci representations are both palindromic.

The programs for A352106, there is no canonical definition to state claims against.
-/

/-! ## A352106.P5046017421904481963

`∩[A006995(n+1), A352105(n+1)]`
-/

namespace A352106.P5046017421904481963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352105 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352106.P5046017421904481963

/-! ## A352106.P2462704913940845518

`∩[A180204(n+1), A352105(n+1)]`
-/

namespace A352106.P2462704913940845518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180204 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352105 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352106.P2462704913940845518

/-! ## A352106.P1718850543585726230

`∩[record[A049776(n+1)-1], A352105(n+1)]`
-/

namespace A352106.P1718850543585726230
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049776 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352105 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A352106.P1718850543585726230

/-! ## A352106.P13545755233794007325

`∩[A352105(n+1), record[n-A303534(n)²]]`
-/

namespace A352106.P13545755233794007325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352105 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A303534 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352106.P13545755233794007325

/-! ## A352106.P2192948597543667139

`filter[A352105(n+1), A178225(#)]`
-/

namespace A352106.P2192948597543667139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352105 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178225 (f1 j).toNat = 1) n)

end

end A352106.P2192948597543667139

/-!
# A352108: Numbers k such that k and k+1 are both lazy-tribonacci-Niven numbers (A352107).

The programs for A352108, there is no canonical definition to state claims against.
-/

/-! ## A352108.P218548727112843535

`∩[A352107(n+1)-1, A352107(n+1)]`
-/

namespace A352108.P218548727112843535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352107 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352107 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352108.P218548727112843535

/-! ## A352108.P11307616764219489032

`∩[A352107(n+1), A023443(A352107(n+1))]`
-/

namespace A352108.P11307616764219489032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352107 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A352107 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352108.P11307616764219489032

/-!
# A352109: Starts of runs of 3 consecutive lazy-tribonacci-Niven numbers (A352107).

The programs for A352109, there is no canonical definition to state claims against.
-/

/-! ## A352109.P14847512195789534751

`∩[A352108(n+1)-1, A352108(n+1)]`
-/

namespace A352109.P14847512195789534751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352108 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352108 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352109.P14847512195789534751

/-!
# A352110: Starts of runs of 4 consecutive lazy-tribonacci-Niven numbers (A352107).

The programs for A352110, there is no canonical definition to state claims against.
-/

/-! ## A352110.P3286894235243709410

`∩[A352109(n+1)-1, A352109(n+1)]`
-/

namespace A352110.P3286894235243709410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352109 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352110.P3286894235243709410

/-!
# A352111: In the factorial base expansion of n, replace each place value, say k! with k > 0, by (-1)^(k-1) * k!.

The programs for A352111, there is no canonical definition to state claims against.
-/

/-! ## A352111.P6663400039034511

`A352112(n)%A101554(n)`
-/

namespace A352111.P6663400039034511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A352112 n) (A101554 n)

end

end A352111.P6663400039034511

/-! ## A352111.P3380775786812407316

`A352112(n^A091717(n+1))`
-/

namespace A352111.P3380775786812407316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352112 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A091717 (n + 1) : ℤ))).toNat

end

end A352111.P3380775786812407316

/-! ## A352111.P12651093797802906273

`A352112(n)+A010673(A352115(n))`
-/

namespace A352111.P12651093797802906273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352112 n + A010673 (A352115 n).toNat

end

end A352111.P12651093797802906273

/-! ## A352111.P6992112625511718391

`A352112(n)+A000007(A370233(n))`
-/

namespace A352111.P6992112625511718391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352112 n + A000007 (A370233 n).toNat

end

end A352111.P6992112625511718391

/-! ## A352111.P18010103791517967464

`A352112(n)*A361948(A361948(n))`
-/

namespace A352111.P18010103791517967464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352112 n * A361948 (A361948 n).toNat

end

end A352111.P18010103791517967464

/-!
# A352112: In the primorial base expansion of n, replace each place value, say A002110(k) with k >= 0, by (-1)^k * A002110(k).

The programs for A352112, there is no canonical definition to state claims against.
-/

/-! ## A352112.P12830730198477993833

`n-A070437(A056453(n+1))`
-/

namespace A352112.P12830730198477993833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A070437 (A056453 (n + 1)).toNat

end

end A352112.P12830730198477993833

/-!
# A352113: Expansion of e.g.f. (1 - log(1 - 3*x))^(1/3).

The programs for A352113, there is no canonical definition to state claims against.
-/

/-! ## A352113.P567810805825723054

`A049782(3*(n+1)^(n-1))`
-/

namespace A352113.P567810805825723054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049782 (SequenceMachineLib.roundAway (3 * (n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A352113.P567810805825723054

/-! ## A352113.P14104191918713876235

`A306927(A119649(n)+2)`
-/

namespace A352113.P14104191918713876235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306927 (A119649 n + 2).toNat

end

end A352113.P14104191918713876235

/-!
# A352114: Expansion of e.g.f. (1 - log(1 - 4*x))^(1/4).

The programs for A352114, there is no canonical definition to state claims against.
-/

/-! ## A352114.P3584412331431775311

`A236380(A292932(n))+1`
-/

namespace A352114.P3584412331431775311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236380 (A292932 n).toNat + 1

end

end A352114.P3584412331431775311

/-! ## A352114.P13344550721577438557

`A001065(lcm(2, A301335(n))+1)`
-/

namespace A352114.P13344550721577438557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (Int.lcm 2 (A301335 n) + 1)

end

end A352114.P13344550721577438557

/-!
# A352115: Partial sums of the even triangular numbers (A014494).

The programs for A352115, the canonical program `A352115.P16343132515004381264` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352115 has offset 0).

The definition of A352115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A352115.P16343132515004381264

`ogf((6x+4x^2+6x^3)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A352115

/-- `ogf((6x+4x^2+6x^3)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P16343132515004381264.Spec : Prop :=
  ∀ n, P16343132515004381264.a n = A352115 n

theorem P16343132515004381264.correct : P16343132515004381264.Spec := by
  intro n
  simp only [A352115]

end A352115

/-! ## A352115.P2198151441432500455

`(n+1)*(4*n²+8*n+3-3*(-1)^n)/6`
-/

namespace A352115.P2198151441432500455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((4 * n ^ 2 + 8 * n + 3 : ℤ) - 3 * (-1) ^ n) : ℚ) / 6

end

end A352115.P2198151441432500455

namespace A352115

/-- `(n+1)*(4*n²+8*n+3-3*(-1)^n)/6` -/
def P2198151441432500455.Spec : Prop :=
  ∀ n, P2198151441432500455.a n = (A352115 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2198151441432500455.correct : P2198151441432500455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A352115, Nat.add_sub_cancel, A352115.P2198151441432500455.a, A352115.P16343132515004381264.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A352115

/-! ## A352115.P10580641687462032406

`∑[C(∑[3^(n%2)], 2)]`
-/

namespace A352115.P10580641687462032406
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (n % 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P10580641687462032406

namespace A352115

/-- `∑[C(∑[3^(n%2)], 2)]` -/
def P10580641687462032406.Spec : Prop :=
  ∀ n, (P10580641687462032406.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P14116818057449838082

`∑[C(∑[3^and(1, n)], 2)]`
-/

namespace A352115.P14116818057449838082
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ Nat.land 1 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P14116818057449838082

namespace A352115

/-- `∑[C(∑[3^and(1, n)], 2)]` -/
def P14116818057449838082.Spec : Prop :=
  ∀ n, (P14116818057449838082.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P6941509767287782769

`∑[C(∑[C(3, and(1, n))], 2)]`
-/

namespace A352115.P6941509767287782769
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (Nat.land 1 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P6941509767287782769

namespace A352115

/-- `∑[C(∑[C(3, and(1, n))], 2)]` -/
def P6941509767287782769.Spec : Prop :=
  ∀ n, (P6941509767287782769.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P12962433988074504218

`∑[∑[lcm(2, lcm(2, n)+n)]]`
-/

namespace A352115.P12962433988074504218
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (Nat.lcm 2 n + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P12962433988074504218

namespace A352115

/-- `∑[∑[lcm(2, lcm(2, n)+n)]]` -/
def P12962433988074504218.Spec : Prop :=
  ∀ n, (P12962433988074504218.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P10817380432838034763

`∑[C(or(1, n+1)+n, 2)]`
-/

namespace A352115.P10817380432838034763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 (n + 1) + n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P10817380432838034763

namespace A352115

/-- `∑[C(or(1, n+1)+n, 2)]` -/
def P10817380432838034763.Spec : Prop :=
  ∀ n, (P10817380432838034763.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P9654576609543508780

`∑[C(∑[(2*n)%4+1], 2)]`
-/

namespace A352115.P9654576609543508780
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n % 4 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P9654576609543508780

namespace A352115

/-- `∑[C(∑[(2*n)%4+1], 2)]` -/
def P9654576609543508780.Spec : Prop :=
  ∀ n, (P9654576609543508780.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P12453534909638865485

`∑[C(∑[4-a(n-1)], 2)]` with `a(0)=1`
-/

namespace A352115.P12453534909638865485
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  4 - f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P12453534909638865485

namespace A352115

/-- `∑[C(∑[4-a(n-1)], 2)]` -/
def P12453534909638865485.Spec : Prop :=
  ∀ n, (P12453534909638865485.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P4788035356888753181

`∑[C(gcd(2, n+1)+2*n, 2)]`
-/

namespace A352115.P4788035356888753181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.gcd 2 (n + 1) + 2 * n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P4788035356888753181

namespace A352115

/-- `∑[C(gcd(2, n+1)+2*n, 2)]` -/
def P4788035356888753181.Spec : Prop :=
  ∀ n, (P4788035356888753181.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P16072919912994947871

`∑[(and(1, n)+n)*(2*n+1)]`
-/

namespace A352115.P16072919912994947871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + n) * (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P16072919912994947871

namespace A352115

/-- `∑[(and(1, n)+n)*(2*n+1)]` -/
def P16072919912994947871.Spec : Prop :=
  ∀ n, (P16072919912994947871.a n : ℤ) = A352115 n

end A352115

/-! ## A352115.P356655161685432184

`∑[(2*n+1)*(or(1, n+1)-1)]`
-/

namespace A352115.P356655161685432184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((Nat.lor 1 (n + 1) : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P356655161685432184

namespace A352115

/-- `∑[(2*n+1)*(or(1, n+1)-1)]` -/
def P356655161685432184.Spec : Prop :=
  ∀ n, P356655161685432184.a n = A352115 n

end A352115

/-! ## A352115.P13357446445909358706

`∑[(2*n+1)*∑[2-a(n-1)]]` with `a(0)=0`
-/

namespace A352115.P13357446445909358706
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  2 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P13357446445909358706

namespace A352115

/-- `∑[(2*n+1)*∑[2-a(n-1)]]` -/
def P13357446445909358706.Spec : Prop :=
  ∀ n, P13357446445909358706.a n = A352115 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13357446445909358706.correct : P13357446445909358706.Spec := by
  sequence_tactic Tactics.keepers_merged [A352115] [A352115.P13357446445909358706.f2, A352115.P13357446445909358706.f1, A352115.P13357446445909358706.a, A352115.P16343132515004381264.a] []

end A352115

/-! ## A352115.P4418160599657704384

`∑[A014494(n)]`
-/

namespace A352115.P4418160599657704384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P4418160599657704384

namespace A352115

/-- `∑[A014494(n)]` -/
def P4418160599657704384.Spec : Prop :=
  ∀ n, P4418160599657704384.a n = A352115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4418160599657704384.correct : P4418160599657704384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352115] [A352115.P4418160599657704384.f1, A352115.P4418160599657704384.a, A352115.P16343132515004381264.a] [A014494, A014494.P4970245120649333827.a]

end A352115

/-! ## A352115.P7225281737722732520

`∑[2*A074378(n)]`
-/

namespace A352115.P7225281737722732520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074378 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P7225281737722732520

namespace A352115

/-- `∑[2*A074378(n)]` -/
def P7225281737722732520.Spec : Prop :=
  ∀ n, P7225281737722732520.a n = A352115 n

end A352115

/-! ## A352115.P4038872401274666585

`∑[A193867(n+1)-1]`
-/

namespace A352115.P4038872401274666585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193867 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P4038872401274666585

namespace A352115

/-- `∑[A193867(n+1)-1]` -/
def P4038872401274666585.Spec : Prop :=
  ∀ n, P4038872401274666585.a n = A352115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4038872401274666585.correct : P4038872401274666585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352115] [A352115.P4038872401274666585.f1, A352115.P4038872401274666585.a, A352115.P16343132515004381264.a] [A193867, A193867.P15975463476327367108.a, A014494, A014494.P4970245120649333827.a]

end A352115

/-! ## A352115.P7108574606601821715

`∑[A354595(n+1)-(n+1)]`
-/

namespace A352115.P7108574606601821715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354595 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352115.P7108574606601821715

namespace A352115

/-- `∑[A354595(n+1)-(n+1)]` -/
def P7108574606601821715.Spec : Prop :=
  ∀ n, P7108574606601821715.a n = A352115 n

end A352115

/-! ## A352115.P11282172624894567755

`A111746(n)+A001057(n)`
-/

namespace A352115.P11282172624894567755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111746 n + A001057 n

end

end A352115.P11282172624894567755

namespace A352115

/-- `A111746(n)+A001057(n)` -/
def P11282172624894567755.Spec : Prop :=
  ∀ n, P11282172624894567755.a n = A352115 n

end A352115

/-! ## A352115.P4046288732827369961

`A111746(n)-A130472(n)`
-/

namespace A352115.P4046288732827369961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111746 n - A130472 n

end

end A352115.P4046288732827369961

namespace A352115

/-- `A111746(n)-A130472(n)` -/
def P4046288732827369961.Spec : Prop :=
  ∀ n, P4046288732827369961.a n = A352115 n

end A352115

/-! ## A352115.P11283652085120295406

`A238411(n+1)+A006331(n)`
-/

namespace A352115.P11283652085120295406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238411 (n + 1) + A006331 n

end

end A352115.P11283652085120295406

namespace A352115

/-- `A238411(n+1)+A006331(n)` -/
def P11283652085120295406.Spec : Prop :=
  ∀ n, P11283652085120295406.a n = A352115 n

end A352115

/-!
# A352116: Partial sums of the odd triangular numbers (A014493).

The programs for A352116, the canonical program `A352116.P10023477106212243746` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352116 has offset 1).

The definition of A352116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A352116.P12045441416411112259

`ogf((1+2x+10x^2+2x^3+x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`
-/

namespace A352116.P12045441416411112259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 10, 2, 1] [1, -2, -1, 4, -1, -2, 1] n

end

end A352116.P12045441416411112259

namespace A352116

/-- `ogf((1+2x+10x^2+2x^3+x^4)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P12045441416411112259.Spec : Prop :=
  ∀ n, P12045441416411112259.a n = A352116 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12045441416411112259.correct : P12045441416411112259.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A352116, Nat.add_sub_cancel, A352116.P12045441416411112259.a, A352116.P10023477106212243746.a, A000447, A000447.P17250821094733215500.a, A352115, A352115.P16343132515004381264.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 10, 2, 1] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 6, 4, 6] [1, -2, -1, 4, -1, -2, 1] [1] [1, -2, -1, 4, -1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A352116

/-! ## A352116.P14198472526386667906

`(n+1)*(4*(n+1)²-1-3*(-1)^(n+1))/6`
-/

namespace A352116.P14198472526386667906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((4 * (n + 1) ^ 2 : ℤ) - 1 - 3 * (-1) ^ (n + 1)) : ℚ) / 6

end

end A352116.P14198472526386667906

namespace A352116

/-- `(n+1)*(4*(n+1)²-1-3*(-1)^(n+1))/6` -/
def P14198472526386667906.Spec : Prop :=
  ∀ n, P14198472526386667906.a n = (A352116 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14198472526386667906.correct : P14198472526386667906.Spec := by
  sequence_tactic Tactics.window7_closers_references [A352116] [A352116.P14198472526386667906.a, A352116.P10023477106212243746.a] [A000447, A000447.P17250821094733215500.a, A352115, A352115.P16343132515004381264.a]

end A352116

/-! ## A352116.P10334164648572434710

`A352115(n)+(-1)^n*(n+1)`
-/

namespace A352116.P10334164648572434710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352115 n + (-1) ^ n * (n + 1 : ℤ)

end

end A352116.P10334164648572434710

namespace A352116

/-- `A352115(n)+(-1)^n*(n+1)` -/
def P10334164648572434710.Spec : Prop :=
  ∀ n, P10334164648572434710.a n = A352116 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10334164648572434710.correct : P10334164648572434710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352116] [A352116.P10334164648572434710.a, A352116.P10023477106212243746.a] [A000447, A000447.P17250821094733215500.a, A352115, A352115.P16343132515004381264.a]

end A352116

/-! ## A352116.P10023477106212243746

`A000447(n+1)-A352115(n)`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A352116

/-- `A000447(n+1)-A352115(n)` -/
def P10023477106212243746.Spec : Prop :=
  ∀ n, P10023477106212243746.a n = A352116 (n + 1)

theorem P10023477106212243746.correct : P10023477106212243746.Spec := by
  intro n
  simp only [A352116, Nat.add_sub_cancel]

end A352116

/-! ## A352116.P13625663799879448414

`∑[record[C(or(2, n), 2)]]`
-/

namespace A352116.P13625663799879448414
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 2 n) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P13625663799879448414

namespace A352116

/-- `∑[record[C(or(2, n), 2)]]` -/
def P13625663799879448414.Spec : Prop :=
  ∀ n, (P13625663799879448414.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P5101775164104737363

`∑[record[C(xor(2, n), 2)]]`
-/

namespace A352116.P5101775164104737363
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.xor 2 n) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P5101775164104737363

namespace A352116

/-- `∑[record[C(xor(2, n), 2)]]` -/
def P5101775164104737363.Spec : Prop :=
  ∀ n, (P5101775164104737363.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P10005660321958610526

`∑[record[C(n, and(2, n))]]`
-/

namespace A352116.P10005660321958610526
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (Nat.land 2 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P10005660321958610526

namespace A352116

/-- `∑[record[C(n, and(2, n))]]` -/
def P10005660321958610526.Spec : Prop :=
  ∀ n, (P10005660321958610526.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P13020060579606060649

`∑[C(eq[n, or(2, n)], 2)]`
-/

namespace A352116.P13020060579606060649
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => f2 j = f3 j) n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P13020060579606060649

namespace A352116

/-- `∑[C(eq[n, or(2, n)], 2)]` -/
def P13020060579606060649.Spec : Prop :=
  ∀ n, (P13020060579606060649.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P15336183254535044397

`∑[C(lt[xor(2, n), n], 2)]`
-/

namespace A352116.P15336183254535044397
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => f2 j < f3 j) n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P15336183254535044397

namespace A352116

/-- `∑[C(lt[xor(2, n), n], 2)]` -/
def P15336183254535044397.Spec : Prop :=
  ∀ n, (P15336183254535044397.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P15646946238243298695

`∑[or(1, n)*Δ[n²]]`
-/

namespace A352116.P15646946238243298695
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P15646946238243298695

namespace A352116

/-- `∑[or(1, n)*Δ[n²]]` -/
def P15646946238243298695.Spec : Prop :=
  ∀ n, P15646946238243298695.a n = A352116 (n + 1)

end A352116

/-! ## A352116.P2397258960782592757

`∑[(2*n+1)*or(1, n)]`
-/

namespace A352116.P2397258960782592757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P2397258960782592757

namespace A352116

/-- `∑[(2*n+1)*or(1, n)]` -/
def P2397258960782592757.Spec : Prop :=
  ∀ n, (P2397258960782592757.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P14932755676285077392

`∑[C(gcd(2, n)+2*n, 2)]`
-/

namespace A352116.P14932755676285077392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.gcd 2 n + 2 * n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P14932755676285077392

namespace A352116

/-- `∑[C(gcd(2, n)+2*n, 2)]` -/
def P14932755676285077392.Spec : Prop :=
  ∀ n, (P14932755676285077392.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P8053409046620822147

`∑[C(or(1, n)+n+1, 2)]`
-/

namespace A352116.P8053409046620822147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 n + (n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P8053409046620822147

namespace A352116

/-- `∑[C(or(1, n)+n+1, 2)]` -/
def P8053409046620822147.Spec : Prop :=
  ∀ n, (P8053409046620822147.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P14096975495609678853

`∑[or(1, n*or(3, 2*n))]`
-/

namespace A352116.P14096975495609678853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n * Nat.lor 3 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P14096975495609678853

namespace A352116

/-- `∑[or(1, n*or(3, 2*n))]` -/
def P14096975495609678853.Spec : Prop :=
  ∀ n, (P14096975495609678853.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P15589735174574234129

`∑[lcm(n+1+n, or(1, n))]`
-/

namespace A352116.P15589735174574234129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1 + n) (Nat.lor 1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P15589735174574234129

namespace A352116

/-- `∑[lcm(n+1+n, or(1, n))]` -/
def P15589735174574234129.Spec : Prop :=
  ∀ n, (P15589735174574234129.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P15093176650193877656

`∑[C(and(1, n+1)+2*n+1, 2)]`
-/

namespace A352116.P15093176650193877656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.land 1 (n + 1) + (2 * n + 1)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P15093176650193877656

namespace A352116

/-- `∑[C(and(1, n+1)+2*n+1, 2)]` -/
def P15093176650193877656.Spec : Prop :=
  ∀ n, (P15093176650193877656.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P2569832194013422413

`∑[(2*n+1)*((n+1)%2+n)]`
-/

namespace A352116.P2569832194013422413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * ((n + 1) % 2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P2569832194013422413

namespace A352116

/-- `∑[(2*n+1)*((n+1)%2+n)]` -/
def P2569832194013422413.Spec : Prop :=
  ∀ n, (P2569832194013422413.a n : ℤ) = A352116 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2569832194013422413.correct : P2569832194013422413.Spec := by
  sequence_tactic Tactics.window7_closers_references [A352116] [A352116.P2569832194013422413.f1, A352116.P2569832194013422413.a, A352116.P10023477106212243746.a] [A000447, A000447.P17250821094733215500.a, A352115, A352115.P16343132515004381264.a]

end A352116

/-! ## A352116.P13763574158407737569

`∑[(and(1, n+1)+n)*(2*n+1)]`
-/

namespace A352116.P13763574158407737569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 (n + 1) + n) * (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P13763574158407737569

namespace A352116

/-- `∑[(and(1, n+1)+n)*(2*n+1)]` -/
def P13763574158407737569.Spec : Prop :=
  ∀ n, (P13763574158407737569.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P12126212490194446692

`a(n-1)+(2*n+1)*or(1, n)` with `a(0)=1`
-/

namespace A352116.P12126212490194446692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 * n + 1) * Nat.lor 1 n

end

end A352116.P12126212490194446692

namespace A352116

/-- `a(n-1)+(2*n+1)*or(1, n)` -/
def P12126212490194446692.Spec : Prop :=
  ∀ n, (P12126212490194446692.a n : ℤ) = A352116 (n + 1)

end A352116

/-! ## A352116.P1428219690391943877

`∑[(2*n+1)*∑[2-a(n-1)]]` with `a(0)=1, a(1)=0`
-/

namespace A352116.P1428219690391943877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  2 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352116.P1428219690391943877

namespace A352116

/-- `∑[(2*n+1)*∑[2-a(n-1)]]` -/
def P1428219690391943877.Spec : Prop :=
  ∀ n, P1428219690391943877.a n = A352116 (n + 1)

end A352116

/-!
# A352117: Expansion of e.g.f. 1/sqrt(2 - exp(2*x)).

The programs for A352117, there is no canonical definition to state claims against.
-/

/-! ## A352117.P15738255492756315398

`A084820(A101483(n))`
-/

namespace A352117.P15738255492756315398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084820 (A101483 n).toNat

end

end A352117.P15738255492756315398

/-! ## A352117.P6020583006899080634

`A065033(Δ[abs(A352121(n))])`
-/

namespace A352117.P6020583006899080634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A352121 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (f1 (n + 1) - f1 n).toNat

end

end A352117.P6020583006899080634

/-!
# A352118: Expansion of e.g.f. 1/(2 - exp(3*x))^(1/3).

The programs for A352118, there is no canonical definition to state claims against.
-/

/-! ## A352118.P2971936242678982899

`A287635(∏[∑[n+1]])`
-/

namespace A352118.P2971936242678982899
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287635 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A352118.P2971936242678982899

/-!
# A352119: Expansion of e.g.f. 1/(2 - exp(4*x))^(1/4).

The programs for A352119, there is no canonical definition to state claims against.
-/

/-! ## A352119.P10114800967440436261

`A110091(2*(3*n+1)!/(2*(n+1))!)`
-/

namespace A352119.P10114800967440436261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110091 (SequenceMachineLib.roundAway ((2 * Nat.factorial (3 * n + 1) : ℚ) / (Nat.factorial (2 * (n + 1)) : ℚ))).toNat

end

end A352119.P10114800967440436261

/-!
# A352121: Expansion of e.g.f. sqrt(2 - exp(-2*x)).

The programs for A352121, there is no canonical definition to state claims against.
-/

/-! ## A352121.P5153899290739243563

`A110665(A001831(n))`
-/

namespace A352121.P5153899290739243563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110665 (A001831 n).toNat

end

end A352121.P5153899290739243563

/-! ## A352121.P9994741869933062535

`A030640(A001831(n)-1)`
-/

namespace A352121.P9994741869933062535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030640 (A001831 n - 1).toNat

end

end A352121.P9994741869933062535

/-!
# A352123: Expansion of e.g.f. (2 - exp(-4*x))^(1/4).

The programs for A352123, there is no canonical definition to state claims against.
-/

/-! ## A352123.P11460017988036643392

`A290880(n)%A310599(2^n*n!)`
-/

namespace A352123.P11460017988036643392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A290880 n) (A310599 (2 ^ n * Nat.factorial n))

end

end A352123.P11460017988036643392

/-!
# A352124: Fibonacci numbers k such that pi(k) is also a Fibonacci number.

The programs for A352124, there is no canonical definition to state claims against.
-/

/-! ## A352124.P14380913607904420139

`∑{#}[n-1, C(C(n-1, floor(n/2))+1-#, #)]`
-/

namespace A352124.P14380913607904420139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((Nat.choose ((n : ℤ) - 1).toNat ⌊(n : ℚ) / 2⌋.toNat + 1 : ℤ) - (k : ℤ)).toNat k

end

end A352124.P14380913607904420139

/-! ## A352124.P2176460865783888608

`floor((A128737(n)+3)*n/3)`
-/

namespace A352124.P2176460865783888608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A128737 n + 3 : ℚ) * ((n : ℚ) / 3)⌋

end

end A352124.P2176460865783888608

/-! ## A352124.P17077714122178819548

`∑[ceil(n/3)]*A026352(C(n, 5))`
-/

namespace A352124.P17077714122178819548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A026352 (Nat.choose n 5)

end

end A352124.P17077714122178819548

/-!
# A352127: a(n) is the smallest even number whose n smallest divisors > 2 are all odd.

The programs for A352127, there is no canonical definition to state claims against.
-/

/-! ## A352127.P17315899685667406325

`A203461(A157100(n))`
-/

namespace A352127.P17315899685667406325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203461 (A157100 n).toNat

end

end A352127.P17315899685667406325

/-!
# A352128: Number of strict integer partitions of n with (1) as many even parts as odd parts, and (2) as many even conjugate parts as odd conjugate parts.

The programs for A352128, there is no canonical definition to state claims against.
-/

/-! ## A352128.P16739550049132830615

`A277731(A187920(n+2))`
-/

namespace A352128.P16739550049132830615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277731 (A187920 (n + 2)).toNat

end

end A352128.P16739550049132830615

/-! ## A352128.P12927663211706687240

`A024326(or(5, A018399(n+1)))`
-/

namespace A352128.P12927663211706687240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024326 (Int.lor 5 (A018399 (n + 1))).toNat

end

end A352128.P12927663211706687240

/-! ## A352128.P5865438113211989468

`and(A001694(A285785(n+1)), A007318(n))`
-/

namespace A352128.P5865438113211989468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001694 (A285785 (n + 1)).toNat) (A007318 n)

end

end A352128.P5865438113211989468

/-! ## A352128.P7720593396752900481

`A000161(A002822(n+1)+A000198(n+1))`
-/

namespace A352128.P7720593396752900481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000161 (A002822 (n + 1) + A000198 (n + 1)).toNat

end

end A352128.P7720593396752900481

/-! ## A352128.P7827414848273600012

`A056170(A125851(n+3)+A000120(2*n+3))`
-/

namespace A352128.P7827414848273600012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A125851 (n + 3) + A000120 (2 * n + 3)).toNat

end

end A352128.P7827414848273600012

/-!
# A352129: Number of strict integer partitions of n with as many even conjugate parts as odd conjugate parts.

The programs for A352129, there is no canonical definition to state claims against.
-/

/-! ## A352129.P942753239316610071

`Δ[A048766(record[A095732(n+1)])]`
-/

namespace A352129.P942753239316610071
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095732 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A352129.P942753239316610071

/-! ## A352129.P12190403586772026411

`Δ[A007412(A245271(n))%A245271(n)]`
-/

namespace A352129.P12190403586772026411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007412 (A245271 n).toNat) (A245271 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A352129.P12190403586772026411

/-! ## A352129.P14969074638494594090

`A025851(lt[A024655(n), A114095(2*n+1)])`
-/

namespace A352129.P14969074638494594090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024655 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114095 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025851 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A352129.P14969074638494594090

/-! ## A352129.P8736101888520862666

`A029320(lt[A348781(n+1), A348785(3*n+2)])`
-/

namespace A352129.P8736101888520862666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348781 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348785 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029320 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A352129.P8736101888520862666

/-! ## A352129.P8528287137616134774

`Δ[Δ[A000194(A027337(2*n+1))]]`
-/

namespace A352129.P8528287137616134774
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A027337 (2 * n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A352129.P8528287137616134774

/-!
# A352131: Number of strict integer partitions of n with same number of even parts as odd conjugate parts.

The programs for A352131, there is no canonical definition to state claims against.
-/

/-! ## A352131.P15590774333753439821

`A162909(A162933(2*(n+1)))-A209229(n)`
-/

namespace A352131.P15590774333753439821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162909 (A162933 (2 * (n + 1))).toNat - A209229 n

end

end A352131.P15590774333753439821

/-! ## A352131.P11180923968584785080

`A196563(A209229(n)+A002839(n+1))`
-/

namespace A352131.P11180923968584785080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196563 (A209229 n + A002839 (n + 1)).toNat

end

end A352131.P11180923968584785080

/-! ## A352131.P5146580617942410191

`A257990(A054543(n+1))-A209229(n)`
-/

namespace A352131.P5146580617942410191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257990 (A054543 (n + 1)).toNat - A209229 n

end

end A352131.P5146580617942410191

/-! ## A352131.P6748282362844436007

`A257990(A054543(n+1))-char[A344493(n)]`
-/

namespace A352131.P6748282362844436007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344493 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257990 (A054543 (n + 1)).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A352131.P6748282362844436007

/-! ## A352131.P11105632019308222705

`A097795(xor(9, A124108(n)))`
-/

namespace A352131.P11105632019308222705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097795 (Int.xor 9 (A124108 n)).toNat

end

end A352131.P11105632019308222705

/-!
# A352133: Centered cube numbers that can be written as sums of two other cubes in at least one way.

The programs for A352133, there is no canonical definition to state claims against.
-/

/-! ## A352133.P12933520061236545425

`A352134(n+1)^3+(A352134(n+1)+1)^3`
-/

namespace A352133.P12933520061236545425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352134 (n + 1) ^ 3 + (A352134 (n + 1) + 1) ^ 3

end

end A352133.P12933520061236545425

/-! ## A352133.P14981247859629453618

`A352135(n+1)^3+A352136(n+1)^3`
-/

namespace A352133.P14981247859629453618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352135 (n + 1) ^ 3 + A352136 (n + 1) ^ 3

end

end A352133.P14981247859629453618

/-! ## A352133.P4695096353099414687

`A005898(A352134(1+n))`
-/

namespace A352133.P4695096353099414687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 (A352134 (1 + n)).toNat

end

end A352133.P4695096353099414687

/-! ## A352133.P1241644407089806954

`A246695(2*A352134(n+1))`
-/

namespace A352133.P1241644407089806954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246695 (2 * A352134 (n + 1)).toNat

end

end A352133.P1241644407089806954

/-! ## A352133.P16286288227713063398

`∩[A293647(n+1), A005898(n)]`
-/

namespace A352133.P16286288227713063398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293647 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005898 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352133.P16286288227713063398

/-!
# A352139: Expansion of e.g.f. 1/(exp(x) - log(1 - x)).

The programs for A352139, there is no canonical definition to state claims against.
-/

/-! ## A352139.P14591272560876304710

`xor(A101281(A000142(n)), A269428(n))`
-/

namespace A352139.P14591272560876304710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A101281 (A000142 n).toNat) (A269428 n)

end

end A352139.P14591272560876304710

/-!
# A352140: Numbers whose prime factorization has all even prime indices and all odd exponents.

The programs for A352140, there is no canonical definition to state claims against.
-/

/-! ## A352140.P7764650656197093747

`filter[A066207(n+1), A295316(#)]`
-/

namespace A352140.P7764650656197093747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A295316 (f1 j).toNat = 1) n)

end

end A352140.P7764650656197093747

/-! ## A352140.P5097886046329701255

`∩[A066207(n+1), A376218(n+1)]`
-/

namespace A352140.P5097886046329701255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376218 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352140.P5097886046329701255

/-! ## A352140.P7034051042640707780

`record[A331737(A066207(1+n))]`
-/

namespace A352140.P7034051042640707780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331737 (A066207 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P7034051042640707780

/-! ## A352140.P3664715570372794651

`∩[A066207(n+1), A268335(n+1)]`
-/

namespace A352140.P3664715570372794651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352140.P3664715570372794651

/-! ## A352140.P12052538059843181398

`record[A248101(A002035(n+1))]`
-/

namespace A352140.P12052538059843181398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (A002035 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P12052538059843181398

/-! ## A352140.P6354688623015135394

`record[A331737(A248101(n+1))]`
-/

namespace A352140.P6354688623015135394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331737 (A248101 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P6354688623015135394

/-! ## A352140.P10753544370587365274

`record[A248101(A350389(n+1))]`
-/

namespace A352140.P10753544370587365274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (A350389 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P10753544370587365274

/-! ## A352140.P3963563803295993315

`record[A248101(A350390(n+1))]`
-/

namespace A352140.P3963563803295993315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (A350390 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P3963563803295993315

/-! ## A352140.P17145588826197868193

`record[A248101(n+1)/A056624(n+1)]`
-/

namespace A352140.P17145588826197868193
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248101 (n + 1) : ℚ) / (A056624 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P17145588826197868193

/-! ## A352140.P10481687751086826539

`record[A248101(n+1)/A071974(n+1)]`
-/

namespace A352140.P10481687751086826539
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248101 (n + 1) : ℚ) / (A071974 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P10481687751086826539

/-! ## A352140.P8181987007725697153

`record[A331737(n+1)/A247503(n+1)]`
-/

namespace A352140.P8181987007725697153
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331737 (n + 1) : ℚ) / (A247503 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P8181987007725697153

/-! ## A352140.P7789014596552584771

`record[A350389(n+1)/A247503(n+1)]`
-/

namespace A352140.P7789014596552584771
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350389 (n + 1) : ℚ) / (A247503 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352140.P7789014596552584771

/-!
# A352141: Numbers whose prime factorization has all even indices and all even exponents.

The programs for A352141, there is no canonical definition to state claims against.
-/

/-! ## A352141.P5394146113789174660

`A066207(1+n)²`
-/

namespace A352141.P5394146113789174660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (1 + n) ^ 2

end

end A352141.P5394146113789174660

/-! ## A352141.P14760713269457213718

`A066207(n+1)^2`
-/

namespace A352141.P14760713269457213718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1) ^ 2

end

end A352141.P14760713269457213718

/-! ## A352141.P3430849697986802489

`A066207(A000027(n+1))*A066207(n+1)`
-/

namespace A352141.P3430849697986802489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (A000027 (n + 1)).toNat * A066207 (n + 1)

end

end A352141.P3430849697986802489

/-! ## A352141.P3073181498560944332

`A066207(A028310(n+1))*A066207(n+1)`
-/

namespace A352141.P3073181498560944332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (A028310 (n + 1)).toNat * A066207 (n + 1)

end

end A352141.P3073181498560944332

/-! ## A352141.P11971131167013439087

`(lt[A257991(n+1), 1]+1)²`
-/

namespace A352141.P11971131167013439087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257991 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A352141.P11971131167013439087

/-! ## A352141.P10851100312649060439

`(lt[A344908(n+1), 1]+1)²`
-/

namespace A352141.P10851100312649060439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344908 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) ^ 2

end

end A352141.P10851100312649060439

/-! ## A352141.P11458039514474352006

`A016754((A066207(n+1)-1)/2)`
-/

namespace A352141.P11458039514474352006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 (SequenceMachineLib.roundAway ((A066207 (n + 1) - 1 : ℚ) / 2)).toNat

end

end A352141.P11458039514474352006

/-! ## A352141.P8386741255716431425

`(eq[A001222(n+1), A257992(n+1)]+1)²`
-/

namespace A352141.P8386741255716431425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257992 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1) ^ 2

end

end A352141.P8386741255716431425

/-! ## A352141.P16677960484174892672

`record[A374611(n+1)²]`
-/

namespace A352141.P16677960484174892672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374611 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352141.P16677960484174892672

/-! ## A352141.P5756662758879653681

`A374611(A066208(n+1))²`
-/

namespace A352141.P5756662758879653681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374611 (A066208 (n + 1)).toNat ^ 2

end

end A352141.P5756662758879653681

/-! ## A352141.P16557538186168227005

`A066207(n+1)*A374611(A066208(n+1))`
-/

namespace A352141.P16557538186168227005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066207 (n + 1) * A374611 (A066208 (n + 1)).toNat

end

end A352141.P16557538186168227005

/-! ## A352141.P10472788847686478234

`record[A248101(1+n)²]`
-/

namespace A352141.P10472788847686478234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (1 + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352141.P10472788847686478234

/-! ## A352141.P12173521279980755804

`record[A248101(or(1, n))]²`
-/

namespace A352141.P12173521279980755804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A352141.P12173521279980755804

/-! ## A352141.P2198913658983694025

`A000290(A066207(n+1))`
-/

namespace A352141.P2198913658983694025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A066207 (n + 1)).toNat

end

end A352141.P2198913658983694025

/-!
# A352142: Numbers whose prime factorization has all odd indices and all odd exponents.

The programs for A352142, the canonical program `A352142.P472713201119233147` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352142 has offset 1).

The definition of A352142 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7692 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A352142.P472713201119233147

`filter[A066208(1+n), A295316(#)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A352142

/-- `filter[A066208(1+n), A295316(#)]` -/
def P472713201119233147.Spec : Prop :=
  ∀ n, P472713201119233147.a n = A352142 (n + 1)

theorem P472713201119233147.correct : P472713201119233147.Spec := by
  intro n
  simp only [A352142, Nat.add_sub_cancel]

end A352142

/-! ## A352142.P16782463478375632910

`∩[A066208(n+1), A268335(n+1)]`
-/

namespace A352142.P16782463478375632910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066208 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352142.P16782463478375632910

namespace A352142

/-- `∩[A066208(n+1), A268335(n+1)]` -/
def P16782463478375632910.Spec : Prop :=
  ∀ n, (P16782463478375632910.a n : ℤ) = A352142 (n + 1)

end A352142

/-! ## A352142.P3960033464055845911

`record[A331737(A247503(n+1))]`
-/

namespace A352142.P3960033464055845911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331737 (A247503 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P3960033464055845911

namespace A352142

/-- `record[A331737(A247503(n+1))]` -/
def P3960033464055845911.Spec : Prop :=
  ∀ n, P3960033464055845911.a n = A352142 (n + 1)

end A352142

/-! ## A352142.P1838914951111934941

`filter[A066208(n+1), A350388(#)]`
-/

namespace A352142.P1838914951111934941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066208 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A350388 (f1 j).toNat = 1) n)

end

end A352142.P1838914951111934941

namespace A352142

/-- `filter[A066208(n+1), A350388(#)]` -/
def P1838914951111934941.Spec : Prop :=
  ∀ n, P1838914951111934941.a n = A352142 (n + 1)

end A352142

/-! ## A352142.P5383145743922313219

`filter[A066208(n+1), A367988(#)]`
-/

namespace A352142.P5383145743922313219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066208 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A367988 (f1 j).toNat = 1) n)

end

end A352142.P5383145743922313219

namespace A352142

/-- `filter[A066208(n+1), A367988(#)]` -/
def P5383145743922313219.Spec : Prop :=
  ∀ n, P5383145743922313219.a n = A352142 (n + 1)

end A352142

/-! ## A352142.P7966203027310978241

`filter[A268335(n+1), A248101(#)]`
-/

namespace A352142.P7966203027310978241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A248101 (f1 j).toNat = 1) n)

end

end A352142.P7966203027310978241

namespace A352142

/-- `filter[A268335(n+1), A248101(#)]` -/
def P7966203027310978241.Spec : Prop :=
  ∀ n, P7966203027310978241.a n = A352142 (n + 1)

end A352142

/-! ## A352142.P2283069072551259028

`record[A350389(record[A247503(n+1)])]`
-/

namespace A352142.P2283069072551259028
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P2283069072551259028

namespace A352142

/-- `record[A350389(record[A247503(n+1)])]` -/
def P2283069072551259028.Spec : Prop :=
  ∀ n, P2283069072551259028.a n = A352142 (n + 1)

end A352142

/-! ## A352142.P17177989230837509546

`record[(n+1)*A000035(A304117(n+1))]`
-/

namespace A352142.P17177989230837509546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000035 (A304117 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P17177989230837509546

namespace A352142

/-- `record[(n+1)*A000035(A304117(n+1))]` -/
def P17177989230837509546.Spec : Prop :=
  ∀ n, P17177989230837509546.a n = A352142 (n + 1)

end A352142

/-! ## A352142.P5693038213321233225

`record[A247503(n+1)/A071974(n+1)]`
-/

namespace A352142.P5693038213321233225
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247503 (n + 1) : ℚ) / (A071974 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P5693038213321233225

namespace A352142

/-- `record[A247503(n+1)/A071974(n+1)]` -/
def P5693038213321233225.Spec : Prop :=
  ∀ n, P5693038213321233225.a n = (A352142 (n + 1) : ℚ)

end A352142

/-! ## A352142.P7723670864678299869

`record[A331737(n+1)/A248101(n+1)]`
-/

namespace A352142.P7723670864678299869
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331737 (n + 1) : ℚ) / (A248101 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P7723670864678299869

namespace A352142

/-- `record[A331737(n+1)/A248101(n+1)]` -/
def P7723670864678299869.Spec : Prop :=
  ∀ n, P7723670864678299869.a n = (A352142 (n + 1) : ℚ)

end A352142

/-! ## A352142.P16205855357687105259

`record[A247503(n+1)/A336643(n+1)]`
-/

namespace A352142.P16205855357687105259
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247503 (n + 1) : ℚ) / (A336643 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P16205855357687105259

namespace A352142

/-- `record[A247503(n+1)/A336643(n+1)]` -/
def P16205855357687105259.Spec : Prop :=
  ∀ n, P16205855357687105259.a n = (A352142 (n + 1) : ℚ)

end A352142

/-! ## A352142.P15647385310333593668

`record[A350389(n+1)/A248101(n+1)]`
-/

namespace A352142.P15647385310333593668
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350389 (n + 1) : ℚ) / (A248101 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P15647385310333593668

namespace A352142

/-- `record[A350389(n+1)/A248101(n+1)]` -/
def P15647385310333593668.Spec : Prop :=
  ∀ n, P15647385310333593668.a n = (A352142 (n + 1) : ℚ)

end A352142

/-! ## A352142.P15201089281046976356

`record[A350390(n+1)/A248101(n+1)]`
-/

namespace A352142.P15201089281046976356
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350390 (n + 1) : ℚ) / (A248101 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P15201089281046976356

namespace A352142

/-- `record[A350390(n+1)/A248101(n+1)]` -/
def P15201089281046976356.Spec : Prop :=
  ∀ n, P15201089281046976356.a n = (A352142 (n + 1) : ℚ)

end A352142

/-! ## A352142.P15781325677861993915

`record[A247503(n+1)/A006519(A005361(n+1))]`
-/

namespace A352142.P15781325677861993915
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247503 (n + 1) : ℚ) / (A006519 (A005361 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352142.P15781325677861993915

namespace A352142

/-- `record[A247503(n+1)/A006519(A005361(n+1))]` -/
def P15781325677861993915.Spec : Prop :=
  ∀ n, P15781325677861993915.a n = (A352142 (n + 1) : ℚ)

end A352142

/-!
# A352143: Numbers whose prime indices and conjugate prime indices are all odd.

The programs for A352143, there is no canonical definition to state claims against.
-/

/-! ## A352143.P194738430478959217

`record[A247503(A346635(1+n))]`
-/

namespace A352143.P194738430478959217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (A346635 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352143.P194738430478959217

/-! ## A352143.P17503802522147447804

`∩[A066208(n+1), A346635(n+1)]`
-/

namespace A352143.P17503802522147447804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066208 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346635 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352143.P17503802522147447804

/-! ## A352143.P5768200903937323248

`record[A247503(A350945(n+1))]`
-/

namespace A352143.P5768200903937323248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247503 (A350945 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352143.P5768200903937323248

/-! ## A352143.P9725156192223241090

`∩[A066208(n+1), A350945(n+1)]`
-/

namespace A352143.P9725156192223241090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066208 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352143.P9725156192223241090

/-! ## A352143.P10372897663316453655

`∩[A346635(n+1), A350945(n+1)]`
-/

namespace A352143.P10372897663316453655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346635 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350945 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352143.P10372897663316453655

/-!
# A352144: The number of interior points that are intersections of exactly two chords for a 2n-gon where all its vertices are joined by lines (cf. A006561).

The programs for A352144, there is no canonical definition to state claims against.
-/

/-! ## A352144.P14119563269824525529

`A292105(∑[2+n])`
-/

namespace A352144.P14119563269824525529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292105 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A352144.P14119563269824525529

/-! ## A352144.P2785280791445094398

`A292104(2*(1+n))`
-/

namespace A352144.P2785280791445094398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292104 (2 * (1 + n))

end

end A352144.P2785280791445094398

/-! ## A352144.P15484127292007799279

`A335102(∑[n]+3)`
-/

namespace A352144.P15484127292007799279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335102 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A352144.P15484127292007799279

/-!
# A352146: Expansion of e.g.f. 1/(exp(x) + log(1 - x)).

The programs for A352146, there is no canonical definition to state claims against.
-/

/-! ## A352146.P5202799207513091330

`A175249(a(n-1)+1)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A352146.P5202799207513091330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A175249 (a (n - 1) + 1).toNat

end

end A352146.P5202799207513091330

/-! ## A352146.P6931255822757224541

`A116649(a(n-1)+2)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1`
-/

namespace A352146.P6931255822757224541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1] fun n a =>
  A116649 (a (n - 1) + 2).toNat

end

end A352146.P6931255822757224541

/-! ## A352146.P12724905713232268269

`A165006(A357220(n))`
-/

namespace A352146.P12724905713232268269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165006 (A357220 n).toNat

end

end A352146.P12724905713232268269

/-!
# A352148: Integers m such that nonzero digits of A000217(m) are all the same.

The programs for A352148, there is no canonical definition to state claims against.
-/

/-! ## A352148.P2082174758726178371

`col(4*A352057(n+1))`
-/

namespace A352148.P2082174758726178371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (4 * A352057 (n + 1)).toNat

end

end A352148.P2082174758726178371

/-! ## A352148.P6299654256063771684

`A080098(A352057(n+1))`
-/

namespace A352148.P6299654256063771684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080098 (A352057 (n + 1)).toNat

end

end A352148.P6299654256063771684

/-! ## A352148.P10297107505895315140

`A324351(4*A352057(n+1))`
-/

namespace A352148.P10297107505895315140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324351 (4 * A352057 (n + 1)).toNat

end

end A352148.P10297107505895315140

/-! ## A352148.P9958862614160671680

`A075362(A352057(n+1)+1)-1`
-/

namespace A352148.P9958862614160671680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075362 (A352057 (n + 1) + 1).toNat - 1

end

end A352148.P9958862614160671680

/-! ## A352148.P18124403204680927292

`A094727(A352057(n+1)+1)-1`
-/

namespace A352148.P18124403204680927292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (A352057 (n + 1) + 1).toNat - 1

end

end A352148.P18124403204680927292

/-!
# A352149: a(n) = Sum_{k=0..n-1} binomial(n,k)^2 * (n-k-1)!.

The programs for A352149, the canonical program `A352149.P15499996357527414291` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352149 has offset 0).

The definition of A352149 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, C(n, #)²*(n-#-1)!]` (program `A352149.P15499996357527414291`, by `A352149.P15499996357527414291.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A352149.P15499996357527414291

`∑{#}[n-1, C(n, #)²*(n-#-1)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A352149

/-- `∑{#}[n-1, C(n, #)²*(n-#-1)!]` -/
def P15499996357527414291.Spec : Prop :=
  ∀ n, (P15499996357527414291.a n : ℤ) = A352149 n

theorem P15499996357527414291.correct : P15499996357527414291.Spec := by
  intro n
  simp only [A352149]

end A352149

/-! ## A352149.P11830139906356201041

`A004273(A059685(n+1))-A219861(n+1)`
-/

namespace A352149.P11830139906356201041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A059685 (n + 1)).toNat - A219861 (n + 1)

end

end A352149.P11830139906356201041

namespace A352149

/-- `A004273(A059685(n+1))-A219861(n+1)` -/
def P11830139906356201041.Spec : Prop :=
  ∀ n, P11830139906356201041.a n = A352149 n

end A352149

/-!
# A352150: a(n) = Sum_{k=0..n-1} (-1)^k * binomial(n,k)^2 * (n-k-1)!.

The programs for A352150, the canonical program `A352150.P4645243173634800653` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352150 has offset 0).

The definition of A352150 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n-1, (-1)^#*C(n, #)²*(n-#-1)!]` (program `A352150.P4645243173634800653`, by `A352150.P4645243173634800653.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A352150.P4645243173634800653

`∑{#}[n-1, (-1)^#*C(n, #)²*(n-#-1)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A352150

/-- `∑{#}[n-1, (-1)^#*C(n, #)²*(n-#-1)!]` -/
def P4645243173634800653.Spec : Prop :=
  ∀ n, P4645243173634800653.a n = A352150 n

theorem P4645243173634800653.correct : P4645243173634800653.Spec := by
  intro n
  simp only [A352150]

end A352150

/-!
# A352151: Expansion of e.g.f. 1/(cos(x) - tan(x)).

The programs for A352151, there is no canonical definition to state claims against.
-/

/-! ## A352151.P7796328304581873443

`A055254(A049864(3*n))+1`
-/

namespace A352151.P7796328304581873443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055254 (A049864 (3 * n)).toNat + 1

end

end A352151.P7796328304581873443

/-! ## A352151.P13348221499601073659

`and(-A006228(n), ∑{d}[n!, A256133(#)])`
-/

namespace A352151.P13348221499601073659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A006228 n) (∑ d ∈ Nat.divisors (f1 n), A256133 d)

end

end A352151.P13348221499601073659

/-!
# A352154: Numbers m such that the decimal expansion of 1/m contains the digit 0, ignoring leading and trailing 0's.

The programs for A352154, there is no canonical definition to state claims against.
-/

/-! ## A352154.P17023605560800090848

`comp[A362710(n+1)-1]+1`
-/

namespace A352154.P17023605560800090848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362710 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A352154.P17023605560800090848

/-! ## A352154.P16477472991512668034

`comp[A023443(A362710(1+n))]+1`
-/

namespace A352154.P16477472991512668034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A362710 (1 + n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A352154.P16477472991512668034

/-! ## A352154.P13091904121155657317

`eq[0, A352153(n+1)]+1`
-/

namespace A352154.P13091904121155657317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A352154.P13091904121155657317

/-! ## A352154.P18216955033400883745

`lt[A352153(n+2), 1]+2`
-/

namespace A352154.P18216955033400883745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A352154.P18216955033400883745

/-! ## A352154.P792029437226761237

`eq[0, A352153(ceil(n-(atan(n)-1)))]`
-/

namespace A352154.P792029437226761237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 ⌈(n : ℝ) - (Real.arctan (n : ℝ) - 1)⌉.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A352154.P792029437226761237

/-! ## A352154.P14269443507243169571

`eq[0, A352153(A028310(n))]`
-/

namespace A352154.P14269443507243169571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A352154.P14269443507243169571

/-! ## A352154.P13265791800780871627

`A020725(eq[0, A352153(n+1)])`
-/

namespace A352154.P13265791800780871627
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A352154.P13265791800780871627

/-! ## A352154.P4717401924841815634

`A063660(eq[0, A352153(n+1)])`
-/

namespace A352154.P4717401924841815634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063660 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A352154.P4717401924841815634

/-! ## A352154.P16994823611529189213

`A153152(eq[0, A352153(n+1)])`
-/

namespace A352154.P16994823611529189213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A352154.P16994823611529189213

/-! ## A352154.P14382059782236281516

`eq[0, A352153(A233583(n+1))]`
-/

namespace A352154.P14382059782236281516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A352154.P14382059782236281516

/-!
# A352155: Numbers m such that the smallest digit in the decimal expansion of 1/m is 1, ignoring leading and trailing 0's.

The programs for A352155, there is no canonical definition to state claims against.
-/

/-! ## A352155.P8676744838709042388

`∩[A353437(n+1), A362710(n+1)]`
-/

namespace A352155.P8676744838709042388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362710 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352155.P8676744838709042388

/-! ## A352155.P18423629913442120586

`∩[comp[A352154(n+1)], A353437(n+1)]`
-/

namespace A352155.P18423629913442120586
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352154 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353437 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A352155.P18423629913442120586

/-! ## A352155.P7291697094779670321

`eq[1, A352153(n+1)]+1`
-/

namespace A352155.P7291697094779670321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352153 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A352155.P7291697094779670321

/-! ## A352155.P14763843762272309139

`filter[A353437(n+1), A352153(#)]`
-/

namespace A352155.P14763843762272309139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353437 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A352153 (f1 j).toNat = 1) n)

end

end A352155.P14763843762272309139

/-! ## A352155.P6032247159847782262

`filter[A362710(n+1), A352153(#)]`
-/

namespace A352155.P6032247159847782262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362710 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A352153 (f1 j).toNat = 1) n)

end

end A352155.P6032247159847782262

/-!
# A352157: Numbers m such that the smallest digit in the decimal expansion of 1/m is 3, ignoring leading and trailing 0's.

The programs for A352157, there is no canonical definition to state claims against.
-/

/-! ## A352157.P2710036853056589570

`A344292(A300274(n+2))`
-/

namespace A352157.P2710036853056589570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344292 (A300274 (n + 2)).toNat

end

end A352157.P2710036853056589570

/-!
# A352159: Numbers m such that the smallest digit in the decimal expansion of 1/m is 5, ignoring leading and trailing 0's.

The programs for A352159, there is no canonical definition to state claims against.
-/

/-! ## A352159.P17143625193124876014

`∑[A032644(A288403(n))+1]`
-/

namespace A352159.P17143625193124876014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032644 (A288403 n).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352159.P17143625193124876014

/-!
# A352160: Numbers m such that the smallest digit in the decimal expansion of 1/m is k = 6, ignoring leading and trailing 0's.

The programs for A352160, there is no canonical definition to state claims against.
-/

/-! ## A352160.P5451957965681040075

`A008851(6*5^n+1)*A028846(n+1)`
-/

namespace A352160.P5451957965681040075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008851 (6 * 5 ^ n + 1) * A028846 (n + 1)

end

end A352160.P5451957965681040075

/-!
# A352163: a(n) is the least prime p such that p+3 is divisible by exactly n distinct primes.

The programs for A352163, there is no canonical definition to state claims against.
-/

/-! ## A352163.P2452052989044272240

`A151800(floor(10^n/9)*A096507(n+1))`
-/

namespace A352163.P2452052989044272240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (⌊(10 ^ n : ℚ) / 9⌋ * A096507 (n + 1)).toNat

end

end A352163.P2452052989044272240

/-!
# A352164: Expansion of e.g.f. 1/(cosh(x) - tanh(x)).

The programs for A352164, there is no canonical definition to state claims against.
-/

/-! ## A352164.P5771077995296576138

`1-A165927(A007564(n))`
-/

namespace A352164.P5771077995296576138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A165927 (A007564 n).toNat

end

end A352164.P5771077995296576138

/-! ## A352164.P10272725760419958262

`A059100(n)-A002024(A215623(n))`
-/

namespace A352164.P10272725760419958262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059100 n - A002024 (A215623 n).toNat

end

end A352164.P10272725760419958262

/-!
# A352165: Number of partitions of n into odd prime powers (1 included).

The programs for A352165, there is no canonical definition to state claims against.
-/

/-! ## A352165.P24294919599555918

`∑[A280151(n)]`
-/

namespace A352165.P24294919599555918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280151 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352165.P24294919599555918

/-! ## A352165.P5038442963344981009

`∑[∑[(-1)^n*∑[A329097(n)]]]`
-/

namespace A352165.P5038442963344981009
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329097 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352165.P5038442963344981009

/-! ## A352165.P12756621301110024797

`∑[∑[∑[A329097(n)]*A033999(n)]]`
-/

namespace A352165.P12756621301110024797
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329097 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) * A033999 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352165.P12756621301110024797

/-! ## A352165.P18113937079674245939

`A259899(A114736(n))`
-/

namespace A352165.P18113937079674245939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259899 (A114736 n).toNat

end

end A352165.P18113937079674245939

/-!
# A352166: Number of partitions of n into distinct odd prime powers (1 included).

The programs for A352166, there is no canonical definition to state claims against.
-/

/-! ## A352166.P2011951935446160099

`A280152(abs(1-n))+A280152(n)`
-/

namespace A352166.P2011951935446160099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280152 |1 - (n : ℤ)|.toNat + A280152 n

end

end A352166.P2011951935446160099

/-!
# A352167: a(n) is the sum of the prime factors of n (with multiplicity) that are less than n.

The programs for A352167, the canonical program `A352167.P833396178534285227` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352167 has offset 1).

The definition of A352167 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A352167.P833396178534285227

`A001414(n+1)-A061397(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A352167

/-- `A001414(n+1)-A061397(n+1)` -/
def P833396178534285227.Spec : Prop :=
  ∀ n, P833396178534285227.a n = A352167 (n + 1)

theorem P833396178534285227.correct : P833396178534285227.Spec := by
  intro n
  simp only [A352167, Nat.add_sub_cancel]

end A352167

/-! ## A352167.P8356876768462835668

`∑{p}[n+1, #*val(n+1, #)]-∑{p}[1+n, C(#, n)]`
-/

namespace A352167.P8356876768462835668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n : ℕ) : ℤ)

end

end A352167.P8356876768462835668

namespace A352167

/-- `∑{p}[n+1, #*val(n+1, #)]-∑{p}[1+n, C(#, n)]` -/
def P8356876768462835668.Spec : Prop :=
  ∀ n, P8356876768462835668.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P9493497583079159325

`xor(∑{p}[n+1, #*val(n+1, #)], ∑{p}[n+1, C(#, n)])`
-/

namespace A352167.P9493497583079159325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p) (∑ p ∈ Nat.primeFactors (f2 n), Nat.choose p n)

end

end A352167.P9493497583079159325

namespace A352167

/-- `xor(∑{p}[n+1, #*val(n+1, #)], ∑{p}[n+1, C(#, n)])` -/
def P9493497583079159325.Spec : Prop :=
  ∀ n, (P9493497583079159325.a n : ℤ) = A352167 (n + 1)

end A352167

/-! ## A352167.P4056578803784870163

`floor(atan(∑{e}[n+1, #]))*∑{p}[n+1, #*val(n+1, #)]`
-/

namespace A352167.P4056578803784870163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℝ)⌋ * ((∑ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ)

end

end A352167.P4056578803784870163

namespace A352167

/-- `floor(atan(∑{e}[n+1, #]))*∑{p}[n+1, #*val(n+1, #)]` -/
def P4056578803784870163.Spec : Prop :=
  ∀ n, P4056578803784870163.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P6853972434517949758

`∑{p}[n+1, #*val(n+1, #)]*∏{p}[1+n, C(#%n, #)]`
-/

namespace A352167.P6853972434517949758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p) * (∏ p ∈ Nat.primeFactors (f2 n), Nat.choose (p % n) p)

end

end A352167.P6853972434517949758

namespace A352167

/-- `∑{p}[n+1, #*val(n+1, #)]*∏{p}[1+n, C(#%n, #)]` -/
def P6853972434517949758.Spec : Prop :=
  ∀ n, (P6853972434517949758.a n : ℤ) = A352167 (n + 1)

end A352167

/-! ## A352167.P15840498984349785875

`∑{p}[n+1, #*val(n+1, #)]-∑{p}[n+1, floor(#^(#-n))]`
-/

namespace A352167.P15840498984349785875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ) - ∑ p ∈ Nat.primeFactors (f2 n), ⌊(p : ℚ) ^ ((p : ℤ) - (n : ℤ) : ℤ)⌋

end

end A352167.P15840498984349785875

namespace A352167

/-- `∑{p}[n+1, #*val(n+1, #)]-∑{p}[n+1, floor(#^(#-n))]` -/
def P15840498984349785875.Spec : Prop :=
  ∀ n, P15840498984349785875.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P955637092955094340

`and(-C(n, ∑{p}[n+1, C(#, n)]), ∑{p}[n+1, #*val(n+1, #)])`
-/

namespace A352167.P955637092955094340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(Nat.choose n (∑ p ∈ Nat.primeFactors (f1 n), Nat.choose p n) : ℤ)) ((∑ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ)

end

end A352167.P955637092955094340

namespace A352167

/-- `and(-C(n, ∑{p}[n+1, C(#, n)]), ∑{p}[n+1, #*val(n+1, #)])` -/
def P955637092955094340.Spec : Prop :=
  ∀ n, P955637092955094340.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P675823725422705390

`((1-char[1])*∑{p}[n+1, #*val(n+1, #)])%((n+1)²/∏{p}[n+1, #])`
-/

namespace A352167.P675823725422705390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * ((∑ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p : ℕ) : ℤ)) (SequenceMachineLib.roundAway (((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f3 n), p : ℕ) : ℚ)))

end

end A352167.P675823725422705390

namespace A352167

/-- `((1-char[1])*∑{p}[n+1, #*val(n+1, #)])%((n+1)²/∏{p}[n+1, #])` -/
def P675823725422705390.Spec : Prop :=
  ∀ n, P675823725422705390.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P3579425062077062312

`char[lt[A014963(n+1), n]]*∑{p}[n+1, #*val(n+1, #)]`
-/

namespace A352167.P3579425062077062312
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) * (∑ p ∈ Nat.primeFactors (f4 n), p * SequenceMachineLib.valuation (n + 1) p)

end

end A352167.P3579425062077062312

namespace A352167

/-- `char[lt[A014963(n+1), n]]*∑{p}[n+1, #*val(n+1, #)]` -/
def P3579425062077062312.Spec : Prop :=
  ∀ n, (P3579425062077062312.a n : ℤ) = A352167 (n + 1)

end A352167

/-! ## A352167.P6075699624145712653

`A001414(A005451(n+1))`
-/

namespace A352167.P6075699624145712653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A005451 (n + 1)).toNat

end

end A352167.P6075699624145712653

namespace A352167

/-- `A001414(A005451(n+1))` -/
def P6075699624145712653.Spec : Prop :=
  ∀ n, P6075699624145712653.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P13370133455459068402

`A001414(n+1)%A139693(n)`
-/

namespace A352167.P13370133455459068402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001414 (n + 1)) (A139693 n)

end

end A352167.P13370133455459068402

namespace A352167

/-- `A001414(n+1)%A139693(n)` -/
def P13370133455459068402.Spec : Prop :=
  ∀ n, P13370133455459068402.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P15554563700825910143

`A280292(n+1)+A105221(n+1)`
-/

namespace A352167.P15554563700825910143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280292 (n + 1) + A105221 (n + 1)

end

end A352167.P15554563700825910143

namespace A352167

/-- `A280292(n+1)+A105221(n+1)` -/
def P15554563700825910143.Spec : Prop :=
  ∀ n, P15554563700825910143.a n = A352167 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15554563700825910143.correct : P15554563700825910143.Spec := by
  intro n
  simp only [A352167, Nat.add_sub_cancel, A352167.P15554563700825910143.a, A352167.P833396178534285227.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A061397, A061397.P17730824645895443051.a, A105221, A105221.P17719623874901943766.a, A280292, A280292.P17147228295463227534.a, A000027, A000027.P10331202704469894836.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A352167

/-! ## A352167.P10067793588480446548

`A075254(n+1)-A143545(n+1)`
-/

namespace A352167.P10067793588480446548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075254 (n + 1) - A143545 (n + 1)

end

end A352167.P10067793588480446548

namespace A352167

/-- `A075254(n+1)-A143545(n+1)` -/
def P10067793588480446548.Spec : Prop :=
  ∀ n, P10067793588480446548.a n = A352167 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10067793588480446548.correct : P10067793588480446548.Spec := by
  intro n
  simp only [A352167, Nat.add_sub_cancel, A352167.P10067793588480446548.a, A352167.P833396178534285227.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A061397, A061397.P17730824645895443051.a, A075254, A075254.P6422447875050144596.a, A143545, A143545.P10821814786316977648.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A352167

/-! ## A352167.P11936569772576754157

`A191558(n+1)-A075255(n+1)`
-/

namespace A352167.P11936569772576754157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (n + 1) - A075255 (n + 1)

end

end A352167.P11936569772576754157

namespace A352167

/-- `A191558(n+1)-A075255(n+1)` -/
def P11936569772576754157.Spec : Prop :=
  ∀ n, P11936569772576754157.a n = A352167 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11936569772576754157.correct : P11936569772576754157.Spec := by
  intro n
  simp only [A352167, Nat.add_sub_cancel, A352167.P11936569772576754157.a, A352167.P833396178534285227.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A061397, A061397.P17730824645895443051.a, A075255, A075255.P12137973761347593222.a, A191558, A191558.P14009675995309042097.a, A000027, A000027.P10331202704469894836.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A352167

/-! ## A352167.P15367029496123568388

`A001414(n+1)*A005171(n+1)`
-/

namespace A352167.P15367029496123568388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) * A005171 (n + 1)

end

end A352167.P15367029496123568388

namespace A352167

/-- `A001414(n+1)*A005171(n+1)` -/
def P15367029496123568388.Spec : Prop :=
  ∀ n, P15367029496123568388.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P6276581011110054430

`A001414(n+1)*A066247(n+1)`
-/

namespace A352167.P6276581011110054430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 1) * A066247 (n + 1)

end

end A352167.P6276581011110054430

namespace A352167

/-- `A001414(n+1)*A066247(n+1)` -/
def P6276581011110054430.Spec : Prop :=
  ∀ n, P6276581011110054430.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P11890238545532453709

`lcm(A001414(n+1), A182936(n+1))`
-/

namespace A352167.P11890238545532453709
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001414 (n + 1)) (A182936 (n + 1))

end

end A352167.P11890238545532453709

namespace A352167

/-- `lcm(A001414(n+1), A182936(n+1))` -/
def P11890238545532453709.Spec : Prop :=
  ∀ n, (P11890238545532453709.a n : ℤ) = A352167 (n + 1)

end A352167

/-! ## A352167.P1352624375826844638

`min(A001414(n+1), A023891(n+1))`
-/

namespace A352167.P1352624375826844638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A001414 (n + 1)) (A023891 (n + 1))

end

end A352167.P1352624375826844638

namespace A352167

/-- `min(A001414(n+1), A023891(n+1))` -/
def P1352624375826844638.Spec : Prop :=
  ∀ n, P1352624375826844638.a n = A352167 (n + 1)

end A352167

/-! ## A352167.P1932706310629813620

`min(A001414(n+1), A163407(n+1))`
-/

namespace A352167.P1932706310629813620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A001414 (n + 1)) (A163407 (n + 1))

end

end A352167.P1932706310629813620

namespace A352167

/-- `min(A001414(n+1), A163407(n+1))` -/
def P1932706310629813620.Spec : Prop :=
  ∀ n, P1932706310629813620.a n = A352167 (n + 1)

end A352167

/-!
# A352168: a(n) = Sum_{p+q = 2n, p<=q, p,q prime} (p*q mod 2n).

The programs for A352168, there is no canonical definition to state claims against.
-/

/-! ## A352168.P12097534169869875479

`A338768(2*(1+n))`
-/

namespace A352168.P12097534169869875479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338768 (2 * (1 + n))

end

end A352168.P12097534169869875479

/-!
# A352169: Numbers k with a Goldbach partition (p,q) such that k/2 divides at least one of p*q +- 1.

The programs for A352169, there is no canonical definition to state claims against.
-/

/-! ## A352169.P18102370910680413377

`record[A000005(A071342(2*n+3))]`
-/

namespace A352169.P18102370910680413377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A071342 (2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352169.P18102370910680413377

/-! ## A352169.P18000466309133733325

`∑[A008904(A003399(n+2))]+2`
-/

namespace A352169.P18000466309133733325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008904 (A003399 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A352169.P18000466309133733325

/-! ## A352169.P375926192819787029

`A401147(n+1)-A000122(A007716(n))`
-/

namespace A352169.P375926192819787029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401147 (n + 1) - A000122 (A007716 n).toNat

end

end A352169.P375926192819787029

/-! ## A352169.P159162986721231642

`record[A372792(A363488(n+1))]`
-/

namespace A352169.P159162986721231642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372792 (A363488 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352169.P159162986721231642

/-! ## A352169.P1254109843947586890

`A343150(A152870(n+1)+n)`
-/

namespace A352169.P1254109843947586890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343150 (A152870 (n + 1) + (n : ℤ)).toNat

end

end A352169.P1254109843947586890

/-!
# A352170: Primes p such that p+4, 3*p+4 and 3*p+8 are also prime.

The programs for A352170, there is no canonical definition to state claims against.
-/

/-! ## A352170.P9062953999690398123

`∩[A181848(n+1), A289413(n+1)]`
-/

namespace A352170.P9062953999690398123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181848 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289413 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352170.P9062953999690398123

/-! ## A352170.P6544073915585732131

`∩[A015913(n+1), A181848(n+1)]`
-/

namespace A352170.P6544073915585732131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352170.P6544073915585732131

/-! ## A352170.P5392796041247067919

`∩[A172238(n+1), A181848(n+1)]`
-/

namespace A352170.P5392796041247067919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172238 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352170.P5392796041247067919

/-! ## A352170.P5801984708174336578

`∩[A056772(n+1), A181848(n+1)]`
-/

namespace A352170.P5801984708174336578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181848 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352170.P5801984708174336578

/-! ## A352170.P3913243146711993674

`p?[A045344(A241945(n+1))-4]`
-/

namespace A352170.P3913243146711993674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (A241945 (n + 1)).toNat - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A352170.P3913243146711993674

/-!
# A352172: a(n) is the product of the cubes of the nonzero digits of n.

The programs for A352172, the canonical program `A352172.P9789176704566615314` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352172 has offset 1).

The definition of A352172 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A352172.P9789176704566615314

`A051801(1+n)^3`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A352172

/-- `A051801(1+n)^3` -/
def P9789176704566615314.Spec : Prop :=
  ∀ n, P9789176704566615314.a n = A352172 (n + 1)

theorem P9789176704566615314.correct : P9789176704566615314.Spec := by
  intro n
  simp only [A352172, Nat.add_sub_cancel]

end A352172

/-! ## A352172.P2095228547736641245

`sqrt(A352598(1+n)^3)`
-/

namespace A352172.P2095228547736641245
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A352598 (1 + n) ^ 3 : ℝ)

end

end A352172.P2095228547736641245

namespace A352172

/-- `sqrt(A352598(1+n)^3)` -/
def P2095228547736641245.Spec : Prop :=
  ∀ n, P2095228547736641245.a n = (A352172 (n + 1) : ℝ)

end A352172

/-! ## A352172.P14036362338415590165

`∏{digits}[1+n, A028310(#)]^3`
-/

namespace A352172.P14036362338415590165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A028310 x).prod ^ 3

end

end A352172.P14036362338415590165

namespace A352172

/-- `∏{digits}[1+n, A028310(#)]^3` -/
def P14036362338415590165.Spec : Prop :=
  ∀ n, P14036362338415590165.a n = A352172 (n + 1)

end A352172

/-! ## A352172.P4219913499451103209

`∏{digits}[n+1, A051802(#)]^3`
-/

namespace A352172.P4219913499451103209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A051802 x).prod ^ 3

end

end A352172.P4219913499451103209

namespace A352172

/-- `∏{digits}[n+1, A051802(#)]^3` -/
def P4219913499451103209.Spec : Prop :=
  ∀ n, P4219913499451103209.a n = A352172 (n + 1)

end A352172

/-! ## A352172.P16889605067268344259

`∏{digits}[A004719(n+1), #*#²]`
-/

namespace A352172.P16889605067268344259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x * x ^ 2).prod

end

end A352172.P16889605067268344259

namespace A352172

/-- `∏{digits}[A004719(n+1), #*#²]` -/
def P16889605067268344259.Spec : Prop :=
  ∀ n, (P16889605067268344259.a n : ℤ) = A352172 (n + 1)

end A352172

/-! ## A352172.P7685291976323756696

`(A063114(n+1)-(n+1))^3`
-/

namespace A352172.P7685291976323756696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A063114 (n + 1) - (n + 1 : ℤ)) ^ 3

end

end A352172.P7685291976323756696

namespace A352172

/-- `(A063114(n+1)-(n+1))^3` -/
def P7685291976323756696.Spec : Prop :=
  ∀ n, P7685291976323756696.a n = A352172 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7685291976323756696.correct : P7685291976323756696.Spec := by
  intro n
  simp only [A352172, Nat.add_sub_cancel, A352172.P7685291976323756696.a, A352172.P9789176704566615314.a, A051801, A051801.P15997932515151970978.f1, A051801.P15997932515151970978.a, A063114, A063114.P7069837411164582979.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A352172

/-! ## A352172.P4627018445273602567

`(n+1-A063543(n+1))^3`
-/

namespace A352172.P4627018445273602567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - A063543 (n + 1)) ^ 3

end

end A352172.P4627018445273602567

namespace A352172

/-- `(n+1-A063543(n+1))^3` -/
def P4627018445273602567.Spec : Prop :=
  ∀ n, P4627018445273602567.a n = A352172 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4627018445273602567.correct : P4627018445273602567.Spec := by
  intro n
  simp only [A352172, Nat.add_sub_cancel, A352172.P4627018445273602567.a, A352172.P9789176704566615314.a, A051801, A051801.P15997932515151970978.f1, A051801.P15997932515151970978.a, A063543, A063543.P3901565496532426814.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A352172

/-! ## A352172.P11972719363793701270

`A000578(A051801(n+1))`
-/

namespace A352172.P11972719363793701270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A051801 (n + 1)).toNat

end

end A352172.P11972719363793701270

namespace A352172

/-- `A000578(A051801(n+1))` -/
def P11972719363793701270.Spec : Prop :=
  ∀ n, P11972719363793701270.a n = A352172 (n + 1)

end A352172

/-! ## A352172.P15310866091873545103

`A051801(n+1)*A352598(n+1)`
-/

namespace A352172.P15310866091873545103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051801 (n + 1) * A352598 (n + 1)

end

end A352172.P15310866091873545103

namespace A352172

/-- `A051801(n+1)*A352598(n+1)` -/
def P15310866091873545103.Spec : Prop :=
  ∀ n, P15310866091873545103.a n = A352172 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15310866091873545103.correct : P15310866091873545103.Spec := by
  intro n
  simp only [A352172, Nat.add_sub_cancel, A352172.P15310866091873545103.a, A352172.P9789176704566615314.a, A051801, A051801.P15997932515151970978.f1, A051801.P15997932515151970978.a, A352598, A352598.P1905536074837033519.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A352172

/-! ## A352172.P64764020302872770

`(A230101(n+1)/(n+1))^3`
-/

namespace A352172.P64764020302872770
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A230101 (n + 1) : ℚ) / (n + 1 : ℚ)) ^ 3

end

end A352172.P64764020302872770

namespace A352172

/-- `(A230101(n+1)/(n+1))^3` -/
def P64764020302872770.Spec : Prop :=
  ∀ n, P64764020302872770.a n = (A352172 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P64764020302872770.correct : P64764020302872770.Spec := by
  intro n
  simp only [A352172, Nat.add_sub_cancel, A352172.P64764020302872770.a, A352172.P9789176704566615314.a, A051801, A051801.P15997932515151970978.f1, A051801.P15997932515151970978.a, A230101, A230101.P17823981165506777543.f1, A230101.P17823981165506777543.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A352172

/-! ## A352172.P7563431397871762527

`A000093(A352598(n+1))`
-/

namespace A352172.P7563431397871762527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000093 (A352598 (n + 1)).toNat

end

end A352172.P7563431397871762527

namespace A352172

/-- `A000093(A352598(n+1))` -/
def P7563431397871762527.Spec : Prop :=
  ∀ n, P7563431397871762527.a n = A352172 (n + 1)

end A352172

/-! ## A352172.P4361705488777913918

`A000290(A051801(n+1)²)/A051801(n+1)`
-/

namespace A352172.P4361705488777913918
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000290 (A051801 (n + 1) ^ 2).toNat : ℚ) / (A051801 (n + 1) : ℚ)

end

end A352172.P4361705488777913918

namespace A352172

/-- `A000290(A051801(n+1)²)/A051801(n+1)` -/
def P4361705488777913918.Spec : Prop :=
  ∀ n, P4361705488777913918.a n = (A352172 (n + 1) : ℚ)

end A352172

/-!
# A352173: The number of Feynman graphs in phi^4 theory with n vertices, 2 external legs.

The programs for A352173, there is no canonical definition to state claims against.
-/

/-! ## A352173.P6576609201674431352

`A187187(Δ[(1-2^n)²]+1)+n`
-/

namespace A352173.P6576609201674431352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (2 ^ n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187187 (f1 (n + 1) - f1 n + 1).toNat + (n : ℤ)

end

end A352173.P6576609201674431352

/-! ## A352173.P6496427220069777639

`∑[A194640(A150469(n))]`
-/

namespace A352173.P6496427220069777639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194640 (A150469 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352173.P6496427220069777639

/-!
# A352174: The number of connected Feynman graphs in phi^4 theory with n vertices, 2 external legs.

The programs for A352174, there is no canonical definition to state claims against.
-/

/-! ## A352174.P686025238556138847

`A008621(A083862(n)+A011965(n))`
-/

namespace A352174.P686025238556138847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A083862 n + A011965 n).toNat

end

end A352174.P686025238556138847

/-! ## A352174.P15325162081295900599

`A110655(A110577(n)+A011965(n))`
-/

namespace A352174.P15325162081295900599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A110577 n + A011965 n).toNat

end

end A352174.P15325162081295900599

/-! ## A352174.P10770573116798320519

`A124532(n)-A082859(A016098(n))`
-/

namespace A352174.P10770573116798320519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124532 n - A082859 (A016098 n).toNat

end

end A352174.P10770573116798320519

/-!
# A352175: The number of Feynman graphs in phi^3 theory with 2n vertices, 2 external legs.

The programs for A352175, there is no canonical definition to state claims against.
-/

/-! ## A352175.P12072668312133892401

`A281356((n+2)²)-A281333(n)`
-/

namespace A352175.P12072668312133892401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281356 ((n + 2) ^ 2) - A281333 n

end

end A352175.P12072668312133892401

/-!
# A352176: G.f. A(x) satisfies: 1 - x = Product_{n>=1} (1 + x^(2*n)*A(x)^2) / (1 + x^n*A(x)).

The programs for A352176, there is no canonical definition to state claims against.
-/

/-! ## A352176.P13186097930190764334

`ceil(A004277(A005774(n))/A004277(n+4))`
-/

namespace A352176.P13186097930190764334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A004277 (A005774 n).toNat : ℚ) / (A004277 (n + 4) : ℚ)⌉

end

end A352176.P13186097930190764334

/-! ## A352176.P15876424070051432560

`A081753(A284676(n+2)+A131408(n+1))`
-/

namespace A352176.P15876424070051432560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081753 (A284676 (n + 2) + A131408 (n + 1)).toNat

end

end A352176.P15876424070051432560

/-! ## A352176.P2274207047944277868

`A319315(a(n-1))+a(n-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A352176.P2274207047944277868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A319315 (a (n - 1)).toNat + a (n - 1)

end

end A352176.P2274207047944277868

/-! ## A352176.P16956281752990197359

`ceil(ceil(A022544(A026122(n+2))/6)/6)`
-/

namespace A352176.P16956281752990197359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈(A022544 (A026122 (n + 2)).toNat : ℚ) / 6⌉ : ℚ) / 6⌉

end

end A352176.P16956281752990197359

/-!
# A352177: a(n) is the number of symmetric Toeplitz anti-Hadamard matrices of order n whose sum of the inverse squares of their singular values is maximal.

The programs for A352177, the canonical program `A352177.P7072792430937718436` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352177 has offset 1).

The definition of A352177 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A352177.P7072792430937718436

`ogf((1+x-x^2+x^3-x^4+2x^5-2x^6+x^8-x^9)/(1-x))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A352177

/-- `ogf((1+x-x^2+x^3-x^4+2x^5-2x^6+x^8-x^9)/(1-x))` -/
def P7072792430937718436.Spec : Prop :=
  ∀ n, P7072792430937718436.a n = A352177 (n + 1)

theorem P7072792430937718436.correct : P7072792430937718436.Spec := by
  intro n
  simp only [A352177, Nat.add_sub_cancel]

end A352177

/-!
# A352178: Let S = {t_1, t_2, ..., t_n} be a set of n distinct integers and consider the sums t_i + t_j (i<j); a(n) is the maximum number of such sums that are powers of 2, over all choices for S.

The programs for A352178, there is no canonical definition to state claims against.
-/

/-! ## A352178.P12540706635070246243

`∑[round(sqrt(n))+1-a(n-1)]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A352178.P12540706635070246243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) + 1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352178.P12540706635070246243

/-! ## A352178.P16752720618835525743

`A276611(∑[∑[∑[n]]])`
-/

namespace A352178.P16752720618835525743
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276611 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A352178.P16752720618835525743

/-! ## A352178.P387374251263742023

`round(log(A006212(n+1)))`
-/

namespace A352178.P387374251263742023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A006212 (n + 1) : ℝ))

end

end A352178.P387374251263742023

/-! ## A352178.P1959746253950721280

`round(log(A162977(n+3)))`
-/

namespace A352178.P1959746253950721280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A162977 (n + 3) : ℝ))

end

end A352178.P1959746253950721280

/-! ## A352178.P4130434856136433948

`A347301(n+1)+char[4]`
-/

namespace A352178.P4130434856136433948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347301 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A352178.P4130434856136433948

/-!
# A352179: Numbers k such that the decimal expansion of 14^k begins with 14.

The programs for A352179, there is no canonical definition to state claims against.
-/

/-! ## A352179.P7305384462218799406

`∑[A326533(A035004(n+1)!)]`
-/

namespace A352179.P7305384462218799406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326533 (Nat.factorial (A035004 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352179.P7305384462218799406

/-! ## A352179.P4852461359835306542

`∑[A001333(A020639(5^n*Δ[n²]))]`
-/

namespace A352179.P4852461359835306542
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (A020639 ((5 ^ n : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352179.P4852461359835306542

/-!
# A352180: a(n) = 9*A006190(n)+1.

The programs for A352180, the canonical program `A352180.P7692494567590223161` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352180 has offset 0).

The definition of A352180 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*A006190(n)+1` (program `A352180.P7692494567590223161`, by `A352180.P7692494567590223161.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A352180.P7692494567590223161

`9*A006190(n)+1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A352180

/-- `9*A006190(n)+1` -/
def P7692494567590223161.Spec : Prop :=
  ∀ n, P7692494567590223161.a n = A352180 n

theorem P7692494567590223161.correct : P7692494567590223161.Spec := by
  intro n
  simp only [A352180]

end A352180

/-! ## A352180.P6171720564796156927

`ogf((1+6x-10x^2)/(1-4x+2x^2+x^3))`
-/

namespace A352180.P6171720564796156927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, -10] [1, -4, 2, 1] n

end

end A352180.P6171720564796156927

namespace A352180

/-- `ogf((1+6x-10x^2)/(1-4x+2x^2+x^3))` -/
def P6171720564796156927.Spec : Prop :=
  ∀ n, P6171720564796156927.a n = A352180 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6171720564796156927.correct : P6171720564796156927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352180] [A352180.P6171720564796156927.a, A352180.P7692494567590223161.a] [A006190, A006190.P12879276129277905653.a]

end A352180

/-! ## A352180.P14878982979544325303

`a(n-2)+3*(a(n-1)-1)` with `a(0)=1, a(1)=10`
-/

namespace A352180.P14878982979544325303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 2) + 3 * (a (n - 1) - 1)

end

end A352180.P14878982979544325303

namespace A352180

/-- `a(n-2)+3*(a(n-1)-1)` -/
def P14878982979544325303.Spec : Prop :=
  ∀ n, P14878982979544325303.a n = A352180 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14878982979544325303.correct : P14878982979544325303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352180] [A352180.P14878982979544325303.a, A352180.P7692494567590223161.a] [A006190, A006190.P12879276129277905653.a]

end A352180

/-! ## A352180.P2621417101890438062

`a(n-2)-3*(1-a(n-1))` with `a(0)=1, a(1)=10`
-/

namespace A352180.P2621417101890438062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 2) - 3 * (1 - a (n - 1))

end

end A352180.P2621417101890438062

namespace A352180

/-- `a(n-2)-3*(1-a(n-1))` -/
def P2621417101890438062.Spec : Prop :=
  ∀ n, P2621417101890438062.a n = A352180 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2621417101890438062.correct : P2621417101890438062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352180] [A352180.P2621417101890438062.a, A352180.P7692494567590223161.a] [A006190, A006190.P12879276129277905653.a]

end A352180

/-! ## A352180.P16305744784153400532

`a(n-2)+a(n-1)/(1-2/3)-3` with `a(0)=1, a(1)=10`
-/

namespace A352180.P16305744784153400532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 2) + a (n - 1) / (1 - (2 : ℚ) / 3) - 3

end

end A352180.P16305744784153400532

namespace A352180

/-- `a(n-2)+a(n-1)/(1-2/3)-3` -/
def P16305744784153400532.Spec : Prop :=
  ∀ n, P16305744784153400532.a n = (A352180 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16305744784153400532.correct : P16305744784153400532.Spec := by
  sequence_tactic Tactics.window7_closers_references [A352180] [A352180.P16305744784153400532.a, A352180.P7692494567590223161.a] [A006190, A006190.P12879276129277905653.a]

end A352180

/-! ## A352180.P9838084371388138121

`a(n-1)+a(n-1)+a(n-1)+a(n-2)-3` with `a(0)=1, a(1)=10`
-/

namespace A352180.P9838084371388138121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + a (n - 2))) - 3

end

end A352180.P9838084371388138121

namespace A352180

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-2)-3` -/
def P9838084371388138121.Spec : Prop :=
  ∀ n, P9838084371388138121.a n = A352180 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9838084371388138121.correct : P9838084371388138121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352180] [A352180.P9838084371388138121.a, A352180.P7692494567590223161.a] [A006190, A006190.P12879276129277905653.a]

end A352180

/-!
# A352181: a(n) = A200993(n)/2.

The programs for A352181, the canonical program `A352181.P14252209942141296081` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352181 has offset 0).

The definition of A352181 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A352181.P3612156168572616997

`ogf(5x/(1-99x+99x^2-x^3))`
-/

namespace A352181.P3612156168572616997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -99, 99, -1] n

end

end A352181.P3612156168572616997

namespace A352181

/-- `ogf(5x/(1-99x+99x^2-x^3))` -/
def P3612156168572616997.Spec : Prop :=
  ∀ n, P3612156168572616997.a n = A352181 n

/-- Found by the tactic `generating_function`. -/
theorem P3612156168572616997.correct : P3612156168572616997.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A352181, Nat.add_sub_cancel, A352181.P3612156168572616997.a, A352181.P14252209942141296081.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A352181

/-! ## A352181.P14252209942141296081

`99*a(n-1)-99*a(n-2)+a(n-3)` with `a(0)=0, a(1)=5, a(2)=495`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A352181

/-- `99*a(n-1)-99*a(n-2)+a(n-3)` -/
def P14252209942141296081.Spec : Prop :=
  ∀ n, P14252209942141296081.a n = A352181 n

theorem P14252209942141296081.correct : P14252209942141296081.Spec := by
  intro n
  simp only [A352181]

end A352181

/-! ## A352181.P10310475969918353719

`A200993(n)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A352181.P10310475969918353719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A200993 n : ℚ) / 2

end

end A352181.P10310475969918353719

namespace A352181

/-- `A200993(n)/2` -/
def P10310475969918353719.Spec : Prop :=
  ∀ n, P10310475969918353719.a n = (A352181 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10310475969918353719.correct : P10310475969918353719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352181] [A352181.P10310475969918353719.a, A352181.P14252209942141296081.a] [A200993, A200993.P17553187784047427091.a]

end A352181

/-! ## A352181.P6126248440851054466

`A200994(n)/3`
-/

namespace A352181.P6126248440851054466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A200994 n : ℚ) / 3

end

end A352181.P6126248440851054466

namespace A352181

/-- `A200994(n)/3` -/
def P6126248440851054466.Spec : Prop :=
  ∀ n, P6126248440851054466.a n = (A352181 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6126248440851054466.correct : P6126248440851054466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352181] [A352181.P6126248440851054466.a, A352181.P14252209942141296081.a] [A200994, A200994.P5057025407017602185.a]

end A352181

/-! ## A352181.P17863868492128027982

`5*A278620(n)`
-/

namespace A352181.P17863868492128027982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A278620 n

end

end A352181.P17863868492128027982

namespace A352181

/-- `5*A278620(n)` -/
def P17863868492128027982.Spec : Prop :=
  ∀ n, P17863868492128027982.a n = A352181 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17863868492128027982.correct : P17863868492128027982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352181] [A352181.P17863868492128027982.a, A352181.P14252209942141296081.a] [A278620, A278620.P10708601556131734576.a]

end A352181

/-! ## A352181.P6312421998882390739

`∑[98*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=5`
-/

namespace A352181.P6312421998882390739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  98 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352181.P6312421998882390739

namespace A352181

/-- `∑[98*a(n-1)-a(n-2)]` -/
def P6312421998882390739.Spec : Prop :=
  ∀ n, P6312421998882390739.a n = A352181 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6312421998882390739.correct : P6312421998882390739.Spec := by
  sequence_tactic Tactics.keepers_merged [A352181] [A352181.P6312421998882390739.f1, A352181.P6312421998882390739.a, A352181.P14252209942141296081.a] []

end A352181

/-! ## A352181.P12442876558696248760

`A352182(n)/6`
-/

namespace A352181.P12442876558696248760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A352182 n : ℚ) / 6

end

end A352181.P12442876558696248760

namespace A352181

/-- `A352182(n)/6` -/
def P12442876558696248760.Spec : Prop :=
  ∀ n, P12442876558696248760.a n = (A352181 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12442876558696248760.correct : P12442876558696248760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352181] [A352181.P12442876558696248760.a, A352181.P14252209942141296081.a] [A352182, A352182.P4757771312575534584.a]

end A352181

/-! ## A352181.P6399723110772669672

`A045502(n)/8`
-/

namespace A352181.P6399723110772669672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045502 n : ℚ) / 8

end

end A352181.P6399723110772669672

namespace A352181

/-- `A045502(n)/8` -/
def P6399723110772669672.Spec : Prop :=
  ∀ n, P6399723110772669672.a n = (A352181 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6399723110772669672.correct : P6399723110772669672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352181] [A352181.P6399723110772669672.a, A352181.P14252209942141296081.a] [A045502, A045502.P18302738244362755206.a, A278620, A278620.P10708601556131734576.a]

end A352181

/-! ## A352181.P12008980108610256075

`∑[A168520(n+1)/2]`
-/

namespace A352181.P12008980108610256075
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168520 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352181.P12008980108610256075

namespace A352181

/-- `∑[A168520(n+1)/2]` -/
def P12008980108610256075.Spec : Prop :=
  ∀ n, P12008980108610256075.a n = (A352181 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12008980108610256075.correct : P12008980108610256075.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352181] [A352181.P12008980108610256075.f1, A352181.P12008980108610256075.a, A352181.P14252209942141296081.a] [A168520, A168520.P5730804735122612622.a]

end A352181

/-! ## A352181.P16950090585943918746

`∑[A004189(2*n)/2]`
-/

namespace A352181.P16950090585943918746
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004189 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352181.P16950090585943918746

namespace A352181

/-- `∑[A004189(2*n)/2]` -/
def P16950090585943918746.Spec : Prop :=
  ∀ n, P16950090585943918746.a n = (A352181 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16950090585943918746.correct : P16950090585943918746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352181] [A352181.P16950090585943918746.f1, A352181.P16950090585943918746.a, A352181.P14252209942141296081.a] [A004189, A004189.P15540389601031025057.a]

end A352181

/-!
# A352182: Twice A200994.

The programs for A352182, the canonical program `A352182.P4757771312575534584` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352182 has offset 0).

The definition of A352182 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A352182.P4757771312575534584

`ogf(30x/(1-99x+99x^2-x^3))`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A352182

/-- `ogf(30x/(1-99x+99x^2-x^3))` -/
def P4757771312575534584.Spec : Prop :=
  ∀ n, P4757771312575534584.a n = A352182 n

theorem P4757771312575534584.correct : P4757771312575534584.Spec := by
  intro n
  simp only [A352182]

end A352182

/-! ## A352182.P12268066022851372585

`∑[98*a(n-1)-a(n-2)]` with `a(0)=0, a(1)=30`
-/

namespace A352182.P12268066022851372585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 30] fun n f1 =>
  98 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352182.P12268066022851372585

namespace A352182

/-- `∑[98*a(n-1)-a(n-2)]` -/
def P12268066022851372585.Spec : Prop :=
  ∀ n, P12268066022851372585.a n = A352182 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12268066022851372585.correct : P12268066022851372585.Spec := by
  sequence_tactic Tactics.keepers_merged [A352182] [A352182.P12268066022851372585.f1, A352182.P12268066022851372585.a, A352182.P4757771312575534584.a] []

end A352182

/-! ## A352182.P11971045598432286689

`2*A200994(n)`
-/

namespace A352182.P11971045598432286689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A200994 n

end

end A352182.P11971045598432286689

namespace A352182

/-- `2*A200994(n)` -/
def P11971045598432286689.Spec : Prop :=
  ∀ n, P11971045598432286689.a n = A352182 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11971045598432286689.correct : P11971045598432286689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A352182, Nat.add_sub_cancel, A352182.P11971045598432286689.a, A352182.P4757771312575534584.a, A200994, A200994.P5057025407017602185.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 30] [1, -99, 99, -1] [1] [1, -99, 99, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 15] [1, -99, 99, -1] [1] [1, -99, 99, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A352182

/-! ## A352182.P5481406706517710374

`3*A200993(n)`
-/

namespace A352182.P5481406706517710374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A200993 n

end

end A352182.P5481406706517710374

namespace A352182

/-- `3*A200993(n)` -/
def P5481406706517710374.Spec : Prop :=
  ∀ n, P5481406706517710374.a n = A352182 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5481406706517710374.correct : P5481406706517710374.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A352182, Nat.add_sub_cancel, A352182.P5481406706517710374.a, A352182.P4757771312575534584.a, A200993, A200993.P17553187784047427091.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 30] [1, -99, 99, -1] [1] [1, -99, 99, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A352182

/-! ## A352182.P10737963050239030567

`6*A352181(n)`
-/

namespace A352182.P10737963050239030567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A352181 n

end

end A352182.P10737963050239030567

namespace A352182

/-- `6*A352181(n)` -/
def P10737963050239030567.Spec : Prop :=
  ∀ n, P10737963050239030567.a n = A352182 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10737963050239030567.correct : P10737963050239030567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A352182, Nat.add_sub_cancel, A352182.P10737963050239030567.a, A352182.P4757771312575534584.a, A352181, A352181.P14252209942141296081.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 30] [1, -99, 99, -1] [1] [1, -99, 99, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A352182

/-! ## A352182.P14137485014023237742

`3/4*A045502(n)`
-/

namespace A352182.P14137485014023237742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 4 * (A045502 n : ℚ)

end

end A352182.P14137485014023237742

namespace A352182

/-- `3/4*A045502(n)` -/
def P14137485014023237742.Spec : Prop :=
  ∀ n, P14137485014023237742.a n = (A352182 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14137485014023237742.correct : P14137485014023237742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352182] [A352182.P14137485014023237742.a, A352182.P4757771312575534584.a] [A045502, A045502.P18302738244362755206.a, A278620, A278620.P10708601556131734576.a]

end A352182

/-! ## A352182.P17574323962990481662

`floor((A054320(n)/2)²)`
-/

namespace A352182.P17574323962990481662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A054320 n : ℚ) / 2) ^ 2⌋

end

end A352182.P17574323962990481662

namespace A352182

/-- `floor((A054320(n)/2)²)` -/
def P17574323962990481662.Spec : Prop :=
  ∀ n, P17574323962990481662.a n = A352182 n

end A352182

/-! ## A352182.P8227222951691713276

`∑[A122653(2*n)/2]`
-/

namespace A352182.P8227222951691713276
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122653 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352182.P8227222951691713276

namespace A352182

/-- `∑[A122653(2*n)/2]` -/
def P8227222951691713276.Spec : Prop :=
  ∀ n, P8227222951691713276.a n = (A352182 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P8227222951691713276.correct : P8227222951691713276.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A352182] [A352182.P8227222951691713276.f1, A352182.P8227222951691713276.a, A352182.P4757771312575534584.a] [A122653, A122653.P2879239991648145167.a]

end A352182

/-! ## A352182.P12906399477754349919

`(A219113(n+1)-1)/2`
-/

namespace A352182.P12906399477754349919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219113 (n + 1) - 1 : ℚ) / 2

end

end A352182.P12906399477754349919

namespace A352182

/-- `(A219113(n+1)-1)/2` -/
def P12906399477754349919.Spec : Prop :=
  ∀ n, P12906399477754349919.a n = (A352182 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12906399477754349919.correct : P12906399477754349919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352182] [A352182.P12906399477754349919.a, A352182.P4757771312575534584.a] [A219113, A219113.P1178314472511092302.a]

end A352182

/-! ## A352182.P2831348694731778331

`(A006244(n+1)-1)/3`
-/

namespace A352182.P2831348694731778331
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006244 (n + 1) - 1 : ℚ) / 3

end

end A352182.P2831348694731778331

namespace A352182

/-- `(A006244(n+1)-1)/3` -/
def P2831348694731778331.Spec : Prop :=
  ∀ n, P2831348694731778331.a n = (A352182 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2831348694731778331.correct : P2831348694731778331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A352182] [A352182.P2831348694731778331.a, A352182.P4757771312575534584.a] [A006244, A006244.P11083016073461922843.a, A200994, A200994.P5057025407017602185.a]

end A352182

/-!
# A352184: Coxeter-Catalan numbers for the Coxeter groups A_0, A_1, A_2, A_3 = D_3, D_4, D_5, E_6, E_7, E_8.

The programs for A352184, there is no canonical definition to state claims against.
-/

/-! ## A352184.P1007845571126937305

`A137442(A116704(n+1))`
-/

namespace A352184.P1007845571126937305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137442 (A116704 (n + 1)).toNat

end

end A352184.P1007845571126937305

/-! ## A352184.P535298479060267628

`∑[A002487(A102147(n+1))]`
-/

namespace A352184.P535298479060267628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A102147 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352184.P535298479060267628

/-!
# A352185: a(n) = smallest integer m for which there is an integer k, with 0 < k < m and gcd(k,m)=1, such that the arithmetic progression m+k, 2*m+k, ..., n*m+k contains only composite numbers.

The programs for A352185, there is no canonical definition to state claims against.
-/

/-! ## A352185.P16570670736543788277

`fp[A194943(n+2)-1]+2`
-/

namespace A352185.P16570670736543788277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194943 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 2

end

end A352185.P16570670736543788277

/-! ## A352185.P12703862420970897798

`or(A013632(A008862(n)), A020484(n))`
-/

namespace A352185.P12703862420970897798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A013632 (A008862 n).toNat) (A020484 n)

end

end A352185.P12703862420970897798

/-! ## A352185.P8562305445994310286

`or(A013632(A008862(n)), A151800(2*n+1))`
-/

namespace A352185.P8562305445994310286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A013632 (A008862 n).toNat) (A151800 (2 * n + 1))

end

end A352185.P8562305445994310286

/-! ## A352185.P15448708765959781499

`or(A007918(2*(n+1)), A012257(A352917(n+1)))`
-/

namespace A352185.P15448708765959781499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A007918 (2 * (n + 1))) (A012257 (A352917 (n + 1)).toNat)

end

end A352185.P15448708765959781499

/-! ## A352185.P15038267336829319298

`or(A151800(2*(n+1)), A331847(A374989(n)))`
-/

namespace A352185.P15038267336829319298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A151800 (2 * (n + 1))) (A331847 (A374989 n).toNat)

end

end A352185.P15038267336829319298

/-!
# A352187: a(1)=1, a(2)=2; thereafter, a(n) is the smallest number m not yet in the sequence such that gcd(m,a(n-1)) > 1 and gcd(m,a(n-2))=1, except that the second condition is ignored if it would imply that no choice for m were possible.

The programs for A352187, there is no canonical definition to state claims against.
-/

/-! ## A352187.P2549350594609073775

`fo[A352188(n+1)-1]+1`
-/

namespace A352187.P2549350594609073775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A352187.P2549350594609073775

/-!
# A352188: When n appears in A352187, or -1 if n never appears.

The programs for A352188, there is no canonical definition to state claims against.
-/

/-! ## A352188.P9943783423836284787

`fo[A352187(n+1)-1]+1`
-/

namespace A352188.P9943783423836284787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352187 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A352188.P9943783423836284787

/-! ## A352188.P1053905529761568612

`A098452(A064664(n+1))`
-/

namespace A352188.P1053905529761568612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098452 (A064664 (n + 1)).toNat

end

end A352188.P1053905529761568612

/-! ## A352188.P17495779127232253855

`A086073(A000638(n))+A064664(n+1)`
-/

namespace A352188.P17495779127232253855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086073 (A000638 n).toNat + A064664 (n + 1)

end

end A352188.P17495779127232253855

/-! ## A352188.P12401367897511591702

`A102683(A004733(n))+A064664(n+1)`
-/

namespace A352188.P12401367897511591702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A004733 n).toNat + A064664 (n + 1)

end

end A352188.P12401367897511591702

/-!
# A352189: Index of n-th prime in A352187.

The programs for A352189, there is no canonical definition to state claims against.
-/

/-! ## A352189.P12844155645902682050

`A352193(n+1)+A100484(n+1)`
-/

namespace A352189.P12844155645902682050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352193 (n + 1) + A100484 (n + 1)

end

end A352189.P12844155645902682050

/-! ## A352189.P1636425693190111915

`record[A352188(n+2)]`
-/

namespace A352189.P1636425693190111915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352189.P1636425693190111915

/-! ## A352189.P4222846648513495535

`A352188(Δ[A007504(n)])`
-/

namespace A352189.P4222846648513495535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (f1 (n + 1) - f1 n).toNat

end

end A352189.P4222846648513495535

/-!
# A352190: Indices of records in A352188.

The programs for A352190, the canonical program `A352190.P13911483372323264923` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A352190 has offset 1).

The definition of A352190 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 662 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A352190.P13911483372323264923

`record[n+2-A001222(n+1)!^5]`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A352190

/-- `record[n+2-A001222(n+1)!^5]` -/
def P13911483372323264923.Spec : Prop :=
  ∀ n, P13911483372323264923.a n = A352190 (n + 1)

theorem P13911483372323264923.correct : P13911483372323264923.Spec := by
  intro n
  simp only [A352190, Nat.add_sub_cancel]

end A352190

/-! ## A352190.P8946338013895664544

`filter[A081998(n), A174897(#)]`
-/

namespace A352190.P8946338013895664544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A352190.P8946338013895664544

namespace A352190

/-- `filter[A081998(n), A174897(#)]` -/
def P8946338013895664544.Spec : Prop :=
  ∀ n, P8946338013895664544.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P3989126086781317185

`filter[A117288(n+1), A174897(#)]`
-/

namespace A352190.P3989126086781317185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117288 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A352190.P3989126086781317185

namespace A352190

/-- `filter[A117288(n+1), A174897(#)]` -/
def P3989126086781317185.Spec : Prop :=
  ∀ n, P3989126086781317185.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P8930803571187957533

`filter[A028691(n+1), A294905(#)]`
-/

namespace A352190.P8930803571187957533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028691 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294905 (f1 j).toNat = 1) n)

end

end A352190.P8930803571187957533

namespace A352190

/-- `filter[A028691(n+1), A294905(#)]` -/
def P8930803571187957533.Spec : Prop :=
  ∀ n, P8930803571187957533.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P226753711226210419

`filter[A036116(n+1), A297086(#)]`
-/

namespace A352190.P226753711226210419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A297086 (f1 j).toNat = 1) n)

end

end A352190.P226753711226210419

namespace A352190

/-- `filter[A036116(n+1), A297086(#)]` -/
def P226753711226210419.Spec : Prop :=
  ∀ n, P226753711226210419.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P185938043558331468

`filter[A026416(n+1), A323152(#)]`
-/

namespace A352190.P185938043558331468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026416 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A352190.P185938043558331468

namespace A352190

/-- `filter[A026416(n+1), A323152(#)]` -/
def P185938043558331468.Spec : Prop :=
  ∀ n, P185938043558331468.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P11583267954595126696

`filter[A028691(n+1), A323152(#)]`
-/

namespace A352190.P11583267954595126696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028691 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A352190.P11583267954595126696

namespace A352190

/-- `filter[A028691(n+1), A323152(#)]` -/
def P11583267954595126696.Spec : Prop :=
  ∀ n, P11583267954595126696.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P11392334822782880372

`filter[A343983(n+1), A008966(#)]`
-/

namespace A352190.P11392334822782880372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343983 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A352190.P11392334822782880372

namespace A352190

/-- `filter[A343983(n+1), A008966(#)]` -/
def P11392334822782880372.Spec : Prop :=
  ∀ n, P11392334822782880372.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P8562026456153846237

`filter[A036116(n+1), A323152(#)]`
-/

namespace A352190.P8562026456153846237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A352190.P8562026456153846237

namespace A352190

/-- `filter[A036116(n+1), A323152(#)]` -/
def P8562026456153846237.Spec : Prop :=
  ∀ n, P8562026456153846237.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P4782307622413423826

`filter[A028691(n+1), A353787(#)]`
-/

namespace A352190.P4782307622413423826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028691 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353787 (f1 j).toNat = 1) n)

end

end A352190.P4782307622413423826

namespace A352190

/-- `filter[A028691(n+1), A353787(#)]` -/
def P4782307622413423826.Spec : Prop :=
  ∀ n, P4782307622413423826.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P15333220010933095896

`filter[A052424(n+1), A340374(#)]`
-/

namespace A352190.P15333220010933095896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052424 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340374 (f1 j).toNat = 1) n)

end

end A352190.P15333220010933095896

namespace A352190

/-- `filter[A052424(n+1), A340374(#)]` -/
def P15333220010933095896.Spec : Prop :=
  ∀ n, P15333220010933095896.a n = A352190 (n + 1)

end A352190

/-! ## A352190.P12707737018916445886

`∩[A117283(n+1), A260442(n)]`
-/

namespace A352190.P12707737018916445886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117283 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260442 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A352190.P12707737018916445886

namespace A352190

/-- `∩[A117283(n+1), A260442(n)]` -/
def P12707737018916445886.Spec : Prop :=
  ∀ n, (P12707737018916445886.a n : ℤ) = A352190 (n + 1)

end A352190

/-!
# A352191: Records in A352187.

The programs for A352191, there is no canonical definition to state claims against.
-/

/-! ## A352191.P10747198463934218768

`record[A352187(n+1)]`
-/

namespace A352191.P10747198463934218768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352187 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A352191.P10747198463934218768

/-! ## A352191.P3605463720814245127

`A352187(A352192(n+1))`
-/

namespace A352191.P3605463720814245127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352187 (A352192 (n + 1)).toNat

end

end A352191.P3605463720814245127

/-!
# A352192: Indices of records in A352187.

The programs for A352192, there is no canonical definition to state claims against.
-/

/-! ## A352192.P8681941129249576873

`A352188(A352191(n+1))`
-/

namespace A352192.P8681941129249576873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (A352191 (n + 1)).toNat

end

end A352192.P8681941129249576873

/-! ## A352192.P12277580547794612355

`∑[A181935(A138495(n))]`
-/

namespace A352192.P12277580547794612355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181935 (A138495 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352192.P12277580547794612355

/-! ## A352192.P1053859561639651148

`∑[A181935(Δ[A138477(n)])]`
-/

namespace A352192.P1053859561639651148
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138477 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181935 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A352192.P1053859561639651148

/-! ## A352192.P12637312415034538124

`lt[A000720(n+1), A261161(A261157(n+1))]`
-/

namespace A352192.P12637312415034538124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261161 (A261157 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A352192.P12637312415034538124

/-!
# A352193: It seems that the n-th prime p will appear in A352187 at around position 2*p; if in fact A352187(w) = p then set a(n) = w-2*p, or set a(n) = -1 if p never appears in A352187.

The programs for A352193, there is no canonical definition to state claims against.
-/

/-! ## A352193.P17647176491804998269

`A352189(n+1)-A100484(n+1)`
-/

namespace A352193.P17647176491804998269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352189 (n + 1) - A100484 (n + 1)

end

end A352193.P17647176491804998269

/-! ## A352193.P8718060362031820651

`A352189(n+1)-2*A000040(n+1)`
-/

namespace A352193.P8718060362031820651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352189 (n + 1) - 2 * A000040 (n + 1)

end

end A352193.P8718060362031820651

/-! ## A352193.P1036820174591590627

`A352189(n+1)-A005843(A000040(n+1))`
-/

namespace A352193.P1036820174591590627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352189 (n + 1) - A005843 (A000040 (n + 1)).toNat

end

end A352193.P1036820174591590627

/-! ## A352193.P12035007772708372350

`A352189(n+1)-A103517(A008864(n+1)-2)`
-/

namespace A352193.P12035007772708372350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352189 (n + 1) - A103517 (A008864 (n + 1) - 2).toNat

end

end A352193.P12035007772708372350

/-! ## A352193.P15144381741442854629

`record[A352188(n+2)]-A100484(n+1)`
-/

namespace A352193.P15144381741442854629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A100484 (n + 1)

end

end A352193.P15144381741442854629

/-! ## A352193.P5642253728490507625

`record[A352188(n+2)]-A001747(n+2)`
-/

namespace A352193.P5642253728490507625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A001747 (n + 2)

end

end A352193.P5642253728490507625

/-! ## A352193.P2609241795803697481

`A352188(A000040(n+1))-A100484(n+1)`
-/

namespace A352193.P2609241795803697481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (A000040 (n + 1)).toNat - A100484 (n + 1)

end

end A352193.P2609241795803697481

/-! ## A352193.P4808527366035075555

`A352188(A008578(n+2))-A100484(n+1)`
-/

namespace A352193.P4808527366035075555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (A008578 (n + 2)).toNat - A100484 (n + 1)

end

end A352193.P4808527366035075555

/-! ## A352193.P11806759627555107205

`A352188(p?[A057637(n+1)])-A100484(n+1)`
-/

namespace A352193.P11806759627555107205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057637 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - A100484 (n + 1)

end

end A352193.P11806759627555107205

/-! ## A352193.P6901708667357042670

`A352188(A100484(n+1)/2)-A100484(n+1)`
-/

namespace A352193.P6901708667357042670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352188 (SequenceMachineLib.roundAway ((A100484 (n + 1) : ℚ) / 2)).toNat - A100484 (n + 1)

end

end A352193.P6901708667357042670

/-!
# A352194: It seems that the n-th prime p appears in A064413 at around position 2*p; if in fact A064413(w) = p then set a(n) = 2*p-w.

The programs for A352194, there is no canonical definition to state claims against.
-/

/-! ## A352194.P14823719169387984547

`A268611(A064955(1+n))`
-/

namespace A352194.P14823719169387984547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268611 (A064955 (1 + n)).toNat

end

end A352194.P14823719169387984547

/-! ## A352194.P6345490129107556730

`A100484(n+1)-A064955(n+1)`
-/

namespace A352194.P6345490129107556730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) - A064955 (n + 1)

end

end A352194.P6345490129107556730

/-! ## A352194.P9864861491630381079

`A001747(n+2)-A064955(n+1)`
-/

namespace A352194.P9864861491630381079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001747 (n + 2) - A064955 (n + 1)

end

end A352194.P9864861491630381079

/-! ## A352194.P11189384808429886063

`A100484(n+1)-(A064423(1+n)+1)`
-/

namespace A352194.P11189384808429886063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) - (A064423 (1 + n) + 1)

end

end A352194.P11189384808429886063

/-! ## A352194.P16599696590647538437

`2*A000040(n+1)-A064955(n+1)`
-/

namespace A352194.P16599696590647538437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000040 (n + 1) - A064955 (n + 1)

end

end A352194.P16599696590647538437

/-! ## A352194.P5188875049415616201

`2*p?[A064413(n+1)]-A064955(n+1)`
-/

namespace A352194.P5188875049415616201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A064955 (n + 1)

end

end A352194.P5188875049415616201

/-! ## A352194.P18212391785161545413

`2*p?[A169847(n+1)]-A064955(n+1)`
-/

namespace A352194.P18212391785161545413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169847 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A064955 (n + 1)

end

end A352194.P18212391785161545413

/-! ## A352194.P5597973904819891814

`A100484(n+1)-A064664(A100484(n+1)/2)`
-/

namespace A352194.P5597973904819891814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) - A064664 (SequenceMachineLib.roundAway ((A100484 (n + 1) : ℚ) / 2)).toNat

end

end A352194.P5597973904819891814

/-! ## A352194.P13163455113108512674

`A008578(n+2)+A008578(n+2)-A064955(n+1)`
-/

namespace A352194.P13163455113108512674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) + (A008578 (n + 2) - A064955 (n + 1))

end

end A352194.P13163455113108512674

/-!
# A352195: It seems that the n-th prime p appears in A098550 at around position 2*p; if in fact A098550(w) = p then set a(n) =w-2*p.

The programs for A352195, there is no canonical definition to state claims against.
-/

/-! ## A352195.P9299284202853468789

`A251239(n+1)-A100484(n+1)`
-/

namespace A352195.P9299284202853468789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251239 (n + 1) - A100484 (n + 1)

end

end A352195.P9299284202853468789

/-! ## A352195.P14493231482910839289

`A251239(n+1)-2*A000040(n+1)`
-/

namespace A352195.P14493231482910839289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251239 (n + 1) - 2 * A000040 (n + 1)

end

end A352195.P14493231482910839289

/-! ## A352195.P12987776741537806150

`A098551(record[A051698(n)])-A100484(n+1)`
-/

namespace A352195.P12987776741537806150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098551 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - A100484 (n + 1)

end

end A352195.P12987776741537806150

/-! ## A352195.P4495491055929780694

`A098551(A000040(n+1))-A100484(n+1)`
-/

namespace A352195.P4495491055929780694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098551 (A000040 (n + 1)).toNat - A100484 (n + 1)

end

end A352195.P4495491055929780694

/-! ## A352195.P4677751744690187333

`A251239(n+1)-A004277(A000040(n+1))`
-/

namespace A352195.P4677751744690187333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251239 (n + 1) - A004277 (A000040 (n + 1)).toNat

end

end A352195.P4677751744690187333

/-! ## A352195.P8647290509461894283

`A251239(n+1)-A103517(A006093(n+1))`
-/

namespace A352195.P8647290509461894283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251239 (n + 1) - A103517 (A006093 (n + 1)).toNat

end

end A352195.P8647290509461894283

/-! ## A352195.P962438212004416981

`A251239(n+1)-A005843(record[A020639(n+2)])`
-/

namespace A352195.P962438212004416981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251239 (n + 1) - A005843 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A352195.P962438212004416981

/-!
# A352196: a(n) = number of steps for the standard mod-n Ackermann function to stabilize to a set consisting of only one value, or -1 if it does not stabilize.

The programs for A352196, there is no canonical definition to state claims against.
-/

/-! ## A352196.P117546334070725862

`∑{e}[n*A267695(2*n+3), #]`
-/

namespace A352196.P117546334070725862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A267695 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A352196.P117546334070725862

/-! ## A352196.P14307172988763157218

`A131576(3*(n+1)/2^val(n+1, 2)*p?[round(8*n/7)]²)`
-/

namespace A352196.P14307172988763157218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131576 (SequenceMachineLib.roundAway (3 * ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)) * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 : ℚ))).toNat

end

end A352196.P14307172988763157218

/-! ## A352196.P9615153327853758263

`A325282(A353860(n)+A005811(n))`
-/

namespace A352196.P9615153327853758263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325282 (A353860 n + A005811 n).toNat

end

end A352196.P9615153327853758263

/-! ## A352196.P13101621571610736678

`A305822(A000265(n+1)*A173033(n))`
-/

namespace A352196.P13101621571610736678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305822 (A000265 (n + 1) * A173033 n).toNat

end

end A352196.P13101621571610736678

/-! ## A352196.P2746399018149699031

`A374758(A064989(3*(n+1))*A389370(n+1))`
-/

namespace A352196.P2746399018149699031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374758 (A064989 (3 * (n + 1)) * A389370 (n + 1)).toNat

end

end A352196.P2746399018149699031

/-!
# A352197: Where n appears in A350359, or -1 if n does not appear.

The programs for A352197, there is no canonical definition to state claims against.
-/

/-! ## A352197.P9679929316326431420

`fo[A350359(n+1)-1]+1`
-/

namespace A352197.P9679929316326431420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350359 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A352197.P9679929316326431420

/-!
# A352198: Where n-th prime appears in A350359, or -1 if n-th prime does not appear.

The programs for A352198, there is no canonical definition to state claims against.
-/

/-! ## A352198.P16372915113387561617

`A352197(Δ[A007504(n)])`
-/

namespace A352198.P16372915113387561617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352197 (f1 (n + 1) - f1 n).toNat

end

end A352198.P16372915113387561617

