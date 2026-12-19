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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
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
import Seq.B005.C003
import Seq.B006.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A100001: Number of self-dual combinatorial configurations of type (n_3).

The programs for A100001, there is no canonical definition to state claims against.
-/

/-! ## A100001.P14527884606060408930

`A098852(A279344(n))+A098702(n+1)`
-/

namespace A100001.P14527884606060408930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098852 (A279344 n).toNat + A098702 (n + 1)

end

end A100001.P14527884606060408930

/-! ## A100001.P18079426150212107750

`A098702(n+1)+A001403(A214501(n+1))`
-/

namespace A100001.P18079426150212107750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098702 (n + 1) + A001403 (A214501 (n + 1)).toNat

end

end A100001.P18079426150212107750

/-! ## A100001.P10187387065717563183

`A098702(n+1)+A065744(n)^A131537(n+1)`
-/

namespace A100001.P10187387065717563183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098702 (n + 1) : ℚ) + (A065744 n : ℚ) ^ (A131537 (n + 1) : ℤ)

end

end A100001.P10187387065717563183

/-! ## A100001.P13825118243567880998

`A098702(n+1)+A010060(A052762(n))`
-/

namespace A100001.P13825118243567880998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098702 (n + 1) + A010060 (A052762 n).toNat

end

end A100001.P13825118243567880998

/-! ## A100001.P5004451303955927779

`A185213(n)+A098702(A044915(n+1))`
-/

namespace A100001.P5004451303955927779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185213 n + A098702 (A044915 (n + 1)).toNat

end

end A100001.P5004451303955927779

/-!
# A100002: Start with a sequence of 1's, then replace every other 1 with a 2; then replace every third of the remaining 1's with a 3 and every third of the remaining 2's with a 3; then replace every fourth remaining 1, 2 or 3 with a 4; and so on. The limiting sequence is shown here.

The programs for A100002, there is no canonical definition to state claims against.
-/

/-! ## A100002.P11074467130828057141

`A025907(2*n+1)+A004738(A187829(n+1))`
-/

namespace A100002.P11074467130828057141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025907 (2 * n + 1) + A004738 (A187829 (n + 1)).toNat

end

end A100002.P11074467130828057141

/-! ## A100002.P1768109807095918622

`A025907(A187829(n+1)+n)+A004738(n+1)`
-/

namespace A100002.P1768109807095918622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025907 (A187829 (n + 1) + (n : ℤ)).toNat + A004738 (n + 1)

end

end A100002.P1768109807095918622

/-! ## A100002.P13345804599096374905

`A238966(A167227(3*n+2)+1)`
-/

namespace A100002.P13345804599096374905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238966 (A167227 (3 * n + 2) + 1).toNat

end

end A100002.P13345804599096374905

/-! ## A100002.P3963604885127301808

`A358134(lt[A358156(2*n+1), A358153(n+1)])`
-/

namespace A100002.P3963604885127301808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358156 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358153 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358134 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A100002.P3963604885127301808

/-! ## A100002.P3267906541145522099

`A126306(A345717(3*(n+1))+A293815(3*n+1))`
-/

namespace A100002.P3267906541145522099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126306 (A345717 (3 * (n + 1)) + A293815 (3 * n + 1)).toNat

end

end A100002.P3267906541145522099

/-!
# A100003: Prime numbers p such that the concatenation of all odd primes up through p in decreasing order is prime.

The programs for A100003, there is no canonical definition to state claims against.
-/

/-! ## A100003.P7658624369085986417

`A000040(A099073(n+1))`
-/

namespace A100003.P7658624369085986417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A099073 (n + 1)).toNat

end

end A100003.P7658624369085986417

/-!
# A100004: Theta series of Barnes-Wall lattice in 128 dimensions.

The programs for A100004, there is no canonical definition to state claims against.
-/

/-! ## A100004.P17500210530572042343

`A103936(n)*A348986(A103968(n+1))`
-/

namespace A100004.P17500210530572042343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103936 n * A348986 (A103968 (n + 1)).toNat

end

end A100004.P17500210530572042343

/-!
# A100005: Bisection of A001414.

The programs for A100005, the canonical program `A100005.P15980108924789768817` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100005 has offset 1).

The definition of A100005 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100005.P15980108924789768817

`∑{p}[2*n+1, #*val(2*n+1, #)]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100005

/-- `∑{p}[2*n+1, #*val(2*n+1, #)]` -/
def P15980108924789768817.Spec : Prop :=
  ∀ n, (P15980108924789768817.a n : ℤ) = A100005 (n + 1)

theorem P15980108924789768817.correct : P15980108924789768817.Spec := by
  intro n
  simp only [A100005, Nat.add_sub_cancel]

end A100005

/-! ## A100005.P4156787547446721091

`A001414(Δ[n²])`
-/

namespace A100005.P4156787547446721091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100005.P4156787547446721091

namespace A100005

/-- `A001414(Δ[n²])` -/
def P4156787547446721091.Spec : Prop :=
  ∀ n, P4156787547446721091.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P13930413210878007541

`A001414(4*n+2)-2`
-/

namespace A100005.P13930413210878007541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (4 * n + 2) - 2

end

end A100005.P13930413210878007541

namespace A100005

/-- `A001414(4*n+2)-2` -/
def P13930413210878007541.Spec : Prop :=
  ∀ n, P13930413210878007541.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P15874029619261827828

`A280292(2*n+1)+A008472(2*n+1)`
-/

namespace A100005.P15874029619261827828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280292 (2 * n + 1) + A008472 (2 * n + 1)

end

end A100005.P15874029619261827828

namespace A100005

/-- `A280292(2*n+1)+A008472(2*n+1)` -/
def P15874029619261827828.Spec : Prop :=
  ∀ n, P15874029619261827828.a n = A100005 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15874029619261827828.correct : P15874029619261827828.Spec := by
  intro n
  simp only [A100005, Nat.add_sub_cancel, A100005.P15874029619261827828.a, A100005.P15980108924789768817.f1, A100005.P15980108924789768817.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A280292, A280292.P17147228295463227534.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100005

/-! ## A100005.P1119384194700376673

`A008475(2*n+1)-A078771(2*n+1)`
-/

namespace A100005.P1119384194700376673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (2 * n + 1) - A078771 (2 * n + 1)

end

end A100005.P1119384194700376673

namespace A100005

/-- `A008475(2*n+1)-A078771(2*n+1)` -/
def P1119384194700376673.Spec : Prop :=
  ∀ n, P1119384194700376673.a n = A100005 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1119384194700376673.correct : P1119384194700376673.Spec := by
  intro n
  simp only [A100005, Nat.add_sub_cancel, A100005.P1119384194700376673.a, A100005.P15980108924789768817.f1, A100005.P15980108924789768817.a, A008475, A008475.P2912436043946083167.f1, A008475.P2912436043946083167.a, A078771, A078771.P8502218742761172896.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100005

/-! ## A100005.P13490996581242727215

`A082299(2*n+1)*A082343(2*n+1)`
-/

namespace A100005.P13490996581242727215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082299 (2 * n + 1) * A082343 (2 * n + 1)

end

end A100005.P13490996581242727215

namespace A100005

/-- `A082299(2*n+1)*A082343(2*n+1)` -/
def P13490996581242727215.Spec : Prop :=
  ∀ n, P13490996581242727215.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P1053342097499929269

`A059975(2*n+1)+A001222(2*n+1)`
-/

namespace A100005.P1053342097499929269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059975 (2 * n + 1) + A001222 (2 * n + 1)

end

end A100005.P1053342097499929269

namespace A100005

/-- `A059975(2*n+1)+A001222(2*n+1)` -/
def P1053342097499929269.Spec : Prop :=
  ∀ n, P1053342097499929269.a n = A100005 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1053342097499929269.correct : P1053342097499929269.Spec := by
  intro n
  simp only [A100005, Nat.add_sub_cancel, A100005.P1053342097499929269.a, A100005.P15980108924789768817.f1, A100005.P15980108924789768817.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A059975, A059975.P3594971538098503590.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100005

/-! ## A100005.P2296867167405079203

`A366840(Δ[n²])`
-/

namespace A100005.P2296867167405079203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366840 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100005.P2296867167405079203

namespace A100005

/-- `A366840(Δ[n²])` -/
def P2296867167405079203.Spec : Prop :=
  ∀ n, P2296867167405079203.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P1177364263095066339

`sqrt(A074373(Δ[n²]))`
-/

namespace A100005.P1177364263095066339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A074373 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)

end

end A100005.P1177364263095066339

namespace A100005

/-- `sqrt(A074373(Δ[n²]))` -/
def P1177364263095066339.Spec : Prop :=
  ∀ n, P1177364263095066339.a n = (A100005 (n + 1) : ℝ)

end A100005

/-! ## A100005.P13126283236962630325

`A036288(Δ[n²])-1`
-/

namespace A100005.P13126283236962630325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A100005.P13126283236962630325

namespace A100005

/-- `A036288(Δ[n²])-1` -/
def P13126283236962630325.Spec : Prop :=
  ∀ n, P13126283236962630325.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P8614561129682601373

`A100006(Δ[n²])-2`
-/

namespace A100005.P8614561129682601373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100006 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 2

end

end A100005.P8614561129682601373

namespace A100005

/-- `A100006(Δ[n²])-2` -/
def P8614561129682601373.Spec : Prop :=
  ∀ n, P8614561129682601373.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P15924023833259368165

`∑{d}[2*n+1, A120007(#)]`
-/

namespace A100005.P15924023833259368165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A120007 d

end

end A100005.P15924023833259368165

namespace A100005

/-- `∑{d}[2*n+1, A120007(#)]` -/
def P15924023833259368165.Spec : Prop :=
  ∀ n, P15924023833259368165.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P13557562175935918834

`A075254(2*n+1)-Δ[n²]`
-/

namespace A100005.P13557562175935918834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075254 (2 * n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A100005.P13557562175935918834

namespace A100005

/-- `A075254(2*n+1)-Δ[n²]` -/
def P13557562175935918834.Spec : Prop :=
  ∀ n, P13557562175935918834.a n = A100005 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13557562175935918834.correct : P13557562175935918834.Spec := by
  intro n
  simp only [A100005, Nat.add_sub_cancel, A100005.P13557562175935918834.f1, A100005.P13557562175935918834.a, A100005.P15980108924789768817.f1, A100005.P15980108924789768817.a, A075254, A075254.P6422447875050144596.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100005

/-! ## A100005.P4414491197163824001

`Δ[n²]-A075255(2*n+1)`
-/

namespace A100005.P4414491197163824001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A075255 (2 * n + 1)

end

end A100005.P4414491197163824001

namespace A100005

/-- `Δ[n²]-A075255(2*n+1)` -/
def P4414491197163824001.Spec : Prop :=
  ∀ n, P4414491197163824001.a n = A100005 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4414491197163824001.correct : P4414491197163824001.Spec := by
  intro n
  simp only [A100005, Nat.add_sub_cancel, A100005.P4414491197163824001.f1, A100005.P4414491197163824001.a, A100005.P15980108924789768817.f1, A100005.P15980108924789768817.a, A075255, A075255.P12137973761347593222.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100005

/-! ## A100005.P5054667020577565342

`A023443(A036288(2*n+1))`
-/

namespace A100005.P5054667020577565342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A036288 (2 * n + 1)).toNat

end

end A100005.P5054667020577565342

namespace A100005

/-- `A023443(A036288(2*n+1))` -/
def P5054667020577565342.Spec : Prop :=
  ∀ n, P5054667020577565342.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P7960227571931046855

`A023444(A100006(2*n+1))`
-/

namespace A100005.P7960227571931046855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A100006 (2 * n + 1)).toNat

end

end A100005.P7960227571931046855

namespace A100005

/-- `A023444(A100006(2*n+1))` -/
def P7960227571931046855.Spec : Prop :=
  ∀ n, P7960227571931046855.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P15048980473048544122

`A181894(A354547(2*n+1))`
-/

namespace A100005.P15048980473048544122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181894 (A354547 (2 * n + 1)).toNat

end

end A100005.P15048980473048544122

namespace A100005

/-- `A181894(A354547(2*n+1))` -/
def P15048980473048544122.Spec : Prop :=
  ∀ n, P15048980473048544122.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P5970035363329360377

`A025281(2*n+1)-A025281(2*n)`
-/

namespace A100005.P5970035363329360377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025281 (2 * n + 1) - A025281 (2 * n)

end

end A100005.P5970035363329360377

namespace A100005

/-- `A025281(2*n+1)-A025281(2*n)` -/
def P5970035363329360377.Spec : Prop :=
  ∀ n, P5970035363329360377.a n = A100005 (n + 1)

end A100005

/-! ## A100005.P16278131943927024845

`A122811(2*n+1)+A001222(2*n+1)`
-/

namespace A100005.P16278131943927024845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122811 (2 * n + 1) + A001222 (2 * n + 1)

end

end A100005.P16278131943927024845

namespace A100005

/-- `A122811(2*n+1)+A001222(2*n+1)` -/
def P16278131943927024845.Spec : Prop :=
  ∀ n, P16278131943927024845.a n = A100005 (n + 1)

end A100005

/-!
# A100006: Integer log of 2n: sum of primes dividing 2n (with repetition).

The programs for A100006, the canonical program `A100006.P11597658631363148966` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100006 has offset 1).

The definition of A100006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100006.P11597658631363148966

`A001414(n+1)+2`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100006

/-- `A001414(n+1)+2` -/
def P11597658631363148966.Spec : Prop :=
  ∀ n, P11597658631363148966.a n = A100006 (n + 1)

theorem P11597658631363148966.correct : P11597658631363148966.Spec := by
  intro n
  simp only [A100006, Nat.add_sub_cancel]

end A100006

/-! ## A100006.P10301543697715186993

`∑{p}[n+1, #*val(n+1, #)]+2`
-/

namespace A100006.P10301543697715186993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), p * SequenceMachineLib.valuation (n + 1) p + 2

end

end A100006.P10301543697715186993

namespace A100006

/-- `∑{p}[n+1, #*val(n+1, #)]+2` -/
def P10301543697715186993.Spec : Prop :=
  ∀ n, (P10301543697715186993.a n : ℤ) = A100006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10301543697715186993.correct : P10301543697715186993.Spec := by
  intro n
  simp only [A100006, Nat.add_sub_cancel, A100006.P10301543697715186993.f1, A100006.P10301543697715186993.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100006

/-! ## A100006.P1128547639591596185

`∑{p}[n+1, #]+a(floor(n/∏{p}[n+1, #]))` with `a(0)=2`
-/

namespace A100006.P1128547639591596185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  ∑ p ∈ Nat.primeFactors (f1 n), p + a ⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)⌋.toNat

end

end A100006.P1128547639591596185

namespace A100006

/-- `∑{p}[n+1, #]+a(floor(n/∏{p}[n+1, #]))` -/
def P1128547639591596185.Spec : Prop :=
  ∀ n, (P1128547639591596185.a n : ℤ) = A100006 (n + 1)

end A100006

/-! ## A100006.P14134050352023362908

`∑{p}[n+1, #]+a((n+1)/∏{p}[n+1, #]-1)` with `a(0)=2`
-/

namespace A100006.P14134050352023362908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  ∑ p ∈ Nat.primeFactors (f1 n), p + a (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ) - 1)).toNat

end

end A100006.P14134050352023362908

namespace A100006

/-- `∑{p}[n+1, #]+a((n+1)/∏{p}[n+1, #]-1)` -/
def P14134050352023362908.Spec : Prop :=
  ∀ n, (P14134050352023362908.a n : ℤ) = A100006 (n + 1)

end A100006

/-! ## A100006.P194104756192984371

`2+Δ[A025281(n)]`
-/

namespace A100006.P194104756192984371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025281 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + (f1 (n + 1) - f1 n)

end

end A100006.P194104756192984371

namespace A100006

/-- `2+Δ[A025281(n)]` -/
def P194104756192984371.Spec : Prop :=
  ∀ n, P194104756192984371.a n = A100006 (n + 1)

end A100006

/-! ## A100006.P16466362564293204501

`A036288(1+n)+1`
-/

namespace A100006.P16466362564293204501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036288 (1 + n) + 1

end

end A100006.P16466362564293204501

namespace A100006

/-- `A036288(1+n)+1` -/
def P16466362564293204501.Spec : Prop :=
  ∀ n, P16466362564293204501.a n = A100006 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16466362564293204501.correct : P16466362564293204501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100006] [A100006.P16466362564293204501.a, A100006.P11597658631363148966.a] [A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A036288, A036288.P5869837535348566754.f1, A036288.P5869837535348566754.a]

end A100006

/-! ## A100006.P2781234724910198438

`A001414(Δ[2*∑[n]])`
-/

namespace A100006.P2781234724910198438
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100006.P2781234724910198438

namespace A100006

/-- `A001414(Δ[2*∑[n]])` -/
def P2781234724910198438.Spec : Prop :=
  ∀ n, P2781234724910198438.a n = A100006 (n + 1)

end A100006

/-! ## A100006.P1315649759271631507

`sqrt(A074373(n+1))+2`
-/

namespace A100006.P1315649759271631507
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A074373 (n + 1) : ℝ) + 2

end

end A100006.P1315649759271631507

namespace A100006

/-- `sqrt(A074373(n+1))+2` -/
def P1315649759271631507.Spec : Prop :=
  ∀ n, P1315649759271631507.a n = (A100006 (n + 1) : ℝ)

end A100006

/-! ## A100006.P8762712227159561515

`A075254(n+1)+1-n`
-/

namespace A100006.P8762712227159561515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075254 (n + 1) + (1 - (n : ℤ))

end

end A100006.P8762712227159561515

namespace A100006

/-- `A075254(n+1)+1-n` -/
def P8762712227159561515.Spec : Prop :=
  ∀ n, P8762712227159561515.a n = A100006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8762712227159561515.correct : P8762712227159561515.Spec := by
  intro n
  simp only [A100006, Nat.add_sub_cancel, A100006.P8762712227159561515.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A075254, A075254.P6422447875050144596.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100006

/-! ## A100006.P9911742532062380447

`3-A075255(n+1)+n`
-/

namespace A100006.P9911742532062380447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A075255 (n + 1) + (n : ℤ)

end

end A100006.P9911742532062380447

namespace A100006

/-- `3-A075255(n+1)+n` -/
def P9911742532062380447.Spec : Prop :=
  ∀ n, P9911742532062380447.a n = A100006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9911742532062380447.correct : P9911742532062380447.Spec := by
  intro n
  simp only [A100006, Nat.add_sub_cancel, A100006.P9911742532062380447.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A075255, A075255.P12137973761347593222.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100006

/-! ## A100006.P10573878619567640604

`a(n-1)-A090340(n)` with `a(0)=2`
-/

namespace A100006.P10573878619567640604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) - A090340 n

end

end A100006.P10573878619567640604

namespace A100006

/-- `a(n-1)-A090340(n)` -/
def P10573878619567640604.Spec : Prop :=
  ∀ n, P10573878619567640604.a n = A100006 (n + 1)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10573878619567640604.correct : P10573878619567640604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A100006, Nat.add_sub_cancel, A100006.P10573878619567640604.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A090340, A090340.P10386058790835216760.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A100006, Nat.add_sub_cancel, A100006.P10573878619567640604.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A090340, A090340.P10386058790835216760.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A100006

/-! ## A100006.P2889963541157943481

`A020725(A036288(n+1))`
-/

namespace A100006.P2889963541157943481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A036288 (n + 1)).toNat

end

end A100006.P2889963541157943481

namespace A100006

/-- `A020725(A036288(n+1))` -/
def P2889963541157943481.Spec : Prop :=
  ∀ n, P2889963541157943481.a n = A100006 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2889963541157943481.correct : P2889963541157943481.Spec := by
  sequence_tactic Tactics.offset_window_closers [A100006] [A100006.P2889963541157943481.a, A100006.P11597658631363148966.a] []

end A100006

/-! ## A100006.P17587938818333561151

`A275314(n+1)+A073093(n+1)`
-/

namespace A100006.P17587938818333561151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275314 (n + 1) + A073093 (n + 1)

end

end A100006.P17587938818333561151

namespace A100006

/-- `A275314(n+1)+A073093(n+1)` -/
def P17587938818333561151.Spec : Prop :=
  ∀ n, P17587938818333561151.a n = A100006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17587938818333561151.correct : P17587938818333561151.Spec := by
  intro n
  simp only [A100006, Nat.add_sub_cancel, A100006.P17587938818333561151.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A073093, A073093.P258081957281391684.a, A275314, A275314.P16603517016269577307.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100006

/-! ## A100006.P16071260092536200896

`A366840(n+1)+A366839(n+1)`
-/

namespace A100006.P16071260092536200896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366840 (n + 1) + A366839 (n + 1)

end

end A100006.P16071260092536200896

namespace A100006

/-- `A366840(n+1)+A366839(n+1)` -/
def P16071260092536200896.Spec : Prop :=
  ∀ n, P16071260092536200896.a n = A100006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16071260092536200896.correct : P16071260092536200896.Spec := by
  intro n
  simp only [A100006, Nat.add_sub_cancel, A100006.P16071260092536200896.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A366839, A366839.P8593895561095689137.a, A366840, A366840.P17137846369514752914.a, A001511, A001511.P17146462531039486101.a, A006519, A006519.P10435570611646570274.a, A171977, A171977.P14092944863121073856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100006

/-! ## A100006.P6908886472994289688

`A008472(n+1)+A280292(n+1)+2`
-/

namespace A100006.P6908886472994289688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (n + 1) + (A280292 (n + 1) + 2)

end

end A100006.P6908886472994289688

namespace A100006

/-- `A008472(n+1)+A280292(n+1)+2` -/
def P6908886472994289688.Spec : Prop :=
  ∀ n, P6908886472994289688.a n = A100006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6908886472994289688.correct : P6908886472994289688.Spec := by
  intro n
  simp only [A100006, Nat.add_sub_cancel, A100006.P6908886472994289688.a, A100006.P11597658631363148966.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A280292, A280292.P17147228295463227534.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100006

/-! ## A100006.P15095720199255603363

`A059975(2*(n+1))+A001222(2*(n+1))`
-/

namespace A100006.P15095720199255603363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059975 (2 * (n + 1)) + A001222 (2 * (n + 1))

end

end A100006.P15095720199255603363

namespace A100006

/-- `A059975(2*(n+1))+A001222(2*(n+1))` -/
def P15095720199255603363.Spec : Prop :=
  ∀ n, P15095720199255603363.a n = A100006 (n + 1)

end A100006

/-! ## A100006.P12162169179826278312

`A275314(2*(n+1))+A001222(n+1)`
-/

namespace A100006.P12162169179826278312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275314 (2 * (n + 1)) + A001222 (n + 1)

end

end A100006.P12162169179826278312

namespace A100006

/-- `A275314(2*(n+1))+A001222(n+1)` -/
def P12162169179826278312.Spec : Prop :=
  ∀ n, P12162169179826278312.a n = A100006 (n + 1)

end A100006

/-! ## A100006.P12115338820175382254

`A003963(n+1)-A380344(2*(n+1))`
-/

namespace A100006.P12115338820175382254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 1) - A380344 (2 * (n + 1))

end

end A100006.P12115338820175382254

namespace A100006

/-- `A003963(n+1)-A380344(2*(n+1))` -/
def P12115338820175382254.Spec : Prop :=
  ∀ n, P12115338820175382254.a n = A100006 (n + 1)

end A100006

/-! ## A100006.P8616254267939661199

`A380409(2*(n+1))-A003963(n+1)`
-/

namespace A100006.P8616254267939661199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380409 (2 * (n + 1)) - A003963 (n + 1)

end

end A100006.P8616254267939661199

namespace A100006

/-- `A380409(2*(n+1))-A003963(n+1)` -/
def P8616254267939661199.Spec : Prop :=
  ∀ n, P8616254267939661199.a n = A100006 (n + 1)

end A100006

/-! ## A100006.P10310367688751761322

`A056239(A064988(n+1))+2`
-/

namespace A100006.P10310367688751761322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A064988 (n + 1)).toNat + 2

end

end A100006.P10310367688751761322

namespace A100006

/-- `A056239(A064988(n+1))+2` -/
def P10310367688751761322.Spec : Prop :=
  ∀ n, P10310367688751761322.a n = A100006 (n + 1)

end A100006

/-!
# A100007: Number of unitary divisors of 2n-1 (d such that d divides 2n-1, GCD(d,(2n-1)/d)=1). Bisection of A034444.

The programs for A100007, the canonical program `A100007.P3347003901490045030` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100007 has offset 1).

The definition of A100007 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100007.P17343715693326975069

`2^A001221(2*n+1)`
-/

namespace A100007.P17343715693326975069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001221 (2 * n + 1) : ℤ)

end

end A100007.P17343715693326975069

namespace A100007

/-- `2^A001221(2*n+1)` -/
def P17343715693326975069.Spec : Prop :=
  ∀ n, P17343715693326975069.a n = (A100007 (n + 1) : ℚ)

end A100007

/-! ## A100007.P14372566891152224996

`A034444(2*n+1)`
-/

namespace A100007.P14372566891152224996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (2 * n + 1)

end

end A100007.P14372566891152224996

namespace A100007

/-- `A034444(2*n+1)` -/
def P14372566891152224996.Spec : Prop :=
  ∀ n, P14372566891152224996.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P3347003901490045030

`A068068(2*n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100007

/-- `A068068(2*n+1)` -/
def P3347003901490045030.Spec : Prop :=
  ∀ n, P3347003901490045030.a n = A100007 (n + 1)

theorem P3347003901490045030.correct : P3347003901490045030.Spec := by
  intro n
  simp only [A100007, Nat.add_sub_cancel]

end A100007

/-! ## A100007.P4255335366133317759

`∏{p}[Δ[n²], ceil(root(2, #))]`
-/

namespace A100007.P4255335366133317759
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ⌈(2 : ℝ) ^ (1 / (p : ℝ))⌉

end

end A100007.P4255335366133317759

namespace A100007

/-- `∏{p}[Δ[n²], ceil(root(2, #))]` -/
def P4255335366133317759.Spec : Prop :=
  ∀ n, P4255335366133317759.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P16893510262158612218

`∏{e}[1+2*n, ceil(root(2, #))]`
-/

namespace A100007.P16893510262158612218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(2 : ℝ) ^ (1 / (Nat.factorization (f1 n) p : ℝ))⌉

end

end A100007.P16893510262158612218

namespace A100007

/-- `∏{e}[1+2*n, ceil(root(2, #))]` -/
def P16893510262158612218.Spec : Prop :=
  ∀ n, P16893510262158612218.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P4173059067937469974

`2^∑{p}[2*n+1, #%2]`
-/

namespace A100007.P4173059067937469974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n), p % 2)

end

end A100007.P4173059067937469974

namespace A100007

/-- `2^∑{p}[2*n+1, #%2]` -/
def P4173059067937469974.Spec : Prop :=
  ∀ n, (P4173059067937469974.a n : ℤ) = A100007 (n + 1)

end A100007

/-! ## A100007.P7277971841584148927

`2^∑{p}[2*n+1, and(1, #)]`
-/

namespace A100007.P7277971841584148927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.land 1 p)

end

end A100007.P7277971841584148927

namespace A100007

/-- `2^∑{p}[2*n+1, and(1, #)]` -/
def P7277971841584148927.Spec : Prop :=
  ∀ n, (P7277971841584148927.a n : ℤ) = A100007 (n + 1)

end A100007

/-! ## A100007.P2285005347427619621

`2^∑{e}[∏{p}[2*n+1, #], #]`
-/

namespace A100007.P2285005347427619621
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A100007.P2285005347427619621

namespace A100007

/-- `2^∑{e}[∏{p}[2*n+1, #], #]` -/
def P2285005347427619621.Spec : Prop :=
  ∀ n, (P2285005347427619621.a n : ℤ) = A100007 (n + 1)

end A100007

/-! ## A100007.P8157215451559246641

`2^∑{p}[2*n+1, ceil(1/#)]`
-/

namespace A100007.P8157215451559246641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (p : ℚ)⌉ : ℤ)

end

end A100007.P8157215451559246641

namespace A100007

/-- `2^∑{p}[2*n+1, ceil(1/#)]` -/
def P8157215451559246641.Spec : Prop :=
  ∀ n, P8157215451559246641.a n = (A100007 (n + 1) : ℚ)

end A100007

/-! ## A100007.P6333417549903510125

`2^∑{e}[2*n+1, ceil(1/#)]`
-/

namespace A100007.P6333417549903510125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f1 n), ⌈1 / (Nat.factorization (f1 n) p : ℚ)⌉ : ℤ)

end

end A100007.P6333417549903510125

namespace A100007

/-- `2^∑{e}[2*n+1, ceil(1/#)]` -/
def P6333417549903510125.Spec : Prop :=
  ∀ n, P6333417549903510125.a n = (A100007 (n + 1) : ℚ)

end A100007

/-! ## A100007.P9420962702890405336

`floor(∏{e}[2*n+1, #/(n+1)+2])`
-/

namespace A100007.P9420962702890405336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℚ) / (n + 1 : ℚ) + 2)⌋

end

end A100007.P9420962702890405336

namespace A100007

/-- `floor(∏{e}[2*n+1, #/(n+1)+2])` -/
def P9420962702890405336.Spec : Prop :=
  ∀ n, P9420962702890405336.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P16420837176067772946

`ceil(∏{e}[2*n+1, 2-#/(n+1)])`
-/

namespace A100007.P16420837176067772946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ p ∈ Nat.primeFactors (f1 n), (2 - (Nat.factorization (f1 n) p : ℚ) / (n + 1 : ℚ))⌉

end

end A100007.P16420837176067772946

namespace A100007

/-- `ceil(∏{e}[2*n+1, 2-#/(n+1)])` -/
def P16420837176067772946.Spec : Prop :=
  ∀ n, P16420837176067772946.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P4563547512539246952

`round(∏{e}[2*n+1, 2-#/(n+1)])`
-/

namespace A100007.P4563547512539246952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), (2 - (Nat.factorization (f1 n) p : ℚ) / (n + 1 : ℚ)))

end

end A100007.P4563547512539246952

namespace A100007

/-- `round(∏{e}[2*n+1, 2-#/(n+1)])` -/
def P4563547512539246952.Spec : Prop :=
  ∀ n, P4563547512539246952.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P12765392283063129859

`A306652(Δ[n²])`
-/

namespace A100007.P12765392283063129859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306652 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100007.P12765392283063129859

namespace A100007

/-- `A306652(Δ[n²])` -/
def P12765392283063129859.Spec : Prop :=
  ∀ n, P12765392283063129859.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P13499020039859039840

`A317528(Δ[n²])`
-/

namespace A100007.P13499020039859039840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317528 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100007.P13499020039859039840

namespace A100007

/-- `A317528(Δ[n²])` -/
def P13499020039859039840.Spec : Prop :=
  ∀ n, P13499020039859039840.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P16712330334817885895

`2^A092523(n+1)`
-/

namespace A100007.P16712330334817885895
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A092523 (n + 1) : ℤ)

end

end A100007.P16712330334817885895

namespace A100007

/-- `2^A092523(n+1)` -/
def P16712330334817885895.Spec : Prop :=
  ∀ n, P16712330334817885895.a n = (A100007 (n + 1) : ℚ)

end A100007

/-! ## A100007.P10077659367453796340

`∑{d}[2*(n+1)-1, A008683(#)²]`
-/

namespace A100007.P10077659367453796340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A008683 d ^ 2

end

end A100007.P10077659367453796340

namespace A100007

/-- `∑{d}[2*(n+1)-1, A008683(#)²]` -/
def P10077659367453796340.Spec : Prop :=
  ∀ n, P10077659367453796340.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P15057607713513489853

`A000005(A099984(n+1))`
-/

namespace A100007.P15057607713513489853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A099984 (n + 1)).toNat

end

end A100007.P15057607713513489853

namespace A100007

/-- `A000005(A099984(n+1))` -/
def P15057607713513489853.Spec : Prop :=
  ∀ n, P15057607713513489853.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P10837371798616064572

`A061142(A074816(2*n+1))`
-/

namespace A100007.P10837371798616064572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (A074816 (2 * n + 1)).toNat

end

end A100007.P10837371798616064572

namespace A100007

/-- `A061142(A074816(2*n+1))` -/
def P10837371798616064572.Spec : Prop :=
  ∀ n, P10837371798616064572.a n = A100007 (n + 1)

end A100007

/-! ## A100007.P17497598593589577541

`A060594(Δ[n²])`
-/

namespace A100007.P17497598593589577541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060594 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100007.P17497598593589577541

namespace A100007

/-- `A060594(Δ[n²])` -/
def P17497598593589577541.Spec : Prop :=
  ∀ n, P17497598593589577541.a n = A100007 (n + 1)

end A100007

/-!
# A100008: Number of unitary divisors of 2n.

The programs for A100008, the canonical program `A100008.P11065605102889167328` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100008 has offset 1).

The definition of A100008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100008.P11065605102889167328

`2*A068068(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A100008

/-- `2*A068068(n+1)` -/
def P11065605102889167328.Spec : Prop :=
  ∀ n, P11065605102889167328.a n = A100008 (n + 1)

theorem P11065605102889167328.correct : P11065605102889167328.Spec := by
  intro n
  simp only [A100008, Nat.add_sub_cancel]

end A100008

/-! ## A100008.P10105216769735363457

`2^A001221(2*(n+1))`
-/

namespace A100008.P10105216769735363457
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A001221 (2 * (n + 1)) : ℤ)

end

end A100008.P10105216769735363457

namespace A100008

/-- `2^A001221(2*(n+1))` -/
def P10105216769735363457.Spec : Prop :=
  ∀ n, P10105216769735363457.a n = (A100008 (n + 1) : ℚ)

end A100008

/-! ## A100008.P17993459392799001474

`A000079(A099812(n+1))`
-/

namespace A100008.P17993459392799001474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A099812 (n + 1)).toNat

end

end A100008.P17993459392799001474

namespace A100008

/-- `A000079(A099812(n+1))` -/
def P17993459392799001474.Spec : Prop :=
  ∀ n, P17993459392799001474.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P16264910543011822497

`A000079(A001221(2*(n+1)))`
-/

namespace A100008.P16264910543011822497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A001221 (2 * (n + 1))).toNat

end

end A100008.P16264910543011822497

namespace A100008

/-- `A000079(A001221(2*(n+1)))` -/
def P16264910543011822497.Spec : Prop :=
  ∀ n, P16264910543011822497.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P435526339954390724

`∏{p}[2*(1+n), 2%#²]`
-/

namespace A100008.P435526339954390724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), 2 % p ^ 2

end

end A100008.P435526339954390724

namespace A100008

/-- `∏{p}[2*(1+n), 2%#²]` -/
def P435526339954390724.Spec : Prop :=
  ∀ n, (P435526339954390724.a n : ℤ) = A100008 (n + 1)

end A100008

/-! ## A100008.P2556540324043141329

`∏{p}[2*(n+1), ceil(root(2, #))]`
-/

namespace A100008.P2556540324043141329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(2 : ℝ) ^ (1 / (p : ℝ))⌉

end

end A100008.P2556540324043141329

namespace A100008

/-- `∏{p}[2*(n+1), ceil(root(2, #))]` -/
def P2556540324043141329.Spec : Prop :=
  ∀ n, P2556540324043141329.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P109984930649865798

`∏{e}[2*(n+1), ceil(root(2, #))]`
-/

namespace A100008.P109984930649865798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(2 : ℝ) ^ (1 / (Nat.factorization (f1 n) p : ℝ))⌉

end

end A100008.P109984930649865798

namespace A100008

/-- `∏{e}[2*(n+1), ceil(root(2, #))]` -/
def P109984930649865798.Spec : Prop :=
  ∀ n, P109984930649865798.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P9596161366296289891

`2*∏{p}[n+1, and(1, #)+1]`
-/

namespace A100008.P9596161366296289891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∏ p ∈ Nat.primeFactors (f1 n), (Nat.land 1 p + 1))

end

end A100008.P9596161366296289891

namespace A100008

/-- `2*∏{p}[n+1, and(1, #)+1]` -/
def P9596161366296289891.Spec : Prop :=
  ∀ n, (P9596161366296289891.a n : ℤ) = A100008 (n + 1)

end A100008

/-! ## A100008.P11694042034337954879

`2^(∑{p}[n+1, #%2]+1)`
-/

namespace A100008.P11694042034337954879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n), p % 2 + 1)

end

end A100008.P11694042034337954879

namespace A100008

/-- `2^(∑{p}[n+1, #%2]+1)` -/
def P11694042034337954879.Spec : Prop :=
  ∀ n, (P11694042034337954879.a n : ℤ) = A100008 (n + 1)

end A100008

/-! ## A100008.P6361384492645311914

`2^∑{e}[∏{p}[2*(n+1), #], #]`
-/

namespace A100008.P6361384492645311914
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)

end

end A100008.P6361384492645311914

namespace A100008

/-- `2^∑{e}[∏{p}[2*(n+1), #], #]` -/
def P6361384492645311914.Spec : Prop :=
  ∀ n, (P6361384492645311914.a n : ℤ) = A100008 (n + 1)

end A100008

/-! ## A100008.P13063231477777454986

`A346773(2*(n+1))`
-/

namespace A100008.P13063231477777454986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346773 (2 * (n + 1))

end

end A100008.P13063231477777454986

namespace A100008

/-- `A346773(2*(n+1))` -/
def P13063231477777454986.Spec : Prop :=
  ∀ n, P13063231477777454986.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P8024798492314363509

`2^A099812(n+1)`
-/

namespace A100008.P8024798492314363509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A099812 (n + 1) : ℤ)

end

end A100008.P8024798492314363509

namespace A100008

/-- `2^A099812(n+1)` -/
def P8024798492314363509.Spec : Prop :=
  ∀ n, P8024798492314363509.a n = (A100008 (n + 1) : ℚ)

end A100008

/-! ## A100008.P15606321284903902742

`A054844(∏{p}[n+1, #])`
-/

namespace A100008.P15606321284903902742
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054844 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A100008.P15606321284903902742

namespace A100008

/-- `A054844(∏{p}[n+1, #])` -/
def P15606321284903902742.Spec : Prop :=
  ∀ n, P15606321284903902742.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P16666594655282174073

`2*A206824(2*(n+1))`
-/

namespace A100008.P16666594655282174073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A206824 (2 * (n + 1))

end

end A100008.P16666594655282174073

namespace A100008

/-- `2*A206824(2*(n+1))` -/
def P16666594655282174073.Spec : Prop :=
  ∀ n, P16666594655282174073.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P3865474535764879133

`2^(A005087(n+1)+1)`
-/

namespace A100008.P3865474535764879133
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A005087 (n + 1) + 1 : ℤ)

end

end A100008.P3865474535764879133

namespace A100008

/-- `2^(A005087(n+1)+1)` -/
def P3865474535764879133.Spec : Prop :=
  ∀ n, P3865474535764879133.a n = (A100008 (n + 1) : ℚ)

end A100008

/-! ## A100008.P12293913000726220811

`A000005(∏{p}[2*(n+1), #])`
-/

namespace A100008.P12293913000726220811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A100008.P12293913000726220811

namespace A100008

/-- `A000005(∏{p}[2*(n+1), #])` -/
def P12293913000726220811.Spec : Prop :=
  ∀ n, P12293913000726220811.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P1075247262495851331

`∑{d}[2*(n+1), A008683(#)²]`
-/

namespace A100008.P1075247262495851331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d ^ 2

end

end A100008.P1075247262495851331

namespace A100008

/-- `∑{d}[2*(n+1), A008683(#)²]` -/
def P1075247262495851331.Spec : Prop :=
  ∀ n, P1075247262495851331.a n = A100008 (n + 1)

end A100008

/-! ## A100008.P11999115919025351000

`root(2, 1/A001221(2*n+2))`
-/

namespace A100008.P11999115919025351000
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (1 / (1 / (A001221 (2 * n + 2) : ℚ) : ℝ))

end

end A100008.P11999115919025351000

namespace A100008

/-- `root(2, 1/A001221(2*n+2))` -/
def P11999115919025351000.Spec : Prop :=
  ∀ n, P11999115919025351000.a n = (A100008 (n + 1) : ℝ)

end A100008

/-! ## A100008.P3963964464783186357

`4^(A001221(n+2+n)/2)`
-/

namespace A100008.P3963964464783186357
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (4 : ℝ) ^ ((A001221 (n + 2 + n) : ℚ) / 2 : ℝ)

end

end A100008.P3963964464783186357

namespace A100008

/-- `4^(A001221(n+2+n)/2)` -/
def P3963964464783186357.Spec : Prop :=
  ∀ n, P3963964464783186357.a n = (A100008 (n + 1) : ℝ)

end A100008

/-! ## A100008.P4937273206174067424

`2*∏{p}[n+1, A020639(#-1)]`
-/

namespace A100008.P4937273206174067424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∏ p ∈ Nat.primeFactors (f1 n), A020639 (p - 1))

end

end A100008.P4937273206174067424

namespace A100008

/-- `2*∏{p}[n+1, A020639(#-1)]` -/
def P4937273206174067424.Spec : Prop :=
  ∀ n, P4937273206174067424.a n = A100008 (n + 1)

end A100008

/-!
# A100009: a(1) = 2; for n >= 2, a(n) = f(a(n-1)) where f(n) = n*(n+1)*(n+2)*(n+3)/24.

The programs for A100009, there is no canonical definition to state claims against.
-/

/-! ## A100009.P3370367124970721602

`C(3+a(n-1), 4)` with `a(0)=2`
-/

namespace A100009.P3370367124970721602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.choose (3 + a (n - 1)) 4

end

end A100009.P3370367124970721602

/-!
# A100016: a(0) = 1; a(n+1) = a(n) * (next prime larger than a(n)).

The programs for A100016, there is no canonical definition to state claims against.
-/

/-! ## A100016.P13484627947195041691

`floor(ratio[A082993(n+1)])`
-/

namespace A100016.P13484627947195041691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082993 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A100016.P13484627947195041691

/-! ## A100016.P10968188704665196880

`floor(A082993(n+2)/A082993(n+1))`
-/

namespace A100016.P10968188704665196880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A082993 (n + 2) : ℚ) / (A082993 (n + 1) : ℚ)⌋

end

end A100016.P10968188704665196880

/-!
# A100019: a(n) = n^4 + n^3 + n^2.

The programs for A100019, the canonical program `A100019.P10475415265072854522` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100019 has offset 0).

The definition of A100019 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^4+n^3+n²` (program `A100019.P10475415265072854522`, by `A100019.P10475415265072854522.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100019.P10475415265072854522

`n^4+n^3+n²`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100019

/-- `n^4+n^3+n²` -/
def P10475415265072854522.Spec : Prop :=
  ∀ n, (P10475415265072854522.a n : ℤ) = A100019 n

theorem P10475415265072854522.correct : P10475415265072854522.Spec := by
  intro n
  simp only [A100019]

end A100019

/-! ## A100019.P3752556658097303194

`ogf((3x+13x^2+7x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A100019.P3752556658097303194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 13, 7, 1] [1, -5, 10, -10, 5, -1] n

end

end A100019.P3752556658097303194

namespace A100019

/-- `ogf((3x+13x^2+7x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P3752556658097303194.Spec : Prop :=
  ∀ n, P3752556658097303194.a n = A100019 n

/-- Found by the tactic `generating_function`. -/
theorem P3752556658097303194.correct : P3752556658097303194.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100019, Nat.add_sub_cancel, A100019.P3752556658097303194.a, A100019.P10475415265072854522.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100019

/-! ## A100019.P7560996698587869356

`∑{#}[2, n^(#+2)]`
-/

namespace A100019.P7560996698587869356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n ^ (k + 2)

end

end A100019.P7560996698587869356

namespace A100019

/-- `∑{#}[2, n^(#+2)]` -/
def P7560996698587869356.Spec : Prop :=
  ∀ n, (P7560996698587869356.a n : ℤ) = A100019 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7560996698587869356.correct : P7560996698587869356.Spec := by
  sequence_tactic Tactics.keepers_merged [A100019] [A100019.P7560996698587869356.f1, A100019.P7560996698587869356.a, A100019.P10475415265072854522.a] []

end A100019

/-! ## A100019.P15128792434845628678

`n*floor(n/Δ[atan(n)])`
-/

namespace A100019.P15128792434845628678
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌊(n : ℝ) / (f1 (n + 1) - f1 n)⌋

end

end A100019.P15128792434845628678

namespace A100019

/-- `n*floor(n/Δ[atan(n)])` -/
def P15128792434845628678.Spec : Prop :=
  ∀ n, P15128792434845628678.a n = A100019 n

end A100019

/-! ## A100019.P10332523185278878264

`n²*∑{#}[2, n^#]`
-/

namespace A100019.P10332523185278878264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (∑ k ∈ Finset.range (f1 n + 1), n ^ k)

end

end A100019.P10332523185278878264

namespace A100019

/-- `n²*∑{#}[2, n^#]` -/
def P10332523185278878264.Spec : Prop :=
  ∀ n, (P10332523185278878264.a n : ℤ) = A100019 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10332523185278878264.correct : P10332523185278878264.Spec := by
  sequence_tactic Tactics.keepers_merged [A100019] [A100019.P10332523185278878264.f1, A100019.P10332523185278878264.a, A100019.P10475415265072854522.a] []

end A100019

/-! ## A100019.P13461451038694593459

`lcm(∑[2*n]+1, n²)`
-/

namespace A100019.P13461451038694593459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (∑ j ∈ Finset.range (n + 1), f1 j + 1) (n ^ 2)

end

end A100019.P13461451038694593459

namespace A100019

/-- `lcm(∑[2*n]+1, n²)` -/
def P13461451038694593459.Spec : Prop :=
  ∀ n, (P13461451038694593459.a n : ℤ) = A100019 n

end A100019

/-! ## A100019.P10656033156756064035

`or(1, n²+n)*n²`
-/

namespace A100019.P10656033156756064035
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (n ^ 2 + n) * n ^ 2

end

end A100019.P10656033156756064035

namespace A100019

/-- `or(1, n²+n)*n²` -/
def P10656033156756064035.Spec : Prop :=
  ∀ n, (P10656033156756064035.a n : ℤ) = A100019 n

end A100019

/-! ## A100019.P8503695647708992642

`lcm(n, n²+n+1)*n`
-/

namespace A100019.P8503695647708992642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (n ^ 2 + n + 1) * n

end

end A100019.P8503695647708992642

namespace A100019

/-- `lcm(n, n²+n+1)*n` -/
def P8503695647708992642.Spec : Prop :=
  ∀ n, (P8503695647708992642.a n : ℤ) = A100019 n

end A100019

/-! ## A100019.P1280503322828414997

`(1-∑[a(n-1)-2])*n²` with `a(0)=0`
-/

namespace A100019.P1280503322828414997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ∑ j ∈ Finset.range (n + 1), f1 j) * (n ^ 2 : ℤ)

end

end A100019.P1280503322828414997

namespace A100019

/-- `(1-∑[a(n-1)-2])*n²` -/
def P1280503322828414997.Spec : Prop :=
  ∀ n, P1280503322828414997.a n = A100019 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1280503322828414997.correct : P1280503322828414997.Spec := by
  sequence_tactic Tactics.keepers_merged [A100019] [A100019.P1280503322828414997.f1, A100019.P1280503322828414997.a, A100019.P10475415265072854522.a] []

end A100019

/-! ## A100019.P9081467999287462837

`n*A027444(n)`
-/

namespace A100019.P9081467999287462837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A027444 n

end

end A100019.P9081467999287462837

namespace A100019

/-- `n*A027444(n)` -/
def P9081467999287462837.Spec : Prop :=
  ∀ n, P9081467999287462837.a n = A100019 n

/-- Found by the tactic `unfold_references`. -/
theorem P9081467999287462837.correct : P9081467999287462837.Spec := by
  intro n
  simp only [A100019, Nat.add_sub_cancel, A100019.P9081467999287462837.a, A100019.P10475415265072854522.a, A027444, A027444.P13486811862535796769.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100019

/-! ## A100019.P4526639732018523653

`n*(A053698(n)-1)`
-/

namespace A100019.P4526639732018523653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A053698 n - 1)

end

end A100019.P4526639732018523653

namespace A100019

/-- `n*(A053698(n)-1)` -/
def P4526639732018523653.Spec : Prop :=
  ∀ n, P4526639732018523653.a n = A100019 n

/-- Found by the tactic `unfold_references`. -/
theorem P4526639732018523653.correct : P4526639732018523653.Spec := by
  intro n
  simp only [A100019, Nat.add_sub_cancel, A100019.P4526639732018523653.a, A100019.P10475415265072854522.a, A053698, A053698.P17380684271159484773.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100019

/-! ## A100019.P17769470902726176381

`n*(A011379(n)+n)`
-/

namespace A100019.P17769470902726176381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A011379 n + (n : ℤ))

end

end A100019.P17769470902726176381

namespace A100019

/-- `n*(A011379(n)+n)` -/
def P17769470902726176381.Spec : Prop :=
  ∀ n, P17769470902726176381.a n = A100019 n

/-- Found by the tactic `unfold_references`. -/
theorem P17769470902726176381.correct : P17769470902726176381.Spec := by
  intro n
  simp only [A100019, Nat.add_sub_cancel, A100019.P17769470902726176381.a, A100019.P10475415265072854522.a, A011379, A011379.P13170028565952122956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100019

/-! ## A100019.P5120606528858213670

`n²*∑[A004277(n)]`
-/

namespace A100019.P5120606528858213670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100019.P5120606528858213670

namespace A100019

/-- `n²*∑[A004277(n)]` -/
def P5120606528858213670.Spec : Prop :=
  ∀ n, P5120606528858213670.a n = A100019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5120606528858213670.correct : P5120606528858213670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100019] [A100019.P5120606528858213670.f1, A100019.P5120606528858213670.a, A100019.P10475415265072854522.a] [A004277, A004277.P16884561295845951342.a]

end A100019

/-! ## A100019.P17110234482973036834

`A002061(n+1)*n²`
-/

namespace A100019.P17110234482973036834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (n + 1) * (n ^ 2 : ℤ)

end

end A100019.P17110234482973036834

namespace A100019

/-- `A002061(n+1)*n²` -/
def P17110234482973036834.Spec : Prop :=
  ∀ n, P17110234482973036834.a n = A100019 n

/-- Found by the tactic `unfold_references`. -/
theorem P17110234482973036834.correct : P17110234482973036834.Spec := by
  intro n
  simp only [A100019, Nat.add_sub_cancel, A100019.P17110234482973036834.a, A100019.P10475415265072854522.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100019

/-! ## A100019.P15789559148591171469

`n*(A188947(n+1)-2)`
-/

namespace A100019.P15789559148591171469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A188947 (n + 1) - 2)

end

end A100019.P15789559148591171469

namespace A100019

/-- `n*(A188947(n+1)-2)` -/
def P15789559148591171469.Spec : Prop :=
  ∀ n, P15789559148591171469.a n = A100019 n

/-- Found by the tactic `unfold_references`. -/
theorem P15789559148591171469.correct : P15789559148591171469.Spec := by
  intro n
  simp only [A100019, Nat.add_sub_cancel, A100019.P15789559148591171469.a, A100019.P10475415265072854522.a, A188947, A188947.P13044450238604799921.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100019

/-! ## A100019.P16171012292208334071

`n*(A100705(n)-(n+1))`
-/

namespace A100019.P16171012292208334071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A100705 n - (n + 1 : ℤ))

end

end A100019.P16171012292208334071

namespace A100019

/-- `n*(A100705(n)-(n+1))` -/
def P16171012292208334071.Spec : Prop :=
  ∀ n, P16171012292208334071.a n = A100019 n

/-- Found by the tactic `unfold_references`. -/
theorem P16171012292208334071.correct : P16171012292208334071.Spec := by
  intro n
  simp only [A100019, Nat.add_sub_cancel, A100019.P16171012292208334071.a, A100019.P10475415265072854522.a, A100705, A100705.P6779774238995480043.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100019

/-! ## A100019.P4086802163085487055

`A069779(n)%A165563(n)`
-/

namespace A100019.P4086802163085487055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069779 n) (A165563 n)

end

end A100019.P4086802163085487055

namespace A100019

/-- `A069779(n)%A165563(n)` -/
def P4086802163085487055.Spec : Prop :=
  ∀ n, P4086802163085487055.a n = A100019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4086802163085487055.correct : P4086802163085487055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100019] [A100019.P4086802163085487055.a, A100019.P10475415265072854522.a] [A069779, A069779.P16547002669838579975.a, A165563, A165563.P4429587067576573213.a]

end A100019

/-! ## A100019.P11541864165979469628

`A000290(n)*A002061(n+1)`
-/

namespace A100019.P11541864165979469628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n * A002061 (n + 1)

end

end A100019.P11541864165979469628

namespace A100019

/-- `A000290(n)*A002061(n+1)` -/
def P11541864165979469628.Spec : Prop :=
  ∀ n, P11541864165979469628.a n = A100019 n

/-- Found by the tactic `unfold_references`. -/
theorem P11541864165979469628.correct : P11541864165979469628.Spec := by
  intro n
  simp only [A100019, Nat.add_sub_cancel, A100019.P11541864165979469628.a, A100019.P10475415265072854522.a, A000290, A000290.P12206242496348924484.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100019

/-! ## A100019.P9031375587585739761

`A060883(n)%A128091(n+1)`
-/

namespace A100019.P9031375587585739761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060883 n) (A128091 (n + 1))

end

end A100019.P9031375587585739761

namespace A100019

/-- `A060883(n)%A128091(n+1)` -/
def P9031375587585739761.Spec : Prop :=
  ∀ n, P9031375587585739761.a n = A100019 n

end A100019

/-! ## A100019.P9066528869233996823

`A022522(n)%A237516(n+1)`
-/

namespace A100019.P9066528869233996823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022522 n) (A237516 (n + 1))

end

end A100019.P9066528869233996823

namespace A100019

/-- `A022522(n)%A237516(n+1)` -/
def P9066528869233996823.Spec : Prop :=
  ∀ n, P9066528869233996823.a n = A100019 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9066528869233996823.correct : P9066528869233996823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100019] [A100019.P9066528869233996823.a, A100019.P10475415265072854522.a] [A022522, A022522.P16854360949907572851.a, A237516, A237516.P16074374390928351392.a]

end A100019

/-!
# A100020: a(n) = smallest prime p such that x^2-n has roots in the p-adic integers.

The programs for A100020, there is no canonical definition to state claims against.
-/

/-! ## A100020.P17068792819191604625

`A306220(A037449(37*(n+1)))`
-/

namespace A100020.P17068792819191604625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306220 (A037449 (37 * (n + 1))).toNat

end

end A100020.P17068792819191604625

/-!
# A100021: a(n) = 3*prime(n) - prime(n+1) - 3.

The programs for A100021, the canonical program `A100021.P10486759654254201555` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100021 has offset 1).

The definition of A100021 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*A000040(n+1)-A000040(n+2)-3` (program `A100021.P10486759654254201555`, by `A100021.P10486759654254201555.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100021.P10840842949691680391

`A098764(n+1)-3`
-/

namespace A100021.P10840842949691680391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098764 (n + 1) - 3

end

end A100021.P10840842949691680391

namespace A100021

/-- `A098764(n+1)-3` -/
def P10840842949691680391.Spec : Prop :=
  ∀ n, P10840842949691680391.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10840842949691680391.correct : P10840842949691680391.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P10840842949691680391.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A098764, A098764.P1450263935949736531.a, A062234, A062234.P8592873382335253705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P10486759654254201555

`3*A000040(n+1)-A000040(n+2)-3`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100021

/-- `3*A000040(n+1)-A000040(n+2)-3` -/
def P10486759654254201555.Spec : Prop :=
  ∀ n, P10486759654254201555.a n = A100021 (n + 1)

theorem P10486759654254201555.correct : P10486759654254201555.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel]

end A100021

/-! ## A100021.P17337605711733601632

`A086801(n+1)+A062234(n+1)`
-/

namespace A100021.P17337605711733601632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1) + A062234 (n + 1)

end

end A100021.P17337605711733601632

namespace A100021

/-- `A086801(n+1)+A062234(n+1)` -/
def P17337605711733601632.Spec : Prop :=
  ∀ n, P17337605711733601632.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17337605711733601632.correct : P17337605711733601632.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P17337605711733601632.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A062234, A062234.P8592873382335253705.a, A086801, A086801.P17699144881820784956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P9286775979399692491

`A154115(n+1)+A107471(n+1)`
-/

namespace A100021.P9286775979399692491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154115 (n + 1) + A107471 (n + 1)

end

end A100021.P9286775979399692491

namespace A100021

/-- `A154115(n+1)+A107471(n+1)` -/
def P9286775979399692491.Spec : Prop :=
  ∀ n, P9286775979399692491.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9286775979399692491.correct : P9286775979399692491.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P9286775979399692491.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A107471, A107471.P13513587101651290245.a, A154115, A154115.P220062109648616098.a, A086801, A086801.P17699144881820784956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P2161410110485905999

`A131426(n+1)-A001223(n+1)`
-/

namespace A100021.P2161410110485905999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131426 (n + 1) - A001223 (n + 1)

end

end A100021.P2161410110485905999

namespace A100021

/-- `A131426(n+1)-A001223(n+1)` -/
def P2161410110485905999.Spec : Prop :=
  ∀ n, P2161410110485905999.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2161410110485905999.correct : P2161410110485905999.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P2161410110485905999.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A131426, A131426.P1992533446428371945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P8922450470485924474

`A140777(n+1)-A046933(n+1)`
-/

namespace A100021.P8922450470485924474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140777 (n + 1) - A046933 (n + 1)

end

end A100021.P8922450470485924474

namespace A100021

/-- `A140777(n+1)-A046933(n+1)` -/
def P8922450470485924474.Spec : Prop :=
  ∀ n, P8922450470485924474.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8922450470485924474.correct : P8922450470485924474.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P8922450470485924474.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A046933, A046933.P9479947770746769512.a, A140777, A140777.P12433789027448162273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P11714615683651262685

`A001748(n+1)-A298252(n+1)`
-/

namespace A100021.P11714615683651262685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) - A298252 (n + 1)

end

end A100021.P11714615683651262685

namespace A100021

/-- `A001748(n+1)-A298252(n+1)` -/
def P11714615683651262685.Spec : Prop :=
  ∀ n, P11714615683651262685.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11714615683651262685.correct : P11714615683651262685.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P11714615683651262685.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A298252, A298252.P859259455876682479.a, A113935, A113935.P8490065931569907193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P17225790016379449768

`A001748(n+1)-(A048974(n+1)+1)`
-/

namespace A100021.P17225790016379449768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) - (A048974 (n + 1) + 1)

end

end A100021.P17225790016379449768

namespace A100021

/-- `A001748(n+1)-(A048974(n+1)+1)` -/
def P17225790016379449768.Spec : Prop :=
  ∀ n, P17225790016379449768.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17225790016379449768.correct : P17225790016379449768.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P17225790016379449768.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A048974, A048974.P12620924037349992420.a, A065091, A065091.P6971844946592549357.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P14732892514315526686

`A040976(n+1)+A062234(n+1)-1`
-/

namespace A100021.P14732892514315526686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) + (A062234 (n + 1) - 1)

end

end A100021.P14732892514315526686

namespace A100021

/-- `A040976(n+1)+A062234(n+1)-1` -/
def P14732892514315526686.Spec : Prop :=
  ∀ n, P14732892514315526686.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14732892514315526686.correct : P14732892514315526686.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P14732892514315526686.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, A062234, A062234.P8592873382335253705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P1757245882434964331

`A006093(n+1)+A062234(n+1)-2`
-/

namespace A100021.P1757245882434964331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (A062234 (n + 1) - 2)

end

end A100021.P1757245882434964331

namespace A100021

/-- `A006093(n+1)+A062234(n+1)-2` -/
def P1757245882434964331.Spec : Prop :=
  ∀ n, P1757245882434964331.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1757245882434964331.correct : P1757245882434964331.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P1757245882434964331.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A062234, A062234.P8592873382335253705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P11672930055359966077

`2*A040976(n+1)-A046933(n+1)`
-/

namespace A100021.P11672930055359966077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A040976 (n + 1) - A046933 (n + 1)

end

end A100021.P11672930055359966077

namespace A100021

/-- `2*A040976(n+1)-A046933(n+1)` -/
def P11672930055359966077.Spec : Prop :=
  ∀ n, P11672930055359966077.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11672930055359966077.correct : P11672930055359966077.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P11672930055359966077.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, A046933, A046933.P9479947770746769512.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P11598903465161972448

`A001748(n+1)-2*A098090(n+1)`
-/

namespace A100021.P11598903465161972448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) - 2 * A098090 (n + 1)

end

end A100021.P11598903465161972448

namespace A100021

/-- `A001748(n+1)-2*A098090(n+1)` -/
def P11598903465161972448.Spec : Prop :=
  ∀ n, P11598903465161972448.a n = A100021 (n + 1)

end A100021

/-! ## A100021.P11963316943185793524

`A001749(n+1)%A001043(n+1)-3`
-/

namespace A100021.P11963316943185793524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001749 (n + 1)) (A001043 (n + 1)) - 3

end

end A100021.P11963316943185793524

namespace A100021

/-- `A001749(n+1)%A001043(n+1)-3` -/
def P11963316943185793524.Spec : Prop :=
  ∀ n, P11963316943185793524.a n = A100021 (n + 1)

end A100021

/-! ## A100021.P12953551713890048849

`A006093(n+1)+A040976(n+1)-A001223(n+1)`
-/

namespace A100021.P12953551713890048849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (A040976 (n + 1) - A001223 (n + 1))

end

end A100021.P12953551713890048849

namespace A100021

/-- `A006093(n+1)+A040976(n+1)-A001223(n+1)` -/
def P12953551713890048849.Spec : Prop :=
  ∀ n, P12953551713890048849.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12953551713890048849.correct : P12953551713890048849.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P12953551713890048849.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A006093, A006093.P2906174024863549003.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P12545525195244497936

`A000040(n+1)+A086801(n+1)-A001223(n+1)`
-/

namespace A100021.P12545525195244497936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A086801 (n + 1) - A001223 (n + 1))

end

end A100021.P12545525195244497936

namespace A100021

/-- `A000040(n+1)+A086801(n+1)-A001223(n+1)` -/
def P12545525195244497936.Spec : Prop :=
  ∀ n, P12545525195244497936.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12545525195244497936.correct : P12545525195244497936.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P12545525195244497936.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001223, A001223.P5034056745985311719.a, A086801, A086801.P17699144881820784956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P16689178580576929190

`A001748(n+1)+A086801(n+1)-A001043(n+1)`
-/

namespace A100021.P16689178580576929190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (n + 1) + (A086801 (n + 1) - A001043 (n + 1))

end

end A100021.P16689178580576929190

namespace A100021

/-- `A001748(n+1)+A086801(n+1)-A001043(n+1)` -/
def P16689178580576929190.Spec : Prop :=
  ∀ n, P16689178580576929190.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16689178580576929190.correct : P16689178580576929190.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P16689178580576929190.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001043, A001043.P18269783162673735460.a, A001748, A001748.P16019639290970068825.a, A086801, A086801.P17699144881820784956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P7018228630332288181

`A037168(n+1)-Δ[A014688(n+1)]`
-/

namespace A100021.P7018228630332288181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014688 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037168 (n + 1) - (f1 (n + 1) - f1 n)

end

end A100021.P7018228630332288181

namespace A100021

/-- `A037168(n+1)-Δ[A014688(n+1)]` -/
def P7018228630332288181.Spec : Prop :=
  ∀ n, P7018228630332288181.a n = A100021 (n + 1)

end A100021

/-! ## A100021.P1688431808670355790

`A131426(n+1)-Δ[A000040(n+1)]`
-/

namespace A100021.P1688431808670355790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131426 (n + 1) - (f1 (n + 1) - f1 n)

end

end A100021.P1688431808670355790

namespace A100021

/-- `A131426(n+1)-Δ[A000040(n+1)]` -/
def P1688431808670355790.Spec : Prop :=
  ∀ n, P1688431808670355790.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1688431808670355790.correct : P1688431808670355790.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P1688431808670355790.f1, A100021.P1688431808670355790.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A131426, A131426.P1992533446428371945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P4613076971930809287

`A131426(n+1)-Δ[A006093(n+1)]`
-/

namespace A100021.P4613076971930809287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131426 (n + 1) - (f1 (n + 1) - f1 n)

end

end A100021.P4613076971930809287

namespace A100021

/-- `A131426(n+1)-Δ[A006093(n+1)]` -/
def P4613076971930809287.Spec : Prop :=
  ∀ n, P4613076971930809287.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4613076971930809287.correct : P4613076971930809287.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P4613076971930809287.f1, A100021.P4613076971930809287.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A131426, A131426.P1992533446428371945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-! ## A100021.P8136100487133308654

`A131426(n+1)-Δ[A008864(n+1)]`
-/

namespace A100021.P8136100487133308654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131426 (n + 1) - (f1 (n + 1) - f1 n)

end

end A100021.P8136100487133308654

namespace A100021

/-- `A131426(n+1)-Δ[A008864(n+1)]` -/
def P8136100487133308654.Spec : Prop :=
  ∀ n, P8136100487133308654.a n = A100021 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8136100487133308654.correct : P8136100487133308654.Spec := by
  intro n
  simp only [A100021, Nat.add_sub_cancel, A100021.P8136100487133308654.f1, A100021.P8136100487133308654.a, A100021.P10486759654254201555.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A131426, A131426.P1992533446428371945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100021

/-!
# A100022: Number of digits in A090162(n).

The programs for A100022, there is no canonical definition to state claims against.
-/

/-! ## A100022.P17203941667588727501

`∑[A004526(2^n+7^n-1)+(-1)^∑{e}[n+1, #]]`
-/

namespace A100022.P17203941667588727501
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 ((2 ^ n : ℤ) + ((7 ^ n : ℤ) - 1)).toNat + (-1) ^ (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100022.P17203941667588727501

/-!
# A100023: Molien series for complete weight enumerators of Hermitian self-dual codes over the Galois ring GR(4,2) that contain the all-ones vector.

The programs for A100023, there is no canonical definition to state claims against.
-/

/-! ## A100023.P17304033524445855968

`A345163(n)+A057165(A321283(2*n))`
-/

namespace A100023.P17304033524445855968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345163 n + A057165 (A321283 (2 * n)).toNat

end

end A100023.P17304033524445855968

/-!
# A100024: Molien series for complete weight enumerators of trace-additive Hermitian self-dual codes over the Galois ring GR(4,2).

The programs for A100024, there is no canonical definition to state claims against.
-/

/-! ## A100024.P1883467892692334825

`A054503(A002281(n))+A054493(n)`
-/

namespace A100024.P1883467892692334825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054503 (A002281 n).toNat + A054493 n

end

end A100024.P1883467892692334825

/-!
# A100025: Molien series for complete weight enumerators of trace-additive Hermitian self-dual codes over the Galois ring GR(4,2) that contain the all-ones vector.

The programs for A100025, there is no canonical definition to state claims against.
-/

/-! ## A100025.P114883722888629925

`A100949(A149719(n+2)+1)`
-/

namespace A100025.P114883722888629925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100949 (A149719 (n + 2) + 1).toNat

end

end A100025.P114883722888629925

/-!
# A100027: Smallest (2n+1)-digit palindromic prime of the form 10...0M0...01 (thus M is a palindrome with <= 2n-1 digits).

The programs for A100027, there is no canonical definition to state claims against.
-/

/-! ## A100027.P4243391671357042922

`A028989(2+n)`
-/

namespace A100027.P4243391671357042922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028989 (2 + n)

end

end A100027.P4243391671357042922

/-! ## A100027.P15912299450790076851

`record[A056732(3+n)]`
-/

namespace A100027.P15912299450790076851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056732 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100027.P15912299450790076851

/-! ## A100027.P12322678365712335892

`A056732(2*n+3)`
-/

namespace A100027.P12322678365712335892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056732 (2 * n + 3)

end

end A100027.P12322678365712335892

/-! ## A100027.P16978617975693292616

`A078790(A008574(n)+3)`
-/

namespace A100027.P16978617975693292616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078790 (A008574 n + 3).toNat

end

end A100027.P16978617975693292616

/-! ## A100027.P9558628211386450140

`A115941(2*n+3)`
-/

namespace A100027.P9558628211386450140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115941 (2 * n + 3)

end

end A100027.P9558628211386450140

/-!
# A100028: Values of n for which the decimal number 10...030...01 is an n-digit prime.

The programs for A100028, there is no canonical definition to state claims against.
-/

/-! ## A100028.P17060741771259014764

`2*A171376(n+2)+1`
-/

namespace A100028.P17060741771259014764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A171376 (n + 2) + 1

end

end A100028.P17060741771259014764

/-!
# A100029: Bisection of A008472.

The programs for A100029, the canonical program `A100029.P3344876230183862405` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100029 has offset 1).

The definition of A100029 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100029.P3344876230183862405

`∑{p}[Δ[n²], #]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100029

/-- `∑{p}[Δ[n²], #]` -/
def P3344876230183862405.Spec : Prop :=
  ∀ n, (P3344876230183862405.a n : ℤ) = A100029 (n + 1)

theorem P3344876230183862405.correct : P3344876230183862405.Spec := by
  intro n
  simp only [A100029, Nat.add_sub_cancel]

end A100029

/-! ## A100029.P11317462504655438076

`∑{p}[4*n+2, #]-2`
-/

namespace A100029.P11317462504655438076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) - 2

end

end A100029.P11317462504655438076

namespace A100029

/-- `∑{p}[4*n+2, #]-2` -/
def P11317462504655438076.Spec : Prop :=
  ∀ n, P11317462504655438076.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P10389082825412342086

`and(∑{p}[2*n+1, #], -1)`
-/

namespace A100029.P10389082825412342086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) (-1)

end

end A100029.P10389082825412342086

namespace A100029

/-- `and(∑{p}[2*n+1, #], -1)` -/
def P10389082825412342086.Spec : Prop :=
  ∀ n, P10389082825412342086.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P5054339925426930734

`or(char[1], ∑{p}[2*n+1, #])`
-/

namespace A100029.P5054339925426930734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (if ∃ j, f1 j = n then 1 else 0) (∑ p ∈ Nat.primeFactors (f2 n), p)

end

end A100029.P5054339925426930734

namespace A100029

/-- `or(char[1], ∑{p}[2*n+1, #])` -/
def P5054339925426930734.Spec : Prop :=
  ∀ n, (P5054339925426930734.a n : ℤ) = A100029 (n + 1)

end A100029

/-! ## A100029.P8462146271876998048

`2*∑{p}[2*n+1, #/2]`
-/

namespace A100029.P8462146271876998048
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (∑ p ∈ Nat.primeFactors (f1 n), (p : ℚ) / 2)

end

end A100029.P8462146271876998048

namespace A100029

/-- `2*∑{p}[2*n+1, #/2]` -/
def P8462146271876998048.Spec : Prop :=
  ∀ n, P8462146271876998048.a n = (A100029 (n + 1) : ℚ)

end A100029

/-! ## A100029.P806277103852225784

`-∑{p}[2*n+1, or(1, -#)]`
-/

namespace A100029.P806277103852225784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ p ∈ Nat.primeFactors (f1 n), Int.lor 1 (-(p : ℤ)))

end

end A100029.P806277103852225784

namespace A100029

/-- `-∑{p}[2*n+1, or(1, -#)]` -/
def P806277103852225784.Spec : Prop :=
  ∀ n, P806277103852225784.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P4455598112897969455

`-∑{p}[2*n+1, xor(#, -2)]`
-/

namespace A100029.P4455598112897969455
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ p ∈ Nat.primeFactors (f1 n), Int.xor (p : ℤ) (-2))

end

end A100029.P4455598112897969455

namespace A100029

/-- `-∑{p}[2*n+1, xor(#, -2)]` -/
def P4455598112897969455.Spec : Prop :=
  ∀ n, P4455598112897969455.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P12261785391825278929

`∑{p}[2*n+1, #]%(n+1)²`
-/

namespace A100029.P12261785391825278929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), p) % (n + 1) ^ 2

end

end A100029.P12261785391825278929

namespace A100029

/-- `∑{p}[2*n+1, #]%(n+1)²` -/
def P12261785391825278929.Spec : Prop :=
  ∀ n, (P12261785391825278929.a n : ℤ) = A100029 (n + 1)

end A100029

/-! ## A100029.P297311086741307738

`lcm((-1)^n, ∑{p}[2*n+1, #])`
-/

namespace A100029.P297311086741307738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) ((∑ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ)

end

end A100029.P297311086741307738

namespace A100029

/-- `lcm((-1)^n, ∑{p}[2*n+1, #])` -/
def P297311086741307738.Spec : Prop :=
  ∀ n, (P297311086741307738.a n : ℤ) = A100029 (n + 1)

end A100029

/-! ## A100029.P10635636256781293180

`A008472(Δ[n²])`
-/

namespace A100029.P10635636256781293180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100029.P10635636256781293180

namespace A100029

/-- `A008472(Δ[n²])` -/
def P10635636256781293180.Spec : Prop :=
  ∀ n, P10635636256781293180.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P8573224344707514460

`A008475(∏{p}[Δ[n²], #])`
-/

namespace A100029.P8573224344707514460
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A100029.P8573224344707514460

namespace A100029

/-- `A008475(∏{p}[Δ[n²], #])` -/
def P8573224344707514460.Spec : Prop :=
  ∀ n, P8573224344707514460.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P7536862509836748033

`A001414(∏{p}[2*n+1, #])`
-/

namespace A100029.P7536862509836748033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A100029.P7536862509836748033

namespace A100029

/-- `A001414(∏{p}[2*n+1, #])` -/
def P7536862509836748033.Spec : Prop :=
  ∀ n, P7536862509836748033.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P13388232732962168772

`-∑{p}[2*n+1, #*A008683(#)]`
-/

namespace A100029.P13388232732962168772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ p ∈ Nat.primeFactors (f1 n), (p : ℤ) * A008683 p)

end

end A100029.P13388232732962168772

namespace A100029

/-- `-∑{p}[2*n+1, #*A008683(#)]` -/
def P13388232732962168772.Spec : Prop :=
  ∀ n, P13388232732962168772.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P4073311651856422229

`A008472(A017113(n))-2`
-/

namespace A100029.P4073311651856422229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A017113 n).toNat - 2

end

end A100029.P4073311651856422229

namespace A100029

/-- `A008472(A017113(n))-2` -/
def P4073311651856422229.Spec : Prop :=
  ∀ n, P4073311651856422229.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P8987664586600917026

`A000203(2*n+1)-A023890(2*n+1)`
-/

namespace A100029.P8987664586600917026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * n + 1) - A023890 (2 * n + 1)

end

end A100029.P8987664586600917026

namespace A100029

/-- `A000203(2*n+1)-A023890(2*n+1)` -/
def P8987664586600917026.Spec : Prop :=
  ∀ n, P8987664586600917026.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P11404211442601747024

`A099636(2*n+1)*A340678(2*n+1)`
-/

namespace A100029.P11404211442601747024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099636 (2 * n + 1) * A340678 (2 * n + 1)

end

end A100029.P11404211442601747024

namespace A100029

/-- `A099636(2*n+1)*A340678(2*n+1)` -/
def P11404211442601747024.Spec : Prop :=
  ∀ n, P11404211442601747024.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P355787109368720123

`A345280(A064216(n+1))`
-/

namespace A100029.P355787109368720123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345280 (A064216 (n + 1)).toNat

end

end A100029.P355787109368720123

namespace A100029

/-- `A345280(A064216(n+1))` -/
def P355787109368720123.Spec : Prop :=
  ∀ n, P355787109368720123.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P5626192975821282950

`A005069(Δ[n²])`
-/

namespace A100029.P5626192975821282950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005069 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100029.P5626192975821282950

namespace A100029

/-- `A005069(Δ[n²])` -/
def P5626192975821282950.Spec : Prop :=
  ∀ n, P5626192975821282950.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P15756993113999703759

`A300852(Δ[n²])`
-/

namespace A100029.P15756993113999703759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300852 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100029.P15756993113999703759

namespace A100029

/-- `A300852(Δ[n²])` -/
def P15756993113999703759.Spec : Prop :=
  ∀ n, P15756993113999703759.a n = A100029 (n + 1)

end A100029

/-! ## A100029.P7593759714177416551

`A074372(Δ[n²])-1`
-/

namespace A100029.P7593759714177416551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074372 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A100029.P7593759714177416551

namespace A100029

/-- `A074372(Δ[n²])-1` -/
def P7593759714177416551.Spec : Prop :=
  ∀ n, P7593759714177416551.a n = A100029 (n + 1)

end A100029

/-!
# A100030: Bisection of A008472.

The programs for A100030, the canonical program `A100030.P16458425276391705137` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100030 has offset 1).

The definition of A100030 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100030.P16458425276391705137

`∑{p}[2*(1+n), #]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100030

/-- `∑{p}[2*(1+n), #]` -/
def P16458425276391705137.Spec : Prop :=
  ∀ n, (P16458425276391705137.a n : ℤ) = A100030 (n + 1)

theorem P16458425276391705137.correct : P16458425276391705137.Spec := by
  intro n
  simp only [A100030, Nat.add_sub_cancel]

end A100030

/-! ## A100030.P14321549263758147913

`-Δ[-∑[∑{p}[2*n, #]]]`
-/

namespace A100030.P14321549263758147913
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A100030.P14321549263758147913

namespace A100030

/-- `-Δ[-∑[∑{p}[2*n, #]]]` -/
def P14321549263758147913.Spec : Prop :=
  ∀ n, P14321549263758147913.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P9623787366681154656

`∑{p}[n+2+n, #]%(n+4)`
-/

namespace A100030.P9623787366681154656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ p ∈ Nat.primeFactors (f1 n), p) % (n + 4)

end

end A100030.P9623787366681154656

namespace A100030

/-- `∑{p}[n+2+n, #]%(n+4)` -/
def P9623787366681154656.Spec : Prop :=
  ∀ n, (P9623787366681154656.a n : ℤ) = A100030 (n + 1)

end A100030

/-! ## A100030.P12222605557212202560

`(-1)^n+∑{p}[n+1, #]+1`
-/

namespace A100030.P12222605557212202560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n + ((∑ p ∈ Nat.primeFactors (f1 n), p + 1 : ℕ) : ℤ)

end

end A100030.P12222605557212202560

namespace A100030

/-- `(-1)^n+∑{p}[n+1, #]+1` -/
def P12222605557212202560.Spec : Prop :=
  ∀ n, P12222605557212202560.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P8905370742387813070

`round(sqrt(∑{p}[n+2+n, #]²+1))`
-/

namespace A100030.P8905370742387813070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (((∑ p ∈ Nat.primeFactors (f1 n), p) ^ 2 + 1 : ℕ) : ℝ))

end

end A100030.P8905370742387813070

namespace A100030

/-- `round(sqrt(∑{p}[n+2+n, #]²+1))` -/
def P8905370742387813070.Spec : Prop :=
  ∀ n, P8905370742387813070.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P12975068901476243775

`A005069(1+n)+2`
-/

namespace A100030.P12975068901476243775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005069 (1 + n) + 2

end

end A100030.P12975068901476243775

namespace A100030

/-- `A005069(1+n)+2` -/
def P12975068901476243775.Spec : Prop :=
  ∀ n, P12975068901476243775.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P6623220105711293061

`A008472(2*(1+n))`
-/

namespace A100030.P6623220105711293061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (2 * (1 + n))

end

end A100030.P6623220105711293061

namespace A100030

/-- `A008472(2*(1+n))` -/
def P6623220105711293061.Spec : Prop :=
  ∀ n, P6623220105711293061.a n = A100030 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6623220105711293061.correct : P6623220105711293061.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100030] [A100030.P6623220105711293061.a, A100030.P16458425276391705137.f1, A100030.P16458425276391705137.a] [A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a]

end A100030

/-! ## A100030.P17999935705106631926

`∑{p}[A000265(n+1), #]+2`
-/

namespace A100030.P17999935705106631926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p + 2

end

end A100030.P17999935705106631926

namespace A100030

/-- `∑{p}[A000265(n+1), #]+2` -/
def P17999935705106631926.Spec : Prop :=
  ∀ n, (P17999935705106631926.a n : ℤ) = A100030 (n + 1)

end A100030

/-! ## A100030.P7827485540625707524

`A001414(lcm(2, ∏{p}[n+1, #]))`
-/

namespace A100030.P7827485540625707524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (Nat.lcm 2 (∏ p ∈ Nat.primeFactors (f1 n), p))

end

end A100030.P7827485540625707524

namespace A100030

/-- `A001414(lcm(2, ∏{p}[n+1, #]))` -/
def P7827485540625707524.Spec : Prop :=
  ∀ n, P7827485540625707524.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P11351270911296235887

`∑{p}[n+1, xor(1, A000010(#))]+2`
-/

namespace A100030.P11351270911296235887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Int.xor 1 (A000010 p) + 2

end

end A100030.P11351270911296235887

namespace A100030

/-- `∑{p}[n+1, xor(1, A000010(#))]+2` -/
def P11351270911296235887.Spec : Prop :=
  ∀ n, P11351270911296235887.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P9842736541074751135

`A008472((n+1)/and(n+1, -(n+1)))+2`
-/

namespace A100030.P9842736541074751135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat + 2

end

end A100030.P9842736541074751135

namespace A100030

/-- `A008472((n+1)/and(n+1, -(n+1)))+2` -/
def P9842736541074751135.Spec : Prop :=
  ∀ n, P9842736541074751135.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P17597523485459005754

`A100006(A204455(n+1))`
-/

namespace A100030.P17597523485459005754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100006 (A204455 (n + 1)).toNat

end

end A100030.P17597523485459005754

namespace A100030

/-- `A100006(A204455(n+1))` -/
def P17597523485459005754.Spec : Prop :=
  ∀ n, P17597523485459005754.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P17902644031298569309

`A008472(A000265(n+1))+2`
-/

namespace A100030.P17902644031298569309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A000265 (n + 1)).toNat + 2

end

end A100030.P17902644031298569309

namespace A100030

/-- `A008472(A000265(n+1))+2` -/
def P17902644031298569309.Spec : Prop :=
  ∀ n, P17902644031298569309.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P11924805893837055023

`A008475(A007947(2*n+2))`
-/

namespace A100030.P11924805893837055023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008475 (A007947 (2 * n + 2)).toNat

end

end A100030.P11924805893837055023

namespace A100030

/-- `A008475(A007947(2*n+2))` -/
def P11924805893837055023.Spec : Prop :=
  ∀ n, P11924805893837055023.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P5163180605781166677

`A074372(n+1)+A033999(n)`
-/

namespace A100030.P5163180605781166677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074372 (n + 1) + A033999 n

end

end A100030.P5163180605781166677

namespace A100030

/-- `A074372(n+1)+A033999(n)` -/
def P5163180605781166677.Spec : Prop :=
  ∀ n, P5163180605781166677.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P10118219655871682113

`A114285(n)+A075653(n+1)`
-/

namespace A100030.P10118219655871682113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114285 n + A075653 (n + 1)

end

end A100030.P10118219655871682113

namespace A100030

/-- `A114285(n)+A075653(n+1)` -/
def P10118219655871682113.Spec : Prop :=
  ∀ n, P10118219655871682113.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P4247317627780227506

`A344931(n+1)+A344908(2*(n+1))`
-/

namespace A100030.P4247317627780227506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344931 (n + 1) + A344908 (2 * (n + 1))

end

end A100030.P4247317627780227506

namespace A100030

/-- `A344931(n+1)+A344908(2*(n+1))` -/
def P4247317627780227506.Spec : Prop :=
  ∀ n, P4247317627780227506.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P14280669924374492790

`A000203(2*(n+1))-A023890(2*(n+1))`
-/

namespace A100030.P14280669924374492790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (2 * (n + 1)) - A023890 (2 * (n + 1))

end

end A100030.P14280669924374492790

namespace A100030

/-- `A000203(2*(n+1))-A023890(2*(n+1))` -/
def P14280669924374492790.Spec : Prop :=
  ∀ n, P14280669924374492790.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P13612735780594441294

`A055631(2*(n+1))+A001221(2*(n+1))`
-/

namespace A100030.P13612735780594441294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055631 (2 * (n + 1)) + A001221 (2 * (n + 1))

end

end A100030.P13612735780594441294

namespace A100030

/-- `A055631(2*(n+1))+A001221(2*(n+1))` -/
def P13612735780594441294.Spec : Prop :=
  ∀ n, P13612735780594441294.a n = A100030 (n + 1)

end A100030

/-! ## A100030.P5101556397274128138

`A063958(2*(n+1))+A063956(2*(n+1))`
-/

namespace A100030.P5101556397274128138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063958 (2 * (n + 1)) + A063956 (2 * (n + 1))

end

end A100030.P5101556397274128138

namespace A100030

/-- `A063958(2*(n+1))+A063956(2*(n+1))` -/
def P5101556397274128138.Spec : Prop :=
  ∀ n, P5101556397274128138.a n = A100030 (n + 1)

end A100030

/-!
# A100031: Bisection of A005384.

The programs for A100031, the canonical program `A100031.P6992441292231894961` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100031 has offset 1).

The definition of A100031 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100031.P6992441292231894961

`A005384(Δ[n²])`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A100031

/-- `A005384(Δ[n²])` -/
def P6992441292231894961.Spec : Prop :=
  ∀ n, P6992441292231894961.a n = A100031 (n + 1)

theorem P6992441292231894961.correct : P6992441292231894961.Spec := by
  intro n
  simp only [A100031, Nat.add_sub_cancel]

end A100031

/-! ## A100031.P11083674469176040199

`record[A005384(n^(n%2))]`
-/

namespace A100031.P11083674469176040199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n ^ (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P11083674469176040199

namespace A100031

/-- `record[A005384(n^(n%2))]` -/
def P11083674469176040199.Spec : Prop :=
  ∀ n, P11083674469176040199.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P9776316285871367269

`record[A005384(n^and(1, n))]`
-/

namespace A100031.P9776316285871367269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n ^ Nat.land 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P9776316285871367269

namespace A100031

/-- `record[A005384(n^and(1, n))]` -/
def P9776316285871367269.Spec : Prop :=
  ∀ n, P9776316285871367269.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P6752439517587993686

`record[(-1)^n*A005384(n+1)]`
-/

namespace A100031.P6752439517587993686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A005384 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P6752439517587993686

namespace A100031

/-- `record[(-1)^n*A005384(n+1)]` -/
def P6752439517587993686.Spec : Prop :=
  ∀ n, P6752439517587993686.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P5212954094293442868

`record[A005384((n+1)/2^val(n+1, 2))]`
-/

namespace A100031.P5212954094293442868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P5212954094293442868

namespace A100031

/-- `record[A005384((n+1)/2^val(n+1, 2))]` -/
def P5212954094293442868.Spec : Prop :=
  ∀ n, P5212954094293442868.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P14778272416376122758

`record[A005384((n+1)/and(n+1, -(n+1)))]`
-/

namespace A100031.P14778272416376122758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P14778272416376122758

namespace A100031

/-- `record[A005384((n+1)/and(n+1, -(n+1)))]` -/
def P14778272416376122758.Spec : Prop :=
  ∀ n, P14778272416376122758.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P9561353006032597222

`record[A005384(A000265(n+1))]`
-/

namespace A100031.P9561353006032597222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P9561353006032597222

namespace A100031

/-- `record[A005384(A000265(n+1))]` -/
def P9561353006032597222.Spec : Prop :=
  ∀ n, P9561353006032597222.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P16289409085061778476

`record[A005384(n+1)*A033999(n)]`
-/

namespace A100031.P16289409085061778476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P16289409085061778476

namespace A100031

/-- `record[A005384(n+1)*A033999(n)]` -/
def P16289409085061778476.Spec : Prop :=
  ∀ n, P16289409085061778476.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P2530634957954039949

`A176045(Δ[n²])-1`
-/

namespace A100031.P2530634957954039949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A100031.P2530634957954039949

namespace A100031

/-- `A176045(Δ[n²])-1` -/
def P2530634957954039949.Spec : Prop :=
  ∀ n, P2530634957954039949.a n = A100031 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2530634957954039949.correct : P2530634957954039949.Spec := by
  intro n
  simp only [A100031, Nat.add_sub_cancel, A100031.P2530634957954039949.f1, A100031.P2530634957954039949.a, A100031.P6992441292231894961.f1, A100031.P6992441292231894961.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A176045, A176045.P10228396740254184789.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100031

/-! ## A100031.P6457638630205757521

`A077065(Δ[n²])/2`
-/

namespace A100031.P6457638630205757521
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077065 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A100031.P6457638630205757521

namespace A100031

/-- `A077065(Δ[n²])/2` -/
def P6457638630205757521.Spec : Prop :=
  ∀ n, P6457638630205757521.a n = (A100031 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6457638630205757521.correct : P6457638630205757521.Spec := by
  intro n
  simp only [A100031, Nat.add_sub_cancel, A100031.P6457638630205757521.f1, A100031.P6457638630205757521.a, A100031.P6992441292231894961.f1, A100031.P6992441292231894961.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A077065, A077065.P3431251406781570749.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100031

/-! ## A100031.P13770768023409275567

`floor(A005385(2*n+1)/2)`
-/

namespace A100031.P13770768023409275567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005385 (2 * n + 1) : ℚ) / 2⌋

end

end A100031.P13770768023409275567

namespace A100031

/-- `floor(A005385(2*n+1)/2)` -/
def P13770768023409275567.Spec : Prop :=
  ∀ n, P13770768023409275567.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P5009956400543002945

`record[A005384(A026741(n+1))]`
-/

namespace A100031.P5009956400543002945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (A026741 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100031.P5009956400543002945

namespace A100031

/-- `record[A005384(A026741(n+1))]` -/
def P5009956400543002945.Spec : Prop :=
  ∀ n, P5009956400543002945.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P4784430762000629765

`A000040(A072192(2*n+1))`
-/

namespace A100031.P4784430762000629765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A072192 (2 * n + 1)).toNat

end

end A100031.P4784430762000629765

namespace A100031

/-- `A000040(A072192(2*n+1))` -/
def P4784430762000629765.Spec : Prop :=
  ∀ n, P4784430762000629765.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P9951360519126285746

`A005097(A266400(2*n+1))`
-/

namespace A100031.P9951360519126285746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (A266400 (2 * n + 1)).toNat

end

end A100031.P9951360519126285746

namespace A100031

/-- `A005097(A266400(2*n+1))` -/
def P9951360519126285746.Spec : Prop :=
  ∀ n, P9951360519126285746.a n = A100031 (n + 1)

end A100031

/-! ## A100031.P4212130211706736542

`A001358(A174838(2*n+1))/2`
-/

namespace A100031.P4212130211706736542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001358 (A174838 (2 * n + 1)).toNat : ℚ) / 2

end

end A100031.P4212130211706736542

namespace A100031

/-- `A001358(A174838(2*n+1))/2` -/
def P4212130211706736542.Spec : Prop :=
  ∀ n, P4212130211706736542.a n = (A100031 (n + 1) : ℚ)

end A100031

/-!
# A100032: Bisection of A005384.

The programs for A100032, the canonical program `A100032.P5585835796736551971` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100032 has offset 1).

The definition of A100032 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100032.P5585835796736551971

`A005384(2*(1+n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A100032

/-- `A005384(2*(1+n))` -/
def P5585835796736551971.Spec : Prop :=
  ∀ n, P5585835796736551971.a n = A100032 (n + 1)

theorem P5585835796736551971.correct : P5585835796736551971.Spec := by
  intro n
  simp only [A100032, Nat.add_sub_cancel]

end A100032

/-! ## A100032.P5629766041721481531

`record[A005384(xor(1, n)+1)]`
-/

namespace A100032.P5629766041721481531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100032.P5629766041721481531

namespace A100032

/-- `record[A005384(xor(1, n)+1)]` -/
def P5629766041721481531.Spec : Prop :=
  ∀ n, P5629766041721481531.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P10904866829728629014

`record[A005384(A000265(n+1)+1)]`
-/

namespace A100032.P10904866829728629014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (A000265 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100032.P10904866829728629014

namespace A100032

/-- `record[A005384(A000265(n+1)+1)]` -/
def P10904866829728629014.Spec : Prop :=
  ∀ n, P10904866829728629014.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P1553773923736435961

`record[A005384(n+2)/A033999(n)]`
-/

namespace A100032.P1553773923736435961
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005384 (n + 2) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100032.P1553773923736435961

namespace A100032

/-- `record[A005384(n+2)/A033999(n)]` -/
def P1553773923736435961.Spec : Prop :=
  ∀ n, P1553773923736435961.a n = (A100032 (n + 1) : ℚ)

end A100032

/-! ## A100032.P13173694160168909901

`A176045(2*(n+1))-1`
-/

namespace A100032.P13173694160168909901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176045 (2 * (n + 1)) - 1

end

end A100032.P13173694160168909901

namespace A100032

/-- `A176045(2*(n+1))-1` -/
def P13173694160168909901.Spec : Prop :=
  ∀ n, P13173694160168909901.a n = A100032 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13173694160168909901.correct : P13173694160168909901.Spec := by
  intro n
  simp only [A100032, Nat.add_sub_cancel, A100032.P13173694160168909901.a, A100032.P5585835796736551971.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A176045, A176045.P10228396740254184789.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100032

/-! ## A100032.P6274997787866266994

`A077065(2*(n+1))/2`
-/

namespace A100032.P6274997787866266994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077065 (2 * (n + 1)) : ℚ) / 2

end

end A100032.P6274997787866266994

namespace A100032

/-- `A077065(2*(n+1))/2` -/
def P6274997787866266994.Spec : Prop :=
  ∀ n, P6274997787866266994.a n = (A100032 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6274997787866266994.correct : P6274997787866266994.Spec := by
  intro n
  simp only [A100032, Nat.add_sub_cancel, A100032.P6274997787866266994.a, A100032.P5585835796736551971.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A077065, A077065.P3431251406781570749.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100032

/-! ## A100032.P13984612957058014570

`floor(A005385(2*(n+1))/2)`
-/

namespace A100032.P13984612957058014570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005385 (2 * (n + 1)) : ℚ) / 2⌋

end

end A100032.P13984612957058014570

namespace A100032

/-- `floor(A005385(2*(n+1))/2)` -/
def P13984612957058014570.Spec : Prop :=
  ∀ n, P13984612957058014570.a n = A100032 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13984612957058014570.correct : P13984612957058014570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100032] [A100032.P13984612957058014570.a, A100032.P5585835796736551971.a] [A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a]

end A100032

/-! ## A100032.P3563104878843743180

`2*A124485(2*n+1)-1`
-/

namespace A100032.P3563104878843743180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A124485 (2 * n + 1) - 1

end

end A100032.P3563104878843743180

namespace A100032

/-- `2*A124485(2*n+1)-1` -/
def P3563104878843743180.Spec : Prop :=
  ∀ n, P3563104878843743180.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P11791832359705201398

`(A005385(2*n+2)-1)/2`
-/

namespace A100032.P11791832359705201398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005385 (2 * n + 2) - 1 : ℚ) / 2

end

end A100032.P11791832359705201398

namespace A100032

/-- `(A005385(2*n+2)-1)/2` -/
def P11791832359705201398.Spec : Prop :=
  ∀ n, P11791832359705201398.a n = (A100032 (n + 1) : ℚ)

end A100032

/-! ## A100032.P2840561400485324939

`record[A005384(A026741(n+1)+1)]`
-/

namespace A100032.P2840561400485324939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (A026741 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100032.P2840561400485324939

namespace A100032

/-- `record[A005384(A026741(n+1)+1)]` -/
def P2840561400485324939.Spec : Prop :=
  ∀ n, P2840561400485324939.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P1881637329496217525

`A066819(2*(n+1))-A066819(2*n+1)`
-/

namespace A100032.P1881637329496217525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066819 (2 * (n + 1)) - A066819 (2 * n + 1)

end

end A100032.P1881637329496217525

namespace A100032

/-- `A066819(2*(n+1))-A066819(2*n+1)` -/
def P1881637329496217525.Spec : Prop :=
  ∀ n, P1881637329496217525.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P11574372082650537029

`A175666(2*(n+1))-A005385(2*(n+1))`
-/

namespace A100032.P11574372082650537029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175666 (2 * (n + 1)) - A005385 (2 * (n + 1))

end

end A100032.P11574372082650537029

namespace A100032

/-- `A175666(2*(n+1))-A005385(2*(n+1))` -/
def P11574372082650537029.Spec : Prop :=
  ∀ n, P11574372082650537029.a n = A100032 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11574372082650537029.correct : P11574372082650537029.Spec := by
  intro n
  simp only [A100032, Nat.add_sub_cancel, A100032.P11574372082650537029.a, A100032.P5585835796736551971.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A175666, A175666.P11802829545752177848.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100032

/-! ## A100032.P12710809455426705180

`A156592(2*(n+1))/A005385(2*(n+1))`
-/

namespace A100032.P12710809455426705180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156592 (2 * (n + 1)) : ℚ) / (A005385 (2 * (n + 1)) : ℚ)

end

end A100032.P12710809455426705180

namespace A100032

/-- `A156592(2*(n+1))/A005385(2*(n+1))` -/
def P12710809455426705180.Spec : Prop :=
  ∀ n, P12710809455426705180.a n = (A100032 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12710809455426705180.correct : P12710809455426705180.Spec := by
  intro n
  simp only [A100032, Nat.add_sub_cancel, A100032.P12710809455426705180.a, A100032.P5585835796736551971.a, A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A005385, A005385.P12850744102754472242.a, A156592, A156592.P11546580422876167646.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A246277, A246277.P3450750564944014413.a, A348717, A348717.P703712104273003584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100032

/-! ## A100032.P7759410906473980561

`(A077068(2*(n+1))-A232342(2*(n+1)))/2`
-/

namespace A100032.P7759410906473980561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077068 (2 * (n + 1)) - A232342 (2 * (n + 1)) : ℚ) / 2

end

end A100032.P7759410906473980561

namespace A100032

/-- `(A077068(2*(n+1))-A232342(2*(n+1)))/2` -/
def P7759410906473980561.Spec : Prop :=
  ∀ n, P7759410906473980561.a n = (A100032 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7759410906473980561.correct : P7759410906473980561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100032] [A100032.P7759410906473980561.a, A100032.P5585835796736551971.a] [A005384, A005384.P4537023799186511760.f1, A005384.P4537023799186511760.a, A077068, A077068.P1223850379431236608.a, A232342, A232342.P16208743810185256767.a, A005383, A005383.P14491179252099632441.a, A077065, A077065.P3431251406781570749.a, A348511, A348511.P16032306020572469586.f1, A348511.P16032306020572469586.f2, A348511.P16032306020572469586.a, A005382, A005382.P6052769528681184091.f1, A005382.P6052769528681184091.f2, A005382.P6052769528681184091.a, A005385, A005385.P12850744102754472242.a, A246277, A246277.P3450750564944014413.a, A232667, A232667.P15325416728092359477.f1, A232667.P15325416728092359477.f2, A232667.P15325416728092359477.a, A234999, A234999.P3604876205550161988.f1, A234999.P3604876205550161988.a, A348717, A348717.P703712104273003584.a]

end A100032

/-! ## A100032.P10583076634773651303

`p?[A005384(n+1)^and(1, n)]`
-/

namespace A100032.P10583076634773651303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A100032.P10583076634773651303

namespace A100032

/-- `p?[A005384(n+1)^and(1, n)]` -/
def P10583076634773651303.Spec : Prop :=
  ∀ n, P10583076634773651303.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P3521332951020698114

`A000040(A072192(2*(n+1)))`
-/

namespace A100032.P3521332951020698114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A072192 (2 * (n + 1))).toNat

end

end A100032.P3521332951020698114

namespace A100032

/-- `A000040(A072192(2*(n+1)))` -/
def P3521332951020698114.Spec : Prop :=
  ∀ n, P3521332951020698114.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P9651103150544420189

`A052248(A266400(2*(n+1)))`
-/

namespace A100032.P9651103150544420189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052248 (A266400 (2 * (n + 1))).toNat

end

end A100032.P9651103150544420189

namespace A100032

/-- `A052248(A266400(2*(n+1)))` -/
def P9651103150544420189.Spec : Prop :=
  ∀ n, P9651103150544420189.a n = A100032 (n + 1)

end A100032

/-! ## A100032.P10647252421104754861

`A005097(A266400(2*(n+1)))`
-/

namespace A100032.P10647252421104754861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (A266400 (2 * (n + 1))).toNat

end

end A100032.P10647252421104754861

namespace A100032

/-- `A005097(A266400(2*(n+1)))` -/
def P10647252421104754861.Spec : Prop :=
  ∀ n, P10647252421104754861.a n = A100032 (n + 1)

end A100032

/-!
# A100033: Bisection of A001700.

The programs for A100033, the canonical program `A100033.P3961227300071630067` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100033 has offset 0).

The definition of A100033 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100033.P10716746942346862446

`1/2*∑{#}[2*n+2, C(2*n+2, #)²]`
-/

namespace A100033.P10716746942346862446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n + 2) k ^ 2 : ℕ) : ℚ)

end

end A100033.P10716746942346862446

namespace A100033

/-- `1/2*∑{#}[2*n+2, C(2*n+2, #)²]` -/
def P10716746942346862446.Spec : Prop :=
  ∀ n, P10716746942346862446.a n = (A100033 n : ℚ)

end A100033

/-! ## A100033.P6578883741666883935

`2*(4*n+1)*(4*n+3)/((n+1)*(2*n+1))*a(n-1)` with `a(0)=3`
-/

namespace A100033.P6578883741666883935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3] fun n a =>
  (2 * (4 * n + 1) * (4 * n + 3) : ℚ) / ((n + 1) * (2 * n + 1) : ℚ) * a (n - 1)

end

end A100033.P6578883741666883935

namespace A100033

/-- `2*(4*n+1)*(4*n+3)/((n+1)*(2*n+1))*a(n-1)` -/
def P6578883741666883935.Spec : Prop :=
  ∀ n, P6578883741666883935.a n = (A100033 n : ℚ)

end A100033

/-! ## A100033.P3961227300071630067

`C(4*n+3, 2*n+2)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100033

/-- `C(4*n+3, 2*n+2)` -/
def P3961227300071630067.Spec : Prop :=
  ∀ n, (P3961227300071630067.a n : ℤ) = A100033 n

theorem P3961227300071630067.correct : P3961227300071630067.Spec := by
  intro n
  simp only [A100033]

end A100033

/-! ## A100033.P17232151796378692726

`record[-∏[2/(2+n)-4]]`
-/

namespace A100033.P17232151796378692726
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (2 + n : ℚ) - 4

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100033.P17232151796378692726

namespace A100033

/-- `record[-∏[2/(2+n)-4]]` -/
def P17232151796378692726.Spec : Prop :=
  ∀ n, P17232151796378692726.a n = (A100033 n : ℚ)

end A100033

/-! ## A100033.P7448029903601830292

`A259557(1+n)`
-/

namespace A100033.P7448029903601830292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259557 (1 + n)

end

end A100033.P7448029903601830292

namespace A100033

/-- `A259557(1+n)` -/
def P7448029903601830292.Spec : Prop :=
  ∀ n, P7448029903601830292.a n = A100033 n

end A100033

/-! ## A100033.P1364304060324292890

`A001700(Δ[n²])`
-/

namespace A100033.P1364304060324292890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A100033.P1364304060324292890

namespace A100033

/-- `A001700(Δ[n²])` -/
def P1364304060324292890.Spec : Prop :=
  ∀ n, P1364304060324292890.a n = A100033 n

end A100033

/-! ## A100033.P12708830507850546034

`A193632(∑[n+2])`
-/

namespace A100033.P12708830507850546034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193632 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100033.P12708830507850546034

namespace A100033

/-- `A193632(∑[n+2])` -/
def P12708830507850546034.Spec : Prop :=
  ∀ n, P12708830507850546034.a n = A100033 n

end A100033

/-! ## A100033.P17503172879802416625

`Δ[A106269(2*n)]`
-/

namespace A100033.P17503172879802416625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106269 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100033.P17503172879802416625

namespace A100033

/-- `Δ[A106269(2*n)]` -/
def P17503172879802416625.Spec : Prop :=
  ∀ n, P17503172879802416625.a n = A100033 n

end A100033

/-! ## A100033.P14583493466986015550

`A001405(record[xor(3, n)])`
-/

namespace A100033.P14583493466986015550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A100033.P14583493466986015550

namespace A100033

/-- `A001405(record[xor(3, n)])` -/
def P14583493466986015550.Spec : Prop :=
  ∀ n, P14583493466986015550.a n = A100033 n

end A100033

/-! ## A100033.P10382611727901587273

`A088218(2*(n+1))`
-/

namespace A100033.P10382611727901587273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088218 (2 * (n + 1))

end

end A100033.P10382611727901587273

namespace A100033

/-- `A088218(2*(n+1))` -/
def P10382611727901587273.Spec : Prop :=
  ∀ n, P10382611727901587273.a n = A100033 n

end A100033

/-!
# A100034: Bisection of A000081 (even part).

The programs for A100034, there is no canonical definition to state claims against.
-/

/-! ## A100034.P13233334116297990826

`A000081(2*n)`
-/

namespace A100034.P13233334116297990826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (2 * n)

end

end A100034.P13233334116297990826

/-! ## A100034.P14863961486315728615

`record[A000081(and(1+n, n))]`
-/

namespace A100034.P14863961486315728615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (Nat.land (1 + n) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P14863961486315728615

/-! ## A100034.P4113112114906200557

`record[gcd(n%2, A000081(n))]`
-/

namespace A100034.P4113112114906200557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n % 2 : ℕ) : ℤ) (A000081 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P4113112114906200557

/-! ## A100034.P17102580041555999313

`record[A000081(col(n)+col(n))]`
-/

namespace A100034.P17102580041555999313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (SequenceMachineLib.triCol n + SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P17102580041555999313

/-! ## A100034.P16391529099577483991

`record[A000081(n-∑{e}[xor(n, -n), #])]`
-/

namespace A100034.P16391529099577483991
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (n - ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P16391529099577483991

/-! ## A100034.P4524464088627633062

`record[A000081(floor(n/2^val(n+1, 2)))]`
-/

namespace A100034.P4524464088627633062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 ⌊(n : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P4524464088627633062

/-! ## A100034.P6009224150161824706

`record[A000081(A014681(n))]`
-/

namespace A100034.P6009224150161824706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P6009224150161824706

/-! ## A100034.P10221665423073408031

`record[A000081(A029578(n))]`
-/

namespace A100034.P10221665423073408031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A029578 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P10221665423073408031

/-! ## A100034.P11522966488656833337

`record[A000081(A083220(n))]`
-/

namespace A100034.P11522966488656833337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A083220 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P11522966488656833337

/-! ## A100034.P15119355755588792947

`record[A000081(A110090(n))]`
-/

namespace A100034.P15119355755588792947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A110090 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P15119355755588792947

/-! ## A100034.P18258898534489303376

`record[A000081(A131508(n))]`
-/

namespace A100034.P18258898534489303376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A131508 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P18258898534489303376

/-! ## A100034.P8977644885365066078

`record[A000081(A028897(n)+n)]`
-/

namespace A100034.P8977644885365066078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A028897 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P8977644885365066078

/-! ## A100034.P4565711531342438829

`record[A000081(A081594(n)+n)]`
-/

namespace A100034.P4565711531342438829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A081594 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P4565711531342438829

/-! ## A100034.P8444272398123225789

`record[A000081(lcm(n, A056594(n)))]`
-/

namespace A100034.P8444272398123225789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (Int.lcm (n : ℤ) (A056594 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P8444272398123225789

/-! ## A100034.P10525154694770962326

`A222380(2*n)+A222379(2*n)`
-/

namespace A100034.P10525154694770962326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222380 (2 * n) + A222379 (2 * n)

end

end A100034.P10525154694770962326

/-! ## A100034.P16079498806654311416

`A211192(2*n)+2*A222379(2*n)`
-/

namespace A100034.P16079498806654311416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211192 (2 * n) + 2 * A222379 (2 * n)

end

end A100034.P16079498806654311416

/-! ## A100034.P14509437012384271780

`record[A000081(A004275(A264749(n)))]`
-/

namespace A100034.P14509437012384271780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A004275 (A264749 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P14509437012384271780

/-! ## A100034.P13681163595422603146

`record[A000081(A075167(n+1)+A049084(n+1))]`
-/

namespace A100034.P13681163595422603146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 (A075167 (n + 1) + A049084 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100034.P13681163595422603146

/-! ## A100034.P10947871065413766011

`A095341(2*n+1)/Δ[n²]`
-/

namespace A100034.P10947871065413766011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A095341 (2 * n + 1) : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A100034.P10947871065413766011

/-! ## A100034.P10747176811165027412

`A213674(2*n)-A213683(2*n)`
-/

namespace A100034.P10747176811165027412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213674 (2 * n) - A213683 (2 * n)

end

end A100034.P10747176811165027412

/-!
# A100036: a(n) = smallest m such that A100035(m) = n.

The programs for A100036, there is no canonical definition to state claims against.
-/

/-! ## A100036.P14162170584680885628

`∑[xor(2, a(n-2))+2]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=2, a(5)=5`
-/

namespace A100036.P14162170584680885628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2, 2, 5] fun n f1 =>
  Nat.xor 2 (f1 (n - 2)) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100036.P14162170584680885628

/-! ## A100036.P1977807672605418271

`∑[a(n-2)+4%a(n-2)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=2, a(5)=5`
-/

namespace A100036.P1977807672605418271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2, 2, 5] fun n f1 =>
  f1 (n - 2) + 4 % f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100036.P1977807672605418271

/-! ## A100036.P12582098243751008618

`∑[2*a(n-2)-a(n-4)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=2, a(5)=5, a(6)=2, a(7)=9`
-/

namespace A100036.P12582098243751008618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2, 2, 5, 2, 9] fun n f1 =>
  2 * f1 (n - 2) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100036.P12582098243751008618

/-! ## A100036.P7443964916300236590

`fp[A100035(n+1)]+1`
-/

namespace A100036.P7443964916300236590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100035 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A100036.P7443964916300236590

/-! ## A100036.P17192481835518696259

`∑[A266662(floor(n-atan(n)))]`
-/

namespace A100036.P17192481835518696259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266662 ⌊(n : ℝ) - Real.arctan (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100036.P17192481835518696259

/-! ## A100036.P3676105453511847008

`∑[A266662(n-ceil(atan(n)))]`
-/

namespace A100036.P3676105453511847008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266662 ((n : ℤ) - ⌈Real.arctan (n : ℝ)⌉).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100036.P3676105453511847008

/-! ## A100036.P9559713944345807019

`∑[A266662(round(acot(n)+n)-2)]`
-/

namespace A100036.P9559713944345807019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266662 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ)) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100036.P9559713944345807019

/-! ## A100036.P12416951763399182827

`∑[A266662(comp[2*n+3]-n)]`
-/

namespace A100036.P12416951763399182827
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266662 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100036.P12416951763399182827

/-! ## A100036.P14655455563830565313

`A266662(n-2)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A100036.P14655455563830565313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A266662 (n - 2) + a (n - 1)

end

end A100036.P14655455563830565313

/-! ## A100036.P1242419608698355817

`A216249(A266594(n))-n`
-/

namespace A100036.P1242419608698355817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216249 (A266594 n).toNat - (n : ℤ)

end

end A100036.P1242419608698355817

/-!
# A100037: Positions of occurrences of the natural numbers as a second subsequence in A100035.

The programs for A100037, there is no canonical definition to state claims against.
-/

/-! ## A100037.P16430239828898423543

`2*(n+1)²-(n+1)+3`
-/

namespace A100037.P16430239828898423543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ 2 : ℤ) - (n + 1 : ℤ) + 3

end

end A100037.P16430239828898423543

/-! ## A100037.P2737516313643900012

`fp[row(n)/2]+3`
-/

namespace A100037.P2737516313643900012
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + 3

end

end A100037.P2737516313643900012

/-! ## A100037.P8383029248419566554

`∑[4+a(n-1)]` with `a(0)=4, a(1)=5`
-/

namespace A100037.P8383029248419566554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 5] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100037.P8383029248419566554

/-! ## A100037.P1598112247087728539

`∑[record[abs(xor(3, -n))+1]]`
-/

namespace A100037.P1598112247087728539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 3 (-(n : ℤ))| + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100037.P1598112247087728539

/-! ## A100037.P5032477542809659394

`∑[or(4*n, ceil(acot(n))²)]`
-/

namespace A100037.P5032477542809659394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (4 * n : ℤ) (⌈SequenceMachineLib.acot (n : ℝ)⌉ ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100037.P5032477542809659394

/-!
# A100038: Positions of occurrences of the natural numbers as third subsequence in A100035.

The programs for A100038, there is no canonical definition to state claims against.
-/

/-! ## A100038.P2445422273394122577

`2*(n+1)²+3*(n+1)+6`
-/

namespace A100038.P2445422273394122577
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ 2 + 3 * (n + 1) + 6

end

end A100038.P2445422273394122577

/-! ## A100038.P5745618486640264580

`∑[4+a(n-1)]` with `a(0)=11, a(1)=9`
-/

namespace A100038.P5745618486640264580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [11, 9] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100038.P5745618486640264580

/-! ## A100038.P5137145842736441773

`∑[xor(2, record[lcm(2, n)+9])]`
-/

namespace A100038.P5137145842736441773
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + 9

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100038.P5137145842736441773

/-! ## A100038.P14030779469439563186

`a(n-1)+4*n+5` with `a(0)=11`
-/

namespace A100038.P14030779469439563186
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [11] fun n a =>
  a (n - 1) + 4 * n + 5

end

end A100038.P14030779469439563186

/-! ## A100038.P8907460841742776208

`∑[4-floor(-a(n-1))]` with `a(0)=11, a(1)=9`

`floor` is left out, it is the identity on integers.
-/

namespace A100038.P8907460841742776208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [11, 9] fun n f1 =>
  4 - (-f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100038.P8907460841742776208

/-!
# A100039: Positions of occurrences of the natural numbers as fourth subsequence in A100035.

The programs for A100039, there is no canonical definition to state claims against.
-/

/-! ## A100039.P16536632729491982016

`2*(n+1)²+7*(n+1)+13`
-/

namespace A100039.P16536632729491982016
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ 2 + 7 * (n + 1) + 13

end

end A100039.P16536632729491982016

/-! ## A100039.P9944712864347793676

`∑[a(n-1)+4]` with `a(0)=22, a(1)=13`
-/

namespace A100039.P9944712864347793676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [22, 13] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100039.P9944712864347793676

/-! ## A100039.P12469685829052569240

`∑[4-floor(-a(n-1))]` with `a(0)=22, a(1)=13`

`floor` is left out, it is the identity on integers.
-/

namespace A100039.P12469685829052569240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [22, 13] fun n f1 =>
  4 - (-f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100039.P12469685829052569240

/-! ## A100039.P11733130529972691821

`floor(n-∑[a(n-1)-4])` with `a(0)=-22, a(1)=-12`

`floor` is left out, it is the identity on integers.
-/

namespace A100039.P11733130529972691821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-22, -12] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100039.P11733130529972691821

/-! ## A100039.P3853307730750768516

`record[4*n+a(n-1)+1]` with `a(0)=22, a(1)=13`
-/

namespace A100039.P3853307730750768516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [22, 13] fun n f1 =>
  4 * n + (f1 (n - 1) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100039.P3853307730750768516

/-!
# A100040: a(n) = 2*n^2 + n - 5.

The programs for A100040, the canonical program `A100040.P576159871325661819` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100040 has offset 0).

The definition of A100040 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n²+n-5` (program `A100040.P576159871325661819`, by `A100040.P576159871325661819.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100040.P576159871325661819

`2*n²+n-5`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100040

/-- `2*n²+n-5` -/
def P576159871325661819.Spec : Prop :=
  ∀ n, P576159871325661819.a n = A100040 n

theorem P576159871325661819.correct : P576159871325661819.Spec := by
  intro n
  simp only [A100040]

end A100040

/-! ## A100040.P4027965297216588002

`ogf((-5+13x-4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A100040.P4027965297216588002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-5, 13, -4] [1, -3, 3, -1] n

end

end A100040.P4027965297216588002

namespace A100040

/-- `ogf((-5+13x-4x^2)/(1-3x+3x^2-x^3))` -/
def P4027965297216588002.Spec : Prop :=
  ∀ n, P4027965297216588002.a n = A100040 n

/-- Found by the tactic `generating_function`. -/
theorem P4027965297216588002.correct : P4027965297216588002.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100040, Nat.add_sub_cancel, A100040.P4027965297216588002.a, A100040.P576159871325661819.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100040

/-! ## A100040.P1660964785121874677

`2*a(n-1)-a(n-2)+4` with `a(0)=-5, a(1)=-2`
-/

namespace A100040.P1660964785121874677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-5, -2] fun n a =>
  2 * a (n - 1) - a (n - 2) + 4

end

end A100040.P1660964785121874677

namespace A100040

/-- `2*a(n-1)-a(n-2)+4` -/
def P1660964785121874677.Spec : Prop :=
  ∀ n, P1660964785121874677.a n = A100040 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1660964785121874677.correct : P1660964785121874677.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A100040, Nat.add_sub_cancel, A100040.P1660964785121874677.a, A100040.P576159871325661819.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A100040, Nat.add_sub_cancel, A100040.P1660964785121874677.a, A100040.P576159871325661819.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A100040

/-! ## A100040.P14882406980436457783

`C(Δ[n²], 2)-5`
-/

namespace A100040.P14882406980436457783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2 : ℤ) - 5

end

end A100040.P14882406980436457783

namespace A100040

/-- `C(Δ[n²], 2)-5` -/
def P14882406980436457783.Spec : Prop :=
  ∀ n, P14882406980436457783.a n = A100040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14882406980436457783.correct : P14882406980436457783.Spec := by
  sequence_tactic Tactics.keepers_merged [A100040] [A100040.P14882406980436457783.f1, A100040.P14882406980436457783.a, A100040.P576159871325661819.a] []

end A100040

/-! ## A100040.P1539605215053643870

`lcm(n, Δ[n²])-5`
-/

namespace A100040.P1539605215053643870
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ) - 5

end

end A100040.P1539605215053643870

namespace A100040

/-- `lcm(n, Δ[n²])-5` -/
def P1539605215053643870.Spec : Prop :=
  ∀ n, P1539605215053643870.a n = A100040 n

end A100040

/-! ## A100040.P10329534839133912716

`record[C(xor(1, n), 2)]-5`
-/

namespace A100040.P10329534839133912716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.xor 1 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) - 5

end

end A100040.P10329534839133912716

namespace A100040

/-- `record[C(xor(1, n), 2)]-5` -/
def P10329534839133912716.Spec : Prop :=
  ∀ n, P10329534839133912716.a n = A100040 n

end A100040

/-! ## A100040.P18027148591080727485

`∑[4+a(n-1)]` with `a(0)=-5, a(1)=3`
-/

namespace A100040.P18027148591080727485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-5, 3] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100040.P18027148591080727485

namespace A100040

/-- `∑[4+a(n-1)]` -/
def P18027148591080727485.Spec : Prop :=
  ∀ n, P18027148591080727485.a n = A100040 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18027148591080727485.correct : P18027148591080727485.Spec := by
  sequence_tactic Tactics.offset_window_closers [A100040] [A100040.P18027148591080727485.f1, A100040.P18027148591080727485.a, A100040.P576159871325661819.a] []

end A100040

/-! ## A100040.P10567963353669525322

`a(n-1)+4*n-1` with `a(0)=-5`
-/

namespace A100040.P10567963353669525322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-5] fun n a =>
  a (n - 1) + (4 * n : ℤ) - 1

end

end A100040.P10567963353669525322

namespace A100040

/-- `a(n-1)+4*n-1` -/
def P10567963353669525322.Spec : Prop :=
  ∀ n, P10567963353669525322.a n = A100040 n

/-- Found by the tactic `induction_first_order`. -/
theorem P10567963353669525322.correct : P10567963353669525322.Spec := by
  intro n
  induction n with
  | zero => simp [A100040, A100040.P10567963353669525322.a, A100040.P576159871325661819.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A100040, Nat.add_sub_cancel, A100040.P10567963353669525322.a, A100040.P576159871325661819.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A100040

/-! ## A100040.P13516565926506345664

`n-∑[a(n-1)-4]` with `a(0)=5, a(1)=-2`
-/

namespace A100040.P13516565926506345664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, -2] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100040.P13516565926506345664

namespace A100040

/-- `n-∑[a(n-1)-4]` -/
def P13516565926506345664.Spec : Prop :=
  ∀ n, P13516565926506345664.a n = A100040 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13516565926506345664.correct : P13516565926506345664.Spec := by
  sequence_tactic Tactics.keepers_merged [A100040] [A100040.P13516565926506345664.f1, A100040.P13516565926506345664.a, A100040.P576159871325661819.a] []

end A100040

/-! ## A100040.P14490368106674672164

`xor(4-C(2*n+1, 2), -1)`
-/

namespace A100040.P14490368106674672164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (4 - (Nat.choose (2 * n + 1) 2 : ℤ)) (-1)

end

end A100040.P14490368106674672164

namespace A100040

/-- `xor(4-C(2*n+1, 2), -1)` -/
def P14490368106674672164.Spec : Prop :=
  ∀ n, P14490368106674672164.a n = A100040 n

end A100040

/-! ## A100040.P6578734420986831689

`xor(4-n*(2*n+1), -1)`
-/

namespace A100040.P6578734420986831689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (4 - (n * (2 * n + 1) : ℤ)) (-1)

end

end A100040.P6578734420986831689

namespace A100040

/-- `xor(4-n*(2*n+1), -1)` -/
def P6578734420986831689.Spec : Prop :=
  ∀ n, P6578734420986831689.a n = A100040 n

end A100040

/-! ## A100040.P16800649380958486697

`(lcm(2*n+1, 2*n)-10)/2`
-/

namespace A100040.P16800649380958486697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm (2 * n + 1) (2 * n) : ℤ) - 10 : ℚ) / 2

end

end A100040.P16800649380958486697

namespace A100040

/-- `(lcm(2*n+1, 2*n)-10)/2` -/
def P16800649380958486697.Spec : Prop :=
  ∀ n, P16800649380958486697.a n = (A100040 n : ℚ)

end A100040

/-! ## A100040.P394960986529887718

`Δ[∑[C(2*n, 2)]-(n+2)*(n+3)]`
-/

namespace A100040.P394960986529887718
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((n + 2) * (n + 3) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100040.P394960986529887718

namespace A100040

/-- `Δ[∑[C(2*n, 2)]-(n+2)*(n+3)]` -/
def P394960986529887718.Spec : Prop :=
  ∀ n, P394960986529887718.a n = A100040 n

end A100040

/-! ## A100040.P6236962124782965026

`∑[Δ[A046092(abs(1-n))]-1]`
-/

namespace A100040.P6236962124782965026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 |1 - (n : ℤ)|.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100040.P6236962124782965026

namespace A100040

/-- `∑[Δ[A046092(abs(1-n))]-1]` -/
def P6236962124782965026.Spec : Prop :=
  ∀ n, P6236962124782965026.a n = A100040 n

end A100040

/-! ## A100040.P15891243459039632361

`∑[(n-1)*A016969(n)+n]/(n+1)`
-/

namespace A100040.P15891243459039632361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A016969 n + (n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A100040.P15891243459039632361

namespace A100040

/-- `∑[(n-1)*A016969(n)+n]/(n+1)` -/
def P15891243459039632361.Spec : Prop :=
  ∀ n, P15891243459039632361.a n = (A100040 n : ℚ)

end A100040

/-! ## A100040.P4378062527556086183

`∑[4*n-gcd(5, A000040(n+3))]`
-/

namespace A100040.P4378062527556086183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - (Int.gcd 5 (A000040 (n + 3)) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100040.P4378062527556086183

namespace A100040

/-- `∑[4*n-gcd(5, A000040(n+3))]` -/
def P4378062527556086183.Spec : Prop :=
  ∀ n, P4378062527556086183.a n = A100040 n

end A100040

/-! ## A100040.P4619515740050607706

`(8*A000217(n+1)-A008592(n+2)+2)/2`
-/

namespace A100040.P4619515740050607706
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 * A000217 (n + 1) - A008592 (n + 2) + 2 : ℚ) / 2

end

end A100040.P4619515740050607706

namespace A100040

/-- `(8*A000217(n+1)-A008592(n+2)+2)/2` -/
def P4619515740050607706.Spec : Prop :=
  ∀ n, P4619515740050607706.a n = (A100040 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4619515740050607706.correct : P4619515740050607706.Spec := by
  intro n
  simp only [A100040, Nat.add_sub_cancel, A100040.P4619515740050607706.a, A100040.P576159871325661819.a, A000217, A000217.P10269402890581615239.a, A008592, A008592.P4981059802862696142.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100040

/-! ## A100040.P4126247232807535668

`Δ[A005900(n)-A046691(n+3)]`
-/

namespace A100040.P4126247232807535668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n - A046691 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100040.P4126247232807535668

namespace A100040

/-- `Δ[A005900(n)-A046691(n+3)]` -/
def P4126247232807535668.Spec : Prop :=
  ∀ n, P4126247232807535668.a n = A100040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4126247232807535668.correct : P4126247232807535668.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100040] [A100040.P4126247232807535668.f1, A100040.P4126247232807535668.a, A100040.P576159871325661819.a] [A005900, A005900.P11090799480023705185.a, A046691, A046691.P4440521238781218067.a]

end A100040

/-! ## A100040.P3615668603666643751

`Δ[A005900(n)-(A000096(n+4)+7)]`
-/

namespace A100040.P3615668603666643751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n - (A000096 (n + 4) + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100040.P3615668603666643751

namespace A100040

/-- `Δ[A005900(n)-(A000096(n+4)+7)]` -/
def P3615668603666643751.Spec : Prop :=
  ∀ n, P3615668603666643751.a n = A100040 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3615668603666643751.correct : P3615668603666643751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100040] [A100040.P3615668603666643751.f1, A100040.P3615668603666643751.a, A100040.P576159871325661819.a] [A000096, A000096.P6925830517264718723.a, A005900, A005900.P11090799480023705185.a]

end A100040

/-! ## A100040.P872855294269800283

`∑[record[A157142(n+1)-2]]`
-/

namespace A100040.P872855294269800283
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157142 (n + 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100040.P872855294269800283

namespace A100040

/-- `∑[record[A157142(n+1)-2]]` -/
def P872855294269800283.Spec : Prop :=
  ∀ n, P872855294269800283.a n = A100040 n

end A100040

/-!
# A100041: a(n) = 2*n^2 + n - 7.

The programs for A100041, the canonical program `A100041.P81806741470320488` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100041 has offset 0).

The definition of A100041 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n²+n-7` (program `A100041.P81806741470320488`, by `A100041.P81806741470320488.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100041.P81806741470320488

`2*n²+n-7`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100041

/-- `2*n²+n-7` -/
def P81806741470320488.Spec : Prop :=
  ∀ n, P81806741470320488.a n = A100041 n

theorem P81806741470320488.correct : P81806741470320488.Spec := by
  intro n
  simp only [A100041]

end A100041

/-! ## A100041.P7578349300246142974

`ogf((-7+17x-6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A100041.P7578349300246142974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-7, 17, -6] [1, -3, 3, -1] n

end

end A100041.P7578349300246142974

namespace A100041

/-- `ogf((-7+17x-6x^2)/(1-3x+3x^2-x^3))` -/
def P7578349300246142974.Spec : Prop :=
  ∀ n, P7578349300246142974.a n = A100041 n

/-- Found by the tactic `generating_function`. -/
theorem P7578349300246142974.correct : P7578349300246142974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100041, Nat.add_sub_cancel, A100041.P7578349300246142974.a, A100041.P81806741470320488.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100041

/-! ## A100041.P2496310169286398301

`C(Δ[n²], 2)-7`
-/

namespace A100041.P2496310169286398301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2 : ℤ) - 7

end

end A100041.P2496310169286398301

namespace A100041

/-- `C(Δ[n²], 2)-7` -/
def P2496310169286398301.Spec : Prop :=
  ∀ n, P2496310169286398301.a n = A100041 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2496310169286398301.correct : P2496310169286398301.Spec := by
  sequence_tactic Tactics.keepers_merged [A100041] [A100041.P2496310169286398301.f1, A100041.P2496310169286398301.a, A100041.P81806741470320488.a] []

end A100041

/-! ## A100041.P14131076547127137341

`lcm(n, Δ[n²])-7`
-/

namespace A100041.P14131076547127137341
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ) - 7

end

end A100041.P14131076547127137341

namespace A100041

/-- `lcm(n, Δ[n²])-7` -/
def P14131076547127137341.Spec : Prop :=
  ∀ n, P14131076547127137341.a n = A100041 n

end A100041

/-! ## A100041.P11438827263146067142

`record[C(xor(1, n), 2)-7]`
-/

namespace A100041.P11438827263146067142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (Nat.xor 1 n) 2 : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100041.P11438827263146067142

namespace A100041

/-- `record[C(xor(1, n), 2)-7]` -/
def P11438827263146067142.Spec : Prop :=
  ∀ n, P11438827263146067142.a n = A100041 n

end A100041

/-! ## A100041.P4099265771314659180

`∑[4+a(n-1)]` with `a(0)=-7, a(1)=3`
-/

namespace A100041.P4099265771314659180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-7, 3] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100041.P4099265771314659180

namespace A100041

/-- `∑[4+a(n-1)]` -/
def P4099265771314659180.Spec : Prop :=
  ∀ n, P4099265771314659180.a n = A100041 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P4099265771314659180.correct : P4099265771314659180.Spec := by
  sequence_tactic Tactics.offset_window_closers [A100041] [A100041.P4099265771314659180.f1, A100041.P4099265771314659180.a, A100041.P81806741470320488.a] []

end A100041

/-! ## A100041.P8722719712663374004

`xor((n+2)*(3-2*n), -1)`
-/

namespace A100041.P8722719712663374004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((n + 2 : ℤ) * (3 - (2 * n : ℤ))) (-1)

end

end A100041.P8722719712663374004

namespace A100041

/-- `xor((n+2)*(3-2*n), -1)` -/
def P8722719712663374004.Spec : Prop :=
  ∀ n, P8722719712663374004.a n = A100041 n

end A100041

/-! ## A100041.P16341374643870262091

`floor(n-5-∑[a(n-1)-4])` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A100041.P16341374643870262091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 5 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100041.P16341374643870262091

namespace A100041

/-- `floor(n-5-∑[a(n-1)-4])` -/
def P16341374643870262091.Spec : Prop :=
  ∀ n, P16341374643870262091.a n = A100041 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16341374643870262091.correct : P16341374643870262091.Spec := by
  sequence_tactic Tactics.keepers_merged [A100041] [A100041.P16341374643870262091.f1, A100041.P16341374643870262091.a, A100041.P81806741470320488.a] []

end A100041

/-! ## A100041.P17272322757207414230

`Δ[∑[C(2*n, 2)]-n*(n+7)]`
-/

namespace A100041.P17272322757207414230
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n * (n + 7) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100041.P17272322757207414230

namespace A100041

/-- `Δ[∑[C(2*n, 2)]-n*(n+7)]` -/
def P17272322757207414230.Spec : Prop :=
  ∀ n, P17272322757207414230.a n = A100041 n

end A100041

/-! ## A100041.P10801444216118173651

`(A054569(n+1)-15)/2`
-/

namespace A100041.P10801444216118173651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054569 (n + 1) - 15 : ℚ) / 2

end

end A100041.P10801444216118173651

namespace A100041

/-- `(A054569(n+1)-15)/2` -/
def P10801444216118173651.Spec : Prop :=
  ∀ n, P10801444216118173651.a n = (A100041 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10801444216118173651.correct : P10801444216118173651.Spec := by
  intro n
  simp only [A100041, Nat.add_sub_cancel, A100041.P10801444216118173651.a, A100041.P81806741470320488.a, A054569, A054569.P15731719506517451756.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A100041

/-! ## A100041.P7052390304521213847

`floor(A058331(n)+cot(3)+n)`
-/

namespace A100041.P7052390304521213847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A058331 n : ℝ) + (Real.cot (3 : ℝ) + (n : ℝ))⌋

end

end A100041.P7052390304521213847

namespace A100041

/-- `floor(A058331(n)+cot(3)+n)` -/
def P7052390304521213847.Spec : Prop :=
  ∀ n, P7052390304521213847.a n = A100041 n

end A100041

/-! ## A100041.P11501916381490077118

`∑[A033581(n)-7]/(n+1)`
-/

namespace A100041.P11501916381490077118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n - 7

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A100041.P11501916381490077118

namespace A100041

/-- `∑[A033581(n)-7]/(n+1)` -/
def P11501916381490077118.Spec : Prop :=
  ∀ n, P11501916381490077118.a n = (A100041 n : ℚ)

end A100041

/-! ## A100041.P11603022684481734981

`Δ[A006331(n)-A140673(n)]`
-/

namespace A100041.P11603022684481734981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 n - A140673 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100041.P11603022684481734981

namespace A100041

/-- `Δ[A006331(n)-A140673(n)]` -/
def P11603022684481734981.Spec : Prop :=
  ∀ n, P11603022684481734981.a n = A100041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11603022684481734981.correct : P11603022684481734981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100041] [A100041.P11603022684481734981.f1, A100041.P11603022684481734981.a, A100041.P81806741470320488.a] [A006331, A006331.P17861476964948562924.a, A140673, A140673.P2699349939488236431.a]

end A100041

/-! ## A100041.P17390265021669916594

`Δ[A005900(n)-A000217(n+7)]`
-/

namespace A100041.P17390265021669916594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n - A000217 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100041.P17390265021669916594

namespace A100041

/-- `Δ[A005900(n)-A000217(n+7)]` -/
def P17390265021669916594.Spec : Prop :=
  ∀ n, P17390265021669916594.a n = A100041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17390265021669916594.correct : P17390265021669916594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100041] [A100041.P17390265021669916594.f1, A100041.P17390265021669916594.a, A100041.P81806741470320488.a] [A000217, A000217.P10269402890581615239.a, A005900, A005900.P11090799480023705185.a]

end A100041

/-! ## A100041.P13750728081865809497

`Δ[A174723(n+1)-A084849(n+2)]`
-/

namespace A100041.P13750728081865809497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174723 (n + 1) - A084849 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100041.P13750728081865809497

namespace A100041

/-- `Δ[A174723(n+1)-A084849(n+2)]` -/
def P13750728081865809497.Spec : Prop :=
  ∀ n, P13750728081865809497.a n = A100041 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13750728081865809497.correct : P13750728081865809497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100041] [A100041.P13750728081865809497.f1, A100041.P13750728081865809497.a, A100041.P81806741470320488.a] [A084849, A084849.P10620509709519408572.a, A174723, A174723.P2806079014507555104.a]

end A100041

/-! ## A100041.P14142767340195987616

`Δ[A005900(n)-A000124(n+7)]`
-/

namespace A100041.P14142767340195987616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n - A000124 (n + 7)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100041.P14142767340195987616

namespace A100041

/-- `Δ[A005900(n)-A000124(n+7)]` -/
def P14142767340195987616.Spec : Prop :=
  ∀ n, P14142767340195987616.a n = A100041 n

end A100041

/-! ## A100041.P17472289269704147666

`record[(∑[n]+1)*char[2*n]-8]`
-/

namespace A100041.P17472289269704147666
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j + 1) * (if ∃ j, f3 j = n then 1 else 0) : ℕ) : ℤ) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100041.P17472289269704147666

namespace A100041

/-- `record[(∑[n]+1)*char[2*n]-8]` -/
def P17472289269704147666.Spec : Prop :=
  ∀ n, P17472289269704147666.a n = A100041 n

end A100041

/-!
# A100042: a(n) = prime(n)*2^prime(n).

The programs for A100042, the canonical program `A100042.P11235407234197316096` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100042 has offset 1).

The definition of A100042 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A100042.anchor (n : ℕ) : (A100042 (n + 1) : ℚ) = (A000040 (n + 1) : ℚ) * (2 : ℚ) ^ (A000040 (n + 1) : ℤ)` in `Proof.A100.A100042`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100042.P11235407234197316096

`A000040(n+1)*2^A000040(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100042

/-- `A000040(n+1)*2^A000040(n+1)` -/
def P11235407234197316096.Spec : Prop :=
  ∀ n, P11235407234197316096.a n = (A100042 (n + 1) : ℚ)

end A100042

/-! ## A100042.P14467120207954046668

`record[∑{p}[n+2, #*2^#]]`
-/

namespace A100042.P14467120207954046668
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p * 2 ^ p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100042.P14467120207954046668

namespace A100042

/-- `record[∑{p}[n+2, #*2^#]]` -/
def P14467120207954046668.Spec : Prop :=
  ∀ n, (P14467120207954046668.a n : ℤ) = A100042 (n + 1)

end A100042

/-! ## A100042.P7373145146818379391

`A099051(1+n)+1`
-/

namespace A100042.P7373145146818379391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099051 (1 + n) + 1

end

end A100042.P7373145146818379391

namespace A100042

/-- `A099051(1+n)+1` -/
def P7373145146818379391.Spec : Prop :=
  ∀ n, P7373145146818379391.a n = A100042 (n + 1)

end A100042

/-! ## A100042.P8265448764730001258

`A098773(n+1)-1`
-/

namespace A100042.P8265448764730001258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098773 (n + 1) - 1

end

end A100042.P8265448764730001258

namespace A100042

/-- `A098773(n+1)-1` -/
def P8265448764730001258.Spec : Prop :=
  ∀ n, P8265448764730001258.a n = A100042 (n + 1)

end A100042

/-! ## A100042.P1341161837985140656

`2*A299795(1+n)`
-/

namespace A100042.P1341161837985140656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A299795 (1 + n)

end

end A100042.P1341161837985140656

namespace A100042

/-- `2*A299795(1+n)` -/
def P1341161837985140656.Spec : Prop :=
  ∀ n, P1341161837985140656.a n = A100042 (n + 1)

end A100042

/-! ## A100042.P10184526834366345318

`∑{p}[A000040(n+1), #*2^#]`
-/

namespace A100042.P10184526834366345318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p * 2 ^ p

end

end A100042.P10184526834366345318

namespace A100042

/-- `∑{p}[A000040(n+1), #*2^#]` -/
def P10184526834366345318.Spec : Prop :=
  ∀ n, (P10184526834366345318.a n : ℤ) = A100042 (n + 1)

end A100042

/-! ## A100042.P10330645793295962124

`record[(n+2)*2^A006530(n+2)]`
-/

namespace A100042.P10330645793295962124
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * (2 : ℚ) ^ (A006530 (n + 2) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100042.P10330645793295962124

namespace A100042

/-- `record[(n+2)*2^A006530(n+2)]` -/
def P10330645793295962124.Spec : Prop :=
  ∀ n, P10330645793295962124.a n = (A100042 (n + 1) : ℚ)

end A100042

/-! ## A100042.P15744537795978324780

`record[(n+2)*2^A020639(n+2)]`
-/

namespace A100042.P15744537795978324780
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) * (2 : ℚ) ^ (A020639 (n + 2) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100042.P15744537795978324780

namespace A100042

/-- `record[(n+2)*2^A020639(n+2)]` -/
def P15744537795978324780.Spec : Prop :=
  ∀ n, P15744537795978324780.a n = (A100042 (n + 1) : ℚ)

end A100042

/-! ## A100042.P5412037518153446546

`A036289(A000040(n+1))`
-/

namespace A100042.P5412037518153446546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 (A000040 (n + 1)).toNat

end

end A100042.P5412037518153446546

namespace A100042

/-- `A036289(A000040(n+1))` -/
def P5412037518153446546.Spec : Prop :=
  ∀ n, P5412037518153446546.a n = A100042 (n + 1)

end A100042

/-! ## A100042.P3149561227635612036

`A097064(A008864(n+1))`
-/

namespace A100042.P3149561227635612036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 (A008864 (n + 1)).toNat

end

end A100042.P3149561227635612036

namespace A100042

/-- `A097064(A008864(n+1))` -/
def P3149561227635612036.Spec : Prop :=
  ∀ n, P3149561227635612036.a n = A100042 (n + 1)

end A100042

/-!
# A100043: a(n) = (3*n-1)!.

The programs for A100043, the canonical program `A100043.P8925342547488593121` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100043 has offset 1).

The definition of A100043 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*(n+1)-1)!` (program `A100043.P8925342547488593121`, by `A100043.P8925342547488593121.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100043.P8925342547488593121

`(3*(n+1)-1)!`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100043

/-- `(3*(n+1)-1)!` -/
def P8925342547488593121.Spec : Prop :=
  ∀ n, (P8925342547488593121.a n : ℤ) = A100043 (n + 1)

theorem P8925342547488593121.correct : P8925342547488593121.Spec := by
  intro n
  simp only [A100043, Nat.add_sub_cancel]

end A100043

/-! ## A100043.P9991294943488260283

`lcm(2, (Δ[n²]+n+1)!)`
-/

namespace A100043.P9991294943488260283
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n + 1 : ℤ)).toNat)

end

end A100043.P9991294943488260283

namespace A100043

/-- `lcm(2, (Δ[n²]+n+1)!)` -/
def P9991294943488260283.Spec : Prop :=
  ∀ n, (P9991294943488260283.a n : ℤ) = A100043 (n + 1)

end A100043

/-! ## A100043.P18202607416880178013

`record[(n+2+dr(n)+n)!]`
-/

namespace A100043.P18202607416880178013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 2 + (SequenceMachineLib.digitalRoot (n : ℤ) + n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100043.P18202607416880178013

namespace A100043

/-- `record[(n+2+dr(n)+n)!]` -/
def P18202607416880178013.Spec : Prop :=
  ∀ n, (P18202607416880178013.a n : ℤ) = A100043 (n + 1)

end A100043

/-! ## A100043.P14733591455184826671

`record[(gcd(3, n+2)+n+1)!]`
-/

namespace A100043.P14733591455184826671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.gcd 3 (n + 2) + (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100043.P14733591455184826671

namespace A100043

/-- `record[(gcd(3, n+2)+n+1)!]` -/
def P14733591455184826671.Spec : Prop :=
  ∀ n, (P14733591455184826671.a n : ℤ) = A100043 (n + 1)

end A100043

/-! ## A100043.P11972104165266900588

`record[((n²-1)%Δ[n²]+2)!]`
-/

namespace A100043.P11972104165266900588
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.tmod ((n ^ 2 : ℤ) - 1) ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100043.P11972104165266900588

namespace A100043

/-- `record[((n²-1)%Δ[n²]+2)!]` -/
def P11972104165266900588.Spec : Prop :=
  ∀ n, (P11972104165266900588.a n : ℤ) = A100043 (n + 1)

end A100043

/-!
# A100047: A Chebyshev transform of the Fibonacci numbers.

The programs for A100047, the canonical program `A100047.P5020897337373153072` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100047 has offset 0).

The definition of A100047 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100047.P5020897337373153072

`ogf((x-x^3)/(1-x+x^2-x^3+x^4))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100047

/-- `ogf((x-x^3)/(1-x+x^2-x^3+x^4))` -/
def P5020897337373153072.Spec : Prop :=
  ∀ n, P5020897337373153072.a n = A100047 n

theorem P5020897337373153072.correct : P5020897337373153072.Spec := by
  intro n
  simp only [A100047]

end A100047

/-!
# A100048: A Chebyshev transform of the Pell numbers.

The programs for A100048, the canonical program `A100048.P13956110710116001576` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100048 has offset 0).

The definition of A100048 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100048.P3920389614748225663

`ogf((x-x^3)/(1-2x+x^2-2x^3+x^4))`
-/

namespace A100048.P3920389614748225663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1] [1, -2, 1, -2, 1] n

end

end A100048.P3920389614748225663

namespace A100048

/-- `ogf((x-x^3)/(1-2x+x^2-2x^3+x^4))` -/
def P3920389614748225663.Spec : Prop :=
  ∀ n, P3920389614748225663.a n = A100048 n

/-- Found by the tactic `generating_function`. -/
theorem P3920389614748225663.correct : P3920389614748225663.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100048, Nat.add_sub_cancel, A100048.P3920389614748225663.a, A100048.P13956110710116001576.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100048

/-! ## A100048.P13956110710116001576

`2*a(n-1)-a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=2`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100048

/-- `2*a(n-1)-a(n-2)+2*a(n-3)-a(n-4)` -/
def P13956110710116001576.Spec : Prop :=
  ∀ n, P13956110710116001576.a n = A100048 n

theorem P13956110710116001576.correct : P13956110710116001576.Spec := by
  intro n
  simp only [A100048]

end A100048

/-! ## A100048.P8256723448021565786

`A045626(n)-A027674(n)`
-/

namespace A100048.P8256723448021565786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045626 n - A027674 n

end

end A100048.P8256723448021565786

namespace A100048

/-- `A045626(n)-A027674(n)` -/
def P8256723448021565786.Spec : Prop :=
  ∀ n, P8256723448021565786.a n = A100048 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8256723448021565786.correct : P8256723448021565786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100048] [A100048.P8256723448021565786.a, A100048.P13956110710116001576.a] [A027674, A027674.P14607552039919879899.a, A045626, A045626.P11809376648633099556.a]

end A100048

/-! ## A100048.P11728707680336768974

`A112575(n)-A112575(A289207(n))`
-/

namespace A100048.P11728707680336768974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 n - A112575 (A289207 n).toNat

end

end A100048.P11728707680336768974

namespace A100048

/-- `A112575(n)-A112575(A289207(n))` -/
def P11728707680336768974.Spec : Prop :=
  ∀ n, P11728707680336768974.a n = A100048 n

end A100048

/-! ## A100048.P15931710307739191450

`A183324(n+1)-A118870(n)`
-/

namespace A100048.P15931710307739191450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183324 (n + 1) - A118870 n

end

end A100048.P15931710307739191450

namespace A100048

/-- `A183324(n+1)-A118870(n)` -/
def P15931710307739191450.Spec : Prop :=
  ∀ n, P15931710307739191450.a n = A100048 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15931710307739191450.correct : P15931710307739191450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100048] [A100048.P15931710307739191450.a, A100048.P13956110710116001576.a] [A118870, A118870.P5488737142856365502.a, A183324, A183324.P6500009440408032523.a, A288380, A288380.P11868395335621616048.a]

end A100048

/-! ## A100048.P17365568954979114912

`A288380(n)-(A118870(n)+1)`
-/

namespace A100048.P17365568954979114912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288380 n - (A118870 n + 1)

end

end A100048.P17365568954979114912

namespace A100048

/-- `A288380(n)-(A118870(n)+1)` -/
def P17365568954979114912.Spec : Prop :=
  ∀ n, P17365568954979114912.a n = A100048 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17365568954979114912.correct : P17365568954979114912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100048] [A100048.P17365568954979114912.a, A100048.P13956110710116001576.a] [A118870, A118870.P5488737142856365502.a, A288380, A288380.P11868395335621616048.a]

end A100048

/-! ## A100048.P2476554325990636520

`A183324(1-(n-2*n))%A118870(n)`
-/

namespace A100048.P2476554325990636520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183324 (1 - ((n : ℤ) - (2 * n : ℤ))).toNat) (A118870 n)

end

end A100048.P2476554325990636520

namespace A100048

/-- `A183324(1-(n-2*n))%A118870(n)` -/
def P2476554325990636520.Spec : Prop :=
  ∀ n, P2476554325990636520.a n = A100048 n

end A100048

/-! ## A100048.P10969247761314692511

`A112575(n)+A367400(n)-A118870(n)`
-/

namespace A100048.P10969247761314692511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 n + (A367400 n - A118870 n)

end

end A100048.P10969247761314692511

namespace A100048

/-- `A112575(n)+A367400(n)-A118870(n)` -/
def P10969247761314692511.Spec : Prop :=
  ∀ n, P10969247761314692511.a n = A100048 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P10969247761314692511.correct : P10969247761314692511.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100048] [A100048.P10969247761314692511.a, A100048.P13956110710116001576.a] [A112575, A112575.P15248625132262373415.a, A118870, A118870.P5488737142856365502.a, A367400, A367400.P12110256212531602540.a]

end A100048

/-! ## A100048.P10503924817856602774

`A033305(n+1)+record[A033305(n)]-A118870(n)`
-/

namespace A100048.P10503924817856602774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A118870 n

end

end A100048.P10503924817856602774

namespace A100048

/-- `A033305(n+1)+record[A033305(n)]-A118870(n)` -/
def P10503924817856602774.Spec : Prop :=
  ∀ n, P10503924817856602774.a n = A100048 n

end A100048

/-! ## A100048.P15517074555268752667

`A033305(n+1)+A033305(n+2)-A118870(n)`
-/

namespace A100048.P15517074555268752667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033305 (n + 1) + A033305 (n + 2) - A118870 n

end

end A100048.P15517074555268752667

namespace A100048

/-- `A033305(n+1)+A033305(n+2)-A118870(n)` -/
def P15517074555268752667.Spec : Prop :=
  ∀ n, P15517074555268752667.a n = A100048 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15517074555268752667.correct : P15517074555268752667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100048] [A100048.P15517074555268752667.a, A100048.P13956110710116001576.a] [A033305, A033305.P874355326494320662.a, A118870, A118870.P5488737142856365502.a]

end A100048

/-! ## A100048.P11732147382026534762

`Δ[A112575(n+2)]-A118870(n)`
-/

namespace A100048.P11732147382026534762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112575 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A118870 n

end

end A100048.P11732147382026534762

namespace A100048

/-- `Δ[A112575(n+2)]-A118870(n)` -/
def P11732147382026534762.Spec : Prop :=
  ∀ n, P11732147382026534762.a n = A100048 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11732147382026534762.correct : P11732147382026534762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100048] [A100048.P11732147382026534762.f1, A100048.P11732147382026534762.a, A100048.P13956110710116001576.a] [A112575, A112575.P15248625132262373415.a, A118870, A118870.P5488737142856365502.a]

end A100048

/-!
# A100049: A Chebyshev transform of the Padovan numbers.

The programs for A100049, the canonical program `A100049.P10818015984579851473` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100049 has offset 0).

The definition of A100049 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100049.P10818015984579851473

`ogf((1+x^2-x^4-x^6)/(1+2x^2-x^3+2x^4+x^6))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100049

/-- `ogf((1+x^2-x^4-x^6)/(1+2x^2-x^3+2x^4+x^6))` -/
def P10818015984579851473.Spec : Prop :=
  ∀ n, P10818015984579851473.a n = A100049 n

theorem P10818015984579851473.correct : P10818015984579851473.Spec := by
  intro n
  simp only [A100049]

end A100049

/-!
# A100050: A Chebyshev transform of n.

The programs for A100050, the canonical program `A100050.P9619698012909193927` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100050 has offset 0).

The definition of A100050 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100050.P5299391345512122403

`ogf((x-x^3)/(1-2x+3x^2-2x^3+x^4))`
-/

namespace A100050.P5299391345512122403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1] [1, -2, 3, -2, 1] n

end

end A100050.P5299391345512122403

namespace A100050

/-- `ogf((x-x^3)/(1-2x+3x^2-2x^3+x^4))` -/
def P5299391345512122403.Spec : Prop :=
  ∀ n, P5299391345512122403.a n = A100050 n

/-- Found by the tactic `generating_function`. -/
theorem P5299391345512122403.correct : P5299391345512122403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100050, Nat.add_sub_cancel, A100050.P5299391345512122403.a, A100050.P9619698012909193927.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100050

/-! ## A100050.P9619698012909193927

`2*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=0`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100050

/-- `2*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` -/
def P9619698012909193927.Spec : Prop :=
  ∀ n, P9619698012909193927.a n = A100050 n

theorem P9619698012909193927.correct : P9619698012909193927.Spec := by
  intro n
  simp only [A100050]

end A100050

/-! ## A100050.P12794161904365640934

`n*round(sin(n%6))`
-/

namespace A100050.P12794161904365640934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * SequenceMachineLib.roundAway (Real.sin ((n % 6 : ℕ) : ℝ))

end

end A100050.P12794161904365640934

namespace A100050

/-- `n*round(sin(n%6))` -/
def P12794161904365640934.Spec : Prop :=
  ∀ n, P12794161904365640934.a n = A100050 n

end A100050

/-! ## A100050.P9459900906847381518

`n*round(cos((1-n)%6))`
-/

namespace A100050.P9459900906847381518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * SequenceMachineLib.roundAway (Real.cos (Int.tmod (1 - (n : ℤ)) 6 : ℝ))

end

end A100050.P9459900906847381518

namespace A100050

/-- `n*round(cos((1-n)%6))` -/
def P9459900906847381518.Spec : Prop :=
  ∀ n, P9459900906847381518.a n = A100050 n

end A100050

/-! ## A100050.P14664720473664523507

`n*(∑[ogf(1/(1-x+x^2))]-1)`
-/

namespace A100050.P14664720473664523507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A100050.P14664720473664523507

namespace A100050

/-- `n*(∑[ogf(1/(1-x+x^2))]-1)` -/
def P14664720473664523507.Spec : Prop :=
  ∀ n, P14664720473664523507.a n = A100050 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14664720473664523507.correct : P14664720473664523507.Spec := by
  sequence_tactic Tactics.keepers_merged [A100050] [A100050.P14664720473664523507.f1, A100050.P14664720473664523507.a, A100050.P9619698012909193927.a] []

end A100050

/-! ## A100050.P2123479779097768504

`n*((gcd(n, ∑[n])+1)%3-1)`
-/

namespace A100050.P2123479779097768504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((((Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) + 1) % 3 : ℕ) : ℤ) - 1)

end

end A100050.P2123479779097768504

namespace A100050

/-- `n*((gcd(n, ∑[n])+1)%3-1)` -/
def P2123479779097768504.Spec : Prop :=
  ∀ n, P2123479779097768504.a n = A100050 n

end A100050

/-! ## A100050.P12967273664511975080

`n*∑[a(n-1)-a(n-2)]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A100050.P12967273664511975080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100050.P12967273664511975080

namespace A100050

/-- `n*∑[a(n-1)-a(n-2)]` -/
def P12967273664511975080.Spec : Prop :=
  ∀ n, P12967273664511975080.a n = A100050 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12967273664511975080.correct : P12967273664511975080.Spec := by
  sequence_tactic Tactics.keepers_merged [A100050] [A100050.P12967273664511975080.f1, A100050.P12967273664511975080.a, A100050.P9619698012909193927.a] []

end A100050

/-! ## A100050.P17317244952749944544

`n*(1-∑{e}[4-a(n-3), #])` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2`
-/

namespace A100050.P17317244952749944544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2] fun n f1 =>
  4 - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (1 - ((∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p : ℕ) : ℤ))

end

end A100050.P17317244952749944544

namespace A100050

/-- `n*(1-∑{e}[4-a(n-3), #])` -/
def P17317244952749944544.Spec : Prop :=
  ∀ n, P17317244952749944544.a n = A100050 n

end A100050

/-! ## A100050.P15880508000502683103

`n*(a(n-1)-2*a(n-2))%3` with `a(0)=0, a(1)=1`
-/

namespace A100050.P15880508000502683103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (n : ℤ) * Int.tmod (a (n - 1) - 2 * a (n - 2)) 3

end

end A100050.P15880508000502683103

namespace A100050

/-- `n*(a(n-1)-2*a(n-2))%3` -/
def P15880508000502683103.Spec : Prop :=
  ∀ n, P15880508000502683103.a n = A100050 n

end A100050

/-! ## A100050.P2242018281299086831

`n*A128834(n)`
-/

namespace A100050.P2242018281299086831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A128834 n

end

end A100050.P2242018281299086831

namespace A100050

/-- `n*A128834(n)` -/
def P2242018281299086831.Spec : Prop :=
  ∀ n, P2242018281299086831.a n = A100050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2242018281299086831.correct : P2242018281299086831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100050] [A100050.P2242018281299086831.a, A100050.P9619698012909193927.a] [A128834, A128834.P4430347604004376390.a]

end A100050

/-! ## A100050.P4834951839171001299

`n*A163806(n)`
-/

namespace A100050.P4834951839171001299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A163806 n

end

end A100050.P4834951839171001299

namespace A100050

/-- `n*A163806(n)` -/
def P4834951839171001299.Spec : Prop :=
  ∀ n, P4834951839171001299.a n = A100050 n

end A100050

/-! ## A100050.P13261761866274236005

`n*(A164965(n)-1)`
-/

namespace A100050.P13261761866274236005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A164965 n - 1)

end

end A100050.P13261761866274236005

namespace A100050

/-- `n*(A164965(n)-1)` -/
def P13261761866274236005.Spec : Prop :=
  ∀ n, P13261761866274236005.a n = A100050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13261761866274236005.correct : P13261761866274236005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100050] [A100050.P13261761866274236005.a, A100050.P9619698012909193927.a] [A164965, A164965.P3335458585991084627.a]

end A100050

/-! ## A100050.P8692369874461146983

`n/2*A184334(n)`
-/

namespace A100050.P8692369874461146983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A184334 n : ℚ)

end

end A100050.P8692369874461146983

namespace A100050

/-- `n/2*A184334(n)` -/
def P8692369874461146983.Spec : Prop :=
  ∀ n, P8692369874461146983.a n = (A100050 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8692369874461146983.correct : P8692369874461146983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100050] [A100050.P8692369874461146983.a, A100050.P9619698012909193927.a] [A184334, A184334.P1266956492677702501.a]

end A100050

/-! ## A100050.P1863949805821944672

`n/3*A084103(n)`
-/

namespace A100050.P1863949805821944672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3 * (A084103 n : ℚ)

end

end A100050.P1863949805821944672

namespace A100050

/-- `n/3*A084103(n)` -/
def P1863949805821944672.Spec : Prop :=
  ∀ n, P1863949805821944672.a n = (A100050 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1863949805821944672.correct : P1863949805821944672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100050] [A100050.P1863949805821944672.a, A100050.P9619698012909193927.a] [A084103, A084103.P17100835781425445549.a]

end A100050

/-! ## A100050.P1233075598567182413

`n*round(sin(A010875(n)))`
-/

namespace A100050.P1233075598567182413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * SequenceMachineLib.roundAway (Real.sin (A010875 n : ℝ))

end

end A100050.P1233075598567182413

namespace A100050

/-- `n*round(sin(A010875(n)))` -/
def P1233075598567182413.Spec : Prop :=
  ∀ n, P1233075598567182413.a n = A100050 n

end A100050

/-! ## A100050.P3612151738664259446

`n*(∑[A010892(n)]-1)`
-/

namespace A100050.P3612151738664259446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A100050.P3612151738664259446

namespace A100050

/-- `n*(∑[A010892(n)]-1)` -/
def P3612151738664259446.Spec : Prop :=
  ∀ n, P3612151738664259446.a n = A100050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3612151738664259446.correct : P3612151738664259446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100050] [A100050.P3612151738664259446.f1, A100050.P3612151738664259446.a, A100050.P9619698012909193927.a] [A010892, A010892.P4802983290749115514.a]

end A100050

/-! ## A100050.P4318200945499992779

`n/2*∑[A257076(n)]`
-/

namespace A100050.P4318200945499992779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257076 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A100050.P4318200945499992779

namespace A100050

/-- `n/2*∑[A257076(n)]` -/
def P4318200945499992779.Spec : Prop :=
  ∀ n, P4318200945499992779.a n = (A100050 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4318200945499992779.correct : P4318200945499992779.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100050] [A100050.P4318200945499992779.f1, A100050.P4318200945499992779.a, A100050.P9619698012909193927.a] [A257076, A257076.P14930900354382646488.a]

end A100050

/-! ## A100050.P10324251779997369862

`n*(n-∑[A021823(n)])`
-/

namespace A100050.P10324251779997369862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021823 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100050.P10324251779997369862

namespace A100050

/-- `n*(n-∑[A021823(n)])` -/
def P10324251779997369862.Spec : Prop :=
  ∀ n, P10324251779997369862.a n = A100050 n

end A100050

/-! ## A100050.P5606686011765331117

`gcd(n, ∑[n])*A186809(n)`
-/

namespace A100050.P5606686011765331117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) * A186809 n

end

end A100050.P5606686011765331117

namespace A100050

/-- `gcd(n, ∑[n])*A186809(n)` -/
def P5606686011765331117.Spec : Prop :=
  ∀ n, P5606686011765331117.a n = A100050 n

end A100050

/-! ## A100050.P3901689486450034069

`n*(1-A030118(n)+n)`
-/

namespace A100050.P3901689486450034069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (1 - A030118 n + (n : ℤ))

end

end A100050.P3901689486450034069

namespace A100050

/-- `n*(1-A030118(n)+n)` -/
def P3901689486450034069.Spec : Prop :=
  ∀ n, P3901689486450034069.a n = A100050 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3901689486450034069.correct : P3901689486450034069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100050] [A100050.P3901689486450034069.a, A100050.P9619698012909193927.a] [A030118, A030118.P6436773226617813877.a]

end A100050

/-!
# A100051: A Chebyshev transform of 1,1,1,...

The programs for A100051, the canonical program `A100051.P2524829308642187681` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100051 has offset 0).

The definition of A100051 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100051.P2524829308642187681

`ogf((1-x^2)/(1-x+x^2))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100051

/-- `ogf((1-x^2)/(1-x+x^2))` -/
def P2524829308642187681.Spec : Prop :=
  ∀ n, P2524829308642187681.a n = A100051 n

theorem P2524829308642187681.correct : P2524829308642187681.Spec := by
  intro n
  simp only [A100051]

end A100051

/-!
# A100052: A Chebyshev transform of the odd numbers.

The programs for A100052, the canonical program `A100052.P5948352671181927295` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100052 has offset 0).

The definition of A100052 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100052.P9207230666120096883

`ogf((1+x-x^3-x^4)/(1-2x+3x^2-2x^3+x^4))`
-/

namespace A100052.P9207230666120096883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, -1, -1] [1, -2, 3, -2, 1] n

end

end A100052.P9207230666120096883

namespace A100052

/-- `ogf((1+x-x^3-x^4)/(1-2x+3x^2-2x^3+x^4))` -/
def P9207230666120096883.Spec : Prop :=
  ∀ n, P9207230666120096883.a n = A100052 n

/-- Found by the tactic `generating_function`. -/
theorem P9207230666120096883.correct : P9207230666120096883.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100052, Nat.add_sub_cancel, A100052.P9207230666120096883.a, A100052.P5948352671181927295.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A100052

/-! ## A100052.P5948352671181927295

`2*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=3, a(3)=-2, a(4)=-9`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100052

/-- `2*a(n-1)-3*a(n-2)+2*a(n-3)-a(n-4)` -/
def P5948352671181927295.Spec : Prop :=
  ∀ n, P5948352671181927295.a n = A100052 n

theorem P5948352671181927295.correct : P5948352671181927295.Spec := by
  intro n
  simp only [A100052]

end A100052

/-! ## A100052.P16641517073481192361

`A228936(round(2*n/3))`
-/

namespace A100052.P16641517073481192361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228936 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A100052.P16641517073481192361

namespace A100052

/-- `A228936(round(2*n/3))` -/
def P16641517073481192361.Spec : Prop :=
  ∀ n, P16641517073481192361.a n = A100052 n

end A100052

/-! ## A100052.P3985356851701643968

`A100051(n)+2*A100050(n)`
-/

namespace A100052.P3985356851701643968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100051 n + 2 * A100050 n

end

end A100052.P3985356851701643968

namespace A100052

/-- `A100051(n)+2*A100050(n)` -/
def P3985356851701643968.Spec : Prop :=
  ∀ n, P3985356851701643968.a n = A100052 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3985356851701643968.correct : P3985356851701643968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100052] [A100052.P3985356851701643968.a, A100052.P5948352671181927295.a] [A100050, A100050.P9619698012909193927.a, A100051, A100051.P2524829308642187681.a]

end A100052

/-! ## A100052.P13964111915702334686

`∑[(A004275(n)+1)*A010892(n)]`
-/

namespace A100052.P13964111915702334686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004275 n + 1) * A010892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100052.P13964111915702334686

namespace A100052

/-- `∑[(A004275(n)+1)*A010892(n)]` -/
def P13964111915702334686.Spec : Prop :=
  ∀ n, P13964111915702334686.a n = A100052 n

end A100052

/-! ## A100052.P900210902580916162

`∑[A004280(n+1)*A010892(n)]`
-/

namespace A100052.P900210902580916162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (n + 1) * A010892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100052.P900210902580916162

namespace A100052

/-- `∑[A004280(n+1)*A010892(n)]` -/
def P900210902580916162.Spec : Prop :=
  ∀ n, P900210902580916162.a n = A100052 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P900210902580916162.correct : P900210902580916162.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100052] [A100052.P900210902580916162.f1, A100052.P900210902580916162.a, A100052.P5948352671181927295.a] [A004280, A004280.P18251991264162813989.a, A010892, A010892.P4802983290749115514.a]

end A100052

/-! ## A100052.P153900287991673807

`∑[record[A029579(n)]*A010892(n)]`
-/

namespace A100052.P153900287991673807
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * A010892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100052.P153900287991673807

namespace A100052

/-- `∑[record[A029579(n)]*A010892(n)]` -/
def P153900287991673807.Spec : Prop :=
  ∀ n, P153900287991673807.a n = A100052 n

end A100052

/-! ## A100052.P18293209673922009789

`xor(A100050(2*n), A100051(n))`
-/

namespace A100052.P18293209673922009789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A100050 (2 * n)) (A100051 n)

end

end A100052.P18293209673922009789

namespace A100052

/-- `xor(A100050(2*n), A100051(n))` -/
def P18293209673922009789.Spec : Prop :=
  ∀ n, P18293209673922009789.a n = A100052 n

end A100052

/-! ## A100052.P4838804286520351234

`A098106(n)/A011782(n)`
-/

namespace A100052.P4838804286520351234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098106 n : ℚ) / (A011782 n : ℚ)

end

end A100052.P4838804286520351234

namespace A100052

/-- `A098106(n)/A011782(n)` -/
def P4838804286520351234.Spec : Prop :=
  ∀ n, P4838804286520351234.a n = (A100052 n : ℚ)

end A100052

/-!
# A100053: Maximum run of white (or OFF) cells in generation n of the Rule 30 elementary cellular automaton.

The programs for A100053, there is no canonical definition to state claims against.
-/

/-! ## A100053.P8491495387594248395

`A007895(A073711(3*n+1)*A325535(n))`
-/

namespace A100053.P8491495387594248395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A073711 (3 * n + 1) * A325535 n).toNat

end

end A100053.P8491495387594248395

/-!
# A100054: Records in A100053.

The programs for A100054, there is no canonical definition to state claims against.
-/

/-! ## A100054.P6395426899456823162

`record[A100053(n)]`
-/

namespace A100054.P6395426899456823162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100053 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100054.P6395426899456823162

/-! ## A100054.P14367321075344932935

`A100053(A100055(n))`
-/

namespace A100054.P14367321075344932935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100053 (A100055 n).toNat

end

end A100054.P14367321075344932935

/-! ## A100054.P13912707955118120171

`lt[A192182(3*n), A192183(n)²]`
-/

namespace A100054.P13912707955118120171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192182 (3 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192183 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A100054.P13912707955118120171

/-! ## A100054.P6413782042328177839

`lt[A070452(A002375(2*n+3)), A083946(2*n+1)²-n]`
-/

namespace A100054.P6413782042328177839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070452 (A002375 (2 * n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083946 (2 * n + 1) ^ 2 - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A100054.P6413782042328177839

/-!
# A100056: Sum of absolute differences of p(n) defined in A054065.

The programs for A100056, there is no canonical definition to state claims against.
-/

/-! ## A100056.P10278416908776552198

`∑[A246104(n)-A130312(A130312(n+2))]`
-/

namespace A100056.P10278416908776552198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246104 n - A130312 (A130312 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100056.P10278416908776552198

/-! ## A100056.P8154332826212058631

`A001967(A130473(n+2))-A246104(n+1)`
-/

namespace A100056.P8154332826212058631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001967 (A130473 (n + 2)).toNat - A246104 (n + 1)

end

end A100056.P8154332826212058631

/-! ## A100056.P17802350965635719668

`A100057(n+2)-A130312(A130312(n+2))`
-/

namespace A100056.P17802350965635719668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100057 (n + 2) - A130312 (A130312 (n + 2)).toNat

end

end A100056.P17802350965635719668

/-! ## A100056.P10025065541813980854

`∑[2*A130312(n+1)]-A130312(A130312(n+2))`
-/

namespace A100056.P10025065541813980854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A130312 (A130312 (n + 2)).toNat

end

end A100056.P10025065541813980854

/-! ## A100056.P14051944026946454594

`A001967(A130473(n+1))-A130312(A130312(n+2))`
-/

namespace A100056.P14051944026946454594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001967 (A130473 (n + 1)).toNat - A130312 (A130312 (n + 2)).toNat

end

end A100056.P14051944026946454594

/-! ## A100056.P10328251698016330835

`∑[A055389(A072649(n+1))]-A130312(A130312(n+2))`
-/

namespace A100056.P10328251698016330835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 (A072649 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A130312 (A130312 (n + 2)).toNat

end

end A100056.P10328251698016330835

/-!
# A100057: Sum of absolute differences of p(n) defined in A054065, oriented around a clock.

The programs for A100057, there is no canonical definition to state claims against.
-/

/-! ## A100057.P12260684380643102190

`∑[2*A130312(1+n)]`
-/

namespace A100057.P12260684380643102190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A130312 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100057.P12260684380643102190

/-! ## A100057.P14522485949832338427

`∑[2*(A183544(1+n)-n)]`
-/

namespace A100057.P14522485949832338427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A183544 (1 + n) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100057.P14522485949832338427

/-! ## A100057.P11471529240308425815

`∑[2*A000045(floor(log((n+1)²))+1)]`
-/

namespace A100057.P11471529240308425815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 (⌊Real.log ((n + 1) ^ 2 : ℝ)⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100057.P11471529240308425815

/-! ## A100057.P17281449697963587167

`2*(∑[A000045(ceil(log((n+1)²)))]+1)`
-/

namespace A100057.P17281449697963587167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ⌈Real.log ((n + 1) ^ 2 : ℝ)⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A100057.P17281449697963587167

/-! ## A100057.P7950223409371362954

`A001967(A130473(1+n))`
-/

namespace A100057.P7950223409371362954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001967 (A130473 (1 + n)).toNat

end

end A100057.P7950223409371362954

/-! ## A100057.P8599237478650610438

`∑[A055389(A072649(n+1))]`
-/

namespace A100057.P8599237478650610438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 (A072649 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100057.P8599237478650610438

/-! ## A100057.P6723911518226622464

`A004277(∑[A130312(n+1)])`
-/

namespace A100057.P6723911518226622464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A100057.P6723911518226622464

/-! ## A100057.P17994554824520343829

`2*∑[A000045(∑[char[∑[A000045(n)]]])]`
-/

namespace A100057.P17994554824520343829
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100057.P17994554824520343829

/-! ## A100057.P6420631588203068571

`∑[2*A000045(∑[A010056(n+1)])%(n+2)]`
-/

namespace A100057.P6420631588203068571
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010056 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.tmod (A000045 (∑ j ∈ Finset.range (n + 1), f2 j).toNat) (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100057.P6420631588203068571

/-! ## A100057.P1721971640050421068

`(A130312(n+2)+A130312(n+2))*A357589(n+2)`
-/

namespace A100057.P1721971640050421068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A130312 (n + 2) + A130312 (n + 2)) * A357589 (n + 2)

end

end A100057.P1721971640050421068

/-!
# A100058: Expansion of 1 / (1 - 3x - x^2 + 2x^3).

The programs for A100058, the canonical program `A100058.P8347065271442415847` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100058 has offset 0).

The definition of A100058 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x-x^2+2x^3))` (program `A100058.P8347065271442415847`, by `A100058.P8347065271442415847.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100058.P8347065271442415847

`ogf(1/(1-3x-x^2+2x^3))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100058

/-- `ogf(1/(1-3x-x^2+2x^3))` -/
def P8347065271442415847.Spec : Prop :=
  ∀ n, P8347065271442415847.a n = A100058 n

theorem P8347065271442415847.correct : P8347065271442415847.Spec := by
  intro n
  simp only [A100058]

end A100058

/-! ## A100058.P9569428002438376338

`3*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=10`
-/

namespace A100058.P9569428002438376338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 10] fun n a =>
  3 * a (n - 1) + a (n - 2) - 2 * a (n - 3)

end

end A100058.P9569428002438376338

namespace A100058

/-- `3*a(n-1)+a(n-2)-2*a(n-3)` -/
def P9569428002438376338.Spec : Prop :=
  ∀ n, P9569428002438376338.a n = A100058 n

/-- Found by the tactic `generating_function`. -/
theorem P9569428002438376338.correct : P9569428002438376338.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P9569428002438376338.a, A100058.P8347065271442415847.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100058

/-! ## A100058.P17384025177899013066

`∑[A052911(n)]`
-/

namespace A100058.P17384025177899013066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052911 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100058.P17384025177899013066

namespace A100058

/-- `∑[A052911(n)]` -/
def P17384025177899013066.Spec : Prop :=
  ∀ n, P17384025177899013066.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17384025177899013066.correct : P17384025177899013066.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P17384025177899013066.f1, A100058.P17384025177899013066.a, A100058.P8347065271442415847.a, A052911, A052911.P17183817005748457731.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -3, -1, 2] [1, -1] [1, -4, 2, 3, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-! ## A100058.P10678703337708369900

`A052939(n)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A100058.P10678703337708369900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A052939 n + a (n - 2)

end

end A100058.P10678703337708369900

namespace A100058

/-- `A052939(n)+a(n-2)` -/
def P10678703337708369900.Spec : Prop :=
  ∀ n, P10678703337708369900.a n = A100058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10678703337708369900.correct : P10678703337708369900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100058] [A100058.P10678703337708369900.a, A100058.P8347065271442415847.a] [A052939, A052939.P13017272327102901285.a]

end A100058

/-! ## A100058.P3856445931675914767

`∑[A100059(n)+a(n-1)]` with `a(0)=1`
-/

namespace A100058.P3856445931675914767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A100059 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100058.P3856445931675914767

namespace A100058

/-- `∑[A100059(n)+a(n-1)]` -/
def P3856445931675914767.Spec : Prop :=
  ∀ n, P3856445931675914767.a n = A100058 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3856445931675914767.correct : P3856445931675914767.Spec := by
  sequence_tactic Tactics.window7_closers_references [A100058] [A100058.P3856445931675914767.f1, A100058.P3856445931675914767.a, A100058.P8347065271442415847.a] [A100059, A100059.P1717465946971346680.a]

end A100058

/-! ## A100058.P1366962750861077314

`A052550(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A100058.P1366962750861077314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052550 n + 2 * a (n - 1)

end

end A100058.P1366962750861077314

namespace A100058

/-- `A052550(n)+2*a(n-1)` -/
def P1366962750861077314.Spec : Prop :=
  ∀ n, P1366962750861077314.a n = A100058 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1366962750861077314.correct : P1366962750861077314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100058] [A100058.P1366962750861077314.a, A100058.P8347065271442415847.a] [A052550, A052550.P7304336276943108275.a]

end A100058

/-! ## A100058.P8741314582246921191

`2*A052911(n)-A052550(n)`
-/

namespace A100058.P8741314582246921191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052911 n - A052550 n

end

end A100058.P8741314582246921191

namespace A100058

/-- `2*A052911(n)-A052550(n)` -/
def P8741314582246921191.Spec : Prop :=
  ∀ n, P8741314582246921191.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8741314582246921191.correct : P8741314582246921191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P8741314582246921191.a, A100058.P8347065271442415847.a, A052550, A052550.P7304336276943108275.a, A052911, A052911.P17183817005748457731.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-! ## A100058.P9973611604350176746

`Δ[A052939(n)]-A052939(n)`
-/

namespace A100058.P9973611604350176746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052939 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A052939 n

end

end A100058.P9973611604350176746

namespace A100058

/-- `Δ[A052939(n)]-A052939(n)` -/
def P9973611604350176746.Spec : Prop :=
  ∀ n, P9973611604350176746.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9973611604350176746.correct : P9973611604350176746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P9973611604350176746.f1, A100058.P9973611604350176746.a, A100058.P8347065271442415847.a, A052939, A052939.P13017272327102901285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-! ## A100058.P13143105832605971158

`A019481(n)-3*A052939(n)`
-/

namespace A100058.P13143105832605971158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019481 n - 3 * A052939 n

end

end A100058.P13143105832605971158

namespace A100058

/-- `A019481(n)-3*A052939(n)` -/
def P13143105832605971158.Spec : Prop :=
  ∀ n, P13143105832605971158.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13143105832605971158.correct : P13143105832605971158.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P13143105832605971158.a, A100058.P8347065271442415847.a, A019481, A019481.P15282223044704217942.a, A052939, A052939.P13017272327102901285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-! ## A100058.P10947439905076258616

`A052911(n+1)-A052550(n+1)`
-/

namespace A100058.P10947439905076258616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052911 (n + 1) - A052550 (n + 1)

end

end A100058.P10947439905076258616

namespace A100058

/-- `A052911(n+1)-A052550(n+1)` -/
def P10947439905076258616.Spec : Prop :=
  ∀ n, P10947439905076258616.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10947439905076258616.correct : P10947439905076258616.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P10947439905076258616.a, A100058.P8347065271442415847.a, A052550, A052550.P7304336276943108275.a, A052911, A052911.P17183817005748457731.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -2] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-! ## A100058.P7730653504588970731

`A100059(n+2)-A052550(n+2)`
-/

namespace A100058.P7730653504588970731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100059 (n + 2) - A052550 (n + 2)

end

end A100058.P7730653504588970731

namespace A100058

/-- `A100059(n+2)-A052550(n+2)` -/
def P7730653504588970731.Spec : Prop :=
  ∀ n, P7730653504588970731.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7730653504588970731.correct : P7730653504588970731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P7730653504588970731.a, A100058.P8347065271442415847.a, A052550, A052550.P7304336276943108275.a, A100059, A100059.P1717465946971346680.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-! ## A100058.P16606114670321164197

`A052939(n+1)-2*A052939(n)`
-/

namespace A100058.P16606114670321164197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052939 (n + 1) - 2 * A052939 n

end

end A100058.P16606114670321164197

namespace A100058

/-- `A052939(n+1)-2*A052939(n)` -/
def P16606114670321164197.Spec : Prop :=
  ∀ n, P16606114670321164197.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16606114670321164197.correct : P16606114670321164197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P16606114670321164197.a, A100058.P8347065271442415847.a, A052939, A052939.P13017272327102901285.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-! ## A100058.P12903413574315224644

`A100059(n+2)-(A052939(n+1)+A052911(n))`
-/

namespace A100058.P12903413574315224644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100059 (n + 2) - (A052939 (n + 1) + A052911 n)

end

end A100058.P12903413574315224644

namespace A100058

/-- `A100059(n+2)-(A052939(n+1)+A052911(n))` -/
def P12903413574315224644.Spec : Prop :=
  ∀ n, P12903413574315224644.a n = A100058 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12903413574315224644.correct : P12903413574315224644.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100058, Nat.add_sub_cancel, A100058.P12903413574315224644.a, A100058.P8347065271442415847.a, A052911, A052911.P17183817005748457731.a, A052939, A052939.P13017272327102901285.a, A100059, A100059.P1717465946971346680.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -3, -1, 2] [1] [1, -3, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100058

/-!
# A100059: First differences of A052911.

The programs for A100059, the canonical program `A100059.P1717465946971346680` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100059 has offset 1).

The definition of A100059 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100059.P7783946058979610903

`ogf((1+2x-2x^2)/(1-3x-x^2+2x^3))`
-/

namespace A100059.P7783946058979610903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -3, -1, 2] n

end

end A100059.P7783946058979610903

namespace A100059

/-- `ogf((1+2x-2x^2)/(1-3x-x^2+2x^3))` -/
def P7783946058979610903.Spec : Prop :=
  ∀ n, P7783946058979610903.a n = A100059 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7783946058979610903.correct : P7783946058979610903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100059, Nat.add_sub_cancel, A100059.P7783946058979610903.a, A100059.P1717465946971346680.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100059

/-! ## A100059.P1717465946971346680

`3*a(n-1)+a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=5, a(2)=14`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100059

/-- `3*a(n-1)+a(n-2)-2*a(n-3)` -/
def P1717465946971346680.Spec : Prop :=
  ∀ n, P1717465946971346680.a n = A100059 (n + 1)

theorem P1717465946971346680.correct : P1717465946971346680.Spec := by
  intro n
  simp only [A100059, Nat.add_sub_cancel]

end A100059

/-! ## A100059.P15028240604310043287

`A052911(n)+Δ[A052550(n)]`
-/

namespace A100059.P15028240604310043287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052550 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052911 n + (f1 (n + 1) - f1 n)

end

end A100059.P15028240604310043287

namespace A100059

/-- `A052911(n)+Δ[A052550(n)]` -/
def P15028240604310043287.Spec : Prop :=
  ∀ n, P15028240604310043287.a n = A100059 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15028240604310043287.correct : P15028240604310043287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100059] [A100059.P15028240604310043287.f1, A100059.P15028240604310043287.a, A100059.P1717465946971346680.a] [A052550, A052550.P7304336276943108275.a, A052911, A052911.P17183817005748457731.a]

end A100059

/-! ## A100059.P5540273441002702061

`2*A052939(n)-A052550(n)`
-/

namespace A100059.P5540273441002702061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052939 n - A052550 n

end

end A100059.P5540273441002702061

namespace A100059

/-- `2*A052939(n)-A052550(n)` -/
def P5540273441002702061.Spec : Prop :=
  ∀ n, P5540273441002702061.a n = A100059 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5540273441002702061.correct : P5540273441002702061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100059] [A100059.P5540273441002702061.a, A100059.P1717465946971346680.a] [A052550, A052550.P7304336276943108275.a, A052939, A052939.P13017272327102901285.a]

end A100059

/-! ## A100059.P12193631765963899311

`Δ[A052911(n)]`
-/

namespace A100059.P12193631765963899311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052911 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100059.P12193631765963899311

namespace A100059

/-- `Δ[A052911(n)]` -/
def P12193631765963899311.Spec : Prop :=
  ∀ n, P12193631765963899311.a n = A100059 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12193631765963899311.correct : P12193631765963899311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100059] [A100059.P12193631765963899311.f1, A100059.P12193631765963899311.a, A100059.P1717465946971346680.a] [A052911, A052911.P17183817005748457731.a]

end A100059

/-! ## A100059.P5221194043484453211

`A052911(n+1)-A052911(n)`
-/

namespace A100059.P5221194043484453211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052911 (n + 1) - A052911 n

end

end A100059.P5221194043484453211

namespace A100059

/-- `A052911(n+1)-A052911(n)` -/
def P5221194043484453211.Spec : Prop :=
  ∀ n, P5221194043484453211.a n = A100059 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5221194043484453211.correct : P5221194043484453211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100059] [A100059.P5221194043484453211.a, A100059.P1717465946971346680.a] [A052911, A052911.P17183817005748457731.a]

end A100059

/-! ## A100059.P12689980410283347116

`record[A052911(A152271(n))]-A052911(n)`
-/

namespace A100059.P12689980410283347116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052911 (A152271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A052911 n

end

end A100059.P12689980410283347116

namespace A100059

/-- `record[A052911(A152271(n))]-A052911(n)` -/
def P12689980410283347116.Spec : Prop :=
  ∀ n, P12689980410283347116.a n = A100059 (n + 1)

end A100059

/-!
# A100060: a(n)=1 if the n-th second difference of the imaginary parts of the nontrivial zeros of the Riemann zeta function is positive, otherwise a(n)=0.

The programs for A100060, there is no canonical definition to state claims against.
-/

/-! ## A100060.P7306321737119239814

`∑{#}[n, (-1)^(n-#)*C(n, #)*A106399(#+1)]`
-/

namespace A100060.P7306321737119239814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A106399 (k + 1) : ℚ)

end

end A100060.P7306321737119239814

/-! ## A100060.P11675862011186453836

`C(A089407(n), 2*3^n*A288640(n+1))`
-/

namespace A100060.P11675862011186453836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A089407 n).toNat ((2 * 3 ^ n : ℤ) * A288640 (n + 1)).toNat

end

end A100060.P11675862011186453836

/-! ## A100060.P4554626076707820580

`A140074(A313722(n))`
-/

namespace A100060.P4554626076707820580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140074 (A313722 n).toNat

end

end A100060.P4554626076707820580

/-! ## A100060.P9455627052111251279

`A286749(A033958(n+1))`
-/

namespace A100060.P9455627052111251279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286749 (A033958 (n + 1)).toNat

end

end A100060.P9455627052111251279

/-!
# A100062: Denominator of the probability that an integer n occurs in the cumulative sums of the decimal digits of a random real number between 0 and 1.

The programs for A100062, the canonical program `A100062.P15754738640146403582` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100062 has offset 1).

The definition of A100062 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100062.P15754738640146403582

`9^(n+1)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100062

/-- `9^(n+1)` -/
def P15754738640146403582.Spec : Prop :=
  ∀ n, (P15754738640146403582.a n : ℤ) = A100062 (n + 1)

theorem P15754738640146403582.correct : P15754738640146403582.Spec := by
  intro n
  simp only [A100062, Nat.add_sub_cancel]

end A100062

/-!
# A100063: A Chebyshev transform of Jacobsthal numbers.

The programs for A100063, the canonical program `A100063.P5004072682268113416` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100063 has offset 0).

The definition of A100063 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100063.P5004072682268113416

`ogf((1+x+x^2+x^3)/(1-x^3))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100063

/-- `ogf((1+x+x^2+x^3)/(1-x^3))` -/
def P5004072682268113416.Spec : Prop :=
  ∀ n, P5004072682268113416.a n = A100063 n

theorem P5004072682268113416.correct : P5004072682268113416.Spec := by
  intro n
  simp only [A100063]

end A100063

/-!
# A100065: E.g.f. A(x) satisfies: Sum_{k=0..n} (A(x)^n)_k/k! = [exp(n)] (integer floor of e^n) for all n>=0, where (A(x)^n)_k/k! is the coefficient of x^k in A(x)^n.

The programs for A100065, there is no canonical definition to state claims against.
-/

/-! ## A100065.P7788554352999099484

`or(A120952(n), A124769(A006003(n)))`
-/

namespace A100065.P7788554352999099484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A120952 n) (A124769 (A006003 n).toNat)

end

end A100065.P7788554352999099484

/-! ## A100065.P16512244177218714396

`or(A120952(n), A135010(A125793(n)))`
-/

namespace A100065.P16512244177218714396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A120952 n) (A135010 (A125793 n).toNat)

end

end A100065.P16512244177218714396

/-!
# A100066: Expansion of x/((1-x)*sqrt(1-4*x^2)).

The programs for A100066, the canonical program `A100066.P7417080745644275163` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100066 has offset 0).

The definition of A100066 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 339 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100066.P7417080745644275163

`∑[A126869(abs(1-n))]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100066

/-- `∑[A126869(abs(1-n))]` -/
def P7417080745644275163.Spec : Prop :=
  ∀ n, P7417080745644275163.a n = A100066 n

theorem P7417080745644275163.correct : P7417080745644275163.Spec := by
  intro n
  simp only [A100066]

end A100066

/-! ## A100066.P8382713206059386547

`∑[ceil(n/2)*A097331(n)]`
-/

namespace A100066.P8382713206059386547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ * A097331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P8382713206059386547

namespace A100066

/-- `∑[ceil(n/2)*A097331(n)]` -/
def P8382713206059386547.Spec : Prop :=
  ∀ n, P8382713206059386547.a n = A100066 n

end A100066

/-! ## A100066.P14975317062047458630

`A126869(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A100066.P14975317062047458630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A126869 (n - 1) + a (n - 1)

end

end A100066.P14975317062047458630

namespace A100066

/-- `A126869(n-1)+a(n-1)` -/
def P14975317062047458630.Spec : Prop :=
  ∀ n, P14975317062047458630.a n = A100066 n

end A100066

/-! ## A100066.P2490271992187269777

`∑[A129383(A124625(n))]`
-/

namespace A100066.P2490271992187269777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129383 (A124625 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P2490271992187269777

namespace A100066

/-- `∑[A129383(A124625(n))]` -/
def P2490271992187269777.Spec : Prop :=
  ∀ n, P2490271992187269777.a n = A100066 n

end A100066

/-! ## A100066.P10399448924792439600

`A078478(A213222(n+3))`
-/

namespace A100066.P10399448924792439600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078478 (A213222 (n + 3)).toNat

end

end A100066.P10399448924792439600

namespace A100066

/-- `A078478(A213222(n+3))` -/
def P10399448924792439600.Spec : Prop :=
  ∀ n, P10399448924792439600.a n = A100066 n

end A100066

/-! ## A100066.P11788889570802870445

`∑[A097331(n)*A302043(n+1)]`
-/

namespace A100066.P11788889570802870445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 n * A302043 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P11788889570802870445

namespace A100066

/-- `∑[A097331(n)*A302043(n+1)]` -/
def P11788889570802870445.Spec : Prop :=
  ∀ n, P11788889570802870445.a n = A100066 n

end A100066

/-! ## A100066.P5326767382951902744

`∑[A126869(xor(1, n))]`
-/

namespace A100066.P5326767382951902744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P5326767382951902744

namespace A100066

/-- `∑[A126869(xor(1, n))]` -/
def P5326767382951902744.Spec : Prop :=
  ∀ n, P5326767382951902744.a n = A100066 n

end A100066

/-! ## A100066.P9470715205665375228

`∑[n%2*A210736(n)]`
-/

namespace A100066.P9470715205665375228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A210736 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P9470715205665375228

namespace A100066

/-- `∑[n%2*A210736(n)]` -/
def P9470715205665375228.Spec : Prop :=
  ∀ n, P9470715205665375228.a n = A100066 n

end A100066

/-! ## A100066.P12907264164366599635

`∑[A126869(n)]-A126869(n)`
-/

namespace A100066.P12907264164366599635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A126869 n

end

end A100066.P12907264164366599635

namespace A100066

/-- `∑[A126869(n)]-A126869(n)` -/
def P12907264164366599635.Spec : Prop :=
  ∀ n, P12907264164366599635.a n = A100066 n

end A100066

/-! ## A100066.P3856667315147201054

`2*A100071(n)-∑[A100071(n)]`
-/

namespace A100066.P3856667315147201054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100071 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100071 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P3856667315147201054

namespace A100066

/-- `2*A100071(n)-∑[A100071(n)]` -/
def P3856667315147201054.Spec : Prop :=
  ∀ n, P3856667315147201054.a n = A100066 n

end A100066

/-! ## A100066.P3772792314183906445

`∑{#}[floor((n-1)/2), C(2*#, #)]`
-/

namespace A100066.P3772792314183906445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k

end

end A100066.P3772792314183906445

namespace A100066

/-- `∑{#}[floor((n-1)/2), C(2*#, #)]` -/
def P3772792314183906445.Spec : Prop :=
  ∀ n, (P3772792314183906445.a n : ℤ) = A100066 n

end A100066

/-! ## A100066.P12048033447172169854

`A006134(n)-A129368(n)`
-/

namespace A100066.P12048033447172169854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006134 n - A129368 n

end

end A100066.P12048033447172169854

namespace A100066

/-- `A006134(n)-A129368(n)` -/
def P12048033447172169854.Spec : Prop :=
  ∀ n, P12048033447172169854.a n = A100066 n

end A100066

/-! ## A100066.P5133440544668677014

`∑[A097805(A176889(n+1))]`
-/

namespace A100066.P5133440544668677014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (A176889 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P5133440544668677014

namespace A100066

/-- `∑[A097805(A176889(n+1))]` -/
def P5133440544668677014.Spec : Prop :=
  ∀ n, P5133440544668677014.a n = A100066 n

end A100066

/-! ## A100066.P13241468194527449212

`∑[A097805(A093005(n+1))]`
-/

namespace A100066.P13241468194527449212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (A093005 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A100066.P13241468194527449212

namespace A100066

/-- `∑[A097805(A093005(n+1))]` -/
def P13241468194527449212.Spec : Prop :=
  ∀ n, P13241468194527449212.a n = A100066 n

end A100066

/-!
# A100067: a(n) = Sum_{k=0..floor(n/2)} binomial(n,k)*2^(n-2*k).

The programs for A100067, the canonical program `A100067.P13671019376509850418` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100067 has offset 0).

The definition of A100067 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100067.P13671019376509850418

`∑{#}[floor(n/2), C(n, #)*2^(n-2*#)]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100067

/-- `∑{#}[floor(n/2), C(n, #)*2^(n-2*#)]` -/
def P13671019376509850418.Spec : Prop :=
  ∀ n, P13671019376509850418.a n = (A100067 n : ℚ)

end A100067

/-! ## A100067.P10911449893289943013

`A100099(n)+A100098(n)`
-/

namespace A100067.P10911449893289943013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100099 n + A100098 n

end

end A100067.P10911449893289943013

namespace A100067

/-- `A100099(n)+A100098(n)` -/
def P10911449893289943013.Spec : Prop :=
  ∀ n, P10911449893289943013.a n = A100067 n

end A100067

/-! ## A100067.P13304223128240722681

`A100099(n)+abs(A127361(n))`
-/

namespace A100067.P13304223128240722681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100099 n + |A127361 n|

end

end A100067.P13304223128240722681

namespace A100067

/-- `A100099(n)+abs(A127361(n))` -/
def P13304223128240722681.Spec : Prop :=
  ∀ n, P13304223128240722681.a n = A100067 n

end A100067

/-! ## A100067.P10603461381499722519

`A126869(n)+2*A100099(n)`
-/

namespace A100067.P10603461381499722519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 n + 2 * A100099 n

end

end A100067.P10603461381499722519

namespace A100067

/-- `A126869(n)+2*A100099(n)` -/
def P10603461381499722519.Spec : Prop :=
  ∀ n, P10603461381499722519.a n = A100067 n

end A100067

/-! ## A100067.P1342495875024455340

`2*A100098(n)-A126869(n)`
-/

namespace A100067.P1342495875024455340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100098 n - A126869 n

end

end A100067.P1342495875024455340

namespace A100067

/-- `2*A100098(n)-A126869(n)` -/
def P1342495875024455340.Spec : Prop :=
  ∀ n, P1342495875024455340.a n = A100067 n

end A100067

/-! ## A100067.P17287000310912300994

`abs(2*A127361(n)-A126869(n))`
-/

namespace A100067.P17287000310912300994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A127361 n - A126869 n|

end

end A100067.P17287000310912300994

namespace A100067

/-- `abs(2*A127361(n)-A126869(n))` -/
def P17287000310912300994.Spec : Prop :=
  ∀ n, P17287000310912300994.a n = A100067 n

end A100067

/-! ## A100067.P14543445144788391874

`A127358(n)-A100099(n)`
-/

namespace A100067.P14543445144788391874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127358 n - A100099 n

end

end A100067.P14543445144788391874

namespace A100067

/-- `A127358(n)-A100099(n)` -/
def P14543445144788391874.Spec : Prop :=
  ∀ n, P14543445144788391874.a n = A100067 n

end A100067

/-! ## A100067.P14193301411462566141

`(A127358(n)+A100098(n))/2`
-/

namespace A100067.P14193301411462566141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127358 n + A100098 n : ℚ) / 2

end

end A100067.P14193301411462566141

namespace A100067

/-- `(A127358(n)+A100098(n))/2` -/
def P14193301411462566141.Spec : Prop :=
  ∀ n, P14193301411462566141.a n = (A100067 n : ℚ)

end A100067

/-!
# A100068: a(n) = Sum_{k=0..floor(n/2)} binomial(n,k)*3^(n-2*k).

The programs for A100068, the canonical program `A100068.P15481447812142204754` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100068 has offset 0).

The definition of A100068 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100068.P15481447812142204754

`∑{#}[floor(n/2), C(n, #)*3^(n-2*#)]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100068

/-- `∑{#}[floor(n/2), C(n, #)*3^(n-2*#)]` -/
def P15481447812142204754.Spec : Prop :=
  ∀ n, P15481447812142204754.a n = (A100068 n : ℚ)

end A100068

/-! ## A100068.P10464566336221456876

`∑{#}[n-ceil(n/2), 3^(2*(#+ceil(n/2))-n)*C(n, #+ceil(n/2))]`
-/

namespace A100068.P10464566336221456876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ⌈(n : ℚ) / 2⌉

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (3 : ℚ) ^ (2 * ((k : ℤ) + ⌈(n : ℚ) / 2⌉) - (n : ℤ) : ℤ) * (Nat.choose n ((k : ℤ) + ⌈(n : ℚ) / 2⌉).toNat : ℚ)

end

end A100068.P10464566336221456876

namespace A100068

/-- `∑{#}[n-ceil(n/2), 3^(2*(#+ceil(n/2))-n)*C(n, #+ceil(n/2))]` -/
def P10464566336221456876.Spec : Prop :=
  ∀ n, P10464566336221456876.a n = (A100068 n : ℚ)

end A100068

/-! ## A100068.P2764805066044278729

`(A133443(n)+A127359(n))/2`
-/

namespace A100068.P2764805066044278729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133443 n + A127359 n : ℚ) / 2

end

end A100068.P2764805066044278729

namespace A100068

/-- `(A133443(n)+A127359(n))/2` -/
def P2764805066044278729.Spec : Prop :=
  ∀ n, P2764805066044278729.a n = (A100068 n : ℚ)

end A100068

/-! ## A100068.P9290580818422067936

`A004526(A133443(n)+A127359(n))`
-/

namespace A100068.P9290580818422067936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A133443 n + A127359 n).toNat

end

end A100068.P9290580818422067936

namespace A100068

/-- `A004526(A133443(n)+A127359(n))` -/
def P9290580818422067936.Spec : Prop :=
  ∀ n, P9290580818422067936.a n = A100068 n

end A100068

/-!
# A100069: a(n) = Sum_{k=0..floor(n/2)} binomial(n,k)*4^(n-2*k).

The programs for A100069, the canonical program `A100069.P1205419056824447652` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100069 has offset 0).

The definition of A100069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100069.P1205419056824447652

`∑{#}[floor(n/2), C(n, #)*4^(n-2*#)]`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100069

/-- `∑{#}[floor(n/2), C(n, #)*4^(n-2*#)]` -/
def P1205419056824447652.Spec : Prop :=
  ∀ n, P1205419056824447652.a n = (A100069 n : ℚ)

end A100069

/-! ## A100069.P15745189475741642062

`A233795(A096647(n))+A017958(n)`
-/

namespace A100069.P15745189475741642062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233795 (A096647 n).toNat + A017958 n

end

end A100069.P15745189475741642062

namespace A100069

/-- `A233795(A096647(n))+A017958(n)` -/
def P15745189475741642062.Spec : Prop :=
  ∀ n, P15745189475741642062.a n = A100069 n

end A100069

/-!
# A100070: Number of forests with two components in the complete bipartite graph K_{n,n}.

The programs for A100070, there is no canonical definition to state claims against.
-/

/-! ## A100070.P14134156609592848591

`((n+3)²-3)*(n+2)^(2*n)`
-/

namespace A100070.P14134156609592848591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 3) ^ 2 : ℤ) - 3) * ((n + 2) ^ (2 * n) : ℤ)

end

end A100070.P14134156609592848591

/-!
# A100071: a(n) = n * binomial(n-1, floor((n-1)/2)) = n * max_{i=0..n} binomial(n-1, i).

The programs for A100071, the canonical program `A100071.P108043524234924627` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100071 has offset 0).

The definition of A100071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100071.P108043524234924627

`4*a(n-2)+2*a(n-1)/(n-1)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100071

/-- `4*a(n-2)+2*a(n-1)/(n-1)` -/
def P108043524234924627.Spec : Prop :=
  ∀ n, P108043524234924627.a n = (A100071 n : ℚ)

end A100071

/-! ## A100071.P10665491721939642449

`a(n-1)*n/floor(n/2)` with `a(0)=0, a(1)=1`
-/

namespace A100071.P10665491721939642449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) * (n : ℚ) / (⌊(n : ℚ) / 2⌋ : ℚ)

end

end A100071.P10665491721939642449

namespace A100071

/-- `a(n-1)*n/floor(n/2)` -/
def P10665491721939642449.Spec : Prop :=
  ∀ n, P10665491721939642449.a n = (A100071 n : ℚ)

end A100071

/-! ## A100071.P7594914968633394914

`∑{#}[floor(n/2), C(n, #)*(n-2*#)]`
-/

namespace A100071.P7594914968633394914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n k : ℤ) * ((n : ℤ) - (2 * k : ℤ))

end

end A100071.P7594914968633394914

namespace A100071

/-- `∑{#}[floor(n/2), C(n, #)*(n-2*#)]` -/
def P7594914968633394914.Spec : Prop :=
  ∀ n, P7594914968633394914.a n = A100071 n

end A100071

/-! ## A100071.P12941614388860411287

`(-1)^(n*(n+1)/2)*∑{#}[n, (-1)^#*#*C(n, #)²]`
-/

namespace A100071.P12941614388860411287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (-1 : ℝ) ^ ((n * (n + 1) : ℚ) / 2 : ℝ) * ((∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (k : ℤ) * (Nat.choose n k ^ 2 : ℤ) : ℤ) : ℝ)

end

end A100071.P12941614388860411287

namespace A100071

/-- `(-1)^(n*(n+1)/2)*∑{#}[n, (-1)^#*#*C(n, #)²]` -/
def P12941614388860411287.Spec : Prop :=
  ∀ n, P12941614388860411287.a n = (A100071 n : ℝ)

end A100071

/-! ## A100071.P10352767376556837483

`lcm(2, n)/2*∑{#}[n, C(floor(n/2), #)²]`
-/

namespace A100071.P10352767376556837483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose ⌊(n : ℚ) / 2⌋.toNat k ^ 2 : ℕ) : ℚ)

end

end A100071.P10352767376556837483

namespace A100071

/-- `lcm(2, n)/2*∑{#}[n, C(floor(n/2), #)²]` -/
def P10352767376556837483.Spec : Prop :=
  ∀ n, P10352767376556837483.a n = (A100071 n : ℚ)

end A100071

/-! ## A100071.P1660830160400905641

`n*A210736(n)`
-/

namespace A100071.P1660830160400905641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A210736 n

end

end A100071.P1660830160400905641

namespace A100071

/-- `n*A210736(n)` -/
def P1660830160400905641.Spec : Prop :=
  ∀ n, P1660830160400905641.a n = A100071 n

end A100071

/-! ## A100071.P8250303519297155335

`n/2*A063886(n)`
-/

namespace A100071.P8250303519297155335
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A063886 n : ℚ)

end

end A100071.P8250303519297155335

namespace A100071

/-- `n/2*A063886(n)` -/
def P8250303519297155335.Spec : Prop :=
  ∀ n, P8250303519297155335.a n = (A100071 n : ℚ)

end A100071

/-! ## A100071.P8396180016226964810

`n*A001405(abs(1-n))`
-/

namespace A100071.P8396180016226964810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001405 |1 - (n : ℤ)|.toNat

end

end A100071.P8396180016226964810

namespace A100071

/-- `n*A001405(abs(1-n))` -/
def P8396180016226964810.Spec : Prop :=
  ∀ n, P8396180016226964810.a n = A100071 n

end A100071

/-! ## A100071.P3586862323246861784

`n/2*A182027(n+1)`
-/

namespace A100071.P3586862323246861784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A182027 (n + 1) : ℚ)

end

end A100071.P3586862323246861784

namespace A100071

/-- `n/2*A182027(n+1)` -/
def P3586862323246861784.Spec : Prop :=
  ∀ n, P3586862323246861784.a n = (A100071 n : ℚ)

end A100071

/-! ## A100071.P6567206972720570333

`A189911(n)-A001405(n)`
-/

namespace A100071.P6567206972720570333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189911 n - A001405 n

end

end A100071.P6567206972720570333

namespace A100071

/-- `A189911(n)-A001405(n)` -/
def P6567206972720570333.Spec : Prop :=
  ∀ n, P6567206972720570333.a n = A100071 n

end A100071

/-! ## A100071.P15396706056067500969

`A014314(n)-A294175(n)`
-/

namespace A100071.P15396706056067500969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014314 n - A294175 n

end

end A100071.P15396706056067500969

namespace A100071

/-- `A014314(n)-A294175(n)` -/
def P15396706056067500969.Spec : Prop :=
  ∀ n, P15396706056067500969.a n = A100071 n

end A100071

/-! ## A100071.P9331047524071434215

`A323988(n)-A027306(n)`
-/

namespace A100071.P9331047524071434215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323988 n - A027306 n

end

end A100071.P9331047524071434215

namespace A100071

/-- `A323988(n)-A027306(n)` -/
def P9331047524071434215.Spec : Prop :=
  ∀ n, P9331047524071434215.a n = A100071 n

end A100071

/-! ## A100071.P15756766286558358040

`A008619(n)*A037952(n)`
-/

namespace A100071.P15756766286558358040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n * A037952 n

end

end A100071.P15756766286558358040

namespace A100071

/-- `A008619(n)*A037952(n)` -/
def P15756766286558358040.Spec : Prop :=
  ∀ n, P15756766286558358040.a n = A100071 n

end A100071

/-! ## A100071.P8382552258597628987

`A001405(n)*A110654(n)`
-/

namespace A100071.P8382552258597628987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 n * A110654 n

end

end A100071.P8382552258597628987

namespace A100071

/-- `A001405(n)*A110654(n)` -/
def P8382552258597628987.Spec : Prop :=
  ∀ n, P8382552258597628987.a n = A100071 n

end A100071

/-! ## A100071.P9090672729383857738

`A026741(n)*A128014(n)`
-/

namespace A100071.P9090672729383857738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n * A128014 n

end

end A100071.P9090672729383857738

namespace A100071

/-- `A026741(n)*A128014(n)` -/
def P9090672729383857738.Spec : Prop :=
  ∀ n, P9090672729383857738.a n = A100071 n

end A100071

/-! ## A100071.P12507063100981575286

`A126930(n)*A130472(n)`
-/

namespace A100071.P12507063100981575286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126930 n * A130472 n

end

end A100071.P12507063100981575286

namespace A100071

/-- `A126930(n)*A130472(n)` -/
def P12507063100981575286.Spec : Prop :=
  ∀ n, P12507063100981575286.a n = A100071 n

end A100071

/-! ## A100071.P15061443443912564215

`A152271(n)*A212303(n)`
-/

namespace A100071.P15061443443912564215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152271 n * A212303 n

end

end A100071.P15061443443912564215

namespace A100071

/-- `A152271(n)*A212303(n)` -/
def P15061443443912564215.Spec : Prop :=
  ∀ n, P15061443443912564215.a n = A100071 n

end A100071

/-! ## A100071.P16083810160634554966

`A241543(n)*A385083(n)`
-/

namespace A100071.P16083810160634554966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241543 n * A385083 n

end

end A100071.P16083810160634554966

namespace A100071

/-- `A241543(n)*A385083(n)` -/
def P16083810160634554966.Spec : Prop :=
  ∀ n, P16083810160634554966.a n = A100071 n

end A100071

/-! ## A100071.P3288835671314998228

`lcm(A037952(n), A056040(n))`
-/

namespace A100071.P3288835671314998228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A037952 n) (A056040 n)

end

end A100071.P3288835671314998228

namespace A100071

/-- `lcm(A037952(n), A056040(n))` -/
def P3288835671314998228.Spec : Prop :=
  ∀ n, (P3288835671314998228.a n : ℤ) = A100071 n

end A100071

/-! ## A100071.P438751597705023493

`lcm(A128014(n), A212303(n))`
-/

namespace A100071.P438751597705023493
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A128014 n) (A212303 n)

end

end A100071.P438751597705023493

namespace A100071

/-- `lcm(A128014(n), A212303(n))` -/
def P438751597705023493.Spec : Prop :=
  ∀ n, (P438751597705023493.a n : ℤ) = A100071 n

end A100071

/-!
# A100073: Number of representations of n as the difference of two positive squares.

The programs for A100073, the canonical program `A100073.P17444182446032256891` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100073 has offset 1).

The definition of A100073 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100073.P17444182446032256891

`floor(abs(∑{d}[n+1, (-1)^#])/2)`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100073

/-- `floor(abs(∑{d}[n+1, (-1)^#])/2)` -/
def P17444182446032256891.Spec : Prop :=
  ∀ n, P17444182446032256891.a n = A100073 (n + 1)

theorem P17444182446032256891.correct : P17444182446032256891.Spec := by
  intro n
  simp only [A100073, Nat.add_sub_cancel]

end A100073

/-! ## A100073.P7564159251364092410

`floor(∑{d}[n+1, 2-and(4, #²)]/4)`
-/

namespace A100073.P7564159251364092410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ d ∈ Nat.divisors (f1 n), (2 - (Nat.land 4 (d ^ 2) : ℤ)) : ℤ) : ℚ) / 4⌋

end

end A100073.P7564159251364092410

namespace A100073

/-- `floor(∑{d}[n+1, 2-and(4, #²)]/4)` -/
def P7564159251364092410.Spec : Prop :=
  ∀ n, P7564159251364092410.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P18171571220618440360

`ceil(abs(∑{d}[n+1, (-1)^#])/2)-char[n*(n+2)]`
-/

namespace A100073.P18171571220618440360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((|∑ d ∈ Nat.divisors (f1 n), (-1) ^ d| : ℤ) : ℚ) / 2⌉ - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

end

end A100073.P18171571220618440360

namespace A100073

/-- `ceil(abs(∑{d}[n+1, (-1)^#])/2)-char[n*(n+2)]` -/
def P18171571220618440360.Spec : Prop :=
  ∀ n, P18171571220618440360.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P9105501541908495490

`∑{d}[n+1, (#+n)%2]-ceil(∏{e}[n+1, #+1]/2)`
-/

namespace A100073.P9105501541908495490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (d + n) % 2 : ℕ) : ℤ) - ⌈((∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) : ℕ) : ℚ) / 2⌉

end

end A100073.P9105501541908495490

namespace A100073

/-- `∑{d}[n+1, (#+n)%2]-ceil(∏{e}[n+1, #+1]/2)` -/
def P9105501541908495490.Spec : Prop :=
  ∀ n, P9105501541908495490.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P8302745788593792421

`floor(A112329(1+n)/2)`
-/

namespace A100073.P8302745788593792421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A112329 (1 + n) : ℚ) / 2⌋

end

end A100073.P8302745788593792421

namespace A100073

/-- `floor(A112329(1+n)/2)` -/
def P8302745788593792421.Spec : Prop :=
  ∀ n, P8302745788593792421.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P4315934907174875220

`floor(A094572(n+1)/4)`
-/

namespace A100073.P4315934907174875220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A094572 (n + 1) : ℚ) / 4⌋

end

end A100073.P4315934907174875220

namespace A100073

/-- `floor(A094572(n+1)/4)` -/
def P4315934907174875220.Spec : Prop :=
  ∀ n, P4315934907174875220.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P9647661468054358414

`∑{d}[n+1, (#+n)%2]-A038548(n+1)`
-/

namespace A100073.P9647661468054358414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), (d + n) % 2 : ℕ) : ℤ) - A038548 (n + 1)

end

end A100073.P9647661468054358414

namespace A100073

/-- `∑{d}[n+1, (#+n)%2]-A038548(n+1)` -/
def P9647661468054358414.Spec : Prop :=
  ∀ n, P9647661468054358414.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P12043454368555770993

`A002265(A094572(n+1))`
-/

namespace A100073.P12043454368555770993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A094572 (n + 1)).toNat

end

end A100073.P12043454368555770993

namespace A100073

/-- `A002265(A094572(n+1))` -/
def P12043454368555770993.Spec : Prop :=
  ∀ n, P12043454368555770993.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P13234974325711875042

`A004526(A112329(n+1))`
-/

namespace A100073.P13234974325711875042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A112329 (n + 1)).toNat

end

end A100073.P13234974325711875042

namespace A100073

/-- `A004526(A112329(n+1))` -/
def P13234974325711875042.Spec : Prop :=
  ∀ n, P13234974325711875042.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P7185079848106973596

`A338117(n+1)-A072670(n)`
-/

namespace A100073.P7185079848106973596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338117 (n + 1) - A072670 n

end

end A100073.P7185079848106973596

namespace A100073

/-- `A338117(n+1)-A072670(n)` -/
def P7185079848106973596.Spec : Prop :=
  ∀ n, P7185079848106973596.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P5791836273068138364

`A110655(A094572(n+1)+1)-1`
-/

namespace A100073.P5791836273068138364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110655 (A094572 (n + 1) + 1).toNat - 1

end

end A100073.P5791836273068138364

namespace A100073

/-- `A110655(A094572(n+1)+1)-1` -/
def P5791836273068138364.Spec : Prop :=
  ∀ n, P5791836273068138364.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P8941434946344634208

`A131728(A094572(n+1)+2)-1`
-/

namespace A100073.P8941434946344634208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131728 (A094572 (n + 1) + 2).toNat - 1

end

end A100073.P8941434946344634208

namespace A100073

/-- `A131728(A094572(n+1)+2)-1` -/
def P8941434946344634208.Spec : Prop :=
  ∀ n, P8941434946344634208.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P13690209630465796659

`A112329(n+1)-A034178(n+1)`
-/

namespace A100073.P13690209630465796659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112329 (n + 1) - A034178 (n + 1)

end

end A100073.P13690209630465796659

namespace A100073

/-- `A112329(n+1)-A034178(n+1)` -/
def P13690209630465796659.Spec : Prop :=
  ∀ n, P13690209630465796659.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P2387086770475886115

`A066955(n+1)-A290870(n+1)`
-/

namespace A100073.P2387086770475886115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066955 (n + 1) - A290870 (n + 1)

end

end A100073.P2387086770475886115

namespace A100073

/-- `A066955(n+1)-A290870(n+1)` -/
def P2387086770475886115.Spec : Prop :=
  ∀ n, P2387086770475886115.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P4173881497706697479

`A320111(n+1)-A038548(n+1)`
-/

namespace A100073.P4173881497706697479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (n + 1) - A038548 (n + 1)

end

end A100073.P4173881497706697479

namespace A100073

/-- `A320111(n+1)-A038548(n+1)` -/
def P4173881497706697479.Spec : Prop :=
  ∀ n, P4173881497706697479.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P2172813857193893516

`A057555(A048272(n+1)²+1)-1`
-/

namespace A100073.P2172813857193893516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057555 (A048272 (n + 1) ^ 2 + 1).toNat - 1

end

end A100073.P2172813857193893516

namespace A100073

/-- `A057555(A048272(n+1)²+1)-1` -/
def P2172813857193893516.Spec : Prop :=
  ∀ n, P2172813857193893516.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P1150380158966183941

`(A056924(n+1)-A348952(n+1))/2`
-/

namespace A100073.P1150380158966183941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056924 (n + 1) - A348952 (n + 1) : ℚ) / 2

end

end A100073.P1150380158966183941

namespace A100073

/-- `(A056924(n+1)-A348952(n+1))/2` -/
def P1150380158966183941.Spec : Prop :=
  ∀ n, P1150380158966183941.a n = (A100073 (n + 1) : ℚ)

end A100073

/-! ## A100073.P17535488548277802879

`floor(A320111(n+1)-A000005(n+1)/2)`
-/

namespace A100073.P17535488548277802879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A320111 (n + 1) : ℚ) - (A000005 (n + 1) : ℚ) / 2⌋

end

end A100073.P17535488548277802879

namespace A100073

/-- `floor(A320111(n+1)-A000005(n+1)/2)` -/
def P17535488548277802879.Spec : Prop :=
  ∀ n, P17535488548277802879.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P16929683407980338686

`∑{d}[n+1, A008836(#)*A115878((n+1)/#)]`
-/

namespace A100073.P16929683407980338686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008836 d * A115878 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A100073.P16929683407980338686

namespace A100073

/-- `∑{d}[n+1, A008836(#)*A115878((n+1)/#)]` -/
def P16929683407980338686.Spec : Prop :=
  ∀ n, P16929683407980338686.a n = A100073 (n + 1)

end A100073

/-! ## A100073.P8373872602907908545

`A270060(n+1)+A270060(n+1)-A002133(n+1)`
-/

namespace A100073.P8373872602907908545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270060 (n + 1) + A270060 (n + 1) - A002133 (n + 1)

end

end A100073.P8373872602907908545

namespace A100073

/-- `A270060(n+1)+A270060(n+1)-A002133(n+1)` -/
def P8373872602907908545.Spec : Prop :=
  ∀ n, P8373872602907908545.a n = A100073 (n + 1)

end A100073

/-!
# A100081: Position of first occurrence of n in the fractional part of sqrt(2), starting with n=0.

The programs for A100081, there is no canonical definition to state claims against.
-/

/-! ## A100081.P9829772986908297303

`abs(2-A229199(n))+1`
-/

namespace A100081.P9829772986908297303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A229199 n| + 1

end

end A100081.P9829772986908297303

/-! ## A100081.P14656342910697125097

`A229199(n)+A134824(A229199(n))`
-/

namespace A100081.P14656342910697125097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229199 n + A134824 (A229199 n).toNat

end

end A100081.P14656342910697125097

/-! ## A100081.P14959765448138459893

`A229199(n)+A087960(A000051(n))`
-/

namespace A100081.P14959765448138459893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229199 n + A087960 (A000051 n).toNat

end

end A100081.P14959765448138459893

/-! ## A100081.P17793364468794987097

`A229199(n)-A056594(A155559(n))`
-/

namespace A100081.P17793364468794987097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229199 n - A056594 (A155559 n).toNat

end

end A100081.P17793364468794987097

/-!
# A100083: Numbers n such that n divides Sum_{m=1..n} (m+1)!.

The programs for A100083, there is no canonical definition to state claims against.
-/

/-! ## A100083.P13096954886399698307

`lt[A226570(n+1), 1]+1`
-/

namespace A100083.P13096954886399698307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226570 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A100083.P13096954886399698307

/-!
# A100086: Decimal expansion of unique positive solution to y^y = (y-1)^(y+1).

The programs for A100086, there is no canonical definition to state claims against.
-/

/-! ## A100086.P16490225794811401375

`A144211(abs(1-n)+1)`
-/

namespace A100086.P16490225794811401375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144211 ((|1 - (n : ℤ)| + 1).toNat + 1)

end

end A100086.P16490225794811401375

/-! ## A100086.P17915994244440499026

`A144211(n)+C(2, n+2)`
-/

namespace A100086.P17915994244440499026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144211 (n + 1) + (Nat.choose 2 (n + 2) : ℤ)

end

end A100086.P17915994244440499026

/-!
# A100087: Expansion of x/(sqrt(1-4*x^2) + x - 1).

The programs for A100087, the canonical program `A100087.P12359848501336611532` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100087 has offset 0).

The definition of A100087 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100087.P12359848501336611532

`∑{#}[floor(n/2), C(n, #)*A100088(n-2*#)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100087

/-- `∑{#}[floor(n/2), C(n, #)*A100088(n-2*#)]` -/
def P12359848501336611532.Spec : Prop :=
  ∀ n, P12359848501336611532.a n = A100087 n

theorem P12359848501336611532.correct : P12359848501336611532.Spec := by
  intro n
  simp only [A100087]

end A100087

/-! ## A100087.P7227589099223005828

`A040000(n)*A054341(A004273(n)-n)`
-/

namespace A100087.P7227589099223005828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A054341 (A004273 n - (n : ℤ)).toNat

end

end A100087.P7227589099223005828

namespace A100087

/-- `A040000(n)*A054341(A004273(n)-n)` -/
def P7227589099223005828.Spec : Prop :=
  ∀ n, P7227589099223005828.a n = A100087 n

end A100087

/-! ## A100087.P3288193633812519661

`A040000(n)*A126075(A161680(n))`
-/

namespace A100087.P3288193633812519661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A126075 (A161680 n).toNat

end

end A100087.P3288193633812519661

namespace A100087

/-- `A040000(n)*A126075(A161680(n))` -/
def P3288193633812519661.Spec : Prop :=
  ∀ n, P3288193633812519661.a n = A100087 n

end A100087

/-! ## A100087.P5470319047532923482

`A036453(n+1)*A126075(A161680(n))`
-/

namespace A100087.P5470319047532923482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A126075 (A161680 n).toNat

end

end A100087.P5470319047532923482

namespace A100087

/-- `A036453(n+1)*A126075(A161680(n))` -/
def P5470319047532923482.Spec : Prop :=
  ∀ n, P5470319047532923482.a n = A100087 n

end A100087

/-! ## A100087.P1144055325049998707

`(char[A052938(n)]+1)*A126075(A161680(n))`
-/

namespace A100087.P1144055325049998707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1 : ℕ) : ℤ) * A126075 (A161680 n).toNat

end

end A100087.P1144055325049998707

namespace A100087

/-- `(char[A052938(n)]+1)*A126075(A161680(n))` -/
def P1144055325049998707.Spec : Prop :=
  ∀ n, P1144055325049998707.a n = A100087 n

end A100087

/-! ## A100087.P13408841582669755840

`A000032(C(2, n+2))*A126075(A161680(n))`
-/

namespace A100087.P13408841582669755840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Nat.choose 2 (n + 2)) * A126075 (A161680 n).toNat

end

end A100087.P13408841582669755840

namespace A100087

/-- `A000032(C(2, n+2))*A126075(A161680(n))` -/
def P13408841582669755840.Spec : Prop :=
  ∀ n, P13408841582669755840.a n = A100087 n

end A100087

/-! ## A100087.P8094979261359387094

`A020639(A062570(n+1))*A126075(A161680(n))`
-/

namespace A100087.P8094979261359387094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A062570 (n + 1)).toNat * A126075 (A161680 n).toNat

end

end A100087.P8094979261359387094

namespace A100087

/-- `A020639(A062570(n+1))*A126075(A161680(n))` -/
def P8094979261359387094.Spec : Prop :=
  ∀ n, P8094979261359387094.a n = A100087 n

end A100087

/-! ## A100087.P4933732852093392355

`A020639(A247451(n+1))*A126075(A161680(n))`
-/

namespace A100087.P4933732852093392355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A247451 (n + 1)).toNat * A126075 (A161680 n).toNat

end

end A100087.P4933732852093392355

namespace A100087

/-- `A020639(A247451(n+1))*A126075(A161680(n))` -/
def P4933732852093392355.Spec : Prop :=
  ∀ n, P4933732852093392355.a n = A100087 n

end A100087

/-! ## A100087.P4286213253539449552

`A020639(A163989(n+1))*A126075(A161680(n))`
-/

namespace A100087.P4286213253539449552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A163989 (n + 1)).toNat * A126075 (A161680 n).toNat

end

end A100087.P4286213253539449552

namespace A100087

/-- `A020639(A163989(n+1))*A126075(A161680(n))` -/
def P4286213253539449552.Spec : Prop :=
  ∀ n, P4286213253539449552.a n = A100087 n

end A100087

/-!
# A100088: Expansion of (1-x^2)/((1-2*x)*(1+x^2)).

The programs for A100088, the canonical program `A100088.P16898438507576814989` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100088 has offset 0).

The definition of A100088 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x^2)/(1-2x+x^2-2x^3))` (program `A100088.P16898438507576814989`, by `A100088.P16898438507576814989.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100088.P16898438507576814989

`ogf((1-x^2)/(1-2x+x^2-2x^3))`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100088

/-- `ogf((1-x^2)/(1-2x+x^2-2x^3))` -/
def P16898438507576814989.Spec : Prop :=
  ∀ n, P16898438507576814989.a n = A100088 n

theorem P16898438507576814989.correct : P16898438507576814989.Spec := by
  intro n
  simp only [A100088]

end A100088

/-! ## A100088.P2623259485786799644

`2*a(n-1)-a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A100088.P2623259485786799644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  2 * a (n - 1) - a (n - 2) + 2 * a (n - 3)

end

end A100088.P2623259485786799644

namespace A100088

/-- `2*a(n-1)-a(n-2)+2*a(n-3)` -/
def P2623259485786799644.Spec : Prop :=
  ∀ n, P2623259485786799644.a n = A100088 n

/-- Found by the tactic `generating_function`. -/
theorem P2623259485786799644.correct : P2623259485786799644.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100088, Nat.add_sub_cancel, A100088.P2623259485786799644.a, A100088.P16898438507576814989.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A100088

/-! ## A100088.P4618984483444043861

`(3*2^n+2*cos(π*n/2)+4*sin(π*n/2))/5`
-/

namespace A100088.P4618984483444043861
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 * 2 ^ n : ℝ) + 2 * Real.cos (Real.pi * (n : ℝ) / 2) + 4 * Real.sin (Real.pi * (n : ℝ) / 2)) / 5

end

end A100088.P4618984483444043861

namespace A100088

/-- `(3*2^n+2*cos(π*n/2)+4*sin(π*n/2))/5` -/
def P4618984483444043861.Spec : Prop :=
  ∀ n, P4618984483444043861.a n = (A100088 n : ℝ)

end A100088

/-! ## A100088.P11349092684699870067

`2*(∑[(-1)^∑[n]]+a(n-1))` with `a(0)=1`
-/

namespace A100088.P11349092684699870067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A100088.P11349092684699870067

namespace A100088

/-- `2*(∑[(-1)^∑[n]]+a(n-1))` -/
def P11349092684699870067.Spec : Prop :=
  ∀ n, P11349092684699870067.a n = A100088 n

end A100088

/-! ## A100088.P4449289765355703804

`2^(n-2)*3-a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A100088.P4449289765355703804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * 3 - a (n - 2)

end

end A100088.P4449289765355703804

namespace A100088

/-- `2^(n-2)*3-a(n-2)` -/
def P4449289765355703804.Spec : Prop :=
  ∀ n, P4449289765355703804.a n = (A100088 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4449289765355703804.correct : P4449289765355703804.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100088, Nat.add_sub_cancel, A100088.P4449289765355703804.a, A100088.P16898438507576814989.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A100088

/-! ## A100088.P8867426369642618705

`A176742(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A100088.P8867426369642618705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A176742 n + 2 * a (n - 1)

end

end A100088.P8867426369642618705

namespace A100088

/-- `A176742(n)+2*a(n-1)` -/
def P8867426369642618705.Spec : Prop :=
  ∀ n, P8867426369642618705.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8867426369642618705.correct : P8867426369642618705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P8867426369642618705.a, A100088.P16898438507576814989.a] [A176742, A176742.P13679403702882205445.a]

end A100088

/-! ## A100088.P18285606797169909294

`A139763(n)-A181586(n)`
-/

namespace A100088.P18285606797169909294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139763 n - A181586 n

end

end A100088.P18285606797169909294

namespace A100088

/-- `A139763(n)-A181586(n)` -/
def P18285606797169909294.Spec : Prop :=
  ∀ n, P18285606797169909294.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18285606797169909294.correct : P18285606797169909294.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P18285606797169909294.a, A100088.P16898438507576814989.a] [A139763, A139763.P13311849933044043768.a, A181586, A181586.P18149457714210898442.a]

end A100088

/-! ## A100088.P14271773803103433228

`A101455(n)+A016029(n+1)`
-/

namespace A100088.P14271773803103433228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101455 n + A016029 (n + 1)

end

end A100088.P14271773803103433228

namespace A100088

/-- `A101455(n)+A016029(n+1)` -/
def P14271773803103433228.Spec : Prop :=
  ∀ n, P14271773803103433228.a n = A100088 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14271773803103433228.correct : P14271773803103433228.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100088, Nat.add_sub_cancel, A100088.P14271773803103433228.a, A100088.P16898438507576814989.a, A016029, A016029.P17561948932601970067.a, A101455, A101455.P5149011412417872844.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -1] [1, -2, 1, -2] [1, 0, 0, 0, -1] [1, -2, 1, -2, -1, 2, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, 0, -1] [1, 0, 0, 0, -1] [1, -2, 1, -2] [1, -2, 1, -2, -1, 2, -1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100088

/-! ## A100088.P3023014606254504056

`A139814(n)-A161204(n+1)`
-/

namespace A100088.P3023014606254504056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139814 n - A161204 (n + 1)

end

end A100088.P3023014606254504056

namespace A100088

/-- `A139814(n)-A161204(n+1)` -/
def P3023014606254504056.Spec : Prop :=
  ∀ n, P3023014606254504056.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3023014606254504056.correct : P3023014606254504056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P3023014606254504056.a, A100088.P16898438507576814989.a] [A139814, A139814.P18168795064122599387.a, A161204, A161204.P7572225781243277688.a]

end A100088

/-! ## A100088.P10362990752424404857

`A118406(n+2)-A118406(n)`
-/

namespace A100088.P10362990752424404857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118406 (n + 2) - A118406 n

end

end A100088.P10362990752424404857

namespace A100088

/-- `A118406(n+2)-A118406(n)` -/
def P10362990752424404857.Spec : Prop :=
  ∀ n, P10362990752424404857.a n = A100088 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10362990752424404857.correct : P10362990752424404857.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100088, Nat.add_sub_cancel, A100088.P10362990752424404857.a, A100088.P16898438507576814989.a, A118406, A118406.P6982282716656846108.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, -1] [1, -2, 1, -2] [1, -2, 0, 0, -1, 2] [1, -4, 5, -4, 3, 4, -5, 4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, 0, -2, 0, -5] [1, -2, 0, 0, -1, 2] [1, -2, 1, -2] [1, -4, 5, -4, 3, 4, -5, 4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, 0, -2, 0, -5] [1, -2, 0, 0, -1, 2] [1, -2, 1, -2] [1, -4, 5, -4, 3, 4, -5, 4, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100088

/-! ## A100088.P14288794299864753581

`A139800(n+3)+A139800(n)`
-/

namespace A100088.P14288794299864753581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139800 (n + 3) + A139800 n

end

end A100088.P14288794299864753581

namespace A100088

/-- `A139800(n+3)+A139800(n)` -/
def P14288794299864753581.Spec : Prop :=
  ∀ n, P14288794299864753581.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14288794299864753581.correct : P14288794299864753581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P14288794299864753581.a, A100088.P16898438507576814989.a] [A139800, A139800.P11324036949081883395.a]

end A100088

/-! ## A100088.P5405780919308639274

`A007910(n)+A007910(n)-A000079(n)`
-/

namespace A100088.P5405780919308639274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007910 n + (A007910 n - A000079 n)

end

end A100088.P5405780919308639274

namespace A100088

/-- `A007910(n)+A007910(n)-A000079(n)` -/
def P5405780919308639274.Spec : Prop :=
  ∀ n, P5405780919308639274.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5405780919308639274.correct : P5405780919308639274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P5405780919308639274.a, A100088.P16898438507576814989.a] [A000079, A000079.P10855139691139572931.a, A007910, A007910.P14724443002774358306.a]

end A100088

/-! ## A100088.P13447202457274045034

`A181586(n+1)+A181586(n)+A007909(n)`
-/

namespace A100088.P13447202457274045034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181586 (n + 1) + (A181586 n + A007909 n)

end

end A100088.P13447202457274045034

namespace A100088

/-- `A181586(n+1)+A181586(n)+A007909(n)` -/
def P13447202457274045034.Spec : Prop :=
  ∀ n, P13447202457274045034.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13447202457274045034.correct : P13447202457274045034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P13447202457274045034.a, A100088.P16898438507576814989.a] [A007909, A007909.P9585563749969821699.a, A181586, A181586.P18149457714210898442.a]

end A100088

/-! ## A100088.P11793964690634850577

`A007909(n)+A007910(n)-A016029(n+1)`
-/

namespace A100088.P11793964690634850577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007909 n + (A007910 n - A016029 (n + 1))

end

end A100088.P11793964690634850577

namespace A100088

/-- `A007909(n)+A007910(n)-A016029(n+1)` -/
def P11793964690634850577.Spec : Prop :=
  ∀ n, P11793964690634850577.a n = A100088 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11793964690634850577.correct : P11793964690634850577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100088, Nat.add_sub_cancel, A100088.P11793964690634850577.a, A100088.P16898438507576814989.a, A007909, A007909.P9585563749969821699.a, A007910, A007910.P14724443002774358306.a, A016029, A016029.P17561948932601970067.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -2, 1, -2] [1] [1, -2, 1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -2, 1, -2] [1] [1, -2, 1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1] [1, -2, 1, -2] [1] [1, -2, 1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100088

/-! ## A100088.P811843574390678975

`A007910(n)+A190569(n)-A007679(n+1)`
-/

namespace A100088.P811843574390678975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007910 n + (A190569 n - A007679 (n + 1))

end

end A100088.P811843574390678975

namespace A100088

/-- `A007910(n)+A190569(n)-A007679(n+1)` -/
def P811843574390678975.Spec : Prop :=
  ∀ n, P811843574390678975.a n = A100088 n

/-- Found by the tactic `common_recurrence`. -/
theorem P811843574390678975.correct : P811843574390678975.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100088, Nat.add_sub_cancel, A100088.P811843574390678975.a, A100088.P16898438507576814989.a, A007679, A007679.P14526759962440073437.a, A007910, A007910.P14724443002774358306.a, A190569, A190569.P11253134245967014220.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -2, 1, -2] [1] [1, -2, 1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 2] [1, -2, 1, -2] [1] [1, -2, 1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -2, 1, -2] [1] [1, -2, 1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100088

/-! ## A100088.P7881978457602919088

`A181586(n+1)+A181586(n+1)+A078008(n)`
-/

namespace A100088.P7881978457602919088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181586 (n + 1) + (A181586 (n + 1) + A078008 n)

end

end A100088.P7881978457602919088

namespace A100088

/-- `A181586(n+1)+A181586(n+1)+A078008(n)` -/
def P7881978457602919088.Spec : Prop :=
  ∀ n, P7881978457602919088.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7881978457602919088.correct : P7881978457602919088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P7881978457602919088.a, A100088.P16898438507576814989.a] [A078008, A078008.P1209086084566211837.a, A181586, A181586.P18149457714210898442.a]

end A100088

/-! ## A100088.P8301613965330048855

`Δ[2*a(n-1)-and(2, n-1)]` with `a(0)=1`
-/

namespace A100088.P8301613965330048855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1) - Int.land 2 ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A100088.P8301613965330048855

namespace A100088

/-- `Δ[2*a(n-1)-and(2, n-1)]` -/
def P8301613965330048855.Spec : Prop :=
  ∀ n, P8301613965330048855.a n = A100088 n

end A100088

/-! ## A100088.P6725283792989020000

`A283642(n)-A139814(n)`
-/

namespace A100088.P6725283792989020000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283642 n - A139814 n

end

end A100088.P6725283792989020000

namespace A100088

/-- `A283642(n)-A139814(n)` -/
def P6725283792989020000.Spec : Prop :=
  ∀ n, P6725283792989020000.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6725283792989020000.correct : P6725283792989020000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P6725283792989020000.a, A100088.P16898438507576814989.a] [A139814, A139814.P18168795064122599387.a, A283642, A283642.P8321737156268357527.a]

end A100088

/-! ## A100088.P2998689059749691567

`A007679(n+2)-A135541(n)`
-/

namespace A100088.P2998689059749691567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007679 (n + 2) - A135541 n

end

end A100088.P2998689059749691567

namespace A100088

/-- `A007679(n+2)-A135541(n)` -/
def P2998689059749691567.Spec : Prop :=
  ∀ n, P2998689059749691567.a n = A100088 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2998689059749691567.correct : P2998689059749691567.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A100088, Nat.add_sub_cancel, A100088.P2998689059749691567.a, A100088.P16898438507576814989.a, A007679, A007679.P14526759962440073437.a, A135541, A135541.P4717046441647572375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -1] [1, -2, 1, -2] [1] [1, -2, 1, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A100088

/-! ## A100088.P4364083023222687249

`2*A007910(n)-A000079(n)`
-/

namespace A100088.P4364083023222687249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007910 n - A000079 n

end

end A100088.P4364083023222687249

namespace A100088

/-- `2*A007910(n)-A000079(n)` -/
def P4364083023222687249.Spec : Prop :=
  ∀ n, P4364083023222687249.a n = A100088 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4364083023222687249.correct : P4364083023222687249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A100088] [A100088.P4364083023222687249.a, A100088.P16898438507576814989.a] [A000079, A000079.P10855139691139572931.a, A007910, A007910.P14724443002774358306.a]

end A100088

/-!
# A100089: a(n) = (3*n+1)!.

The programs for A100089, the canonical program `A100089.P17051160851446934327` is in `Seq.B000.C018`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100089 has offset 0).

The definition of A100089 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*n+1)!` (program `A100089.P17051160851446934327`, by `A100089.P17051160851446934327.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A100089.P17051160851446934327

`(3*n+1)!`

The canonical program, it is in `Seq.B000.C018`.
-/

namespace A100089

/-- `(3*n+1)!` -/
def P17051160851446934327.Spec : Prop :=
  ∀ n, (P17051160851446934327.a n : ℤ) = A100089 n

theorem P17051160851446934327.correct : P17051160851446934327.Spec := by
  intro n
  simp only [A100089]

end A100089

/-! ## A100089.P1025850757926881141

`record[(gcd(3, n+2)+n)!]`
-/

namespace A100089.P1025850757926881141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.gcd 3 (n + 2) + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100089.P1025850757926881141

namespace A100089

/-- `record[(gcd(3, n+2)+n)!]` -/
def P1025850757926881141.Spec : Prop :=
  ∀ n, (P1025850757926881141.a n : ℤ) = A100089 n

end A100089

/-! ## A100089.P3428625270128591969

`record[Δ[n*ceil(n/2)]!]`
-/

namespace A100089.P3428625270128591969
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℚ) / 2⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100089.P3428625270128591969

namespace A100089

/-- `record[Δ[n*ceil(n/2)]!]` -/
def P3428625270128591969.Spec : Prop :=
  ∀ n, (P3428625270128591969.a n : ℤ) = A100089 n

end A100089

/-! ## A100089.P1165413938142338041

`abs(1-(Δ[n²]+n)!)+1`
-/

namespace A100089.P1165413938142338041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n : ℤ)).toNat : ℤ)| + 1

end

end A100089.P1165413938142338041

namespace A100089

/-- `abs(1-(Δ[n²]+n)!)+1` -/
def P1165413938142338041.Spec : Prop :=
  ∀ n, P1165413938142338041.a n = A100089 n

end A100089

/-! ## A100089.P453638926068011126

`lcm(n+1, (n+1+n+n)!)`
-/

namespace A100089.P453638926068011126
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 1) (Nat.factorial (n + 1 + n + n))

end

end A100089.P453638926068011126

namespace A100089

/-- `lcm(n+1, (n+1+n+n)!)` -/
def P453638926068011126.Spec : Prop :=
  ∀ n, (P453638926068011126.a n : ℤ) = A100089 n

end A100089

/-!
# A100091: Arithmetic mean of the first n primes and a minimal number greater than prime(n) such that an integer results.

The programs for A100091, there is no canonical definition to state claims against.
-/

/-! ## A100091.P4890899480183209280

`ceil((A072055(n+1)+A007504(n))/(n+2))`
-/

namespace A100091.P4890899480183209280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A072055 (n + 1) + A007504 n : ℚ) / (n + 2 : ℚ)⌉

end

end A100091.P4890899480183209280

/-! ## A100091.P4163374172212592525

`A320848(n+2)+A164886(A010754(n))`
-/

namespace A100091.P4163374172212592525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320848 (n + 2) + A164886 (A010754 n).toNat

end

end A100091.P4163374172212592525

/-! ## A100091.P2821168798417759350

`A143824(A368887(n+1)+A080430(n+2))`
-/

namespace A100091.P2821168798417759350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143824 (A368887 (n + 1) + A080430 (n + 2)).toNat

end

end A100091.P2821168798417759350

/-!
# A100092: Number of n-celled polyominoes with minimum perimeter.

The programs for A100092, there is no canonical definition to state claims against.
-/

/-! ## A100092.P16688374825335558569

`A308300(∑[A083479(n)]+C(2, n+2))`
-/

namespace A100092.P16688374825335558569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083479 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308300 (∑ j ∈ Finset.range (n + 1), f1 j + (Nat.choose 2 (n + 2) : ℤ)).toNat

end

end A100092.P16688374825335558569

/-! ## A100092.P13486647728769583941

`A342243(A000124(n)-A083479(n))`
-/

namespace A100092.P13486647728769583941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342243 (A000124 n - A083479 n).toNat

end

end A100092.P13486647728769583941

/-!
# A100093: a(n) = A100092(n^2+1).

The programs for A100093, there is no canonical definition to state claims against.
-/

/-! ## A100093.P7149210470046322118

`A100092(n²+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A100093.P7149210470046322118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100092 (n ^ 2 + 1)

end

end A100093.P7149210470046322118

/-! ## A100093.P3672707500420528285

`A100092(fp[sqrt(n)])`
-/

namespace A100093.P3672707500420528285
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100092 (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0)

end

end A100093.P3672707500420528285

/-!
# A100094: a(n) = A100092(n^2+n+1).

The programs for A100094, there is no canonical definition to state claims against.
-/

/-! ## A100094.P3547824577920970384

`A100092(n²+n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A100094.P3547824577920970384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100092 (n ^ 2 + n + 1)

end

end A100094.P3547824577920970384

/-! ## A100094.P1207284460859177569

`record[A100092(∑[A005131(n)])]`
-/

namespace A100094.P1207284460859177569
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005131 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100092 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100094.P1207284460859177569

/-! ## A100094.P17397464091568777422

`record[A100092(∑[A028242(n)])]`
-/

namespace A100094.P17397464091568777422
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100092 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100094.P17397464091568777422

/-! ## A100094.P16392914616399271769

`record[A100092(∑[A093178(n)])]`
-/

namespace A100094.P16392914616399271769
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100092 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100094.P16392914616399271769

/-! ## A100094.P16105924332122552255

`record[A100092(n+2)/A100092(n)]`
-/

namespace A100094.P16105924332122552255
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100092 (n + 2) : ℚ) / (A100092 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A100094.P16105924332122552255

/-!
# A100095: An inverse Chebyshev transform of the Fibonacci numbers.

The programs for A100095, the canonical program `A100095.P12316261596639991385` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100095 has offset 0).

The definition of A100095 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100095.P12316261596639991385

`∑{#}[floor(n/2), C(n, #)*A000045(n-2*#)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100095

/-- `∑{#}[floor(n/2), C(n, #)*A000045(n-2*#)]` -/
def P12316261596639991385.Spec : Prop :=
  ∀ n, P12316261596639991385.a n = A100095 n

theorem P12316261596639991385.correct : P12316261596639991385.Spec := by
  intro n
  simp only [A100095]

end A100095

/-! ## A100095.P15131241796405216127

`A098615(n)-A126869(n)`
-/

namespace A100095.P15131241796405216127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098615 n - A126869 n

end

end A100095.P15131241796405216127

namespace A100095

/-- `A098615(n)-A126869(n)` -/
def P15131241796405216127.Spec : Prop :=
  ∀ n, P15131241796405216127.a n = A100095 n

end A100095

/-! ## A100095.P1996727176954990318

`A098615(n)-Δ[A100066(n)]`
-/

namespace A100095.P1996727176954990318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100066 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098615 n - (f1 (n + 1) - f1 n)

end

end A100095.P1996727176954990318

namespace A100095

/-- `A098615(n)-Δ[A100066(n)]` -/
def P1996727176954990318.Spec : Prop :=
  ∀ n, P1996727176954990318.a n = A100095 n

end A100095

/-! ## A100095.P6723389881965499131

`A098615(n)-A108044(∑[n])`
-/

namespace A100095.P6723389881965499131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098615 n - A108044 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100095.P6723389881965499131

namespace A100095

/-- `A098615(n)-A108044(∑[n])` -/
def P6723389881965499131.Spec : Prop :=
  ∀ n, P6723389881965499131.a n = A100095 n

end A100095

/-! ## A100095.P15729832610794725252

`A098615(n)-A116389(∑[n])`
-/

namespace A100095.P15729832610794725252
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098615 n - A116389 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A100095.P15729832610794725252

namespace A100095

/-- `A098615(n)-A116389(∑[n])` -/
def P15729832610794725252.Spec : Prop :=
  ∀ n, P15729832610794725252.a n = A100095 n

end A100095

/-!
# A100096: An inverse Chebyshev transform of the Jacobsthal numbers.

The programs for A100096, the canonical program `A100096.P8346812833095849754` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100096 has offset 0).

The definition of A100096 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100096.P8346812833095849754

`∑{#}[floor(n/2), C(n, #)*A001045(n-2*#)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100096

/-- `∑{#}[floor(n/2), C(n, #)*A001045(n-2*#)]` -/
def P8346812833095849754.Spec : Prop :=
  ∀ n, P8346812833095849754.a n = A100096 n

theorem P8346812833095849754.correct : P8346812833095849754.Spec := by
  intro n
  simp only [A100096]

end A100096

/-!
# A100097: An inverse Chebyshev transform of the Pell numbers.

The programs for A100097, the canonical program `A100097.P481258095471177934` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100097 has offset 0).

The definition of A100097 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100097.P481258095471177934

`∑{#}[floor(n/2), C(n, #)*A000129(n-2*#)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100097

/-- `∑{#}[floor(n/2), C(n, #)*A000129(n-2*#)]` -/
def P481258095471177934.Spec : Prop :=
  ∀ n, P481258095471177934.a n = A100097 n

theorem P481258095471177934.correct : P481258095471177934.Spec := by
  intro n
  simp only [A100097]

end A100097

/-! ## A100097.P7788981290676378918

`A305561(n)-abs(A193382(2*n))`
-/

namespace A100097.P7788981290676378918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305561 n - |A193382 (2 * n)|

end

end A100097.P7788981290676378918

namespace A100097

/-- `A305561(n)-abs(A193382(2*n))` -/
def P7788981290676378918.Spec : Prop :=
  ∀ n, P7788981290676378918.a n = A100097 n

end A100097

/-! ## A100097.P9371351384769025538

`(A098617(n)-A126869(n))/2`
-/

namespace A100097.P9371351384769025538
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098617 n - A126869 n : ℚ) / 2

end

end A100097.P9371351384769025538

namespace A100097

/-- `(A098617(n)-A126869(n))/2` -/
def P9371351384769025538.Spec : Prop :=
  ∀ n, P9371351384769025538.a n = (A100097 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9371351384769025538.correct : P9371351384769025538.Spec := by
  intro n
  simp only [A100097, Nat.add_sub_cancel, A100097.P9371351384769025538.a, A100097.P481258095471177934.f1, A100097.P481258095471177934.a, A000129, A000129.P3563729298025900801.a, A098617, A098617.P7179912907923077978.a, A126869, A126869.P7982398467358120385.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100097

/-! ## A100097.P12242612868292427145

`A305561(n)-A004525(A126869(n))`
-/

namespace A100097.P12242612868292427145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305561 n - A004525 (A126869 n).toNat

end

end A100097.P12242612868292427145

namespace A100097

/-- `A305561(n)-A004525(A126869(n))` -/
def P12242612868292427145.Spec : Prop :=
  ∀ n, P12242612868292427145.a n = A100097 n

end A100097

/-! ## A100097.P1166894295172854273

`A004525(A098617(n)-A126869(n))`
-/

namespace A100097.P1166894295172854273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A098617 n - A126869 n).toNat

end

end A100097.P1166894295172854273

namespace A100097

/-- `A004525(A098617(n)-A126869(n))` -/
def P1166894295172854273.Spec : Prop :=
  ∀ n, P1166894295172854273.a n = A100097 n

end A100097

/-!
# A100098: An inverse Chebyshev transform of (1-x)/(1-2x).

The programs for A100098, the canonical program `A100098.P15120307028825142980` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100098 has offset 0).

The definition of A100098 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 253 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A100098.P15120307028825142980

`A126869(n)+A100099(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A100098

/-- `A126869(n)+A100099(n)` -/
def P15120307028825142980.Spec : Prop :=
  ∀ n, P15120307028825142980.a n = A100098 n

theorem P15120307028825142980.correct : P15120307028825142980.Spec := by
  intro n
  simp only [A100098]

end A100098

/-! ## A100098.P2387123720152016982

`abs(A127361(n))`
-/

namespace A100098.P2387123720152016982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A127361 n|

end

end A100098.P2387123720152016982

namespace A100098

/-- `abs(A127361(n))` -/
def P2387123720152016982.Spec : Prop :=
  ∀ n, P2387123720152016982.a n = A100098 n

end A100098

/-! ## A100098.P13167919242148714459

`A100067(n)-A100099(n)`
-/

namespace A100098.P13167919242148714459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100067 n - A100099 n

end

end A100098.P13167919242148714459

namespace A100098

/-- `A100067(n)-A100099(n)` -/
def P13167919242148714459.Spec : Prop :=
  ∀ n, P13167919242148714459.a n = A100098 n

end A100098

/-! ## A100098.P10200593503338157178

`A033999(n)*A127361(n)`
-/

namespace A100098.P10200593503338157178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A127361 n

end

end A100098.P10200593503338157178

namespace A100098

/-- `A033999(n)*A127361(n)` -/
def P10200593503338157178.Spec : Prop :=
  ∀ n, P10200593503338157178.a n = A100098 n

end A100098

/-! ## A100098.P12833212346189875464

`gcd(A000038(n), A127361(n))`
-/

namespace A100098.P12833212346189875464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A127361 n)

end

end A100098.P12833212346189875464

namespace A100098

/-- `gcd(A000038(n), A127361(n))` -/
def P12833212346189875464.Spec : Prop :=
  ∀ n, (P12833212346189875464.a n : ℤ) = A100098 n

end A100098

/-! ## A100098.P4270175517578526359

`lcm(A006466(n), A127361(n))`
-/

namespace A100098.P4270175517578526359
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006466 n) (A127361 n)

end

end A100098.P4270175517578526359

namespace A100098

/-- `lcm(A006466(n), A127361(n))` -/
def P4270175517578526359.Spec : Prop :=
  ∀ n, (P4270175517578526359.a n : ℤ) = A100098 n

end A100098

/-! ## A100098.P9069461445493609317

`2*A100067(n)-A127358(n)`
-/

namespace A100098.P9069461445493609317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100067 n - A127358 n

end

end A100098.P9069461445493609317

namespace A100098

/-- `2*A100067(n)-A127358(n)` -/
def P9069461445493609317.Spec : Prop :=
  ∀ n, P9069461445493609317.a n = A100098 n

end A100098

/-! ## A100098.P2089886536956159674

`A127358(n)-2*A100099(n)`
-/

namespace A100098.P2089886536956159674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127358 n - 2 * A100099 n

end

end A100098.P2089886536956159674

namespace A100098

/-- `A127358(n)-2*A100099(n)` -/
def P2089886536956159674.Spec : Prop :=
  ∀ n, P2089886536956159674.a n = A100098 n

end A100098

/-! ## A100098.P9754684358257508151

`(A026641(n)-A188289(n))*A127361(n)`
-/

namespace A100098.P9754684358257508151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A026641 n - A188289 n) * A127361 n

end

end A100098.P9754684358257508151

namespace A100098

/-- `(A026641(n)-A188289(n))*A127361(n)` -/
def P9754684358257508151.Spec : Prop :=
  ∀ n, P9754684358257508151.a n = A100098 n

end A100098

/-! ## A100098.P9116183093801185596

`∑{#}[n, (-1)^(n-#)*C(n, #)*A112657(#)]`
-/

namespace A100098.P9116183093801185596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A112657 k : ℚ)

end

end A100098.P9116183093801185596

namespace A100098

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A112657(#)]` -/
def P9116183093801185596.Spec : Prop :=
  ∀ n, P9116183093801185596.a n = (A100098 n : ℚ)

end A100098

/-!
# A100099: An inverse Chebyshev transform of x/(1-2x).

The programs for A100099, the canonical program `A100099.P9209090280099343260` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A100099 has offset 0).

The definition of A100099 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A100099.P9209090280099343260

`∑{#}[n, C(n, floor(#/2))*A001045(n-#)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A100099

/-- `∑{#}[n, C(n, floor(#/2))*A001045(n-#)]` -/
def P9209090280099343260.Spec : Prop :=
  ∀ n, P9209090280099343260.a n = A100099 n

theorem P9209090280099343260.correct : P9209090280099343260.Spec := by
  intro n
  simp only [A100099]

end A100099

/-! ## A100099.P3512238348359532506

`∑{#}[floor((n-1)/2), 2^(n-2*#-1)*C(n, #)]`
-/

namespace A100099.P3512238348359532506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) - 1 : ℤ) * (Nat.choose n k : ℚ)

end

end A100099.P3512238348359532506

namespace A100099

/-- `∑{#}[floor((n-1)/2), 2^(n-2*#-1)*C(n, #)]` -/
def P3512238348359532506.Spec : Prop :=
  ∀ n, P3512238348359532506.a n = (A100099 n : ℚ)

end A100099

/-! ## A100099.P15340271273340184667

`A100098(n)-A126869(n)`
-/

namespace A100099.P15340271273340184667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100098 n - A126869 n

end

end A100099.P15340271273340184667

namespace A100099

/-- `A100098(n)-A126869(n)` -/
def P15340271273340184667.Spec : Prop :=
  ∀ n, P15340271273340184667.a n = A100099 n

/-- Found by the tactic `unfold_references`. -/
theorem P15340271273340184667.correct : P15340271273340184667.Spec := by
  intro n
  simp only [A100099, Nat.add_sub_cancel, A100099.P15340271273340184667.a, A100099.P9209090280099343260.f1, A100099.P9209090280099343260.a, A001045, A001045.P7867134490160464591.a, A100098, A100098.P15120307028825142980.a, A126869, A126869.P7982398467358120385.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A100099

/-! ## A100099.P8729325544937959895

`A100067(n)-A100098(n)`
-/

namespace A100099.P8729325544937959895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100067 n - A100098 n

end

end A100099.P8729325544937959895

namespace A100099

/-- `A100067(n)-A100098(n)` -/
def P8729325544937959895.Spec : Prop :=
  ∀ n, P8729325544937959895.a n = A100099 n

end A100099

/-! ## A100099.P1467749651193785362

`abs(A126869(n)-A127361(n))`
-/

namespace A100099.P1467749651193785362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A126869 n - A127361 n|

end

end A100099.P1467749651193785362

namespace A100099

/-- `abs(A126869(n)-A127361(n))` -/
def P1467749651193785362.Spec : Prop :=
  ∀ n, P1467749651193785362.a n = A100099 n

end A100099

/-! ## A100099.P604721484313419296

`A127358(n)-A100067(n)`
-/

namespace A100099.P604721484313419296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127358 n - A100067 n

end

end A100099.P604721484313419296

namespace A100099

/-- `A127358(n)-A100067(n)` -/
def P604721484313419296.Spec : Prop :=
  ∀ n, P604721484313419296.a n = A100099 n

end A100099

/-! ## A100099.P4471110733496760816

`(A127358(n)-A100098(n))/2`
-/

namespace A100099.P4471110733496760816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127358 n - A100098 n : ℚ) / 2

end

end A100099.P4471110733496760816

namespace A100099

/-- `(A127358(n)-A100098(n))/2` -/
def P4471110733496760816.Spec : Prop :=
  ∀ n, P4471110733496760816.a n = (A100099 n : ℚ)

end A100099

/-! ## A100099.P702990435867173276

`(A127358(n)-A126869(n))/3`
-/

namespace A100099.P702990435867173276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127358 n - A126869 n : ℚ) / 3

end

end A100099.P702990435867173276

namespace A100099

/-- `(A127358(n)-A126869(n))/3` -/
def P702990435867173276.Spec : Prop :=
  ∀ n, P702990435867173276.a n = (A100099 n : ℚ)

end A100099

