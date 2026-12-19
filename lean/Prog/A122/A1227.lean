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
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A122700: Numbers k such that the length of the continued fraction for (k/m) is maximized for a unique m (1 < m < k).

The programs for A122700, there is no canonical definition to state claims against.
-/

/-! ## A122700.P3744158289139933683

`floor(A089642(n+1)+acot(n))`
-/

namespace A122700.P3744158289139933683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A089642 (n + 1) : ℝ) + SequenceMachineLib.acot (n : ℝ)⌋

end

end A122700.P3744158289139933683

/-! ## A122700.P3013186044673193387

`A089642(n%a(n-1)+1)` with `a(0)=2`
-/

namespace A122700.P3013186044673193387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A089642 (Int.tmod (n : ℤ) (a (n - 1)) + 1).toNat

end

end A122700.P3013186044673193387

/-! ## A122700.P9661406190201161061

`A089642(C(n+1, n))+C(2, n+2)`
-/

namespace A122700.P9661406190201161061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089642 (Nat.choose (n + 1) n) + (Nat.choose 2 (n + 2) : ℤ)

end

end A122700.P9661406190201161061

/-! ## A122700.P17763708003867541524

`A089642(n+1)+A000007(n)`
-/

namespace A122700.P17763708003867541524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089642 (n + 1) + A000007 n

end

end A122700.P17763708003867541524

/-! ## A122700.P18425200395745665879

`A054977(n)*A089642(n+1)`
-/

namespace A122700.P18425200395745665879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n * A089642 (n + 1)

end

end A122700.P18425200395745665879

/-! ## A122700.P15727001927030766791

`A014963(4*n+2)*A089642(n+1)`
-/

namespace A122700.P15727001927030766791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (4 * n + 2) * A089642 (n + 1)

end

end A122700.P15727001927030766791

/-! ## A122700.P8344645178925562319

`A089642(n+1)+A000045(C(2, n+2))`
-/

namespace A122700.P8344645178925562319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089642 (n + 1) + A000045 (Nat.choose 2 (n + 2))

end

end A122700.P8344645178925562319

/-! ## A122700.P15351420977251129445

`A000041(C(2, n+1))*A089642(n+1)`
-/

namespace A122700.P15351420977251129445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (Nat.choose 2 (n + 1)) * A089642 (n + 1)

end

end A122700.P15351420977251129445

/-! ## A122700.P10022136234397717704

`floor(A089642(n+1)+2/A000040(n+1))`
-/

namespace A122700.P10022136234397717704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A089642 (n + 1) : ℚ) + 2 / (A000040 (n + 1) : ℚ)⌋

end

end A122700.P10022136234397717704

/-! ## A122700.P12105440751913154728

`A020639(ceil(2/(n+1)))*A089642(n+1)`
-/

namespace A122700.P12105440751913154728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 ⌈2 / (n + 1 : ℚ)⌉.toNat * A089642 (n + 1)

end

end A122700.P12105440751913154728

/-! ## A122700.P13437554757397987474

`or(A008683(8*a(n-1)), A089642(n+1))` with `a(0)=2`
-/

namespace A122700.P13437554757397987474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  Int.lor (A008683 (8 * a (n - 1)).toNat) (A089642 (n + 1))

end

end A122700.P13437554757397987474

/-! ## A122700.P1514586511649124285

`A181440(A089642(n+1))`
-/

namespace A122700.P1514586511649124285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181440 (A089642 (n + 1)).toNat

end

end A122700.P1514586511649124285

/-!
# A122701: a(0)=0, a(n) = 2*a(floor(n/2)) + n - 1 for n > 0.

The programs for A122701, the canonical program `A122701.P12348990909977339968` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122701 has offset 0).

The definition of A122701 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(floor(n/2))+n-1` (program `A122701.P12348990909977339968`, by `A122701.P12348990909977339968.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122701.P12348990909977339968

`2*a(floor(n/2))+n-1` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122701

/-- `2*a(floor(n/2))+n-1` -/
def P12348990909977339968.Spec : Prop :=
  ∀ n, P12348990909977339968.a n = A122701 n

theorem P12348990909977339968.correct : P12348990909977339968.Spec := by
  intro n
  simp only [A122701]

end A122701

/-! ## A122701.P9654629828858029762

`2*a(floor(n/2))+n-1` with `a(0)=0`
-/

namespace A122701.P9654629828858029762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 * a ⌊(n : ℚ) / 2⌋.toNat + ((n : ℤ) - 1)

end

end A122701.P9654629828858029762

namespace A122701

/-- `2*a(floor(n/2))+n-1` -/
def P9654629828858029762.Spec : Prop :=
  ∀ n, P9654629828858029762.a n = A122701 n

end A122701

/-! ## A122701.P17853704077709271299

`a(floor(n/2))*2-(1-n)` with `a(0)=0`
-/

namespace A122701.P17853704077709271299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a ⌊(n : ℚ) / 2⌋.toNat * 2 - (1 - (n : ℤ))

end

end A122701.P17853704077709271299

namespace A122701

/-- `a(floor(n/2))*2-(1-n)` -/
def P17853704077709271299.Spec : Prop :=
  ∀ n, P17853704077709271299.a n = A122701 n

end A122701

/-! ## A122701.P3945279690229764814

`∑[or(1, 2*a(∑[n]%n))]` with `a(0)=0, a(1)=0`
-/

namespace A122701.P3945279690229764814
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  Nat.lor 1 (2 * f1 ((∑ j ∈ Finset.range (n + 1), f2 j) % n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122701.P3945279690229764814

namespace A122701

/-- `∑[or(1, 2*a(∑[n]%n))]` -/
def P3945279690229764814.Spec : Prop :=
  ∀ n, (P3945279690229764814.a n : ℤ) = A122701 n

end A122701

/-! ## A122701.P1015966991485866107

`n-1+a(floor(n/2))+a(floor(n/2))` with `a(0)=0`
-/

namespace A122701.P1015966991485866107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - 1 + a ⌊(n : ℚ) / 2⌋.toNat + a ⌊(n : ℚ) / 2⌋.toNat

end

end A122701.P1015966991485866107

namespace A122701

/-- `n-1+a(floor(n/2))+a(floor(n/2))` -/
def P1015966991485866107.Spec : Prop :=
  ∀ n, P1015966991485866107.a n = A122701 n

end A122701

/-! ## A122701.P14798253257954541853

`n-(1-a(floor(n/2))-a(floor(n/2)))` with `a(0)=0`
-/

namespace A122701.P14798253257954541853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (n : ℤ) - (1 - a ⌊(n : ℚ) / 2⌋.toNat - a ⌊(n : ℚ) / 2⌋.toNat)

end

end A122701.P14798253257954541853

namespace A122701

/-- `n-(1-a(floor(n/2))-a(floor(n/2)))` -/
def P14798253257954541853.Spec : Prop :=
  ∀ n, P14798253257954541853.a n = A122701 n

end A122701

/-! ## A122701.P17089919445032398938

`∑[xor(n, A153151(n))]`
-/

namespace A122701.P17089919445032398938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A153151 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122701.P17089919445032398938

namespace A122701

/-- `∑[xor(n, A153151(n))]` -/
def P17089919445032398938.Spec : Prop :=
  ∀ n, P17089919445032398938.a n = A122701 n

end A122701

/-! ## A122701.P7060217243251347463

`∑[xor(n, n-1)%A028310(n)]`
-/

namespace A122701.P7060217243251347463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.xor (n : ℤ) ((n : ℤ) - 1)) (A028310 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122701.P7060217243251347463

namespace A122701

/-- `∑[xor(n, n-1)%A028310(n)]` -/
def P7060217243251347463.Spec : Prop :=
  ∀ n, P7060217243251347463.a n = A122701 n

end A122701

/-! ## A122701.P13910376177059979105

`A023443(n)+2*a(floor(n/2))` with `a(0)=0`
-/

namespace A122701.P13910376177059979105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A023443 n + 2 * a ⌊(n : ℚ) / 2⌋.toNat

end

end A122701.P13910376177059979105

namespace A122701

/-- `A023443(n)+2*a(floor(n/2))` -/
def P13910376177059979105.Spec : Prop :=
  ∀ n, P13910376177059979105.a n = A122701 n

end A122701

/-! ## A122701.P5596619586204367827

`∑[A135481(A261693(n))%A028310(n)]`
-/

namespace A122701.P5596619586204367827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135481 (A261693 n).toNat) (A028310 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122701.P5596619586204367827

namespace A122701

/-- `∑[A135481(A261693(n))%A028310(n)]` -/
def P5596619586204367827.Spec : Prop :=
  ∀ n, P5596619586204367827.a n = A122701 n

end A122701

/-!
# A122704: a(n) = Sum_{k=0..n} 3^(n-k)*A123125(n, k).

The programs for A122704, the canonical program `A122704.P5935536017074335233` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122704 has offset 0).

The definition of A122704 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122704.P5935536017074335233

`∑{#}[n, A131689(C(n+1, 2)+#)*2^(n-#)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A122704

/-- `∑{#}[n, A131689(C(n+1, 2)+#)*2^(n-#)]` -/
def P5935536017074335233.Spec : Prop :=
  ∀ n, P5935536017074335233.a n = (A122704 n : ℚ)

end A122704

/-! ## A122704.P13141497578857773599

`∑{#}[n, 3^(n-#)*A123125(C(n+1, 2)+#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A122704.P13141497578857773599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A123125 (Nat.choose (n + 1) 2 + k) : ℚ)

end

end A122704.P13141497578857773599

namespace A122704

/-- `∑{#}[n, 3^(n-#)*A123125(C(n+1, 2)+#)]` -/
def P13141497578857773599.Spec : Prop :=
  ∀ n, P13141497578857773599.a n = (A122704 n : ℚ)

end A122704

/-! ## A122704.P1035080616885965266

`ceil(A190818(n)/2)`
-/

namespace A122704.P1035080616885965266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A190818 n : ℚ) / 2⌉

end

end A122704.P1035080616885965266

namespace A122704

/-- `ceil(A190818(n)/2)` -/
def P1035080616885965266.Spec : Prop :=
  ∀ n, P1035080616885965266.a n = A122704 n

end A122704

/-! ## A122704.P7251489049210617926

`ceil(A123227(n)/3)`
-/

namespace A122704.P7251489049210617926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A123227 n : ℚ) / 3⌉

end

end A122704.P7251489049210617926

namespace A122704

/-- `ceil(A123227(n)/3)` -/
def P7251489049210617926.Spec : Prop :=
  ∀ n, P7251489049210617926.a n = A122704 n

end A122704

/-! ## A122704.P689893795937224420

`A190818(A028310(n))/2`
-/

namespace A122704.P689893795937224420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190818 (A028310 n).toNat : ℚ) / 2

end

end A122704.P689893795937224420

namespace A122704

/-- `A190818(A028310(n))/2` -/
def P689893795937224420.Spec : Prop :=
  ∀ n, P689893795937224420.a n = (A122704 n : ℚ)

end A122704

/-! ## A122704.P8663118701813672040

`gcd(A123227(n), A190818(n))`
-/

namespace A122704.P8663118701813672040
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A123227 n) (A190818 n)

end

end A122704.P8663118701813672040

namespace A122704

/-- `gcd(A123227(n), A190818(n))` -/
def P8663118701813672040.Spec : Prop :=
  ∀ n, (P8663118701813672040.a n : ℤ) = A122704 n

end A122704

/-! ## A122704.P7823732395878066082

`A190818(n)/(A178334(n)+1)`
-/

namespace A122704.P7823732395878066082
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190818 n : ℚ) / (A178334 n + 1 : ℚ)

end

end A122704.P7823732395878066082

namespace A122704

/-- `A190818(n)/(A178334(n)+1)` -/
def P7823732395878066082.Spec : Prop :=
  ∀ n, P7823732395878066082.a n = (A122704 n : ℚ)

end A122704

/-! ## A122704.P6160385645244670954

`A190818(n)/A060135(A178334(n))`
-/

namespace A122704.P6160385645244670954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190818 n : ℚ) / (A060135 (A178334 n).toNat : ℚ)

end

end A122704.P6160385645244670954

namespace A122704

/-- `A190818(n)/A060135(A178334(n))` -/
def P6160385645244670954.Spec : Prop :=
  ∀ n, P6160385645244670954.a n = (A122704 n : ℚ)

end A122704

/-! ## A122704.P14390148678591464023

`A123227(n)%A190818(A028310(n))`
-/

namespace A122704.P14390148678591464023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A123227 n) (A190818 (A028310 n).toNat)

end

end A122704.P14390148678591464023

namespace A122704

/-- `A123227(n)%A190818(A028310(n))` -/
def P14390148678591464023.Spec : Prop :=
  ∀ n, P14390148678591464023.a n = A122704 n

end A122704

/-! ## A122704.P12765649325848480281

`A123227(n)/A123227(n/A028310(n))`
-/

namespace A122704.P12765649325848480281
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123227 n : ℚ) / (A123227 (SequenceMachineLib.roundAway ((n : ℚ) / (A028310 n : ℚ))).toNat : ℚ)

end

end A122704.P12765649325848480281

namespace A122704

/-- `A123227(n)/A123227(n/A028310(n))` -/
def P12765649325848480281.Spec : Prop :=
  ∀ n, P12765649325848480281.a n = (A122704 n : ℚ)

end A122704

/-!
# A122705: Dimension of the space of totally primitive elements of degree n in the Hopf algebra of parking functions, regarded as a bidendriform algebra.

The programs for A122705, there is no canonical definition to state claims against.
-/

/-! ## A122705.P3384341190305110667

`A127287(A124566(n))`
-/

namespace A122705.P3384341190305110667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127287 (A124566 n).toNat

end

end A122705.P3384341190305110667

/-!
# A122708: Number of connected parking functions of length n. This is the number of independent algebraic generators in degree n of the Hopf algebra of parking functions.

The programs for A122708, there is no canonical definition to state claims against.
-/

/-! ## A122708.P11746352469219925739

`A141313(n+1)/2^(n+1)`
-/

namespace A122708.P11746352469219925739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141313 (n + 1) : ℚ) / (2 ^ (n + 1) : ℚ)

end

end A122708.P11746352469219925739

/-!
# A122709: a(0)=1; thereafter a(n) = 9*n - 3.

The programs for A122709, the canonical program `A122709.P4151605629982792970` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122709 has offset 0).

The definition of A122709 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122709.P4151605629982792970

`max(9*n-3, 1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122709

/-- `max(9*n-3, 1)` -/
def P4151605629982792970.Spec : Prop :=
  ∀ n, P4151605629982792970.a n = A122709 n

theorem P4151605629982792970.correct : P4151605629982792970.Spec := by
  intro n
  simp only [A122709]

end A122709

/-!
# A122710: Primes of the form p^2 + q^8 where p and q are primes.

The programs for A122710, the canonical program `A122710.P1997872951658746602` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122710 has offset 1).

The definition of A122710 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1069 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122710.P1997872951658746602

`∩[A001248(n+1)+256, A256776(n+1)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A122710

/-- `∩[A001248(n+1)+256, A256776(n+1)]` -/
def P1997872951658746602.Spec : Prop :=
  ∀ n, (P1997872951658746602.a n : ℤ) = A122710 (n + 1)

theorem P1997872951658746602.correct : P1997872951658746602.Spec := by
  intro n
  simp only [A122710, Nat.add_sub_cancel]

end A122710

/-! ## A122710.P6898154274120820484

`∩[A256776(n+1), A262340(n+1)]`
-/

namespace A122710.P6898154274120820484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256776 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262340 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122710.P6898154274120820484

namespace A122710

/-- `∩[A256776(n+1), A262340(n+1)]` -/
def P6898154274120820484.Spec : Prop :=
  ∀ n, (P6898154274120820484.a n : ℤ) = A122710 (n + 1)

end A122710

/-! ## A122710.P17042831860685886813

`p?[256+p?[round(8*n/7)]²]`
-/

namespace A122710.P17042831860685886813
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  256 + f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122710.P17042831860685886813

namespace A122710

/-- `p?[256+p?[round(8*n/7)]²]` -/
def P17042831860685886813.Spec : Prop :=
  ∀ n, P17042831860685886813.a n = A122710 (n + 1)

end A122710

/-! ## A122710.P2716288707050071776

`p?[A001248(n+1)+256]`
-/

namespace A122710.P2716288707050071776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) + 256

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122710.P2716288707050071776

namespace A122710

/-- `p?[A001248(n+1)+256]` -/
def P2716288707050071776.Spec : Prop :=
  ∀ n, P2716288707050071776.a n = A122710 (n + 1)

end A122710

/-!
# A122719: Primes p such that (2p)!! - 1 is prime.

The programs for A122719, there is no canonical definition to state claims against.
-/

/-! ## A122719.P2041450311430997628

`p?[A091415(n+1)]`
-/

namespace A122719.P2041450311430997628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091415 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122719.P2041450311430997628

/-! ## A122719.P2121889305767162983

`record[A006530(A007749(n+2))]`
-/

namespace A122719.P2121889305767162983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A007749 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122719.P2121889305767162983

/-! ## A122719.P11524465123628959243

`filter[A091415(n+1), A010051(#)]`
-/

namespace A122719.P11524465123628959243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091415 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A122719.P11524465123628959243

/-! ## A122719.P8591267402020198489

`filter[A091415(n+1), A252233(#)]`
-/

namespace A122719.P8591267402020198489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091415 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A252233 (f1 j).toNat = 1) n)

end

end A122719.P8591267402020198489

/-!
# A122720: Number of free generators of degree n of the primitive Lie algebra of the Hopf algebra of parking functions.

The programs for A122720, there is no canonical definition to state claims against.
-/

/-! ## A122720.P13908729012153608109

`∑[A000015(A002296(n))]`
-/

namespace A122720.P13908729012153608109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A002296 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122720.P13908729012153608109

/-!
# A122723: Primes that are the sum of three distinct positive cubes.

The programs for A122723, there is no canonical definition to state claims against.
-/

/-! ## A122723.P7180220952828844322

`p?[A024975(n+1)]`
-/

namespace A122723.P7180220952828844322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122723.P7180220952828844322

/-! ## A122723.P3650170210771851756

`A024975(A024976(1+n))`
-/

namespace A122723.P3650170210771851756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (A024976 (1 + n)).toNat

end

end A122723.P3650170210771851756

/-! ## A122723.P6272453948744391413

`∩[A000040(n+1), A024975(n+1)]`
-/

namespace A122723.P6272453948744391413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P6272453948744391413

/-! ## A122723.P13196940038984116778

`∩[A004139(n+1), A024975(n+1)]`
-/

namespace A122723.P13196940038984116778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P13196940038984116778

/-! ## A122723.P14639031667177534189

`∩[A006005(n+1), A024975(n+1)]`
-/

namespace A122723.P14639031667177534189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P14639031667177534189

/-! ## A122723.P12622352284217862769

`∩[A007490(n+1), A024975(n+1)]`
-/

namespace A122723.P12622352284217862769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P12622352284217862769

/-! ## A122723.P8761764361376442250

`∩[A008578(n+1), A024975(n+1)]`
-/

namespace A122723.P8761764361376442250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P8761764361376442250

/-! ## A122723.P11139501119016627823

`∩[A024975(n+1), A033946(n+1)]`
-/

namespace A122723.P11139501119016627823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P11139501119016627823

/-! ## A122723.P16900252486266469193

`∩[A024975(n+1), A038672(n+1)]`
-/

namespace A122723.P16900252486266469193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038672 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P16900252486266469193

/-! ## A122723.P11698063606848113219

`∩[A024975(n+1), A045319(n+1)]`
-/

namespace A122723.P11698063606848113219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P11698063606848113219

/-! ## A122723.P17067530007713186806

`∩[A024975(n+1), A045344(n+1)]`
-/

namespace A122723.P17067530007713186806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P17067530007713186806

/-! ## A122723.P15230260695087685047

`∩[A024975(n+1), A046022(n+1)]`
-/

namespace A122723.P15230260695087685047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P15230260695087685047

/-! ## A122723.P15930478479428412501

`∩[A024975(n+1), A051948(n+1)]`
-/

namespace A122723.P15930478479428412501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P15930478479428412501

/-! ## A122723.P10698586767070916557

`∩[A024975(n+1), A053813(n+1)]`
-/

namespace A122723.P10698586767070916557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P10698586767070916557

/-! ## A122723.P9863423525022525660

`∩[A024975(n+1), A062972(n+1)]`
-/

namespace A122723.P9863423525022525660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P9863423525022525660

/-! ## A122723.P13065728542447003728

`∩[A024975(n+1), A064728(n+1)]`
-/

namespace A122723.P13065728542447003728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064728 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P13065728542447003728

/-! ## A122723.P13334647686433852140

`∩[A024975(n+1), A065091(n+1)]`
-/

namespace A122723.P13334647686433852140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P13334647686433852140

/-! ## A122723.P6045039299072035277

`∩[A024975(n+1), A065376(n+1)]`
-/

namespace A122723.P6045039299072035277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P6045039299072035277

/-! ## A122723.P11942392802415417043

`∩[A024975(n+1), A065396(n+1)]`
-/

namespace A122723.P11942392802415417043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P11942392802415417043

/-! ## A122723.P7964860353342852167

`∩[A024975(n+1), A066050(n+1)]`
-/

namespace A122723.P7964860353342852167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122723.P7964860353342852167

/-!
# A122724: Primes p such that (2p)! - 1 is also prime.

The programs for A122724, there is no canonical definition to state claims against.
-/

/-! ## A122724.P13887495287270803602

`p?[A001281(A002982(n+1))]`
-/

namespace A122724.P13887495287270803602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A002982 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122724.P13887495287270803602

/-! ## A122724.P14427776048039299004

`p?[A006370(A088412(n+1))]`
-/

namespace A122724.P14427776048039299004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A088412 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122724.P14427776048039299004

/-! ## A122724.P3388111683671486496

`p?[A006370(A002982(n+2))]`
-/

namespace A122724.P3388111683671486496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A002982 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122724.P3388111683671486496

/-!
# A122725: a(n) = A000670(n)^2.

The programs for A122725, the canonical program `A122725.P5692459659007454883` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122725 has offset 0).

The definition of A122725 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122725.P5692459659007454883

`A000670(n)²`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A122725

/-- `A000670(n)²` -/
def P5692459659007454883.Spec : Prop :=
  ∀ n, P5692459659007454883.a n = A122725 n

theorem P5692459659007454883.correct : P5692459659007454883.Spec := by
  intro n
  simp only [A122725]

end A122725

/-! ## A122725.P7504101477442984410

`A073146(∑[n])²`
-/

namespace A122725.P7504101477442984410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073146 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A122725.P7504101477442984410

namespace A122725

/-- `A073146(∑[n])²` -/
def P7504101477442984410.Spec : Prop :=
  ∀ n, P7504101477442984410.a n = A122725 n

end A122725

/-! ## A122725.P3374978771490361342

`A108694(∑[n])²`
-/

namespace A122725.P3374978771490361342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108694 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A122725.P3374978771490361342

namespace A122725

/-- `A108694(∑[n])²` -/
def P3374978771490361342.Spec : Prop :=
  ∀ n, P3374978771490361342.a n = A122725 n

end A122725

/-! ## A122725.P4325821062452104757

`A122101(∑[n])²`
-/

namespace A122725.P4325821062452104757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122101 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A122725.P4325821062452104757

namespace A122725

/-- `A122101(∑[n])²` -/
def P4325821062452104757.Spec : Prop :=
  ∀ n, P4325821062452104757.a n = A122725 n

end A122725

/-! ## A122725.P14090453641217839491

`A154921(∑[n])²`
-/

namespace A122725.P14090453641217839491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154921 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A122725.P14090453641217839491

namespace A122725

/-- `A154921(∑[n])²` -/
def P14090453641217839491.Spec : Prop :=
  ∀ n, P14090453641217839491.a n = A122725 n

end A122725

/-!
# A122726: Conjectured list of sociable numbers.

The programs for A122726, there is no canonical definition to state claims against.
-/

/-! ## A122726.P3694404334585440839

`A347770((n+1)*A276126(n)+17)`
-/

namespace A122726.P3694404334585440839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347770 ((n + 1 : ℤ) * A276126 n + 17).toNat

end

end A122726.P3694404334585440839

/-!
# A122727: Numbers k such that abs(9^k - 2^11) is prime.

The programs for A122727, there is no canonical definition to state claims against.
-/

/-! ## A122727.P5373228130160907766

`record[gcd(9*n, A297496(n))]`
-/

namespace A122727.P5373228130160907766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (9 * n : ℤ) (A297496 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122727.P5373228130160907766

/-! ## A122727.P9002294663834537112

`record[A353035(or(n, a(n-1)))]` with `a(0)=1, a(1)=0`
-/

namespace A122727.P9002294663834537112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  A353035 (Int.lor (n : ℤ) (f1 (n - 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122727.P9002294663834537112

/-!
# A122728: Primes that are the sum of 4 positive cubes.

The programs for A122728, there is no canonical definition to state claims against.
-/

/-! ## A122728.P11446833460455288312

`p?[A003327(n+1)]`
-/

namespace A122728.P11446833460455288312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122728.P11446833460455288312

/-! ## A122728.P8778846020823231284

`p?[record[A003327(A328396(n))]]`
-/

namespace A122728.P8778846020823231284
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (A328396 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122728.P8778846020823231284

/-! ## A122728.P11684407979838139235

`p?[record[A003327(A328397(n))]]`
-/

namespace A122728.P11684407979838139235
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (A328397 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122728.P11684407979838139235

/-! ## A122728.P12701721898379963619

`record[A006530(A003327(n+2))]`
-/

namespace A122728.P12701721898379963619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A003327 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122728.P12701721898379963619

/-! ## A122728.P10951829184959971914

`record[A020639(A003327(2+n))]`
-/

namespace A122728.P10951829184959971914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A003327 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122728.P10951829184959971914

/-! ## A122728.P10360407134972012737

`filter[A003327(n+1), A010051(#)]`
-/

namespace A122728.P10360407134972012737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A122728.P10360407134972012737

/-! ## A122728.P11369428744008305634

`∩[A000040(n+1), A003327(n+1)]`
-/

namespace A122728.P11369428744008305634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P11369428744008305634

/-! ## A122728.P2389284493436898666

`∩[A003327(n+1), A004139(n+1)]`
-/

namespace A122728.P2389284493436898666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P2389284493436898666

/-! ## A122728.P2969687668406332849

`∩[A003327(n+1), A006005(n+1)]`
-/

namespace A122728.P2969687668406332849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P2969687668406332849

/-! ## A122728.P10476596600537436150

`∩[A003327(n+1), A008578(n+1)]`
-/

namespace A122728.P10476596600537436150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P10476596600537436150

/-! ## A122728.P1647339567352497105

`∩[A003327(n+1), A033946(n+1)]`
-/

namespace A122728.P1647339567352497105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P1647339567352497105

/-! ## A122728.P4118458560549199219

`∩[A003327(n+1), A045319(n+1)]`
-/

namespace A122728.P4118458560549199219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P4118458560549199219

/-! ## A122728.P15499715155232297183

`∩[A003327(n+1), A045344(n+1)]`
-/

namespace A122728.P15499715155232297183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P15499715155232297183

/-! ## A122728.P17700306450806886096

`∩[A003327(n+1), A065091(n+1)]`
-/

namespace A122728.P17700306450806886096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P17700306450806886096

/-! ## A122728.P5127838072481246806

`∩[A003327(n+1), A065396(n+1)]`
-/

namespace A122728.P5127838072481246806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P5127838072481246806

/-! ## A122728.P3410451410369119385

`∩[A003327(n+1), A083249(n+1)]`
-/

namespace A122728.P3410451410369119385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P3410451410369119385

/-! ## A122728.P16758679287370064036

`∩[A003327(n+1), A116974(n+1)]`
-/

namespace A122728.P16758679287370064036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P16758679287370064036

/-! ## A122728.P2383854632045055881

`∩[A003327(n+1), A157996(n+1)]`
-/

namespace A122728.P2383854632045055881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157996 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P2383854632045055881

/-! ## A122728.P3511296947674966820

`∩[A003327(n+1), A158611(n+1)]`
-/

namespace A122728.P3511296947674966820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P3511296947674966820

/-! ## A122728.P1905560907607313456

`∩[A003327(n+1), A162788(n+1)]`
-/

namespace A122728.P1905560907607313456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162788 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122728.P1905560907607313456

/-!
# A122729: Primes that are the sum of 5 positive cubes.

The programs for A122729, there is no canonical definition to state claims against.
-/

/-! ## A122729.P5654040357534862103

`p?[A003328(n+1)]`
-/

namespace A122729.P5654040357534862103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122729.P5654040357534862103

/-! ## A122729.P14828145290931281043

`filter[A003328(1+n), A001222(#)]`
-/

namespace A122729.P14828145290931281043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A122729.P14828145290931281043

/-! ## A122729.P8630264947276218292

`filter[A003328(1+n), A008481(#)]`
-/

namespace A122729.P8630264947276218292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008481 (f1 j).toNat = 1) n)

end

end A122729.P8630264947276218292

/-! ## A122729.P14682882419367688849

`filter[A003328(1+n), A010051(#)]`
-/

namespace A122729.P14682882419367688849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A122729.P14682882419367688849

/-! ## A122729.P17140607019474673553

`filter[A003328(n+1), A074206(#)]`
-/

namespace A122729.P17140607019474673553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A074206 (f1 j).toNat = 1) n)

end

end A122729.P17140607019474673553

/-! ## A122729.P7804117509594085651

`∩[A000040(n+1), A003328(n+1)]`
-/

namespace A122729.P7804117509594085651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P7804117509594085651

/-! ## A122729.P9453274177912923609

`∩[A003328(n+1), A006005(n+1)]`
-/

namespace A122729.P9453274177912923609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P9453274177912923609

/-! ## A122729.P4508239558522334466

`∩[A003328(n+1), A008578(n+1)]`
-/

namespace A122729.P4508239558522334466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P4508239558522334466

/-! ## A122729.P3585105956262376546

`∩[A003328(n+1), A033946(n+1)]`
-/

namespace A122729.P3585105956262376546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P3585105956262376546

/-! ## A122729.P3616311092978428987

`∩[A003328(n+1), A045344(n+1)]`
-/

namespace A122729.P3616311092978428987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P3616311092978428987

/-! ## A122729.P3441534545919143811

`∩[A003328(n+1), A046022(n+1)]`
-/

namespace A122729.P3441534545919143811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P3441534545919143811

/-! ## A122729.P12148754183352895066

`∩[A003328(n+1), A051948(n+1)]`
-/

namespace A122729.P12148754183352895066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P12148754183352895066

/-! ## A122729.P17015229743077986777

`∩[A003328(n+1), A065091(n+1)]`
-/

namespace A122729.P17015229743077986777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P17015229743077986777

/-! ## A122729.P16439245899699005007

`∩[A003328(n+1), A065396(n+1)]`
-/

namespace A122729.P16439245899699005007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P16439245899699005007

/-! ## A122729.P1644929696151112424

`∩[A003328(n+1), A066050(n+1)]`
-/

namespace A122729.P1644929696151112424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P1644929696151112424

/-! ## A122729.P1247219636556993238

`∩[A003328(n+1), A067126(n+1)]`
-/

namespace A122729.P1247219636556993238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P1247219636556993238

/-! ## A122729.P2506319671139935638

`∩[A003328(n+1), A083249(n+1)]`
-/

namespace A122729.P2506319671139935638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P2506319671139935638

/-! ## A122729.P15791734287810955693

`∩[A003328(n+1), A108719(n+1)]`
-/

namespace A122729.P15791734287810955693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P15791734287810955693

/-! ## A122729.P12675538138549718732

`∩[A003328(n+1), A116974(n+1)]`
-/

namespace A122729.P12675538138549718732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P12675538138549718732

/-! ## A122729.P15426213629556044665

`∩[A003328(n+1), A158611(n+1)]`
-/

namespace A122729.P15426213629556044665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122729.P15426213629556044665

/-!
# A122730: Primes that are the sum of 6 positive cubes.

The programs for A122730, there is no canonical definition to state claims against.
-/

/-! ## A122730.P9393341297038929509

`p?[A003329(n+1)]`
-/

namespace A122730.P9393341297038929509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122730.P9393341297038929509

/-! ## A122730.P16627882809026610954

`p?[comp[A057907(n+1)]]`
-/

namespace A122730.P16627882809026610954
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057907 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A122730.P16627882809026610954

/-! ## A122730.P8959756275581791057

`p?[record[A003329(A328396(n))]]`
-/

namespace A122730.P8959756275581791057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (A328396 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122730.P8959756275581791057

/-! ## A122730.P15813168523735442922

`p?[record[A003329(A328397(n))]]`
-/

namespace A122730.P15813168523735442922
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (A328397 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122730.P15813168523735442922

/-! ## A122730.P3969639410311007169

`record[A020639(A003329(n+2))]`
-/

namespace A122730.P3969639410311007169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A003329 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122730.P3969639410311007169

/-! ## A122730.P16890605930893651512

`filter[A003329(n+1), A010051(#)]`
-/

namespace A122730.P16890605930893651512
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A122730.P16890605930893651512

/-! ## A122730.P10186552764658704475

`∩[A000040(n+1), A003329(n+1)]`
-/

namespace A122730.P10186552764658704475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P10186552764658704475

/-! ## A122730.P12413144321687744701

`∩[A003329(n+1), A004139(n+1)]`
-/

namespace A122730.P12413144321687744701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P12413144321687744701

/-! ## A122730.P5612756280718579566

`∩[A003329(n+1), A006005(n+1)]`
-/

namespace A122730.P5612756280718579566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P5612756280718579566

/-! ## A122730.P6630993306760572423

`∩[A003329(n+1), A008578(n+1)]`
-/

namespace A122730.P6630993306760572423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P6630993306760572423

/-! ## A122730.P18148932007473858299

`∩[A003329(n+1), A045319(n+1)]`
-/

namespace A122730.P18148932007473858299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P18148932007473858299

/-! ## A122730.P8361305931046451532

`∩[A003329(n+1), A045344(n+1)]`
-/

namespace A122730.P8361305931046451532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P8361305931046451532

/-! ## A122730.P10639632713521230861

`∩[A003329(n+1), A046022(n+1)]`
-/

namespace A122730.P10639632713521230861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P10639632713521230861

/-! ## A122730.P6877133822741026463

`∩[A003329(n+1), A065091(n+1)]`
-/

namespace A122730.P6877133822741026463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P6877133822741026463

/-! ## A122730.P8528686511677649741

`∩[A003329(n+1), A065396(n+1)]`
-/

namespace A122730.P8528686511677649741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P8528686511677649741

/-! ## A122730.P7155881469169235234

`∩[A003329(n+1), A066050(n+1)]`
-/

namespace A122730.P7155881469169235234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P7155881469169235234

/-! ## A122730.P4342188437294018132

`∩[A003329(n+1), A067126(n+1)]`
-/

namespace A122730.P4342188437294018132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P4342188437294018132

/-! ## A122730.P14586375520929361450

`∩[A003329(n+1), A071621(n+1)]`
-/

namespace A122730.P14586375520929361450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071621 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P14586375520929361450

/-! ## A122730.P12044850981587669753

`∩[A003329(n+1), A078138(n+1)]`
-/

namespace A122730.P12044850981587669753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P12044850981587669753

/-! ## A122730.P16559124142030968056

`∩[A003329(n+1), A083249(n+1)]`
-/

namespace A122730.P16559124142030968056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003329 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122730.P16559124142030968056

/-!
# A122731: Primes that are the sum of 7 positive cubes.

The programs for A122731, there is no canonical definition to state claims against.
-/

/-! ## A122731.P8503496799130483038

`p?[A003330(n+1)]`
-/

namespace A122731.P8503496799130483038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122731.P8503496799130483038

/-! ## A122731.P3849473957766983356

`filter[A003330(1+n), A001222(#)]`
-/

namespace A122731.P3849473957766983356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001222 (f1 j).toNat = 1) n)

end

end A122731.P3849473957766983356

/-! ## A122731.P3792176452970737024

`filter[A003330(n+1), A010051(#)]`
-/

namespace A122731.P3792176452970737024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A122731.P3792176452970737024

/-! ## A122731.P127098043148437841

`filter[A003330(n+1), A211262(#)]`
-/

namespace A122731.P127098043148437841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A211262 (f1 j).toNat = 1) n)

end

end A122731.P127098043148437841

/-! ## A122731.P18145030087124752011

`∩[A000040(n+1), A003330(n+1)]`
-/

namespace A122731.P18145030087124752011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P18145030087124752011

/-! ## A122731.P8704658908831355263

`∩[A003330(n+1), A004139(n+1)]`
-/

namespace A122731.P8704658908831355263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P8704658908831355263

/-! ## A122731.P17149279848151489877

`∩[A003330(n+1), A006005(n+1)]`
-/

namespace A122731.P17149279848151489877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P17149279848151489877

/-! ## A122731.P2033474409296021525

`∩[A003330(n+1), A008578(n+1)]`
-/

namespace A122731.P2033474409296021525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P2033474409296021525

/-! ## A122731.P3320195109933970595

`∩[A003330(n+1), A033946(n+1)]`
-/

namespace A122731.P3320195109933970595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P3320195109933970595

/-! ## A122731.P16586982108139184173

`∩[A003330(n+1), A045319(n+1)]`
-/

namespace A122731.P16586982108139184173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P16586982108139184173

/-! ## A122731.P572301376738296070

`∩[A003330(n+1), A045344(n+1)]`
-/

namespace A122731.P572301376738296070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P572301376738296070

/-! ## A122731.P14177244746122597926

`∩[A003330(n+1), A046022(n+1)]`
-/

namespace A122731.P14177244746122597926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P14177244746122597926

/-! ## A122731.P12297197067249770483

`∩[A003330(n+1), A051948(n+1)]`
-/

namespace A122731.P12297197067249770483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P12297197067249770483

/-! ## A122731.P8045491924298219232

`∩[A003330(n+1), A065091(n+1)]`
-/

namespace A122731.P8045491924298219232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P8045491924298219232

/-! ## A122731.P8231908735110594112

`∩[A003330(n+1), A066050(n+1)]`
-/

namespace A122731.P8231908735110594112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P8231908735110594112

/-! ## A122731.P2586798919884784616

`∩[A003330(n+1), A067126(n+1)]`
-/

namespace A122731.P2586798919884784616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P2586798919884784616

/-! ## A122731.P1053327276027338217

`∩[A003330(n+1), A083249(n+1)]`
-/

namespace A122731.P1053327276027338217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083249 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P1053327276027338217

/-! ## A122731.P10953322019204816654

`∩[A003330(n+1), A108719(n+1)]`
-/

namespace A122731.P10953322019204816654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108719 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P10953322019204816654

/-! ## A122731.P1713077162158921872

`∩[A003330(n+1), A116974(n+1)]`
-/

namespace A122731.P1713077162158921872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003330 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122731.P1713077162158921872

/-!
# A122732: 3-almost primes that are the sum of 2 positive cubes. Sums of 2 positive cubes, with the sums having exactly 3 prime divisors counted with multiplicity.

The programs for A122732, there is no canonical definition to state claims against.
-/

/-! ## A122732.P2928161649292018329

`filter[A014612(n+1), A373971(#)]`
-/

namespace A122732.P2928161649292018329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373971 (f1 j).toNat = 1) n)

end

end A122732.P2928161649292018329

/-! ## A122732.P10651695249329887847

`filter[A217856(n+1), A373971(#)]`
-/

namespace A122732.P10651695249329887847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373971 (f1 j).toNat = 1) n)

end

end A122732.P10651695249329887847

/-! ## A122732.P4817560493280991866

`filter[A217856(n+1), A373972(#)]`
-/

namespace A122732.P4817560493280991866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217856 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373972 (f1 j).toNat = 1) n)

end

end A122732.P4817560493280991866

/-! ## A122732.P5394351434683154704

`∩[A003325(n+1), A014612(n+1)]`
-/

namespace A122732.P5394351434683154704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122732.P5394351434683154704

/-! ## A122732.P8493122869827148582

`∩[A014612(n+1), A024670(n+1)]`
-/

namespace A122732.P8493122869827148582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024670 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122732.P8493122869827148582

/-! ## A122732.P17128246351889695403

`∩[A014612(n+1), A202679(n+1)]`
-/

namespace A122732.P17128246351889695403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014612 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202679 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122732.P17128246351889695403

/-! ## A122732.P57163672101951300

`∩[A003325(n+1), A217856(n+1)]`
-/

namespace A122732.P57163672101951300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122732.P57163672101951300

/-! ## A122732.P6360416292234669238

`∩[A004999(n+1), A217856(n+1)]`
-/

namespace A122732.P6360416292234669238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122732.P6360416292234669238

/-! ## A122732.P13069538597533839727

`∩[A024670(n+1), A217856(n+1)]`
-/

namespace A122732.P13069538597533839727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024670 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122732.P13069538597533839727

/-! ## A122732.P14689715724685393341

`∩[A114090(n+1), A217856(n+1)]`
-/

namespace A122732.P14689715724685393341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217856 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122732.P14689715724685393341

/-!
# A122734: a(n) = A121265(n) - A121263(n).

The programs for A122734, there is no canonical definition to state claims against.
-/

/-! ## A122734.P6969710477498611350

`A121265(n)-A121263(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A122734.P6969710477498611350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121265 (n + 10) - A121263 (n + 10)

end

end A122734.P6969710477498611350

/-! ## A122734.P4435465773540634732

`A131011(n)+A127744(n)`
-/

namespace A122734.P4435465773540634732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131011 (n + 10) + A127744 (n + 10)

end

end A122734.P4435465773540634732

/-! ## A122734.P12474138421661303946

`A121265(n)-A121266(∑[n]+n)`
-/

namespace A122734.P12474138421661303946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121265 (n + 10) - A121266 (∑ j ∈ Finset.range (n + 1), f1 j + n + 10)

end

end A122734.P12474138421661303946

/-! ## A122734.P65088066303964563

`A121265(n)-and(-1, A121266(n*(n+3)/2))`
-/

namespace A122734.P65088066303964563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121265 (n + 10) - Int.land (-1) (A121266 ((SequenceMachineLib.roundAway ((n : ℚ) * ((n + 3 : ℚ) / 2))).toNat + 10))

end

end A122734.P65088066303964563

/-! ## A122734.P18366349237105518488

`A121265(n)-record[A121266(A316964(n))]`
-/

namespace A122734.P18366349237105518488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 ((A316964 n).toNat + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121265 (n + 10) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122734.P18366349237105518488

/-!
# A122736: Number of benzenoids with 21 hexagons, C_(3h) symmetry and containing 61+2n carbon atoms.

The programs for A122736, there is no canonical definition to state claims against.
-/

/-! ## A122736.P11566490861488443369

`A124365(2^(n+1))-1`
-/

namespace A122736.P11566490861488443369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124365 (2 ^ (n + 1)) - 1

end

end A122736.P11566490861488443369

/-!
# A122737: Expansion of 1 - 3*x - sqrt(1 - 6*x + 5*x^2).

The programs for A122737, the canonical program `A122737.P5352890692816768516` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122737 has offset 1).

The definition of A122737 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 148 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122737.P11488354195662405526

`Δ[2*A181768(n)]`
-/

namespace A122737.P11488354195662405526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A181768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122737.P11488354195662405526

namespace A122737

/-- `Δ[2*A181768(n)]` -/
def P11488354195662405526.Spec : Prop :=
  ∀ n, P11488354195662405526.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P7596870321960985926

`Δ[lcm(2, A360322(n))]`
-/

namespace A122737.P7596870321960985926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A360322 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A122737.P7596870321960985926

namespace A122737

/-- `Δ[lcm(2, A360322(n))]` -/
def P7596870321960985926.Spec : Prop :=
  ∀ n, P7596870321960985926.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P5352890692816768516

`record[Δ[2*A055879(n+1)]]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A122737

/-- `record[Δ[2*A055879(n+1)]]` -/
def P5352890692816768516.Spec : Prop :=
  ∀ n, P5352890692816768516.a n = A122737 (n + 1)

theorem P5352890692816768516.correct : P5352890692816768516.Spec := by
  intro n
  simp only [A122737, Nat.add_sub_cancel]

end A122737

/-! ## A122737.P3131258571626122863

`record[n%2*A002215(n+2)]`
-/

namespace A122737.P3131258571626122863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A002215 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122737.P3131258571626122863

namespace A122737

/-- `record[n%2*A002215(n+2)]` -/
def P3131258571626122863.Spec : Prop :=
  ∀ n, P3131258571626122863.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P15736417859279521626

`or(1, A002215(2*n+1))-1`
-/

namespace A122737.P15736417859279521626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A002215 (2 * n + 1)) - 1

end

end A122737.P15736417859279521626

namespace A122737

/-- `or(1, A002215(2*n+1))-1` -/
def P15736417859279521626.Spec : Prop :=
  ∀ n, P15736417859279521626.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P3332823642276453889

`record[Δ[A039658((n+1)%2+n)]]`
-/

namespace A122737.P3332823642276453889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039658 ((n + 1) % 2 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122737.P3332823642276453889

namespace A122737

/-- `record[Δ[A039658((n+1)%2+n)]]` -/
def P3332823642276453889.Spec : Prop :=
  ∀ n, P3332823642276453889.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P11699903782903757448

`Δ[2*A055879(A004277(n))]`
-/

namespace A122737.P11699903782903757448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055879 (A004277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122737.P11699903782903757448

namespace A122737

/-- `Δ[2*A055879(A004277(n))]` -/
def P11699903782903757448.Spec : Prop :=
  ∀ n, P11699903782903757448.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P12286822219057124600

`2*(A002212(n)-A000007(n))`
-/

namespace A122737.P12286822219057124600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002212 n - A000007 n)

end

end A122737.P12286822219057124600

namespace A122737

/-- `2*(A002212(n)-A000007(n))` -/
def P12286822219057124600.Spec : Prop :=
  ∀ n, P12286822219057124600.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P7032549777135588753

`(2-A000038(n))*A002212(n)`
-/

namespace A122737.P7032549777135588753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000038 n) * A002212 n

end

end A122737.P7032549777135588753

namespace A122737

/-- `(2-A000038(n))*A002212(n)` -/
def P7032549777135588753.Spec : Prop :=
  ∀ n, P7032549777135588753.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P367364274536507033

`2*A002212(n)*A057427(n)`
-/

namespace A122737.P367364274536507033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A002212 n * A057427 n)

end

end A122737.P367364274536507033

namespace A122737

/-- `2*A002212(n)*A057427(n)` -/
def P367364274536507033.Spec : Prop :=
  ∀ n, P367364274536507033.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P6009843095891796671

`2*A002212(n)%A045868(n)`
-/

namespace A122737.P6009843095891796671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.tmod (A002212 n) (A045868 n)

end

end A122737.P6009843095891796671

namespace A122737

/-- `2*A002212(n)%A045868(n)` -/
def P6009843095891796671.Spec : Prop :=
  ∀ n, P6009843095891796671.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P12675228820992984842

`2*lcm(A002212(n), A165573(n))`
-/

namespace A122737.P12675228820992984842
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Int.lcm (A002212 n) (A165573 n)

end

end A122737.P12675228820992984842

namespace A122737

/-- `2*lcm(A002212(n), A165573(n))` -/
def P12675228820992984842.Spec : Prop :=
  ∀ n, (P12675228820992984842.a n : ℤ) = A122737 (n + 1)

end A122737

/-! ## A122737.P13130054177778622210

`(2-A000038(n))*A025238(n+1)`
-/

namespace A122737.P13130054177778622210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000038 n) * A025238 (n + 1)

end

end A122737.P13130054177778622210

namespace A122737

/-- `(2-A000038(n))*A025238(n+1)` -/
def P13130054177778622210.Spec : Prop :=
  ∀ n, P13130054177778622210.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P8037288585504618696

`2*(A044045(n)+A030529(n+2))`
-/

namespace A122737.P8037288585504618696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A044045 n + A030529 (n + 2))

end

end A122737.P8037288585504618696

namespace A122737

/-- `2*(A044045(n)+A030529(n+2))` -/
def P8037288585504618696.Spec : Prop :=
  ∀ n, P8037288585504618696.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P9869429049440038366

`2*(A007317(n+1)-A181768(n))`
-/

namespace A122737.P9869429049440038366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007317 (n + 1) - A181768 n)

end

end A122737.P9869429049440038366

namespace A122737

/-- `2*(A007317(n+1)-A181768(n))` -/
def P9869429049440038366.Spec : Prop :=
  ∀ n, P9869429049440038366.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P3601028255644875502

`2*(A181768(n+1)-A181768(n))`
-/

namespace A122737.P3601028255644875502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A181768 (n + 1) - A181768 n)

end

end A122737.P3601028255644875502

namespace A122737

/-- `2*(A181768(n+1)-A181768(n))` -/
def P3601028255644875502.Spec : Prop :=
  ∀ n, P3601028255644875502.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P6157485326974586597

`and(2, A083420(n))*A025238(n+1)`
-/

namespace A122737.P6157485326974586597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A083420 n) * A025238 (n + 1)

end

end A122737.P6157485326974586597

namespace A122737

/-- `and(2, A083420(n))*A025238(n+1)` -/
def P6157485326974586597.Spec : Prop :=
  ∀ n, P6157485326974586597.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P17190278633720904295

`and(2, A267941(n))*A025238(n+1)`
-/

namespace A122737.P17190278633720904295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A267941 n) * A025238 (n + 1)

end

end A122737.P17190278633720904295

namespace A122737

/-- `and(2, A267941(n))*A025238(n+1)` -/
def P17190278633720904295.Spec : Prop :=
  ∀ n, P17190278633720904295.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P6825143544609873614

`(1-A153881(n+1))*A025238(n+1)`
-/

namespace A122737.P6825143544609873614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A153881 (n + 1)) * A025238 (n + 1)

end

end A122737.P6825143544609873614

namespace A122737

/-- `(1-A153881(n+1))*A025238(n+1)` -/
def P6825143544609873614.Spec : Prop :=
  ∀ n, P6825143544609873614.a n = A122737 (n + 1)

end A122737

/-! ## A122737.P8755452557196474047

`A002215(2*n+1)-A000038(n)/2`
-/

namespace A122737.P8755452557196474047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002215 (2 * n + 1) : ℚ) - (A000038 n : ℚ) / 2

end

end A122737.P8755452557196474047

namespace A122737

/-- `A002215(2*n+1)-A000038(n)/2` -/
def P8755452557196474047.Spec : Prop :=
  ∀ n, P8755452557196474047.a n = (A122737 (n + 1) : ℚ)

end A122737

/-!
# A122740: Numbers of benzenoids with one internal vertex made of n hexagons.

The programs for A122740, there is no canonical definition to state claims against.
-/

/-! ## A122740.P12143420567566228149

`A038380(n+3)-A122741(n+3)`
-/

namespace A122740.P12143420567566228149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038380 (n + 3) - A122741 (n + 3)

end

end A122740.P12143420567566228149

/-! ## A122740.P11643156331358467515

`A376455(A149775(n))`
-/

namespace A122740.P11643156331358467515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376455 (A149775 n).toNat

end

end A122740.P11643156331358467515

/-!
# A122741: Numbers of helicenes with one internal vertex made of n hexagons.

The programs for A122741, there is no canonical definition to state claims against.
-/

/-! ## A122741.P6151541676058425038

`A038380(n+3)-A122740(n+3)`
-/

namespace A122741.P6151541676058425038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038380 (n + 3) - A122740 (n + 3)

end

end A122741.P6151541676058425038

/-! ## A122741.P14738641087355961847

`A159787(A005628(n))`
-/

namespace A122741.P14738641087355961847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159787 (A005628 n).toNat

end

end A122741.P14738641087355961847

/-! ## A122741.P5968711614238776679

`A251607(A076822(n))`
-/

namespace A122741.P5968711614238776679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251607 (A076822 n).toNat

end

end A122741.P5968711614238776679

/-!
# A122742: Numbers of polypentagons with two connected internal vertices (see Cyvin et al. for precise definition).

The programs for A122742, the canonical program `A122742.P18050239888988560079` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122742 has offset 4).

The definition of A122742 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122742.P18050239888988560079

`ogf((x^2-x^3-4x^4+6x^5-2x^6)/(1-4x+2x^2+8x^3-8x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122742

/-- `ogf((x^2-x^3-4x^4+6x^5-2x^6)/(1-4x+2x^2+8x^3-8x^4))` -/
def P18050239888988560079.Spec : Prop :=
  ∀ n, P18050239888988560079.a n = A122742 (n + 4)

theorem P18050239888988560079.correct : P18050239888988560079.Spec := by
  intro n
  simp only [A122742, Nat.add_sub_cancel]

end A122742

/-! ## A122742.P1940402586570663545

`A121133(1+n)-A077957(A289207(n))`
-/

namespace A122742.P1940402586570663545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121133 (1 + n) - A077957 (A289207 n).toNat

end

end A122742.P1940402586570663545

namespace A122742

/-- `A121133(1+n)-A077957(A289207(n))` -/
def P1940402586570663545.Spec : Prop :=
  ∀ n, P1940402586570663545.a n = A122742 (n + 4)

end A122742

/-! ## A122742.P8005411003950073804

`A084861(n)-A323936(n+1)`
-/

namespace A122742.P8005411003950073804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084861 n - A323936 (n + 1)

end

end A122742.P8005411003950073804

namespace A122742

/-- `A084861(n)-A323936(n+1)` -/
def P8005411003950073804.Spec : Prop :=
  ∀ n, P8005411003950073804.a n = A122742 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P8005411003950073804.correct : P8005411003950073804.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122742, Nat.add_sub_cancel, A122742.P8005411003950073804.a, A122742.P18050239888988560079.a, A084861, A084861.P1174036714811825226.a, A323936, A323936.P11777817486946171275.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1, -1, -4, 6, -2] [1, -4, 2, 8, -8] [1] [1, -4, 2, 8, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -3, 4, -3, 1] [1, -4, 4] [1, 0, -2] [1, -4, 2, 8, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A122742

/-! ## A122742.P391959584989585684

`A120652(∑[n+1]+1)-A077957(A289207(n))`
-/

namespace A122742.P391959584989585684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120652 (∑ j ∈ Finset.range (n + 1), f1 j + 1) - A077957 (A289207 n).toNat

end

end A122742.P391959584989585684

namespace A122742

/-- `A120652(∑[n+1]+1)-A077957(A289207(n))` -/
def P391959584989585684.Spec : Prop :=
  ∀ n, P391959584989585684.a n = A122742 (n + 4)

end A122742

/-! ## A122742.P17307554293168041720

`A132275(n+1)-A227481(A140824(n))`
-/

namespace A122742.P17307554293168041720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132275 (n + 1) - A227481 (A140824 n).toNat

end

end A122742.P17307554293168041720

namespace A122742

/-- `A132275(n+1)-A227481(A140824(n))` -/
def P17307554293168041720.Spec : Prop :=
  ∀ n, P17307554293168041720.a n = A122742 (n + 4)

end A122742

/-!
# A122743: Number of normalized polynomials of degree n in GF(2)[x,y].

The programs for A122743, the canonical program `A122743.P12664448533369827454` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122743 has offset 0).

The definition of A122743 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122743.P12664448533369827454

`2^(n*(1+n)/2)*(2^(1+n)-1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122743

/-- `2^(n*(1+n)/2)*(2^(1+n)-1)` -/
def P12664448533369827454.Spec : Prop :=
  ∀ n, P12664448533369827454.a n = (A122743 n : ℝ)

end A122743

/-! ## A122743.P6785321044930094904

`Δ[2^∑[gcd(n, n)]]`
-/

namespace A122743.P6785321044930094904
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A122743.P6785321044930094904

namespace A122743

/-- `Δ[2^∑[gcd(n, n)]]` -/
def P6785321044930094904.Spec : Prop :=
  ∀ n, P6785321044930094904.a n = A122743 n

end A122743

/-! ## A122743.P6153617001019759493

`Δ[2^∑[lcm(n, n)]]`
-/

namespace A122743.P6153617001019759493
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A122743.P6153617001019759493

namespace A122743

/-- `Δ[2^∑[lcm(n, n)]]` -/
def P6153617001019759493.Spec : Prop :=
  ∀ n, P6153617001019759493.a n = A122743 n

end A122743

/-! ## A122743.P2500631719537957452

`Δ[2^∑[or(n, n)]]`
-/

namespace A122743.P2500631719537957452
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A122743.P2500631719537957452

namespace A122743

/-- `Δ[2^∑[or(n, n)]]` -/
def P2500631719537957452.Spec : Prop :=
  ∀ n, P2500631719537957452.a n = A122743 n

end A122743

/-! ## A122743.P12573832583323316222

`Δ[2^C(1+n, 2)]`
-/

namespace A122743.P12573832583323316222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ Nat.choose (1 + n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A122743.P12573832583323316222

namespace A122743

/-- `Δ[2^C(1+n, 2)]` -/
def P12573832583323316222.Spec : Prop :=
  ∀ n, P12573832583323316222.a n = A122743 n

end A122743

/-!
# A122744: Numbers of polypentagons with one internal vertex (see Cyvin et al. for precise definition).

The programs for A122744, the canonical program `A122744.P8127088504141508809` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122744 has offset 3).

The definition of A122744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122744.P8127088504141508809

`ogf((x^2-2x^3-4x^4+9x^5+x^6+2x^7-20x^8+4x^9+24x^10-16x^11)/(1-6x+10x^2+2x^3-12x^4-4x^5-8x^6+48x^7-32x^8))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122744

/-- `ogf((x^2-2x^3-4x^4+9x^5+x^6+2x^7-20x^8+4x^9+24x^10-16x^11)/(1-6x+10x^2+2x^3-12x^4-4x^5-8x^6+48x^7-32x^8))` -/
def P8127088504141508809.Spec : Prop :=
  ∀ n, P8127088504141508809.a n = A122744 (n + 3)

theorem P8127088504141508809.correct : P8127088504141508809.Spec := by
  intro n
  simp only [A122744, Nat.add_sub_cancel]

end A122744

/-! ## A122744.P17223914663157392747

`A002524(n)-A205551(n!)`
-/

namespace A122744.P17223914663157392747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002524 n - A205551 (Nat.factorial n)

end

end A122744.P17223914663157392747

namespace A122744

/-- `A002524(n)-A205551(n!)` -/
def P17223914663157392747.Spec : Prop :=
  ∀ n, P17223914663157392747.a n = A122744 (n + 3)

end A122744

/-! ## A122744.P15886964238730501983

`A026819(A032130(n+1))-1`
-/

namespace A122744.P15886964238730501983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026819 (A032130 (n + 1)).toNat - 1

end

end A122744.P15886964238730501983

namespace A122744

/-- `A026819(A032130(n+1))-1` -/
def P15886964238730501983.Spec : Prop :=
  ∀ n, P15886964238730501983.a n = A122744 (n + 3)

end A122744

/-! ## A122744.P12960255087620244443

`A000129(n)-A001221(A000774(n))`
-/

namespace A122744.P12960255087620244443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n - A001221 (A000774 n).toNat

end

end A122744.P12960255087620244443

namespace A122744

/-- `A000129(n)-A001221(A000774(n))` -/
def P12960255087620244443.Spec : Prop :=
  ∀ n, P12960255087620244443.a n = A122744 (n + 3)

end A122744

/-!
# A122745: Numbers of polypentagons with one internal vertex (see Cyvin et al. for precise definition).

The programs for A122745, there is no canonical definition to state claims against.
-/

/-! ## A122745.P6981585108044234907

`A032539(A383479(n))`
-/

namespace A122745.P6981585108044234907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032539 (A383479 n).toNat

end

end A122745.P6981585108044234907

/-! ## A122745.P5155872722389059773

`A001462(A330641(∑[n]))`
-/

namespace A122745.P5155872722389059773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A330641 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A122745.P5155872722389059773

/-! ## A122745.P9707545430826898797

`A108141(A320348(∑[n+1]))`
-/

namespace A122745.P9707545430826898797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108141 (A320348 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A122745.P9707545430826898797

/-!
# A122746: Expansion of o.g.f. 1/((1-2*x)*(1-2*x^2)).

The programs for A122746, the canonical program `A122746.P12132296288740603717` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122746 has offset 0).

The definition of A122746 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-2x^2+4x^3))` (program `A122746.P12132296288740603717`, by `A122746.P12132296288740603717.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122746.P12132296288740603717

`ogf(1/(1-2x-2x^2+4x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122746

/-- `ogf(1/(1-2x-2x^2+4x^3))` -/
def P12132296288740603717.Spec : Prop :=
  ∀ n, P12132296288740603717.a n = A122746 n

theorem P12132296288740603717.correct : P12132296288740603717.Spec := by
  intro n
  simp only [A122746]

end A122746

/-! ## A122746.P3262979960302126282

`2^(n+1)-2^ceil(n/2)`
-/

namespace A122746.P3262979960302126282
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℚ) - (2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ)

end

end A122746.P3262979960302126282

namespace A122746

/-- `2^(n+1)-2^ceil(n/2)` -/
def P3262979960302126282.Spec : Prop :=
  ∀ n, P3262979960302126282.a n = (A122746 n : ℚ)

end A122746

/-! ## A122746.P13605416561694838070

`2*a(n-1)+2*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A122746.P13605416561694838070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2) - 4 * a (n - 3)

end

end A122746.P13605416561694838070

namespace A122746

/-- `2*a(n-1)+2*a(n-2)-4*a(n-3)` -/
def P13605416561694838070.Spec : Prop :=
  ∀ n, P13605416561694838070.a n = A122746 n

/-- Found by the tactic `generating_function`. -/
theorem P13605416561694838070.correct : P13605416561694838070.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122746, Nat.add_sub_cancel, A122746.P13605416561694838070.a, A122746.P12132296288740603717.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A122746

/-! ## A122746.P11497783940405801272

`(A000918(n+2)-A056453(n+2))/2`
-/

namespace A122746.P11497783940405801272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000918 (n + 2) - A056453 (n + 2) : ℚ) / 2

end

end A122746.P11497783940405801272

namespace A122746

/-- `(A000918(n+2)-A056453(n+2))/2` -/
def P11497783940405801272.Spec : Prop :=
  ∀ n, P11497783940405801272.a n = (A122746 n : ℚ)

end A122746

/-! ## A122746.P5796360597741668447

`(A000079(n+2)-A060546(n+2))/2`
-/

namespace A122746.P5796360597741668447
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (n + 2) - A060546 (n + 2) : ℚ) / 2

end

end A122746.P5796360597741668447

namespace A122746

/-- `(A000079(n+2)-A060546(n+2))/2` -/
def P5796360597741668447.Spec : Prop :=
  ∀ n, P5796360597741668447.a n = (A122746 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5796360597741668447.correct : P5796360597741668447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122746] [A122746.P5796360597741668447.a, A122746.P12132296288740603717.a] [A000079, A000079.P10855139691139572931.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A122746

/-! ## A122746.P2999255503971411669

`∑{#}[floor(n/2), 2^(n-#)]`
-/

namespace A122746.P2999255503971411669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A122746.P2999255503971411669

namespace A122746

/-- `∑{#}[floor(n/2), 2^(n-#)]` -/
def P2999255503971411669.Spec : Prop :=
  ∀ n, P2999255503971411669.a n = (A122746 n : ℚ)

end A122746

/-! ## A122746.P5575052563043218056

`2^n+2*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A122746.P5575052563043218056
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 ^ n + 2 * a (n - 2)

end

end A122746.P5575052563043218056

namespace A122746

/-- `2^n+2*a(n-2)` -/
def P5575052563043218056.Spec : Prop :=
  ∀ n, (P5575052563043218056.a n : ℤ) = A122746 n

/-- Found by the tactic `generating_function`. -/
theorem P5575052563043218056.correct : P5575052563043218056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122746, Nat.add_sub_cancel, A122746.P5575052563043218056.a, A122746.P12132296288740603717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122746

/-! ## A122746.P16775855842773060268

`2*or(a(n-1), a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A122746.P16775855842773060268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * Nat.lor (a (n - 1)) (a (n - 2))

end

end A122746.P16775855842773060268

namespace A122746

/-- `2*or(a(n-1), a(n-2))` -/
def P16775855842773060268.Spec : Prop :=
  ∀ n, (P16775855842773060268.a n : ℤ) = A122746 n

end A122746

/-! ## A122746.P11818232329862408557

`floor(a(n-2)+a(n-2)+2^n)` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A122746.P11818232329862408557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (a (n - 2) + 2 ^ n)

end

end A122746.P11818232329862408557

namespace A122746

/-- `floor(a(n-2)+a(n-2)+2^n)` -/
def P11818232329862408557.Spec : Prop :=
  ∀ n, (P11818232329862408557.a n : ℤ) = A122746 n

/-- Found by the tactic `generating_function`. -/
theorem P11818232329862408557.correct : P11818232329862408557.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122746, Nat.add_sub_cancel, A122746.P11818232329862408557.a, A122746.P12132296288740603717.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122746

/-! ## A122746.P14283159489258570154

`A032085(n+2)`
-/

namespace A122746.P14283159489258570154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032085 (n + 2)

end

end A122746.P14283159489258570154

namespace A122746

/-- `A032085(n+2)` -/
def P14283159489258570154.Spec : Prop :=
  ∀ n, P14283159489258570154.a n = A122746 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14283159489258570154.correct : P14283159489258570154.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122746, Nat.add_sub_cancel, A122746.P14283159489258570154.a, A122746.P12132296288740603717.a, A032085, A032085.P11728261101407275475.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -2, -2, 4] [1] [1, -2, -2, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A122746

/-! ## A122746.P248347580965467978

`∑[A007179(n+1)]`
-/

namespace A122746.P248347580965467978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122746.P248347580965467978

namespace A122746

/-- `∑[A007179(n+1)]` -/
def P248347580965467978.Spec : Prop :=
  ∀ n, P248347580965467978.a n = A122746 n

end A122746

/-! ## A122746.P10171363214333851222

`∑[A274638(n)+1]`
-/

namespace A122746.P10171363214333851222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274638 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122746.P10171363214333851222

namespace A122746

/-- `∑[A274638(n)+1]` -/
def P10171363214333851222.Spec : Prop :=
  ∀ n, P10171363214333851222.a n = A122746 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10171363214333851222.correct : P10171363214333851222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122746, Nat.add_sub_cancel, A122746.P10171363214333851222.f1, A122746.P10171363214333851222.a, A122746.P12132296288740603717.a, A274638, A274638.P12427839959905943275.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -2, -2, 4] [1, -4, 3, 6, -10, 4] [1, -6, 9, 12, -44, 24, 36, -48, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A122746

/-! ## A122746.P14707116986704085942

`record[A060550(n+4)]`
-/

namespace A122746.P14707116986704085942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060550 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122746.P14707116986704085942

namespace A122746

/-- `record[A060550(n+4)]` -/
def P14707116986704085942.Spec : Prop :=
  ∀ n, P14707116986704085942.a n = A122746 n

end A122746

/-! ## A122746.P8711128759447212264

`A060550(3*(n+2))`
-/

namespace A122746.P8711128759447212264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060550 (3 * (n + 2))

end

end A122746.P8711128759447212264

namespace A122746

/-- `A060550(3*(n+2))` -/
def P8711128759447212264.Spec : Prop :=
  ∀ n, P8711128759447212264.a n = A122746 n

end A122746

/-! ## A122746.P9755821201803822103

`∑[∑[A113980(n+1)]]`
-/

namespace A122746.P9755821201803822103
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113980 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122746.P9755821201803822103

namespace A122746

/-- `∑[∑[A113980(n+1)]]` -/
def P9755821201803822103.Spec : Prop :=
  ∀ n, P9755821201803822103.a n = A122746 n

end A122746

/-! ## A122746.P17477347790564227197

`∑[A014236(n+1)/2]`
-/

namespace A122746.P17477347790564227197
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A014236 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122746.P17477347790564227197

namespace A122746

/-- `∑[A014236(n+1)/2]` -/
def P17477347790564227197.Spec : Prop :=
  ∀ n, P17477347790564227197.a n = (A122746 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P17477347790564227197.correct : P17477347790564227197.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122746, Nat.add_sub_cancel, A122746.P17477347790564227197.f1, A122746.P17477347790564227197.a, A122746.P12132296288740603717.a, A014236, A014236.P15879854864166839203.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -2, -2, 4] [1, -1] [1, -3, 0, 6, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 2, -2] [1, -2, -2, 4] [1] [1, -2, -2, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A122746

/-! ## A122746.P16111927101664405497

`or(2*a(n-1), A131575(n+1))` with `a(0)=1`
-/

namespace A122746.P16111927101664405497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A131575 (n + 1))

end

end A122746.P16111927101664405497

namespace A122746

/-- `or(2*a(n-1), A131575(n+1))` -/
def P16111927101664405497.Spec : Prop :=
  ∀ n, P16111927101664405497.a n = A122746 n

end A122746

/-! ## A122746.P14119255262747061149

`or(2*a(n-1), A164073(n+2))` with `a(0)=1`
-/

namespace A122746.P14119255262747061149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A164073 (n + 2))

end

end A122746.P14119255262747061149

namespace A122746

/-- `or(2*a(n-1), A164073(n+2))` -/
def P14119255262747061149.Spec : Prop :=
  ∀ n, P14119255262747061149.a n = A122746 n

end A122746

/-! ## A122746.P9706001568872321054

`A016116(n)*A075427(n)`
-/

namespace A122746.P9706001568872321054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n * A075427 n

end

end A122746.P9706001568872321054

namespace A122746

/-- `A016116(n)*A075427(n)` -/
def P9706001568872321054.Spec : Prop :=
  ∀ n, P9706001568872321054.a n = A122746 n

end A122746

/-! ## A122746.P14544126598766363574

`A052551(n)*A060546(n)`
-/

namespace A122746.P14544126598766363574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 n * A060546 n

end

end A122746.P14544126598766363574

namespace A122746

/-- `A052551(n)*A060546(n)` -/
def P14544126598766363574.Spec : Prop :=
  ∀ n, P14544126598766363574.a n = A122746 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14544126598766363574.correct : P14544126598766363574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122746] [A122746.P14544126598766363574.a, A122746.P12132296288740603717.a] [A052551, A052551.P12451787209951696191.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A122746

/-!
# A122747: Bishops on an n X n board (see Robinson paper for details).

The programs for A122747, the canonical program `A122747.P18064843382434901665` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122747 has offset 0).

The definition of A122747 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122747.P18064843382434901665

`4*(2*n-1)²*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122747

/-- `4*(2*n-1)²*a(n-1)` -/
def P18064843382434901665.Spec : Prop :=
  ∀ n, P18064843382434901665.a n = A122747 n

theorem P18064843382434901665.correct : P18064843382434901665.Spec := by
  intro n
  simp only [A122747]

end A122747

/-! ## A122747.P2979413920886863651

`((2*n)!/n!)²`
-/

namespace A122747.P2979413920886863651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (2 * n) : ℚ) / (Nat.factorial n : ℚ)) ^ 2

end

end A122747.P2979413920886863651

namespace A122747

/-- `((2*n)!/n!)²` -/
def P2979413920886863651.Spec : Prop :=
  ∀ n, P2979413920886863651.a n = (A122747 n : ℚ)

end A122747

/-! ## A122747.P17069727565362536039

`(∏[2-4*n]/2)²`
-/

namespace A122747.P17069727565362536039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (4 * n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2) ^ 2

end

end A122747.P17069727565362536039

namespace A122747

/-- `(∏[2-4*n]/2)²` -/
def P17069727565362536039.Spec : Prop :=
  ∀ n, P17069727565362536039.a n = (A122747 n : ℚ)

end A122747

/-! ## A122747.P4457464168954896130

`((2*n)!/n!)^2`
-/

namespace A122747.P4457464168954896130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (2 * n) : ℚ) / (Nat.factorial n : ℚ)) ^ 2

end

end A122747.P4457464168954896130

namespace A122747

/-- `((2*n)!/n!)^2` -/
def P4457464168954896130.Spec : Prop :=
  ∀ n, P4457464168954896130.a n = (A122747 n : ℚ)

end A122747

/-! ## A122747.P12103696680791821992

`∏[a(n-1)+4]²` with `a(0)=1, a(1)=2`
-/

namespace A122747.P12103696680791821992
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A122747.P12103696680791821992

namespace A122747

/-- `∏[a(n-1)+4]²` -/
def P12103696680791821992.Spec : Prop :=
  ∀ n, (P12103696680791821992.a n : ℤ) = A122747 n

end A122747

/-!
# A122748: Bishops on an n X n board (see Robinson paper for details).

The programs for A122748, there is no canonical definition to state claims against.
-/

/-! ## A122748.P8963610319322540504

`A000003(A150071(n))`
-/

namespace A122748.P8963610319322540504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000003 (A150071 n).toNat

end

end A122748.P8963610319322540504

/-! ## A122748.P16477703677767286533

`A279170(A026742(n))`
-/

namespace A122748.P16477703677767286533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279170 (A026742 n).toNat

end

end A122748.P16477703677767286533

/-! ## A122748.P15362513459032236631

`filter[A005864(n+2), A105470(#)]`
-/

namespace A122748.P15362513459032236631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005864 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105470 (f1 j).toNat = 1) n)

end

end A122748.P15362513459032236631

/-! ## A122748.P16192051328841312212

`filter[A005864(n+2), A143222(#)]`
-/

namespace A122748.P16192051328841312212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005864 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A143222 (f1 j).toNat = 1) n)

end

end A122748.P16192051328841312212

/-! ## A122748.P7736957182958013595

`filter[A005864(n+2), A153778(#)]`
-/

namespace A122748.P7736957182958013595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005864 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A153778 (f1 j).toNat = 1) n)

end

end A122748.P7736957182958013595

/-!
# A122749: Number of arrangements of n non-attacking bishops on an n X n board such that every square of the board is controlled by at least one bishop.

The programs for A122749, there is no canonical definition to state claims against.
-/

/-! ## A122749.P12134569346957404443

`A098348(a(n-2)+7)` with `a(0)=4, a(1)=2`
-/

namespace A122749.P12134569346957404443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 2] fun n a =>
  A098348 (a (n - 2) + 7).toNat

end

end A122749.P12134569346957404443

/-!
# A122750: Triangle T(n,k) = (-1)^(k+1) if n is odd, = (-1)^k if n and k are even, = 2*(-1)^k if n is even and k is odd, 0<=k<=n.

The programs for A122750, the canonical program `A122750.P11574992271671755602` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122750 has offset 0).

The definition of A122750 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122750.P16657324298064117068

`(A324351(n)%2+1)*A097807(n)`
-/

namespace A122750.P16657324298064117068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A324351 n) 2 + 1) * A097807 n

end

end A122750.P16657324298064117068

namespace A122750

/-- `(A324351(n)%2+1)*A097807(n)` -/
def P16657324298064117068.Spec : Prop :=
  ∀ n, P16657324298064117068.a n = A122750 n

end A122750

/-! ## A122750.P11574992271671755602

`A106465(n)-A010673(A025581(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122750

/-- `A106465(n)-A010673(A025581(n))` -/
def P11574992271671755602.Spec : Prop :=
  ∀ n, P11574992271671755602.a n = A122750 n

theorem P11574992271671755602.correct : P11574992271671755602.Spec := by
  intro n
  simp only [A122750]

end A122750

/-! ## A122750.P9060136085246228326

`A062157(A004736(n+1))-A004247(n)%2`
-/

namespace A122750.P9060136085246228326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A004736 (n + 1)).toNat - Int.tmod (A004247 n) 2

end

end A122750.P9060136085246228326

namespace A122750

/-- `A062157(A004736(n+1))-A004247(n)%2` -/
def P9060136085246228326.Spec : Prop :=
  ∀ n, P9060136085246228326.a n = A122750 n

end A122750

/-! ## A122750.P7699471420269046953

`A164677(A099375(n))-A000035(A324351(n))`
-/

namespace A122750.P7699471420269046953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164677 (A099375 n).toNat - A000035 (A324351 n).toNat

end

end A122750.P7699471420269046953

namespace A122750

/-- `A164677(A099375(n))-A000035(A324351(n))` -/
def P7699471420269046953.Spec : Prop :=
  ∀ n, P7699471420269046953.a n = A122750 n

end A122750

/-! ## A122750.P10854899429452652487

`A000034(A004198(n))*A034947(A099375(n))`
-/

namespace A122750.P10854899429452652487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A004198 n).toNat * A034947 (A099375 n).toNat

end

end A122750.P10854899429452652487

namespace A122750

/-- `A000034(A004198(n))*A034947(A099375(n))` -/
def P10854899429452652487.Spec : Prop :=
  ∀ n, P10854899429452652487.a n = A122750 n

end A122750

/-! ## A122750.P10021314683923215938

`A000034(A004247(n))*A062157(A094727(n+1))`
-/

namespace A122750.P10021314683923215938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A004247 n).toNat * A062157 (A094727 (n + 1)).toNat

end

end A122750.P10021314683923215938

namespace A122750

/-- `A000034(A004247(n))*A062157(A094727(n+1))` -/
def P10021314683923215938.Spec : Prop :=
  ∀ n, P10021314683923215938.a n = A122750 n

end A122750

/-! ## A122750.P3697051354998810852

`A009531(A099375(n))*A040001(A323956(n+1))`
-/

namespace A122750.P3697051354998810852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (A099375 n).toNat * A040001 (A323956 (n + 1)).toNat

end

end A122750.P3697051354998810852

namespace A122750

/-- `A009531(A099375(n))*A040001(A323956(n+1))` -/
def P3697051354998810852.Spec : Prop :=
  ∀ n, P3697051354998810852.a n = A122750 n

end A122750

/-! ## A122750.P14808673973907482304

`A033999(A063656(n))-A000007(A319929(n+1))`
-/

namespace A122750.P14808673973907482304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A063656 n).toNat - A000007 (A319929 (n + 1)).toNat

end

end A122750.P14808673973907482304

namespace A122750

/-- `A033999(A063656(n))-A000007(A319929(n+1))` -/
def P14808673973907482304.Spec : Prop :=
  ∀ n, P14808673973907482304.a n = A122750 n

end A122750

/-! ## A122750.P7286125204456761715

`A106465(n)-A010673(A063656(n))`
-/

namespace A122750.P7286125204456761715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106465 n - A010673 (A063656 n).toNat

end

end A122750.P7286125204456761715

namespace A122750

/-- `A106465(n)-A010673(A063656(n))` -/
def P7286125204456761715.Spec : Prop :=
  ∀ n, P7286125204456761715.a n = A122750 n

end A122750

/-! ## A122750.P17124181935524462451

`A033999(A063656(n))*A054977(A051159(n))`
-/

namespace A122750.P17124181935524462451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A063656 n).toNat * A054977 (A051159 n).toNat

end

end A122750.P17124181935524462451

namespace A122750

/-- `A033999(A063656(n))*A054977(A051159(n))` -/
def P17124181935524462451.Spec : Prop :=
  ∀ n, P17124181935524462451.a n = A122750 n

end A122750

/-! ## A122750.P905738475806247849

`A001511(A113280(n+1))*A057077(A099375(n))`
-/

namespace A122750.P905738475806247849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A113280 (n + 1)).toNat * A057077 (A099375 n).toNat

end

end A122750.P905738475806247849

namespace A122750

/-- `A001511(A113280(n+1))*A057077(A099375(n))` -/
def P905738475806247849.Spec : Prop :=
  ∀ n, P905738475806247849.a n = A122750 n

end A122750

/-! ## A122750.P16003121188956580867

`A106465(n)-A000038(A108044(n))`
-/

namespace A122750.P16003121188956580867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106465 n - A000038 (A108044 n).toNat

end

end A122750.P16003121188956580867

namespace A122750

/-- `A106465(n)-A000038(A108044(n))` -/
def P16003121188956580867.Spec : Prop :=
  ∀ n, P16003121188956580867.a n = A122750 n

end A122750

/-!
# A122751: Number of essentially different semi-magic squares of order 3 with semimagic sum n.

The programs for A122751, the canonical program `A122751.P6319507747599429921` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122751 has offset 3).

The definition of A122751 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122751.P6319507747599429921

`ogf((1-x+3x^2-x^3+x^4)/(1-3x+2x^2+2x^3-4x^4+4x^5-2x^6-2x^7+3x^8-x^9))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122751

/-- `ogf((1-x+3x^2-x^3+x^4)/(1-3x+2x^2+2x^3-4x^4+4x^5-2x^6-2x^7+3x^8-x^9))` -/
def P6319507747599429921.Spec : Prop :=
  ∀ n, P6319507747599429921.a n = A122751 (n + 3)

theorem P6319507747599429921.correct : P6319507747599429921.Spec := by
  intro n
  simp only [A122751, Nat.add_sub_cancel]

end A122751

/-! ## A122751.P2892721834452104614

`(A008733(n)+A007009(n+1))/2`
-/

namespace A122751.P2892721834452104614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008733 n + A007009 (n + 1) : ℚ) / 2

end

end A122751.P2892721834452104614

namespace A122751

/-- `(A008733(n)+A007009(n+1))/2` -/
def P2892721834452104614.Spec : Prop :=
  ∀ n, P2892721834452104614.a n = (A122751 (n + 3) : ℚ)

end A122751

/-! ## A122751.P10125038466054384336

`A105636(floor((n+1)/2))+A002817(A008619(n))`
-/

namespace A122751.P10125038466054384336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105636 ⌊(n + 1 : ℚ) / 2⌋.toNat + A002817 (A008619 n).toNat

end

end A122751.P10125038466054384336

namespace A122751

/-- `A105636(floor((n+1)/2))+A002817(A008619(n))` -/
def P10125038466054384336.Spec : Prop :=
  ∀ n, P10125038466054384336.a n = A122751 (n + 3)

end A122751

/-! ## A122751.P2395049369105571745

`∑[∑[A008735(3*n)]]`
-/

namespace A122751.P2395049369105571745
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008735 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122751.P2395049369105571745

namespace A122751

/-- `∑[∑[A008735(3*n)]]` -/
def P2395049369105571745.Spec : Prop :=
  ∀ n, P2395049369105571745.a n = A122751 (n + 3)

end A122751

/-! ## A122751.P18165388472896420364

`∑[∑[A008743(A004442(3*(n+1)))]]`
-/

namespace A122751.P18165388472896420364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008743 (A004442 (3 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122751.P18165388472896420364

namespace A122751

/-- `∑[∑[A008743(A004442(3*(n+1)))]]` -/
def P18165388472896420364.Spec : Prop :=
  ∀ n, P18165388472896420364.a n = A122751 (n + 3)

end A122751

/-! ## A122751.P158982450963963590

`∑[∑[A005044(A165754(3*n+2))]]`
-/

namespace A122751.P158982450963963590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (A165754 (3 * n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122751.P158982450963963590

namespace A122751

/-- `∑[∑[A005044(A165754(3*n+2))]]` -/
def P158982450963963590.Spec : Prop :=
  ∀ n, P158982450963963590.a n = A122751 (n + 3)

end A122751

/-!
# A122752: a(0) = 1; a(1) = 1; a(2) = 1; a(n) = (n-1)*a(n-1) + (n-2)*a(n-2) + (n-3)*a(n-3) for n >= 3.

The programs for A122752, the canonical program `A122752.P8793971807914000308` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122752 has offset 0).

The definition of A122752 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-1)*a(n-1)+(n-2)*a(n-2)+(n-3)*a(n-3)` (program `A122752.P8793971807914000308`, by `A122752.P8793971807914000308.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122752.P8793971807914000308

`(n-1)*a(n-1)+(n-2)*a(n-2)+(n-3)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122752

/-- `(n-1)*a(n-1)+(n-2)*a(n-2)+(n-3)*a(n-3)` -/
def P8793971807914000308.Spec : Prop :=
  ∀ n, P8793971807914000308.a n = A122752 n

theorem P8793971807914000308.correct : P8793971807914000308.Spec := by
  intro n
  simp only [A122752]

end A122752

/-! ## A122752.P8894472611079619756

`A006949(A202213(n)+A006926(n))`
-/

namespace A122752.P8894472611079619756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006949 (A202213 n + A006926 n).toNat

end

end A122752.P8894472611079619756

namespace A122752

/-- `A006949(A202213(n)+A006926(n))` -/
def P8894472611079619756.Spec : Prop :=
  ∀ n, P8894472611079619756.a n = A122752 n

end A122752

/-! ## A122752.P14928712695160888139

`A107876(n)+A097508(A186763(n))`
-/

namespace A122752.P14928712695160888139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107876 n + A097508 (A186763 n).toNat

end

end A122752.P14928712695160888139

namespace A122752

/-- `A107876(n)+A097508(A186763(n))` -/
def P14928712695160888139.Spec : Prop :=
  ∀ n, P14928712695160888139.a n = A122752 n

end A122752

/-!
# A122753: Triangle of coefficients of (1 - x)^n*B_n(x/(1 - x)), where B_n(x) is the n-th Bell polynomial.

The programs for A122753, there is no canonical definition to state claims against.
-/

/-! ## A122753.P7835054203456060186

`A325108(A361397(n))-A255327(n)`
-/

namespace A122753.P7835054203456060186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325108 (A361397 n).toNat - A255327 n

end

end A122753.P7835054203456060186

/-! ## A122753.P12828636772683931930

`A111941(and(A080861(n), A111835(n)))`
-/

namespace A122753.P12828636772683931930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111941 (Int.land (A080861 n) (A111835 n)).toNat

end

end A122753.P12828636772683931930

/-! ## A122753.P9157283697392737331

`A292900(A001009(n+1))+A058177(n)`
-/

namespace A122753.P9157283697392737331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292900 (A001009 (n + 1)).toNat + A058177 n

end

end A122753.P9157283697392737331

/-! ## A122753.P1768510880842511060

`A266874(n+1)^A230103(A121577(n))`
-/

namespace A122753.P1768510880842511060
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A266874 (n + 1) : ℚ) ^ (A230103 (A121577 n).toNat : ℤ)

end

end A122753.P1768510880842511060

/-!
# A122754: a(n) = 10*n - A101306(n).

The programs for A122754, the canonical program `A122754.P1087166714470174862` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122754 has offset 1).

The definition of A122754 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A101306, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A122754.P2353064189381025933

`∑[10-A000040(n+1)%10]`
-/

namespace A122754.P2353064189381025933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - Int.tmod (A000040 (n + 1)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P2353064189381025933

namespace A122754

/-- `∑[10-A000040(n+1)%10]` -/
def P2353064189381025933.Spec : Prop :=
  ∀ n, P2353064189381025933.a n = A122754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2353064189381025933.correct : P2353064189381025933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122754] [A122754.P2353064189381025933.f1, A122754.P2353064189381025933.a, A122754.P1087166714470174862.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A101306, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a, A007652, A007652.P8278837090424156821.a, A010879, A010879.P10561743211919002802.a]

end A122754

/-! ## A122754.P1087166714470174862

`10*(n+1)-A101306(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A122754

/-- `10*(n+1)-A101306(n+1)` -/
def P1087166714470174862.Spec : Prop :=
  ∀ n, P1087166714470174862.a n = A122754 (n + 1)

theorem P1087166714470174862.correct : P1087166714470174862.Spec := by
  intro n
  simp only [A122754, Nat.add_sub_cancel]

end A122754

/-! ## A122754.P3798636549837561101

`∑[A072003(1+n)]`
-/

namespace A122754.P3798636549837561101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072003 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P3798636549837561101

namespace A122754

/-- `∑[A072003(1+n)]` -/
def P3798636549837561101.Spec : Prop :=
  ∀ n, P3798636549837561101.a n = A122754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3798636549837561101.correct : P3798636549837561101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122754] [A122754.P3798636549837561101.f1, A122754.P3798636549837561101.a, A122754.P1087166714470174862.a] [A072003, A072003.P2879452219977842173.a, A101306, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A010879, A010879.P10561743211919002802.a]

end A122754

/-! ## A122754.P11560301839996580829

`∑[A277097(1+n)+5]`
-/

namespace A122754.P11560301839996580829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277097 (1 + n) + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P11560301839996580829

namespace A122754

/-- `∑[A277097(1+n)+5]` -/
def P11560301839996580829.Spec : Prop :=
  ∀ n, P11560301839996580829.a n = A122754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11560301839996580829.correct : P11560301839996580829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122754] [A122754.P11560301839996580829.f1, A122754.P11560301839996580829.a, A122754.P1087166714470174862.a] [A101306, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a, A277097, A277097.P9767810022556960971.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A007652, A007652.P8278837090424156821.a, A010879, A010879.P10561743211919002802.a]

end A122754

/-! ## A122754.P16809147535084509733

`∑[10-A007652(n+1)]`
-/

namespace A122754.P16809147535084509733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - A007652 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P16809147535084509733

namespace A122754

/-- `∑[10-A007652(n+1)]` -/
def P16809147535084509733.Spec : Prop :=
  ∀ n, P16809147535084509733.a n = A122754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16809147535084509733.correct : P16809147535084509733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122754] [A122754.P16809147535084509733.f1, A122754.P16809147535084509733.a, A122754.P1087166714470174862.a] [A007652, A007652.P8278837090424156821.a, A101306, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a]

end A122754

/-! ## A122754.P1284137705138879533

`∑[10-abs(Δ[A022837(n)]%10)]`
-/

namespace A122754.P1284137705138879533
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022837 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - |Int.tmod (f2 (n + 1) - f2 n) 10|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P1284137705138879533

namespace A122754

/-- `∑[10-abs(Δ[A022837(n)]%10)]` -/
def P1284137705138879533.Spec : Prop :=
  ∀ n, P1284137705138879533.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P3308581516419553657

`A184593(n+1)+5*(n+1)`
-/

namespace A122754.P3308581516419553657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184593 (n + 1) + (5 * (n + 1) : ℤ)

end

end A122754.P3308581516419553657

namespace A122754

/-- `A184593(n+1)+5*(n+1)` -/
def P3308581516419553657.Spec : Prop :=
  ∀ n, P3308581516419553657.a n = A122754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3308581516419553657.correct : P3308581516419553657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122754] [A122754.P3308581516419553657.a, A122754.P1087166714470174862.a] [A101306, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a, A184593, A184593.P16974756828968323041.f1, A184593.P16974756828968323041.a, A007652, A007652.P8278837090424156821.a, A277097, A277097.P9767810022556960971.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a]

end A122754

/-! ## A122754.P5041783248013668728

`A101306(n+1)+A184593(n+1)+A184593(n+1)`
-/

namespace A122754.P5041783248013668728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101306 (n + 1) + (A184593 (n + 1) + A184593 (n + 1))

end

end A122754.P5041783248013668728

namespace A122754

/-- `A101306(n+1)+A184593(n+1)+A184593(n+1)` -/
def P5041783248013668728.Spec : Prop :=
  ∀ n, P5041783248013668728.a n = A122754 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5041783248013668728.correct : P5041783248013668728.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122754] [A122754.P5041783248013668728.a, A122754.P1087166714470174862.a] [A101306, A101306.P16946006981524181189.f1, A101306.P16946006981524181189.a, A184593, A184593.P16974756828968323041.f1, A184593.P16974756828968323041.a, A007652, A007652.P8278837090424156821.a, A277097, A277097.P9767810022556960971.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010879, A010879.P10561743211919002802.a]

end A122754

/-! ## A122754.P15825420031102006229

`∑[9-record[A000010(n+1)]%10]`
-/

namespace A122754.P15825420031102006229
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P15825420031102006229

namespace A122754

/-- `∑[9-record[A000010(n+1)]%10]` -/
def P15825420031102006229.Spec : Prop :=
  ∀ n, P15825420031102006229.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P8627503890177818462

`∑[record[9*A006530(n+2)]%10]`
-/

namespace A122754.P8627503890177818462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P8627503890177818462

namespace A122754

/-- `∑[record[9*A006530(n+2)]%10]` -/
def P8627503890177818462.Spec : Prop :=
  ∀ n, P8627503890177818462.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P15649576657869988324

`∑[record[9*A020639(n+2)]%10]`
-/

namespace A122754.P15649576657869988324
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P15649576657869988324

namespace A122754

/-- `∑[record[9*A020639(n+2)]%10]` -/
def P15649576657869988324.Spec : Prop :=
  ∀ n, P15649576657869988324.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P3590745538388740020

`∑[record[9*A014963(n+2)]%10]`
-/

namespace A122754.P3590745538388740020
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A014963 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P3590745538388740020

namespace A122754

/-- `∑[record[9*A014963(n+2)]%10]` -/
def P3590745538388740020.Spec : Prop :=
  ∀ n, P3590745538388740020.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P7785270762618342011

`∑[A251984(A000040(n+1))]`
-/

namespace A122754.P7785270762618342011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251984 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P7785270762618342011

namespace A122754

/-- `∑[A251984(A000040(n+1))]` -/
def P7785270762618342011.Spec : Prop :=
  ∀ n, P7785270762618342011.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P14669484660861446921

`∑[A251984(record[A006530(n+2)])]`
-/

namespace A122754.P14669484660861446921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251984 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P14669484660861446921

namespace A122754

/-- `∑[A251984(record[A006530(n+2)])]` -/
def P14669484660861446921.Spec : Prop :=
  ∀ n, P14669484660861446921.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P4428713080021100086

`∑[A251984(record[A014963(n+2)])]`
-/

namespace A122754.P4428713080021100086
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251984 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P4428713080021100086

namespace A122754

/-- `∑[A251984(record[A014963(n+2)])]` -/
def P4428713080021100086.Spec : Prop :=
  ∀ n, P4428713080021100086.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P7773776607227520160

`∑[A251984(A006093(n+1)+1)]`
-/

namespace A122754.P7773776607227520160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251984 (A006093 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P7773776607227520160

namespace A122754

/-- `∑[A251984(A006093(n+1)+1)]` -/
def P7773776607227520160.Spec : Prop :=
  ∀ n, P7773776607227520160.a n = A122754 (n + 1)

end A122754

/-! ## A122754.P725092521121366411

`∑[A251984(record[A000010(n+1)+1])]`
-/

namespace A122754.P725092521121366411
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A251984 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122754.P725092521121366411

namespace A122754

/-- `∑[A251984(record[A000010(n+1)+1])]` -/
def P725092521121366411.Spec : Prop :=
  ∀ n, P725092521121366411.a n = A122754 (n + 1)

end A122754

/-!
# A122755: Let f(m) = 10 - last digit of prime(m). Sequence gives numbers n such that (1/n)*Sum_{ m <= n } f(m) is <= 5.

The programs for A122755, there is no canonical definition to state claims against.
-/

/-! ## A122755.P7065262345651640967

`lt[A184593(n+1), 0]+1`
-/

namespace A122755.P7065262345651640967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184593 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A122755.P7065262345651640967

/-! ## A122755.P17807758491804728599

`lt[5*(n+1)-A101306(n+1), 1]+1`
-/

namespace A122755.P17807758491804728599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * (n + 1) : ℤ) - A101306 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A122755.P17807758491804728599

/-! ## A122755.P11246941628490188667

`lt[3, a(n-1)-A277097(n+1)]+1` with `a(0)=0`
-/

namespace A122755.P11246941628490188667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) - A277097 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A122755.P11246941628490188667

/-! ## A122755.P1639913235691732668

`lt[A184593(A028310(n)), 0]`
-/

namespace A122755.P1639913235691732668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184593 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A122755.P1639913235691732668

/-! ## A122755.P10223154850297561743

`lt[A122754(n+1)-5*(n+1), A277097(n+1)]`
-/

namespace A122755.P10223154850297561743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122754 (n + 1) - (5 * (n + 1) : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277097 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A122755.P10223154850297561743

/-!
# A122756: Odd-indexed terms, a(n) = 2^n. Even-indexed terms, a(n) = floor(2^n+2^(n-1)).

The programs for A122756, the canonical program `A122756.P538582825866431459` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122756 has offset 0).

The definition of A122756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122756.P10610308630356466674

`ogf((1+2x+2x^2)/(1-4x^2))`
-/

namespace A122756.P10610308630356466674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2] [1, 0, -4] n

end

end A122756.P10610308630356466674

namespace A122756

/-- `ogf((1+2x+2x^2)/(1-4x^2))` -/
def P10610308630356466674.Spec : Prop :=
  ∀ n, P10610308630356466674.a n = A122756 n

/-- Found by the tactic `generating_function`. -/
theorem P10610308630356466674.correct : P10610308630356466674.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122756, Nat.add_sub_cancel, A122756.P10610308630356466674.a, A122756.P538582825866431459.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122756

/-! ## A122756.P538582825866431459

`4*a(n-2)` with `a(0)=1, a(1)=2, a(2)=6`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122756

/-- `4*a(n-2)` -/
def P538582825866431459.Spec : Prop :=
  ∀ n, (P538582825866431459.a n : ℤ) = A122756 n

theorem P538582825866431459.correct : P538582825866431459.Spec := by
  intro n
  simp only [A122756]

end A122756

/-! ## A122756.P259860031746594525

`record[4*T(n-1,k)]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A122756.P259860031746594525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122756.P259860031746594525

namespace A122756

/-- `record[4*T(n-1,k)]` -/
def P259860031746594525.Spec : Prop :=
  ∀ n, (P259860031746594525.a n : ℤ) = A122756 n

end A122756

/-! ## A122756.P12478013108670859317

`record[4*T(n-1,k-1)]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A122756.P12478013108670859317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  4 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122756.P12478013108670859317

namespace A122756

/-- `record[4*T(n-1,k-1)]` -/
def P12478013108670859317.Spec : Prop :=
  ∀ n, (P12478013108670859317.a n : ℤ) = A122756 n

end A122756

/-! ## A122756.P13684643080466727184

`∑[ceil(2^(xor(1, n)-1))]`
-/

namespace A122756.P13684643080466727184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((Nat.xor 1 n : ℤ) - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122756.P13684643080466727184

namespace A122756

/-- `∑[ceil(2^(xor(1, n)-1))]` -/
def P13684643080466727184.Spec : Prop :=
  ∀ n, P13684643080466727184.a n = A122756 n

end A122756

/-! ## A122756.P2986642119252028735

`∑[round(2^(xor(1, n)-1))]`
-/

namespace A122756.P2986642119252028735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 : ℚ) ^ ((Nat.xor 1 n : ℤ) - 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122756.P2986642119252028735

namespace A122756

/-- `∑[round(2^(xor(1, n)-1))]` -/
def P2986642119252028735.Spec : Prop :=
  ∀ n, P2986642119252028735.a n = A122756 n

end A122756

/-! ## A122756.P15177037528467276194

`∏[4/a(n-1)]` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A122756.P15177037528467276194
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 3] fun n f1 =>
  4 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A122756.P15177037528467276194

namespace A122756

/-- `∏[4/a(n-1)]` -/
def P15177037528467276194.Spec : Prop :=
  ∀ n, P15177037528467276194.a n = (A122756 n : ℚ)

end A122756

/-! ## A122756.P5508968743539638594

`a(n-2)/(1/2)²` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A122756.P5508968743539638594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A122756.P5508968743539638594

namespace A122756

/-- `a(n-2)/(1/2)²` -/
def P5508968743539638594.Spec : Prop :=
  ∀ n, P5508968743539638594.a n = (A122756 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5508968743539638594.correct : P5508968743539638594.Spec := by
  sequence_tactic Tactics.offset_window_closers [A122756] [A122756.P5508968743539638594.a, A122756.P538582825866431459.a] []

end A122756

/-! ## A122756.P14795213001739253143

`(char[2*(n+1)]+2)*2^(n-1)`
-/

namespace A122756.P14795213001739253143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((if ∃ j, f1 j = n then 1 else 0) + 2 : ℕ) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A122756.P14795213001739253143

namespace A122756

/-- `(char[2*(n+1)]+2)*2^(n-1)` -/
def P14795213001739253143.Spec : Prop :=
  ∀ n, P14795213001739253143.a n = (A122756 n : ℚ)

end A122756

/-! ## A122756.P9716885449130985709

`∑[A011782(xor(1, n))]`
-/

namespace A122756.P9716885449130985709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122756.P9716885449130985709

namespace A122756

/-- `∑[A011782(xor(1, n))]` -/
def P9716885449130985709.Spec : Prop :=
  ∀ n, P9716885449130985709.a n = A122756 n

end A122756

/-! ## A122756.P13247089508985947732

`A282005(n)+n%2`
-/

namespace A122756.P13247089508985947732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282005 n + ((n % 2 : ℕ) : ℤ)

end

end A122756.P13247089508985947732

namespace A122756

/-- `A282005(n)+n%2` -/
def P13247089508985947732.Spec : Prop :=
  ∀ n, P13247089508985947732.a n = A122756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13247089508985947732.correct : P13247089508985947732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122756] [A122756.P13247089508985947732.a, A122756.P538582825866431459.a] [A282005, A282005.P6948125954037535404.a]

end A122756

/-! ## A122756.P18024832114358408644

`A029744(or(1, n)+n)`
-/

namespace A122756.P18024832114358408644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (Nat.lor 1 n + n)

end

end A122756.P18024832114358408644

namespace A122756

/-- `A029744(or(1, n)+n)` -/
def P18024832114358408644.Spec : Prop :=
  ∀ n, P18024832114358408644.a n = A122756 n

end A122756

/-! ## A122756.P8718945217964061149

`record[Δ[A173300(n+2)]]`
-/

namespace A122756.P8718945217964061149
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173300 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122756.P8718945217964061149

namespace A122756

/-- `record[Δ[A173300(n+2)]]` -/
def P8718945217964061149.Spec : Prop :=
  ∀ n, P8718945217964061149.a n = A122756 n

end A122756

/-! ## A122756.P6503336078164186474

`floor(A084221(n+1)/2)`
-/

namespace A122756.P6503336078164186474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A084221 (n + 1) : ℚ) / 2⌋

end

end A122756.P6503336078164186474

namespace A122756

/-- `floor(A084221(n+1)/2)` -/
def P6503336078164186474.Spec : Prop :=
  ∀ n, P6503336078164186474.a n = A122756 n

end A122756

/-! ## A122756.P7505044440123027722

`2^(n+1)-A158302(n)`
-/

namespace A122756.P7505044440123027722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A158302 n

end

end A122756.P7505044440123027722

namespace A122756

/-- `2^(n+1)-A158302(n)` -/
def P7505044440123027722.Spec : Prop :=
  ∀ n, P7505044440123027722.a n = A122756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7505044440123027722.correct : P7505044440123027722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122756] [A122756.P7505044440123027722.a, A122756.P538582825866431459.a] [A158302, A158302.P13707864566656512103.a]

end A122756

/-! ## A122756.P8093225386571449274

`A154383(n)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A122756.P8093225386571449274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A154383 n + a (n - 1)

end

end A122756.P8093225386571449274

namespace A122756

/-- `A154383(n)+a(n-1)` -/
def P8093225386571449274.Spec : Prop :=
  ∀ n, P8093225386571449274.a n = A122756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8093225386571449274.correct : P8093225386571449274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122756] [A122756.P8093225386571449274.a, A122756.P538582825866431459.a] [A154383, A154383.P7046147364191783312.a]

end A122756

/-! ## A122756.P3012137668165138567

`record[A164073(char[4*n+1]+n+1)]`
-/

namespace A122756.P3012137668165138567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164073 ((if ∃ j, f2 j = n then 1 else 0) + n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122756.P3012137668165138567

namespace A122756

/-- `record[A164073(char[4*n+1]+n+1)]` -/
def P3012137668165138567.Spec : Prop :=
  ∀ n, P3012137668165138567.a n = A122756 n

end A122756

/-! ## A122756.P14401482198463815994

`A074323(A014601(n))`
-/

namespace A122756.P14401482198463815994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074323 (A014601 n).toNat

end

end A122756.P14401482198463815994

namespace A122756

/-- `A074323(A014601(n))` -/
def P14401482198463815994.Spec : Prop :=
  ∀ n, P14401482198463815994.a n = A122756 n

end A122756

/-! ## A122756.P16585456825751526743

`A094359(n)+A084214(n)`
-/

namespace A122756.P16585456825751526743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094359 n + A084214 n

end

end A122756.P16585456825751526743

namespace A122756

/-- `A094359(n)+A084214(n)` -/
def P16585456825751526743.Spec : Prop :=
  ∀ n, P16585456825751526743.a n = A122756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16585456825751526743.correct : P16585456825751526743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122756] [A122756.P16585456825751526743.a, A122756.P538582825866431459.a] [A084214, A084214.P17183988949145241867.a, A094359, A094359.P11514789236214253368.a]

end A122756

/-! ## A122756.P7337096316262052703

`A282005(n)+A000035(n)`
-/

namespace A122756.P7337096316262052703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282005 n + A000035 n

end

end A122756.P7337096316262052703

namespace A122756

/-- `A282005(n)+A000035(n)` -/
def P7337096316262052703.Spec : Prop :=
  ∀ n, P7337096316262052703.a n = A122756 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7337096316262052703.correct : P7337096316262052703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122756] [A122756.P7337096316262052703.a, A122756.P538582825866431459.a] [A000035, A000035.P2023072528413494694.a, A282005, A282005.P6948125954037535404.a]

end A122756

/-!
# A122757: Process number as a vertex through put triangular product function: m (In)-> {n-states}->m (Out) T(n,m)=m^2*g(n): g(n)=A084221[n].

The programs for A122757, there is no canonical definition to state claims against.
-/

/-! ## A122757.P11786845202203099209

`A122758(1+n)/2`
-/

namespace A122757.P11786845202203099209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122758 (1 + n) : ℚ) / 2

end

end A122757.P11786845202203099209

/-! ## A122757.P4332312559146076306

`A014682(A122758(1+n))`
-/

namespace A122757.P4332312559146076306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A122758 (1 + n)).toNat

end

end A122757.P4332312559146076306

/-! ## A122757.P5900091576393629398

`row(n)²*A163241(A059268(n))`
-/

namespace A122757.P5900091576393629398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n ^ 2 : ℤ) * A163241 (A059268 n).toNat

end

end A122757.P5900091576393629398

/-! ## A122757.P12452241580204253559

`A003056(n)²*A122756(A002262(n)+1)/2`
-/

namespace A122757.P12452241580204253559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003056 n ^ 2 * A122756 (A002262 n + 1).toNat : ℚ) / 2

end

end A122757.P12452241580204253559

/-! ## A122757.P11994341497937896589

`A003056(n)²*A163241(A059268(n))%(n+2)²`
-/

namespace A122757.P11994341497937896589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n ^ 2 * Int.tmod (A163241 (A059268 n).toNat) ((n + 2) ^ 2 : ℤ)

end

end A122757.P11994341497937896589

/-!
# A122758: Triangle read by rows: T(n,m) = 2*n^2*A084221(n) (n>=0, 0 <= m <= n).

The programs for A122758, the canonical program `A122758.P11142805967211740618` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122758 has offset 1).

The definition of A122758 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122758.P11142805967211740618

`A003056(n)²*A122756(A002262(n)+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122758

/-- `A003056(n)²*A122756(A002262(n)+1)` -/
def P11142805967211740618.Spec : Prop :=
  ∀ n, P11142805967211740618.a n = A122758 (n + 1)

theorem P11142805967211740618.correct : P11142805967211740618.Spec := by
  intro n
  simp only [A122758, Nat.add_sub_cancel]

end A122758

/-! ## A122758.P11009805712056091143

`2*row(n)²*A163241(A059268(n))`
-/

namespace A122758.P11009805712056091143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((SequenceMachineLib.triRow n ^ 2 : ℤ) * A163241 (A059268 n).toNat)

end

end A122758.P11009805712056091143

namespace A122758

/-- `2*row(n)²*A163241(A059268(n))` -/
def P11009805712056091143.Spec : Prop :=
  ∀ n, P11009805712056091143.a n = A122758 (n + 1)

end A122758

/-! ## A122758.P1001834112460193735

`2*A003056(n)²*A163241(A059268(n))`
-/

namespace A122758.P1001834112460193735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A003056 n ^ 2 * A163241 (A059268 n).toNat)

end

end A122758.P1001834112460193735

namespace A122758

/-- `2*A003056(n)²*A163241(A059268(n))` -/
def P1001834112460193735.Spec : Prop :=
  ∀ n, P1001834112460193735.a n = A122758 (n + 1)

end A122758

/-! ## A122758.P14631178928369923797

`2*A122757(n+1)`
-/

namespace A122758.P14631178928369923797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A122757 (n + 1)

end

end A122758.P14631178928369923797

namespace A122758

/-- `2*A122757(n+1)` -/
def P14631178928369923797.Spec : Prop :=
  ∀ n, P14631178928369923797.a n = A122758 (n + 1)

end A122758

/-! ## A122758.P3837933552260214759

`A122757(A000027(n+1))+A122757(n+1)`
-/

namespace A122758.P3837933552260214759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122757 (A000027 (n + 1)).toNat + A122757 (n + 1)

end

end A122758.P3837933552260214759

namespace A122758

/-- `A122757(A000027(n+1))+A122757(n+1)` -/
def P3837933552260214759.Spec : Prop :=
  ∀ n, P3837933552260214759.a n = A122758 (n + 1)

end A122758

/-! ## A122758.P15982733175469411236

`A122757(A069782(n+1))+A122757(n+1)`
-/

namespace A122758.P15982733175469411236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122757 (A069782 (n + 1)).toNat + A122757 (n + 1)

end

end A122758.P15982733175469411236

namespace A122758

/-- `A122757(A069782(n+1))+A122757(n+1)` -/
def P15982733175469411236.Spec : Prop :=
  ∀ n, P15982733175469411236.a n = A122758 (n + 1)

end A122758

/-! ## A122758.P13056205196938434171

`A122757(A090108(n+1))+A122757(n+1)`
-/

namespace A122758.P13056205196938434171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122757 (A090108 (n + 1)).toNat + A122757 (n + 1)

end

end A122758.P13056205196938434171

namespace A122758

/-- `A122757(A090108(n+1))+A122757(n+1)` -/
def P13056205196938434171.Spec : Prop :=
  ∀ n, P13056205196938434171.a n = A122758 (n + 1)

end A122758

/-! ## A122758.P10038203297556041219

`A122757(n+1)+A122757(A130446(n+1))`
-/

namespace A122758.P10038203297556041219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122757 (n + 1) + A122757 (A130446 (n + 1)).toNat

end

end A122758.P10038203297556041219

namespace A122758

/-- `A122757(n+1)+A122757(A130446(n+1))` -/
def P10038203297556041219.Spec : Prop :=
  ∀ n, P10038203297556041219.a n = A122758 (n + 1)

end A122758

/-! ## A122758.P9085786540466585173

`A122757(n+1)+A122757(n+1)%A072074(n)`
-/

namespace A122758.P9085786540466585173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122757 (n + 1) + Int.tmod (A122757 (n + 1)) (A072074 n)

end

end A122758.P9085786540466585173

namespace A122758

/-- `A122757(n+1)+A122757(n+1)%A072074(n)` -/
def P9085786540466585173.Spec : Prop :=
  ∀ n, P9085786540466585173.a n = A122758 (n + 1)

end A122758

/-!
# A122759: Triangle T(n,m) read by rows: 3^n if m is odd, 0 if m is even.

The programs for A122759, the canonical program `A122759.P11354643008060000009` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122759 has offset 1).

The definition of A122759 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122759.P3478506707345347970

`(1-row(n)%2)*A122761(n)`
-/

namespace A122759.P3478506707345347970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - ((SequenceMachineLib.triRow n % 2 : ℕ) : ℤ)) * A122761 n

end

end A122759.P3478506707345347970

namespace A122759

/-- `(1-row(n)%2)*A122761(n)` -/
def P3478506707345347970.Spec : Prop :=
  ∀ n, P3478506707345347970.a n = A122759 (n + 1)

end A122759

/-! ## A122759.P11705608423757741407

`3^A002262(n)*∑[char[∑[n]]]²%2`
-/

namespace A122759.P11705608423757741407
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A002262 n : ℤ) * (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 % 2 : ℕ) : ℚ)

end

end A122759.P11705608423757741407

namespace A122759

/-- `3^A002262(n)*∑[char[∑[n]]]²%2` -/
def P11705608423757741407.Spec : Prop :=
  ∀ n, P11705608423757741407.a n = (A122759 (n + 1) : ℚ)

end A122759

/-! ## A122759.P10988934393521790352

`∑[char[∑[n]]]%2*A000244(n-C(∑[char[∑[n]]], 2))`
-/

namespace A122759.P10988934393521790352
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) % 2 : ℕ) : ℤ) * A000244 (n - Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2)

end

end A122759.P10988934393521790352

namespace A122759

/-- `∑[char[∑[n]]]%2*A000244(n-C(∑[char[∑[n]]], 2))` -/
def P10988934393521790352.Spec : Prop :=
  ∀ n, P10988934393521790352.a n = A122759 (n + 1)

end A122759

/-! ## A122759.P11354643008060000009

`A254006(A211197(1+n)-1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A122759

/-- `A254006(A211197(1+n)-1)` -/
def P11354643008060000009.Spec : Prop :=
  ∀ n, P11354643008060000009.a n = A122759 (n + 1)

theorem P11354643008060000009.correct : P11354643008060000009.Spec := by
  intro n
  simp only [A122759, Nat.add_sub_cancel]

end A122759

/-! ## A122759.P9159714004833470440

`A122761(n)-A122760(n+1)`
-/

namespace A122759.P9159714004833470440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122761 n - A122760 (n + 1)

end

end A122759.P9159714004833470440

namespace A122759

/-- `A122761(n)-A122760(n+1)` -/
def P9159714004833470440.Spec : Prop :=
  ∀ n, P9159714004833470440.a n = A122759 (n + 1)

end A122759

/-! ## A122759.P8787526910474033436

`A057211(n+1)*A122761(n)`
-/

namespace A122759.P8787526910474033436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057211 (n + 1) * A122761 n

end

end A122759.P8787526910474033436

namespace A122759

/-- `A057211(n+1)*A122761(n)` -/
def P8787526910474033436.Spec : Prop :=
  ∀ n, P8787526910474033436.a n = A122759 (n + 1)

end A122759

/-! ## A122759.P11766154624924431362

`3^A002262(n)*∑[A197870(n)]`
-/

namespace A122759.P11766154624924431362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197870 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A002262 n : ℤ) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A122759.P11766154624924431362

namespace A122759

/-- `3^A002262(n)*∑[A197870(n)]` -/
def P11766154624924431362.Spec : Prop :=
  ∀ n, P11766154624924431362.a n = (A122759 (n + 1) : ℚ)

end A122759

/-! ## A122759.P6959227450036121696

`(1-A057212(n+1))*A122761(n)`
-/

namespace A122759.P6959227450036121696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A057212 (n + 1)) * A122761 n

end

end A122759.P6959227450036121696

namespace A122759

/-- `(1-A057212(n+1))*A122761(n)` -/
def P6959227450036121696.Spec : Prop :=
  ∀ n, P6959227450036121696.a n = A122759 (n + 1)

end A122759

/-! ## A122759.P1014746122986508238

`3^A002262(n)*A057211(n+1)`
-/

namespace A122759.P1014746122986508238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A002262 n : ℤ) * (A057211 (n + 1) : ℚ)

end

end A122759.P1014746122986508238

namespace A122759

/-- `3^A002262(n)*A057211(n+1)` -/
def P1014746122986508238.Spec : Prop :=
  ∀ n, P1014746122986508238.a n = (A122759 (n + 1) : ℚ)

end A122759

/-! ## A122759.P5429517410673738272

`A084681(A122761(n))`
-/

namespace A122759.P5429517410673738272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084681 (A122761 n).toNat

end

end A122759.P5429517410673738272

namespace A122759

/-- `A084681(A122761(n))` -/
def P5429517410673738272.Spec : Prop :=
  ∀ n, P5429517410673738272.a n = A122759 (n + 1)

end A122759

/-!
# A122760: Triangle read by rows: t(n,m) = 2*3^m*(n mod 2).

The programs for A122760, the canonical program `A122760.P11551368578351491614` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122760 has offset 1).

The definition of A122760 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*3^col(n)*row(n)%2` (program `A122760.P11551368578351491614`, by `A122760.P11551368578351491614.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122760.P11551368578351491614

`2*3^col(n)*row(n)%2`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122760

/-- `2*3^col(n)*row(n)%2` -/
def P11551368578351491614.Spec : Prop :=
  ∀ n, (P11551368578351491614.a n : ℤ) = A122760 (n + 1)

theorem P11551368578351491614.correct : P11551368578351491614.Spec := by
  intro n
  simp only [A122760, Nat.add_sub_cancel]

end A122760

/-! ## A122760.P18080860870403366723

`A122761(n)-A122759(n+1)`
-/

namespace A122760.P18080860870403366723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122761 n - A122759 (n + 1)

end

end A122760.P18080860870403366723

namespace A122760

/-- `A122761(n)-A122759(n+1)` -/
def P18080860870403366723.Spec : Prop :=
  ∀ n, P18080860870403366723.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P8602666862490880879

`A057212(1+n)*A122761(n)`
-/

namespace A122760.P8602666862490880879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057212 (1 + n) * A122761 n

end

end A122760.P8602666862490880879

namespace A122760

/-- `A057212(1+n)*A122761(n)` -/
def P8602666862490880879.Spec : Prop :=
  ∀ n, P8602666862490880879.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P18292903021287854822

`(1-A057211(n+1))*A122761(n)`
-/

namespace A122760.P18292903021287854822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A057211 (n + 1)) * A122761 n

end

end A122760.P18292903021287854822

namespace A122760

/-- `(1-A057211(n+1))*A122761(n)` -/
def P18292903021287854822.Spec : Prop :=
  ∀ n, P18292903021287854822.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P12700755839112312451

`A008776(A002262(n))*A057212(n+1)`
-/

namespace A122760.P12700755839112312451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008776 (A002262 n).toNat * A057212 (n + 1)

end

end A122760.P12700755839112312451

namespace A122760

/-- `A008776(A002262(n))*A057212(n+1)` -/
def P12700755839112312451.Spec : Prop :=
  ∀ n, P12700755839112312451.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P2423200240781083287

`xor(A122759(A000027(n+1)), A122761(n))`
-/

namespace A122760.P2423200240781083287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A122759 (A000027 (n + 1)).toNat) (A122761 n)

end

end A122760.P2423200240781083287

namespace A122760

/-- `xor(A122759(A000027(n+1)), A122761(n))` -/
def P2423200240781083287.Spec : Prop :=
  ∀ n, P2423200240781083287.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P4251129844451286157

`A182522(A211197(n+1))-A122759(n+1)`
-/

namespace A122760.P4251129844451286157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (A211197 (n + 1)).toNat - A122759 (n + 1)

end

end A122760.P4251129844451286157

namespace A122760

/-- `A182522(A211197(n+1))-A122759(n+1)` -/
def P4251129844451286157.Spec : Prop :=
  ∀ n, P4251129844451286157.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P8119755631607677980

`A057212(n+1)*A182522(A211197(n+1))`
-/

namespace A122760.P8119755631607677980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057212 (n + 1) * A182522 (A211197 (n + 1)).toNat

end

end A122760.P8119755631607677980

namespace A122760

/-- `A057212(n+1)*A182522(A211197(n+1))` -/
def P8119755631607677980.Spec : Prop :=
  ∀ n, P8119755631607677980.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P7565544264741138857

`A038754(A211197(n+1)-1)-A122759(n+1)`
-/

namespace A122760.P7565544264741138857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (A211197 (n + 1) - 1).toNat - A122759 (n + 1)

end

end A122760.P7565544264741138857

namespace A122760

/-- `A038754(A211197(n+1)-1)-A122759(n+1)` -/
def P7565544264741138857.Spec : Prop :=
  ∀ n, P7565544264741138857.a n = A122760 (n + 1)

end A122760

/-! ## A122760.P9210805284380614250

`A038754(A211197(n+1)-1)*A057212(n+1)`
-/

namespace A122760.P9210805284380614250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (A211197 (n + 1) - 1).toNat * A057212 (n + 1)

end

end A122760.P9210805284380614250

namespace A122760

/-- `A038754(A211197(n+1)-1)*A057212(n+1)` -/
def P9210805284380614250.Spec : Prop :=
  ∀ n, P9210805284380614250.a n = A122760 (n + 1)

end A122760

/-!
# A122761: Triangular read by rows: T(n, k) = 3^k * (1 + (n mod 2)).

The programs for A122761, the canonical program `A122761.P14474758603145198592` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122761 has offset 0).

The definition of A122761 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^col(n)*(1+row(n)%2)` (program `A122761.P14474758603145198592`, by `A122761.P14474758603145198592.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122761.P14474758603145198592

`3^col(n)*(1+row(n)%2)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122761

/-- `3^col(n)*(1+row(n)%2)` -/
def P14474758603145198592.Spec : Prop :=
  ∀ n, (P14474758603145198592.a n : ℤ) = A122761 n

theorem P14474758603145198592.correct : P14474758603145198592.Spec := by
  intro n
  simp only [A122761]

end A122761

/-! ## A122761.P3179868252562314135

`3^col(n)*(3-(-1)^row(n))/2`
-/

namespace A122761.P3179868252562314135
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 ^ SequenceMachineLib.triCol n : ℤ) * (3 - (-1) ^ SequenceMachineLib.triRow n) : ℚ) / 2

end

end A122761.P3179868252562314135

namespace A122761

/-- `3^col(n)*(3-(-1)^row(n))/2` -/
def P3179868252562314135.Spec : Prop :=
  ∀ n, P3179868252562314135.a n = (A122761 n : ℚ)

end A122761

/-! ## A122761.P12443263328274366764

`A182522(A211197(1+n))`
-/

namespace A122761.P12443263328274366764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (A211197 (1 + n)).toNat

end

end A122761.P12443263328274366764

namespace A122761

/-- `A182522(A211197(1+n))` -/
def P12443263328274366764.Spec : Prop :=
  ∀ n, P12443263328274366764.a n = A122761 n

end A122761

/-! ## A122761.P13660300627414745975

`A038754(A211197(n+1)-1)`
-/

namespace A122761.P13660300627414745975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (A211197 (n + 1) - 1).toNat

end

end A122761.P13660300627414745975

namespace A122761

/-- `A038754(A211197(n+1)-1)` -/
def P13660300627414745975.Spec : Prop :=
  ∀ n, P13660300627414745975.a n = A122761 n

end A122761

/-! ## A122761.P1790594458940365066

`A122760(n+1)+A122759(n+1)`
-/

namespace A122761.P1790594458940365066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122760 (n + 1) + A122759 (n + 1)

end

end A122761.P1790594458940365066

namespace A122761

/-- `A122760(n+1)+A122759(n+1)` -/
def P1790594458940365066.Spec : Prop :=
  ∀ n, P1790594458940365066.a n = A122761 n

end A122761

/-! ## A122761.P6639659584832110977

`(A057212(n+1)+1)*3^A002262(n)`
-/

namespace A122761.P6639659584832110977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057212 (n + 1) + 1 : ℚ) * (3 : ℚ) ^ (A002262 n : ℤ)

end

end A122761.P6639659584832110977

namespace A122761

/-- `(A057212(n+1)+1)*3^A002262(n)` -/
def P6639659584832110977.Spec : Prop :=
  ∀ n, P6639659584832110977.a n = (A122761 n : ℚ)

end A122761

/-! ## A122761.P15064773027034823172

`A000244(A002262(n))*A201208(n+1)`
-/

namespace A122761.P15064773027034823172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A002262 n).toNat * A201208 (n + 1)

end

end A122761.P15064773027034823172

namespace A122761

/-- `A000244(A002262(n))*A201208(n+1)` -/
def P15064773027034823172.Spec : Prop :=
  ∀ n, P15064773027034823172.a n = A122761 n

end A122761

/-! ## A122761.P14764675257438049054

`A100851(n)%(3^(A002262(n)+1))`
-/

namespace A122761.P14764675257438049054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A100851 n) (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A002262 n + 1 : ℤ)))

end

end A122761.P14764675257438049054

namespace A122761

/-- `A100851(n)%(3^(A002262(n)+1))` -/
def P14764675257438049054.Spec : Prop :=
  ∀ n, P14764675257438049054.a n = A122761 n

end A122761

/-! ## A122761.P16897190329248470514

`A100851(n)%A000244(A002260(n+1))`
-/

namespace A122761.P16897190329248470514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A100851 n) (A000244 (A002260 (n + 1)).toNat)

end

end A122761.P16897190329248470514

namespace A122761

/-- `A100851(n)%A000244(A002260(n+1))` -/
def P16897190329248470514.Spec : Prop :=
  ∀ n, P16897190329248470514.a n = A122761 n

end A122761

/-! ## A122761.P16802988003278263292

`gcd(2, ∑[char[∑[n]]])*A003961(2^(n-C(∑[char[∑[n]]], 2)))`
-/

namespace A122761.P16802988003278263292
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

open Classical in
def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f5 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) * A003961 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f4 j) 2 : ℤ) : ℤ))).toNat

end

end A122761.P16802988003278263292

namespace A122761

/-- `gcd(2, ∑[char[∑[n]]])*A003961(2^(n-C(∑[char[∑[n]]], 2)))` -/
def P16802988003278263292.Spec : Prop :=
  ∀ n, P16802988003278263292.a n = A122761 n

end A122761

/-! ## A122761.P9128833549183592313

`A003961(A059268(n))*A201208(n+1)`
-/

namespace A122761.P9128833549183592313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A059268 n).toNat * A201208 (n + 1)

end

end A122761.P9128833549183592313

namespace A122761

/-- `A003961(A059268(n))*A201208(n+1)` -/
def P9128833549183592313.Spec : Prop :=
  ∀ n, P9128833549183592313.a n = A122761 n

end A122761

/-!
# A122762: a(n) = a(n-2) + a(n-4) + a(n-5) + a(n-7) + a(n-8) + a(n-10) for n >= 10, with a(0) = ... = a(9) = 1.

The programs for A122762, the canonical program `A122762.P3827486472221282419` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122762 has offset 0).

The definition of A122762 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-2)+a(n-4)+a(n-5)+a(n-7)+a(n-8)+a(n-10)` (program `A122762.P3827486472221282419`, by `A122762.P3827486472221282419.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122762.P17490590038994693712

`ogf((1+x-x^4-2x^5-2x^6-3x^7-4x^8-4x^9)/(1-x^2-x^4-x^5-x^7-x^8-x^10))`
-/

namespace A122762.P17490590038994693712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 0, -1, -2, -2, -3, -4, -4] [1, 0, -1, 0, -1, -1, 0, -1, -1, 0, -1] n

end

end A122762.P17490590038994693712

namespace A122762

/-- `ogf((1+x-x^4-2x^5-2x^6-3x^7-4x^8-4x^9)/(1-x^2-x^4-x^5-x^7-x^8-x^10))` -/
def P17490590038994693712.Spec : Prop :=
  ∀ n, P17490590038994693712.a n = A122762 n

/-- Found by the tactic `generating_function`. -/
theorem P17490590038994693712.correct : P17490590038994693712.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122762, Nat.add_sub_cancel, A122762.P17490590038994693712.a, A122762.P3827486472221282419.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 5 = m + 5 by omega, show m + 5 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122762

/-! ## A122762.P3827486472221282419

`a(n-2)+a(n-4)+a(n-5)+a(n-7)+a(n-8)+a(n-10)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=1, a(6)=1, a(7)=1, a(8)=1, a(9)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122762

/-- `a(n-2)+a(n-4)+a(n-5)+a(n-7)+a(n-8)+a(n-10)` -/
def P3827486472221282419.Spec : Prop :=
  ∀ n, (P3827486472221282419.a n : ℤ) = A122762 n

theorem P3827486472221282419.correct : P3827486472221282419.Spec := by
  intro n
  simp only [A122762]

end A122762

/-!
# A122763: A093364 with duplicates removed.

The programs for A122763, there is no canonical definition to state claims against.
-/

/-! ## A122763.P4520080076035959630

`record[A093364(n+1)-char[4]]`
-/

namespace A122763.P4520080076035959630
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093364 (n + 1) - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122763.P4520080076035959630

/-! ## A122763.P2778163243973564006

`record[A093364(gcd(n, floor(ϕ*(n+1))))]`
-/

namespace A122763.P2778163243973564006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093364 (Int.gcd (n : ℤ) ⌊Real.goldenRatio * (n + 1 : ℝ)⌋)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122763.P2778163243973564006

/-! ## A122763.P8503992350749822403

`record[A093364(n%floor(sqrt(n+1))+1)]`
-/

namespace A122763.P8503992350749822403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093364 (n % Nat.sqrt (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122763.P8503992350749822403

/-! ## A122763.P14460391499714200315

`record[A093364(floor((xor(1, n)+1)/4)+1)]`
-/

namespace A122763.P14460391499714200315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093364 (⌊(Nat.xor 1 n + 1 : ℚ) / 4⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122763.P14460391499714200315

/-! ## A122763.P1430721370073032662

`record[A093364(floor(n/2)-floor((n+1)/6)+1)]`
-/

namespace A122763.P1430721370073032662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093364 (⌊(n : ℚ) / 2⌋ - ⌊(n + 1 : ℚ) / 6⌋ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122763.P1430721370073032662

/-!
# A122764: Initial terms of arithmetic progression of primes in A005115 with duplicates removed.

The programs for A122764, there is no canonical definition to state claims against.
-/

/-! ## A122764.P16721898102046136794

`A113827(A194391(n+1))`
-/

namespace A122764.P16721898102046136794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113827 (A194391 (n + 1)).toNat

end

end A122764.P16721898102046136794

/-! ## A122764.P15907571169065942583

`A113827(A004156(n))`
-/

namespace A122764.P15907571169065942583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113827 (A004156 n).toNat

end

end A122764.P15907571169065942583

/-!
# A122765: Triangle read by rows: Let p(k, x) = x*p(k-1, x) - p(k-2, x). Then T(k,x) = dp(k,x)/dx.

The programs for A122765, the canonical program `A122765.P16247163414762864933` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122765 has offset 1).

The definition of A122765 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122765.P7916334614516017217

`A130777(n)+T(n-1,k-1)-T(n-2,k)` with `a(0)=1`
-/

namespace A122765.P7916334614516017217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A130777 n + (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n)

end

end A122765.P7916334614516017217

namespace A122765

/-- `A130777(n)+T(n-1,k-1)-T(n-2,k)` -/
def P7916334614516017217.Spec : Prop :=
  ∀ n, P7916334614516017217.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P16247163414762864933

`A008619(A051162(n))*A130777(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122765

/-- `A008619(A051162(n))*A130777(n)` -/
def P16247163414762864933.Spec : Prop :=
  ∀ n, P16247163414762864933.a n = A122765 (n + 1)

theorem P16247163414762864933.correct : P16247163414762864933.Spec := by
  intro n
  simp only [A122765, Nat.add_sub_cancel]

end A122765

/-! ## A122765.P6934329206345753908

`A008619(A134478(n))*A130777(n)`
-/

namespace A122765.P6934329206345753908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A134478 n).toNat * A130777 n

end

end A122765.P6934329206345753908

namespace A122765

/-- `A008619(A134478(n))*A130777(n)` -/
def P6934329206345753908.Spec : Prop :=
  ∀ n, P6934329206345753908.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P6167306999135611048

`A065033(A094727(n+1))*A130777(n)`
-/

namespace A122765.P6167306999135611048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A094727 (n + 1)).toNat * A130777 n

end

end A122765.P6167306999135611048

namespace A122765

/-- `A065033(A094727(n+1))*A130777(n)` -/
def P6167306999135611048.Spec : Prop :=
  ∀ n, P6167306999135611048.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P12178377322674572119

`A002260(n+1)*A130777(∑[A035214(n)])`
-/

namespace A122765.P12178377322674572119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A130777 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A122765.P12178377322674572119

namespace A122765

/-- `A002260(n+1)*A130777(∑[A035214(n)])` -/
def P12178377322674572119.Spec : Prop :=
  ∀ n, P12178377322674572119.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P8306717283190759242

`A002260(n+1)*A130777(A014132(n+1))`
-/

namespace A122765.P8306717283190759242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A130777 (A014132 (n + 1)).toNat

end

end A122765.P8306717283190759242

namespace A122765

/-- `A002260(n+1)*A130777(A014132(n+1))` -/
def P8306717283190759242.Spec : Prop :=
  ∀ n, P8306717283190759242.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P5968373604913855407

`A001057(A094727(n+1))*A267482(n)`
-/

namespace A122765.P5968373604913855407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A094727 (n + 1)).toNat * A267482 n

end

end A122765.P5968373604913855407

namespace A122765

/-- `A001057(A094727(n+1))*A267482(n)` -/
def P5968373604913855407.Spec : Prop :=
  ∀ n, P5968373604913855407.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P18162956315015753254

`A140756(n+1)*A267482(A014132(n+1))`
-/

namespace A122765.P18162956315015753254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140756 (n + 1) * A267482 (A014132 (n + 1)).toNat

end

end A122765.P18162956315015753254

namespace A122765

/-- `A140756(n+1)*A267482(A014132(n+1))` -/
def P18162956315015753254.Spec : Prop :=
  ∀ n, P18162956315015753254.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P16462782260064518827

`A209279(n+1)*A267482(A007401(n+1))`
-/

namespace A122765.P16462782260064518827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209279 (n + 1) * A267482 (A007401 (n + 1)).toNat

end

end A122765.P16462782260064518827

namespace A122765

/-- `A209279(n+1)*A267482(A007401(n+1))` -/
def P16462782260064518827.Spec : Prop :=
  ∀ n, P16462782260064518827.a n = A122765 (n + 1)

end A122765

/-! ## A122765.P15245360841107900177

`A000005(A059268(n))*A130777(A014132(n+1))`
-/

namespace A122765.P15245360841107900177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A059268 n).toNat * A130777 (A014132 (n + 1)).toNat

end

end A122765.P15245360841107900177

namespace A122765

/-- `A000005(A059268(n))*A130777(A014132(n+1))` -/
def P15245360841107900177.Spec : Prop :=
  ∀ n, P15245360841107900177.a n = A122765 (n + 1)

end A122765

/-!
# A122766: Triangle read by rows: let p(n, x) = x*p(n-1, x) - p(n-2, x), then T(n, x) = d^2/dx^2 (p(n, x)).

The programs for A122766, the canonical program `A122766.P7340364842892422262` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122766 has offset 1).

The definition of A122766 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122766.P7340364842892422262

`A008619(A108872(n+1))*A122765(n+1)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A122766

/-- `A008619(A108872(n+1))*A122765(n+1)` -/
def P7340364842892422262.Spec : Prop :=
  ∀ n, P7340364842892422262.a n = A122766 (n + 1)

theorem P7340364842892422262.correct : P7340364842892422262.Spec := by
  intro n
  simp only [A122766, Nat.add_sub_cancel]

end A122766

/-!
# A122767: Expansion of 2*x/(1-6*x-120*x^2+300*x^3).

The programs for A122767, the canonical program `A122767.P14471024414287826783` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122767 has offset 0).

The definition of A122767 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(2x/(1-6x-120x^2+300x^3))` (program `A122767.P14471024414287826783`, by `A122767.P14471024414287826783.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122767.P14471024414287826783

`ogf(2x/(1-6x-120x^2+300x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122767

/-- `ogf(2x/(1-6x-120x^2+300x^3))` -/
def P14471024414287826783.Spec : Prop :=
  ∀ n, P14471024414287826783.a n = A122767 n

theorem P14471024414287826783.correct : P14471024414287826783.Spec := by
  intro n
  simp only [A122767]

end A122767

/-!
# A122768: Number of combinations which can be taken from the integer partitions of n. Total number of cases in the (n,m)-fragmentation process.

The programs for A122768, there is no canonical definition to state claims against.
-/

/-! ## A122768.P8468683971364163763

`A000712(n)-A000041(n)`
-/

namespace A122768.P8468683971364163763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - A000041 n

end

end A122768.P8468683971364163763

/-! ## A122768.P18402303723488709393

`∑[A000990(n)]-A000041(n)`
-/

namespace A122768.P18402303723488709393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000990 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000041 n

end

end A122768.P18402303723488709393

/-! ## A122768.P15118632818934206901

`A000712(n)-∑[A002865(n)]`
-/

namespace A122768.P15118632818934206901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122768.P15118632818934206901

/-! ## A122768.P16709143503231724522

`∑[A000990(n)-A002865(n)]`
-/

namespace A122768.P16709143503231724522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000990 n - A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122768.P16709143503231724522

/-! ## A122768.P4352718244339557581

`A000712(n)-(A000065(n)+1)`
-/

namespace A122768.P4352718244339557581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A000065 n + 1)

end

end A122768.P4352718244339557581

/-! ## A122768.P2472637684766410139

`A000712(n)-A035363(2*n)`
-/

namespace A122768.P2472637684766410139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - A035363 (2 * n)

end

end A122768.P2472637684766410139

/-! ## A122768.P10669280584981829957

`A000712(n)-A139582(n)/2`
-/

namespace A122768.P10669280584981829957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000712 n : ℚ) - (A139582 n : ℚ) / 2

end

end A122768.P10669280584981829957

/-! ## A122768.P7715155781201634571

`A179906(n+1)-A000041(n+1)`
-/

namespace A122768.P7715155781201634571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179906 (n + 1) - A000041 (n + 1)

end

end A122768.P7715155781201634571

/-! ## A122768.P493107321007583907

`A000712(n)-(A047967(n)+A000009(n))`
-/

namespace A122768.P493107321007583907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A047967 n + A000009 n)

end

end A122768.P493107321007583907

/-! ## A122768.P1936178027131146628

`A000712(n)-(A027193(n)+A027187(n))`
-/

namespace A122768.P1936178027131146628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A027193 n + A027187 n)

end

end A122768.P1936178027131146628

/-! ## A122768.P16355881513922257424

`A000712(n)-(A086543(n)+A035363(n))`
-/

namespace A122768.P16355881513922257424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A086543 n + A035363 n)

end

end A122768.P16355881513922257424

/-! ## A122768.P9041942841813511062

`A000712(n)-(A295341(n)+A000726(n))`
-/

namespace A122768.P9041942841813511062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A295341 n + A000726 n)

end

end A122768.P9041942841813511062

/-! ## A122768.P11388185556218752378

`A000712(n)-(A239262(n)+A239260(n))`
-/

namespace A122768.P11388185556218752378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A239262 n + A239260 n)

end

end A122768.P11388185556218752378

/-! ## A122768.P18253124268148071587

`A000712(n)-(A239263(n)+A239259(n))`
-/

namespace A122768.P18253124268148071587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A239263 n + A239259 n)

end

end A122768.P18253124268148071587

/-! ## A122768.P4774025231137299665

`A182616(n)-A304710(n)`
-/

namespace A122768.P4774025231137299665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182616 n - A304710 n

end

end A122768.P4774025231137299665

/-! ## A122768.P15993126352480010942

`A000712(n)+A182616(n)-A058696(n)`
-/

namespace A122768.P15993126352480010942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n + (A182616 n - A058696 n)

end

end A122768.P15993126352480010942

/-! ## A122768.P10013335441764314848

`A058696(n)-(A304710(n)+A000041(n))`
-/

namespace A122768.P10013335441764314848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 n - (A304710 n + A000041 n)

end

end A122768.P10013335441764314848

/-! ## A122768.P17225469107847351671

`A000712(n)-A143229(n)/A000070(n)`
-/

namespace A122768.P17225469107847351671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000712 n : ℚ) - (A143229 n : ℚ) / (A000070 n : ℚ)

end

end A122768.P17225469107847351671

/-! ## A122768.P5828169355218378232

`A000712(n)-(A241639(n)+A241636(n))`
-/

namespace A122768.P5828169355218378232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A241639 n + A241636 n)

end

end A122768.P5828169355218378232

/-! ## A122768.P8639669342841752838

`A000712(n)-(A241640(n)+A241637(n))`
-/

namespace A122768.P8639669342841752838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000712 n - (A241640 n + A241637 n)

end

end A122768.P8639669342841752838

/-!
# A122769: Numbers k such that k^2 is of the form 3*m^2 + 2*m + 1 (A056109).

The programs for A122769, the canonical program `A122769.P6537851562643021096` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122769 has offset 1).

The definition of A122769 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122769.P16541841271802039455

`ogf((1-3x)/(1-14x+x^2))`
-/

namespace A122769.P16541841271802039455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -14, 1] n

end

end A122769.P16541841271802039455

namespace A122769

/-- `ogf((1-3x)/(1-14x+x^2))` -/
def P16541841271802039455.Spec : Prop :=
  ∀ n, P16541841271802039455.a n = A122769 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16541841271802039455.correct : P16541841271802039455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122769, Nat.add_sub_cancel, A122769.P16541841271802039455.a, A122769.P6537851562643021096.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A122769

/-! ## A122769.P6537851562643021096

`14*a(n-1)-a(n-2)` with `a(0)=1, a(1)=11`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122769

/-- `14*a(n-1)-a(n-2)` -/
def P6537851562643021096.Spec : Prop :=
  ∀ n, P6537851562643021096.a n = A122769 (n + 1)

theorem P6537851562643021096.correct : P6537851562643021096.Spec := by
  intro n
  simp only [A122769, Nat.add_sub_cancel]

end A122769

/-! ## A122769.P17010174108583477790

`record[round(a(n-1)/(sqrt(3)-2))]` with `a(0)=1, a(1)=11`
-/

namespace A122769.P17010174108583477790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n f1 =>
  SequenceMachineLib.roundAway ((f1 (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122769.P17010174108583477790

namespace A122769

/-- `record[round(a(n-1)/(sqrt(3)-2))]` -/
def P17010174108583477790.Spec : Prop :=
  ∀ n, P17010174108583477790.a n = A122769 (n + 1)

end A122769

/-! ## A122769.P18008445280723555104

`Δ[A046174(n)]`
-/

namespace A122769.P18008445280723555104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046174 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122769.P18008445280723555104

namespace A122769

/-- `Δ[A046174(n)]` -/
def P18008445280723555104.Spec : Prop :=
  ∀ n, P18008445280723555104.a n = A122769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18008445280723555104.correct : P18008445280723555104.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122769] [A122769.P18008445280723555104.f1, A122769.P18008445280723555104.a, A122769.P6537851562643021096.a] [A046174, A046174.P17970074796578722677.a]

end A122769

/-! ## A122769.P14625255193229320041

`A140827(6*n)`
-/

namespace A122769.P14625255193229320041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140827 (6 * n)

end

end A122769.P14625255193229320041

namespace A122769

/-- `A140827(6*n)` -/
def P14625255193229320041.Spec : Prop :=
  ∀ n, P14625255193229320041.a n = A122769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14625255193229320041.correct : P14625255193229320041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122769] [A122769.P14625255193229320041.a, A122769.P6537851562643021096.a] [A140827, A140827.P16115100538548681983.a]

end A122769

/-! ## A122769.P15424047243774174157

`A157126(6*n)`
-/

namespace A122769.P15424047243774174157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157126 (6 * n)

end

end A122769.P15424047243774174157

namespace A122769

/-- `A157126(6*n)` -/
def P15424047243774174157.Spec : Prop :=
  ∀ n, P15424047243774174157.a n = A122769 (n + 1)

end A122769

/-! ## A122769.P8983193504273098569

`A001835(Δ[n²])`
-/

namespace A122769.P8983193504273098569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A122769.P8983193504273098569

namespace A122769

/-- `A001835(Δ[n²])` -/
def P8983193504273098569.Spec : Prop :=
  ∀ n, P8983193504273098569.a n = A122769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8983193504273098569.correct : P8983193504273098569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122769] [A122769.P8983193504273098569.f1, A122769.P8983193504273098569.a, A122769.P6537851562643021096.a] [A001835, A001835.P17952656133348368422.a]

end A122769

/-! ## A122769.P11029975487232933466

`A079935(Δ[n²])`
-/

namespace A122769.P11029975487232933466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079935 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A122769.P11029975487232933466

namespace A122769

/-- `A079935(Δ[n²])` -/
def P11029975487232933466.Spec : Prop :=
  ∀ n, P11029975487232933466.a n = A122769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11029975487232933466.correct : P11029975487232933466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122769] [A122769.P11029975487232933466.f1, A122769.P11029975487232933466.a, A122769.P6537851562643021096.a] [A079935, A079935.P8837609554070530735.a]

end A122769

/-! ## A122769.P13869329398206165820

`A002530(4*n+1)`
-/

namespace A122769.P13869329398206165820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 (4 * n + 1)

end

end A122769.P13869329398206165820

namespace A122769

/-- `A002530(4*n+1)` -/
def P13869329398206165820.Spec : Prop :=
  ∀ n, P13869329398206165820.a n = A122769 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13869329398206165820.correct : P13869329398206165820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122769] [A122769.P13869329398206165820.a, A122769.P6537851562643021096.a] [A002530, A002530.P2191391178083288675.a]

end A122769

/-! ## A122769.P8688926095463874160

`A122573(4*(n+1))`
-/

namespace A122769.P8688926095463874160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122573 (4 * (n + 1))

end

end A122769.P8688926095463874160

namespace A122769

/-- `A122573(4*(n+1))` -/
def P8688926095463874160.Spec : Prop :=
  ∀ n, P8688926095463874160.a n = A122769 (n + 1)

end A122769

/-!
# A122770: Numbers k such that A056109(k) is a square.

The programs for A122770, the canonical program `A122770.P6266035480450876959` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122770 has offset 0).

The definition of A122770 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122770.P5066015420186293436

`ogf((6x-2x^2)/(1-15x+15x^2-x^3))`
-/

namespace A122770.P5066015420186293436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, -2] [1, -15, 15, -1] n

end

end A122770.P5066015420186293436

namespace A122770

/-- `ogf((6x-2x^2)/(1-15x+15x^2-x^3))` -/
def P5066015420186293436.Spec : Prop :=
  ∀ n, P5066015420186293436.a n = A122770 n

/-- Found by the tactic `generating_function`. -/
theorem P5066015420186293436.correct : P5066015420186293436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122770, Nat.add_sub_cancel, A122770.P5066015420186293436.a, A122770.P6266035480450876959.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122770

/-! ## A122770.P6266035480450876959

`14*a(n-1)-a(n-2)+4` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122770

/-- `14*a(n-1)-a(n-2)+4` -/
def P6266035480450876959.Spec : Prop :=
  ∀ n, P6266035480450876959.a n = A122770 n

theorem P6266035480450876959.correct : P6266035480450876959.Spec := by
  intro n
  simp only [A122770]

end A122770

/-! ## A122770.P4148647939763044448

`2*A011916(n)`
-/

namespace A122770.P4148647939763044448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011916 n

end

end A122770.P4148647939763044448

namespace A122770

/-- `2*A011916(n)` -/
def P4148647939763044448.Spec : Prop :=
  ∀ n, P4148647939763044448.a n = A122770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4148647939763044448.correct : P4148647939763044448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122770] [A122770.P4148647939763044448.a, A122770.P6266035480450876959.a] [A011916, A011916.P8208383540912210976.a]

end A122770

/-! ## A122770.P11460390124988231886

`(A001353(n+1)²-A001075(n)²)/2`
-/

namespace A122770.P11460390124988231886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001353 (n + 1) ^ 2 - A001075 n ^ 2 : ℚ) / 2

end

end A122770.P11460390124988231886

namespace A122770

/-- `(A001353(n+1)²-A001075(n)²)/2` -/
def P11460390124988231886.Spec : Prop :=
  ∀ n, P11460390124988231886.a n = (A122770 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11460390124988231886.correct : P11460390124988231886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122770] [A122770.P11460390124988231886.a, A122770.P6266035480450876959.a] [A001075, A001075.P11337327749206570882.a, A001353, A001353.P13512861713370832559.a]

end A122770

/-! ## A122770.P16893337424051399170

`A217233(2*n)-1`
-/

namespace A122770.P16893337424051399170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217233 (2 * n) - 1

end

end A122770.P16893337424051399170

namespace A122770

/-- `A217233(2*n)-1` -/
def P16893337424051399170.Spec : Prop :=
  ∀ n, P16893337424051399170.a n = A122770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16893337424051399170.correct : P16893337424051399170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122770] [A122770.P16893337424051399170.a, A122770.P6266035480450876959.a] [A217233, A217233.P16953981567978296025.a]

end A122770

/-! ## A122770.P10147712383538372825

`2*A109437(2*n)`
-/

namespace A122770.P10147712383538372825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109437 (2 * n)

end

end A122770.P10147712383538372825

namespace A122770

/-- `2*A109437(2*n)` -/
def P10147712383538372825.Spec : Prop :=
  ∀ n, P10147712383538372825.a n = A122770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10147712383538372825.correct : P10147712383538372825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122770] [A122770.P10147712383538372825.a, A122770.P6266035480450876959.a] [A109437, A109437.P15797397824752011786.a]

end A122770

/-! ## A122770.P12850365655620665538

`floor(Δ[A046175(n)/3])`
-/

namespace A122770.P12850365655620665538
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046175 n : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A122770.P12850365655620665538

namespace A122770

/-- `floor(Δ[A046175(n)/3])` -/
def P12850365655620665538.Spec : Prop :=
  ∀ n, P12850365655620665538.a n = A122770 n

end A122770

/-! ## A122770.P10781781262898116665

`floor(A001834(2*n)/3)`
-/

namespace A122770.P10781781262898116665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001834 (2 * n) : ℚ) / 3⌋

end

end A122770.P10781781262898116665

namespace A122770

/-- `floor(A001834(2*n)/3)` -/
def P10781781262898116665.Spec : Prop :=
  ∀ n, P10781781262898116665.a n = A122770 n

end A122770

/-! ## A122770.P3889576779410758695

`A001921(n)-A001353(n)²`
-/

namespace A122770.P3889576779410758695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001921 n - A001353 n ^ 2

end

end A122770.P3889576779410758695

namespace A122770

/-- `A001921(n)-A001353(n)²` -/
def P3889576779410758695.Spec : Prop :=
  ∀ n, P3889576779410758695.a n = A122770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3889576779410758695.correct : P3889576779410758695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122770] [A122770.P3889576779410758695.a, A122770.P6266035480450876959.a] [A001353, A001353.P13512861713370832559.a, A001921, A001921.P746869014017220361.a]

end A122770

/-! ## A122770.P16542398247861785479

`record[A041017(n)-A242728(n)]`
-/

namespace A122770.P16542398247861785479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041017 n - A242728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122770.P16542398247861785479

namespace A122770

/-- `record[A041017(n)-A242728(n)]` -/
def P16542398247861785479.Spec : Prop :=
  ∀ n, P16542398247861785479.a n = A122770 n

end A122770

/-!
# A122772: Numbers k, excluding powers of 2, such that a regular k-sided polygon can be constructed with a ruler and compass.

The programs for A122772, there is no canonical definition to state claims against.
-/

/-! ## A122772.P6707833820695344583

`A003401(comp[∑[n]]+1)`
-/

namespace A122772.P6707833820695344583
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A122772.P6707833820695344583

/-! ## A122772.P11365531450109333436

`eq[1, A049115(n+1)]+1`
-/

namespace A122772.P11365531450109333436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049115 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A122772.P11365531450109333436

/-! ## A122772.P13803541861456277814

`eq[1, A049115(A004277(n))]`
-/

namespace A122772.P13803541861456277814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049115 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A122772.P13803541861456277814

/-! ## A122772.P423969908070027798

`eq[1, A049115(A008574(n))]`
-/

namespace A122772.P423969908070027798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049115 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A122772.P423969908070027798

/-! ## A122772.P10049042116702146594

`eq[1, A049115(A028310(n))]`
-/

namespace A122772.P10049042116702146594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049115 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A122772.P10049042116702146594

/-! ## A122772.P7469305565685073917

`record[A052410(A003401(n+3))]`
-/

namespace A122772.P7469305565685073917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A003401 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122772.P7469305565685073917

/-! ## A122772.P14076007649463872108

`lt[A010060(n), char[A099884(n)]]`
-/

namespace A122772.P14076007649463872108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099884 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A122772.P14076007649463872108

/-! ## A122772.P15023358660509631365

`lt[A010060(n), char[A276618(n)]]`
-/

namespace A122772.P15023358660509631365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276618 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A122772.P15023358660509631365

/-! ## A122772.P11459375707646526642

`lt[A268726(n), char[A099884(n)]]`
-/

namespace A122772.P11459375707646526642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099884 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A122772.P11459375707646526642

/-! ## A122772.P8541017695235710340

`lt[A268726(n), char[A276618(n)]]`
-/

namespace A122772.P8541017695235710340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268726 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276618 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A122772.P8541017695235710340

/-!
# A122774: Triangle of bifactorial numbers, n B m = (2(n-m)-1)!! (2(n-1))!! / (2(n-m))!!, read by rows.

The programs for A122774, there is no canonical definition to state claims against.
-/

/-! ## A122774.P360693857364283319

`2*col(n)*T(n-1,k-1)+(2*row(n)-(2*col(n)+1))*T(n-1,k)` with `a(0)=1`
-/

namespace A122774.P360693857364283319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUpLeft a n + ((2 * SequenceMachineLib.triRow n : ℤ) - (2 * SequenceMachineLib.triCol n + 1 : ℤ)) * SequenceMachineLib.triUp a n

end

end A122774.P360693857364283319

/-! ## A122774.P3575737575012777863

`A059268(n)*A108032(n)`
-/

namespace A122774.P3575737575012777863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A108032 n

end

end A122774.P3575737575012777863

/-! ## A122774.P15816213416980636512

`A368235(n)/A007318(n)`
-/

namespace A122774.P15816213416980636512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A368235 n : ℚ) / (A007318 n : ℚ)

end

end A122774.P15816213416980636512

/-! ## A122774.P6482997308703908999

`lcm(A108032(n), A138773(n))`
-/

namespace A122774.P6482997308703908999
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A108032 n) (A138773 n)

end

end A122774.P6482997308703908999

/-! ## A122774.P16112126477056226998

`2^A002262(n)*A108032(n)`
-/

namespace A122774.P16112126477056226998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A108032 n : ℚ)

end

end A122774.P16112126477056226998

/-!
# A122776: Expansion of eta(q^3)eta(q^5)eta(q^6)eta(q^10) + eta(q)eta(q^2)eta(q^15)eta(q^30) in powers of q.

The programs for A122776, there is no canonical definition to state claims against.
-/

/-! ## A122776.P2130949693254197089

`A030218(n+1)+A286137(n+1)`
-/

namespace A122776.P2130949693254197089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030218 (n + 1) + A286137 (n + 1)

end

end A122776.P2130949693254197089

/-! ## A122776.P12156528619617363273

`-A030184(2*(n+1))`
-/

namespace A122776.P12156528619617363273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A030184 (2 * (n + 1))

end

end A122776.P12156528619617363273

/-! ## A122776.P4791055694501277146

`∑{d}[n+1, A030184(#)*A130706((n+1)/#-1)]`
-/

namespace A122776.P4791055694501277146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A030184 d * A130706 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A122776.P4791055694501277146

/-! ## A122776.P535168659680794936

`A030218(n+1)-A030218(3*(n+1))`
-/

namespace A122776.P535168659680794936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030218 (n + 1) - A030218 (3 * (n + 1))

end

end A122776.P535168659680794936

/-! ## A122776.P5286038743892679090

`A286137(n+1)-A286137(3*(n+1))`
-/

namespace A122776.P5286038743892679090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286137 (n + 1) - A286137 (3 * (n + 1))

end

end A122776.P5286038743892679090

/-! ## A122776.P3664627710920319320

`A030184(A317312(n+1))`
-/

namespace A122776.P3664627710920319320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030184 (A317312 (n + 1)).toNat

end

end A122776.P3664627710920319320

/-! ## A122776.P11401635147598517249

`A030184(6*(n+1))`
-/

namespace A122776.P11401635147598517249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030184 (6 * (n + 1))

end

end A122776.P11401635147598517249

/-!
# A122777: Coefficients of L-series for elliptic curve "30a1": y^2 + x * y + y = x^3 + x + 2.

The programs for A122777, there is no canonical definition to state claims against.
-/

/-! ## A122777.P13965178316088315720

`A122779(2*(n+1))`
-/

namespace A122777.P13965178316088315720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122779 (2 * (n + 1))

end

end A122777.P13965178316088315720

/-! ## A122777.P5933740774509454135

`A030218(n+1)-A286137(n+1)`
-/

namespace A122777.P5933740774509454135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030218 (n + 1) - A286137 (n + 1)

end

end A122777.P5933740774509454135

/-! ## A122777.P2990014766789692271

`A030218(n+1)+A030218(n+1)-A122776(n+1)`
-/

namespace A122777.P2990014766789692271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030218 (n + 1) + (A030218 (n + 1) - A122776 (n + 1))

end

end A122777.P2990014766789692271

/-! ## A122777.P10104372763488201369

`A122776(n+1)-(A286137(n+1)+A286137(n+1))`
-/

namespace A122777.P10104372763488201369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122776 (n + 1) - (A286137 (n + 1) + A286137 (n + 1))

end

end A122777.P10104372763488201369

/-! ## A122777.P1776119681865383986

`A286128(2*(n+1))-A286129(2*(n+1))`
-/

namespace A122777.P1776119681865383986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286128 (2 * (n + 1)) - A286129 (2 * (n + 1))

end

end A122777.P1776119681865383986

/-! ## A122777.P11911125778843440948

`A030218(n+1)+A030218(3*(n+1))`
-/

namespace A122777.P11911125778843440948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030218 (n + 1) + A030218 (3 * (n + 1))

end

end A122777.P11911125778843440948

/-! ## A122777.P10794052910732028794

`A286137(5*(n+1))-A286137(n+1)`
-/

namespace A122777.P10794052910732028794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286137 (5 * (n + 1)) - A286137 (n + 1)

end

end A122777.P10794052910732028794

/-!
# A122778: a(n) = Sum_{k=0..n} A(n,k)*n^k where A(n,k) are Eulerian numbers.

The programs for A122778, there is no canonical definition to state claims against.
-/

/-! ## A122778.P6370450768806585309

`A326323(∑[4*n])`
-/

namespace A122778.P6370450768806585309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326323 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122778.P6370450768806585309

/-! ## A122778.P13478943987885235916

`A332700(∑[4*n])`
-/

namespace A122778.P13478943987885235916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332700 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122778.P13478943987885235916

/-! ## A122778.P15448767691082296545

`A122020(A028310(n))/A028310(n)`
-/

namespace A122778.P15448767691082296545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122020 (A028310 n).toNat : ℚ) / (A028310 n : ℚ)

end

end A122778.P15448767691082296545

/-! ## A122778.P6271811715549261449

`A122020(A085158(n))/A085158(n)`
-/

namespace A122778.P6271811715549261449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122020 (A085158 n).toNat : ℚ) / (A085158 n : ℚ)

end

end A122778.P6271811715549261449

/-!
# A122780: Nonprimes k such that 3^k == 3 (mod k).

The programs for A122780, there is no canonical definition to state claims against.
-/

/-! ## A122780.P15147415291940965544

`∪[A002997(n+1), A153514(n+1)]`
-/

namespace A122780.P15147415291940965544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A122780.P15147415291940965544

/-!
# A122782: Nonprimes n such that 5^n==5 (mod n).

The programs for A122782, there is no canonical definition to state claims against.
-/

/-! ## A122782.P824716395197940777

`∪[A002997(n+1), A153515(n+1)]`
-/

namespace A122782.P824716395197940777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153515 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A122782.P824716395197940777

/-! ## A122782.P11946672036311342691

`filter[A123091(n+1), A005171(#)]`
-/

namespace A122782.P11946672036311342691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123091 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A122782.P11946672036311342691

/-! ## A122782.P9018886424653188957

`∩[A018252(n+1), A123091(n+1)]`
-/

namespace A122782.P9018886424653188957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123091 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122782.P9018886424653188957

/-! ## A122782.P11738324693858336153

`∩[A123091(n+1), A141468(n+1)]`
-/

namespace A122782.P11738324693858336153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122782.P11738324693858336153

/-! ## A122782.P15960515436802759100

`∩[A123091(n+1), A377880(n+1)]`
-/

namespace A122782.P15960515436802759100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377880 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122782.P15960515436802759100

/-!
# A122783: Nonprimes k > 0 such that 6^k==6 (mod k).

The programs for A122783, there is no canonical definition to state claims against.
-/

/-! ## A122783.P9469033791534581241

`record[A340679(record[A097621(n+1)²])]`
-/

namespace A122783.P9469033791534581241
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097621 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340679 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122783.P9469033791534581241

/-! ## A122783.P6431981481012317130

`record[gcd(A191278(2*(n+2)), A318256(n))]`
-/

namespace A122783.P6431981481012317130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A191278 (2 * (n + 2))) (A318256 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122783.P6431981481012317130

/-!
# A122785: Nonprimes m such that 8^m == 8 (mod m).

The programs for A122785, there is no canonical definition to state claims against.
-/

/-! ## A122785.P3956894046273184936

`A165412(lcm(A048098(n+1), A194838(n+1)))`
-/

namespace A122785.P3956894046273184936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165412 (Int.lcm (A048098 (n + 1)) (A194838 (n + 1)))

end

end A122785.P3956894046273184936

/-!
# A122786: Nonprimes n such that 9^n == 9 (mod n).

The programs for A122786, there is no canonical definition to state claims against.
-/

/-! ## A122786.P208666198499490837

`∩[A211772(n+1), A246088(n+1)]`
-/

namespace A122786.P208666198499490837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246088 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122786.P208666198499490837

/-! ## A122786.P287641098496704996

`∩[A211772(n+1), A246092(n+1)]`
-/

namespace A122786.P287641098496704996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122786.P287641098496704996

/-!
# A122787: a(n) is the smallest prime p such that the multiplicative order of 10 modulo p is 3^n.

The programs for A122787, there is no canonical definition to state claims against.
-/

/-! ## A122787.P5479673902160325844

`A007138(3^n)`
-/

namespace A122787.P5479673902160325844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007138 (3 ^ n)

end

end A122787.P5479673902160325844

/-!
# A122788: (1,3)-entry of the 3 X 3 matrix M^n, where M = {{0, -1, 1}, {1, 1, 0}, {0, 1, 1}}.

The programs for A122788, the canonical program `A122788.P6107605111448105120` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122788 has offset 0).

The definition of A122788 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122788.P12691864104332367389

`ogf((x-x^2)/(1-2x+2x^2-2x^3))`
-/

namespace A122788.P12691864104332367389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -2, 2, -2] n

end

end A122788.P12691864104332367389

namespace A122788

/-- `ogf((x-x^2)/(1-2x+2x^2-2x^3))` -/
def P12691864104332367389.Spec : Prop :=
  ∀ n, P12691864104332367389.a n = A122788 n

/-- Found by the tactic `generating_function`. -/
theorem P12691864104332367389.correct : P12691864104332367389.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122788, Nat.add_sub_cancel, A122788.P12691864104332367389.a, A122788.P6107605111448105120.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A122788

/-! ## A122788.P6107605111448105120

`2*a(n-1)-2*a(n-2)+2*a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122788

/-- `2*a(n-1)-2*a(n-2)+2*a(n-3)` -/
def P6107605111448105120.Spec : Prop :=
  ∀ n, P6107605111448105120.a n = A122788 n

theorem P6107605111448105120.correct : P6107605111448105120.Spec := by
  intro n
  simp only [A122788]

end A122788

/-! ## A122788.P6057147179238895364

`2*a(n-4)+a(n-1)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A122788.P6057147179238895364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 0] fun n a =>
  2 * a (n - 4) + a (n - 1)

end

end A122788.P6057147179238895364

namespace A122788

/-- `2*a(n-4)+a(n-1)` -/
def P6057147179238895364.Spec : Prop :=
  ∀ n, (P6057147179238895364.a n : ℤ) = A122788 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6057147179238895364.correct : P6057147179238895364.Spec := by
  sequence_tactic Tactics.keepers_merged [A122788] [A122788.P6057147179238895364.a, A122788.P6107605111448105120.a] []

end A122788

/-! ## A122788.P12752706727670853108

`a(n-1)+a(n-4)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A122788.P12752706727670853108
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 0] fun n a =>
  a (n - 1) + a (n - 4) + a (n - 4)

end

end A122788.P12752706727670853108

namespace A122788

/-- `a(n-1)+a(n-4)+a(n-4)` -/
def P12752706727670853108.Spec : Prop :=
  ∀ n, (P12752706727670853108.a n : ℤ) = A122788 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12752706727670853108.correct : P12752706727670853108.Spec := by
  sequence_tactic Tactics.keepers_merged [A122788] [A122788.P12752706727670853108.a, A122788.P6107605111448105120.a] []

end A122788

/-! ## A122788.P14340251372152307286

`2*(a(n-1)-(a(n-2)-a(n-3)))` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A122788.P14340251372152307286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  2 * (a (n - 1) - (a (n - 2) - a (n - 3)))

end

end A122788.P14340251372152307286

namespace A122788

/-- `2*(a(n-1)-(a(n-2)-a(n-3)))` -/
def P14340251372152307286.Spec : Prop :=
  ∀ n, P14340251372152307286.a n = A122788 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14340251372152307286.correct : P14340251372152307286.Spec := by
  intro n
  simp only [A122788, Nat.add_sub_cancel, A122788.P14340251372152307286.a, A122788.P6107605111448105120.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A122788

/-! ## A122788.P9617216433447012808

`Δ[A078003(n+2)/2]`
-/

namespace A122788.P9617216433447012808
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078003 (n + 2) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122788.P9617216433447012808

namespace A122788

/-- `Δ[A078003(n+2)/2]` -/
def P9617216433447012808.Spec : Prop :=
  ∀ n, P9617216433447012808.a n = (A122788 n : ℚ)

end A122788

/-! ## A122788.P8947510611940369094

`(∑[A078003(n)]-A078003(n+1))/2`
-/

namespace A122788.P8947510611940369094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078003 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - A078003 (n + 1) : ℤ) : ℚ) / 2

end

end A122788.P8947510611940369094

namespace A122788

/-- `(∑[A078003(n)]-A078003(n+1))/2` -/
def P8947510611940369094.Spec : Prop :=
  ∀ n, P8947510611940369094.a n = (A122788 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8947510611940369094.correct : P8947510611940369094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122788] [A122788.P8947510611940369094.f1, A122788.P8947510611940369094.a, A122788.P6107605111448105120.a] [A078003, A078003.P1927851915364966778.a]

end A122788

/-! ## A122788.P1565538895324778776

`A077943(n+1)/2-A078003(n+1)`
-/

namespace A122788.P1565538895324778776
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077943 (n + 1) : ℚ) / 2 - (A078003 (n + 1) : ℚ)

end

end A122788.P1565538895324778776

namespace A122788

/-- `A077943(n+1)/2-A078003(n+1)` -/
def P1565538895324778776.Spec : Prop :=
  ∀ n, P1565538895324778776.a n = (A122788 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1565538895324778776.correct : P1565538895324778776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122788] [A122788.P1565538895324778776.a, A122788.P6107605111448105120.a] [A077943, A077943.P10892086496653283819.a, A078003, A078003.P1927851915364966778.a]

end A122788

/-! ## A122788.P13091066316821281012

`A104767(n+1)+A078003(n)-A077943(n+1)`
-/

namespace A122788.P13091066316821281012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104767 (n + 1) + (A078003 n - A077943 (n + 1))

end

end A122788.P13091066316821281012

namespace A122788

/-- `A104767(n+1)+A078003(n)-A077943(n+1)` -/
def P13091066316821281012.Spec : Prop :=
  ∀ n, P13091066316821281012.a n = A122788 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13091066316821281012.correct : P13091066316821281012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122788] [A122788.P13091066316821281012.a, A122788.P6107605111448105120.a] [A077943, A077943.P10892086496653283819.a, A078003, A078003.P1927851915364966778.a, A104767, A104767.P3105381102247423062.a]

end A122788

/-! ## A122788.P10075100669704215338

`Δ[Δ[A077943(n+1)/2]]`
-/

namespace A122788.P10075100669704215338
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077943 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122788.P10075100669704215338

namespace A122788

/-- `Δ[Δ[A077943(n+1)/2]]` -/
def P10075100669704215338.Spec : Prop :=
  ∀ n, P10075100669704215338.a n = (A122788 n : ℚ)

end A122788

/-! ## A122788.P15647938435007340777

`Δ[A077858(n)/2-A077943(n)]`
-/

namespace A122788.P15647938435007340777
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A077858 n : ℚ) / 2 - (A077943 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122788.P15647938435007340777

namespace A122788

/-- `Δ[A077858(n)/2-A077943(n)]` -/
def P15647938435007340777.Spec : Prop :=
  ∀ n, P15647938435007340777.a n = (A122788 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15647938435007340777.correct : P15647938435007340777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122788] [A122788.P15647938435007340777.f1, A122788.P15647938435007340777.a, A122788.P6107605111448105120.a] [A077858, A077858.P2227526579522795421.a, A077943, A077943.P10892086496653283819.a]

end A122788

/-!
# A122789: The (1,4)-entry in the matrix M^n, where M is the 4 X 4 matrix {{0, -1, -1, 1}, {1, -1, 0, 0}, {0, 1, 1, 0}, {0, 0, 1, 1 }}.

The programs for A122789, the canonical program `A122789.P13175499221104242808` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122789 has offset 0).

The definition of A122789 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122789.P18215214922307060108

`ogf((x-x^3)/(1-x-x^4))`
-/

namespace A122789.P18215214922307060108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1] [1, -1, 0, 0, -1] n

end

end A122789.P18215214922307060108

namespace A122789

/-- `ogf((x-x^3)/(1-x-x^4))` -/
def P18215214922307060108.Spec : Prop :=
  ∀ n, P18215214922307060108.a n = A122789 n

/-- Found by the tactic `generating_function`. -/
theorem P18215214922307060108.correct : P18215214922307060108.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122789, Nat.add_sub_cancel, A122789.P18215214922307060108.a, A122789.P13175499221104242808.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122789

/-! ## A122789.P13175499221104242808

`a(n-1)+a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122789

/-- `a(n-1)+a(n-4)` -/
def P13175499221104242808.Spec : Prop :=
  ∀ n, (P13175499221104242808.a n : ℤ) = A122789 n

theorem P13175499221104242808.correct : P13175499221104242808.Spec := by
  intro n
  simp only [A122789]

end A122789

/-! ## A122789.P18323807795697519148

`A003269(n)-A017898(n+1)`
-/

namespace A122789.P18323807795697519148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 n - A017898 (n + 1)

end

end A122789.P18323807795697519148

namespace A122789

/-- `A003269(n)-A017898(n+1)` -/
def P18323807795697519148.Spec : Prop :=
  ∀ n, P18323807795697519148.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18323807795697519148.correct : P18323807795697519148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P18323807795697519148.a, A122789.P13175499221104242808.a] [A003269, A003269.P4495864576817426483.a, A017898, A017898.P10310695555956368774.a]

end A122789

/-! ## A122789.P9529713391159116951

`A017898(n+3)-A017898(n+1)`
-/

namespace A122789.P9529713391159116951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (n + 3) - A017898 (n + 1)

end

end A122789.P9529713391159116951

namespace A122789

/-- `A017898(n+3)-A017898(n+1)` -/
def P9529713391159116951.Spec : Prop :=
  ∀ n, P9529713391159116951.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9529713391159116951.correct : P9529713391159116951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P9529713391159116951.a, A122789.P13175499221104242808.a] [A017898, A017898.P10310695555956368774.a]

end A122789

/-! ## A122789.P11680992783621159872

`A003269(n)-A003269(A233583(n+1)-2)`
-/

namespace A122789.P11680992783621159872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 n - A003269 (A233583 (n + 1) - 2).toNat

end

end A122789.P11680992783621159872

namespace A122789

/-- `A003269(n)-A003269(A233583(n+1)-2)` -/
def P11680992783621159872.Spec : Prop :=
  ∀ n, P11680992783621159872.a n = A122789 n

end A122789

/-! ## A122789.P15583754126485981222

`A003269(n)+A003269(n)-A103632(n+1)`
-/

namespace A122789.P15583754126485981222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 n + (A003269 n - A103632 (n + 1))

end

end A122789.P15583754126485981222

namespace A122789

/-- `A003269(n)+A003269(n)-A103632(n+1)` -/
def P15583754126485981222.Spec : Prop :=
  ∀ n, P15583754126485981222.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15583754126485981222.correct : P15583754126485981222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P15583754126485981222.a, A122789.P13175499221104242808.a] [A003269, A003269.P4495864576817426483.a, A103632, A103632.P3168371361197844340.a]

end A122789

/-! ## A122789.P10392084492071574604

`A003269(n)-Δ[A003269(n+1)]`
-/

namespace A122789.P10392084492071574604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 n - (f1 (n + 1) - f1 n)

end

end A122789.P10392084492071574604

namespace A122789

/-- `A003269(n)-Δ[A003269(n+1)]` -/
def P10392084492071574604.Spec : Prop :=
  ∀ n, P10392084492071574604.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10392084492071574604.correct : P10392084492071574604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P10392084492071574604.f1, A122789.P10392084492071574604.a, A122789.P13175499221104242808.a] [A003269, A003269.P4495864576817426483.a]

end A122789

/-! ## A122789.P9716760424895732535

`Δ[A017898(n+1)+A017898(n+2)]`
-/

namespace A122789.P9716760424895732535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (n + 1) + A017898 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122789.P9716760424895732535

namespace A122789

/-- `Δ[A017898(n+1)+A017898(n+2)]` -/
def P9716760424895732535.Spec : Prop :=
  ∀ n, P9716760424895732535.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9716760424895732535.correct : P9716760424895732535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P9716760424895732535.f1, A122789.P9716760424895732535.a, A122789.P13175499221104242808.a] [A017898, A017898.P10310695555956368774.a]

end A122789

/-! ## A122789.P113346593709634334

`Δ[A078467(n)-A003269(n)]`
-/

namespace A122789.P113346593709634334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078467 n - A003269 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122789.P113346593709634334

namespace A122789

/-- `Δ[A078467(n)-A003269(n)]` -/
def P113346593709634334.Spec : Prop :=
  ∀ n, P113346593709634334.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P113346593709634334.correct : P113346593709634334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P113346593709634334.f1, A122789.P113346593709634334.a, A122789.P13175499221104242808.a] [A003269, A003269.P4495864576817426483.a, A078467, A078467.P469941307673899794.a]

end A122789

/-! ## A122789.P17332599210046623785

`A078467(n+1)-A003269(n+3)`
-/

namespace A122789.P17332599210046623785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078467 (n + 1) - A003269 (n + 3)

end

end A122789.P17332599210046623785

namespace A122789

/-- `A078467(n+1)-A003269(n+3)` -/
def P17332599210046623785.Spec : Prop :=
  ∀ n, P17332599210046623785.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17332599210046623785.correct : P17332599210046623785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P17332599210046623785.a, A122789.P13175499221104242808.a] [A003269, A003269.P4495864576817426483.a, A078467, A078467.P469941307673899794.a]

end A122789

/-! ## A122789.P11104581908593468103

`A078467(n+1)-(A103632(n+1)+A103632(n))`
-/

namespace A122789.P11104581908593468103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078467 (n + 1) - (A103632 (n + 1) + A103632 n)

end

end A122789.P11104581908593468103

namespace A122789

/-- `A078467(n+1)-(A103632(n+1)+A103632(n))` -/
def P11104581908593468103.Spec : Prop :=
  ∀ n, P11104581908593468103.a n = A122789 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11104581908593468103.correct : P11104581908593468103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122789] [A122789.P11104581908593468103.a, A122789.P13175499221104242808.a] [A078467, A078467.P469941307673899794.a, A103632, A103632.P3168371361197844340.a]

end A122789

/-! ## A122789.P3536155613381977103

`A003269(n)+A098578(n)-A168639(n)`
-/

namespace A122789.P3536155613381977103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 n + (A098578 n - A168639 n)

end

end A122789.P3536155613381977103

namespace A122789

/-- `A003269(n)+A098578(n)-A168639(n)` -/
def P3536155613381977103.Spec : Prop :=
  ∀ n, P3536155613381977103.a n = A122789 n

end A122789

/-! ## A122789.P18008478332909007860

`A003269(n)-Δ[Δ[A098578(n)]]`
-/

namespace A122789.P18008478332909007860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098578 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 n - (f1 (n + 1) - f1 n)

end

end A122789.P18008478332909007860

namespace A122789

/-- `A003269(n)-Δ[Δ[A098578(n)]]` -/
def P18008478332909007860.Spec : Prop :=
  ∀ n, P18008478332909007860.a n = A122789 n

end A122789

/-!
# A122792: Expansion of eta(q^2)^2/(eta(q)eta(q^3)) in powers of q.

The programs for A122792, there is no canonical definition to state claims against.
-/

/-! ## A122792.P17865728656801168299

`abs(A139136(n))`
-/

namespace A122792.P17865728656801168299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A139136 n|

end

end A122792.P17865728656801168299

/-! ## A122792.P4026084980144803791

`A033999(n)*A139136(n)`
-/

namespace A122792.P4026084980144803791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A139136 n

end

end A122792.P4026084980144803791

/-! ## A122792.P8726252023864720800

`A139137(n)/A057079(n)`
-/

namespace A122792.P8726252023864720800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139137 n : ℚ) / (A057079 n : ℚ)

end

end A122792.P8726252023864720800

/-! ## A122792.P15245696721423157193

`A139137(n)/A132954(n)`
-/

namespace A122792.P15245696721423157193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139137 n : ℚ) / (A132954 n : ℚ)

end

end A122792.P15245696721423157193

/-! ## A122792.P5099771758638928460

`A252706(n)/A131713(n)`
-/

namespace A122792.P5099771758638928460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252706 n : ℚ) / (A131713 n : ℚ)

end

end A122792.P5099771758638928460

/-! ## A122792.P5445032484021270371

`gcd(A000038(n), A139136(n))`
-/

namespace A122792.P5445032484021270371
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A139136 n)

end

end A122792.P5445032484021270371

/-! ## A122792.P12802870368254438153

`lcm(A010892(n), A139136(n))`
-/

namespace A122792.P12802870368254438153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010892 n) (A139136 n)

end

end A122792.P12802870368254438153

/-! ## A122792.P4172441160493897834

`A252706(n)/(2-A057079(n)²)`
-/

namespace A122792.P4172441160493897834
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252706 n : ℚ) / (2 - A057079 n ^ 2 : ℚ)

end

end A122792.P4172441160493897834

/-! ## A122792.P558009200681403972

`A252706(n)/(2-A132954(n)²)`
-/

namespace A122792.P558009200681403972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252706 n : ℚ) / (2 - A132954 n ^ 2 : ℚ)

end

end A122792.P558009200681403972

/-! ## A122792.P14653904782417824883

`gcd(A139137(n)+A139136(n), A139137(n))`
-/

namespace A122792.P14653904782417824883
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A139137 n + A139136 n) (A139137 n)

end

end A122792.P14653904782417824883

/-! ## A122792.P11303525897017740729

`A057079(n+2)*A139136(n)`
-/

namespace A122792.P11303525897017740729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057079 (n + 2) * A139136 n

end

end A122792.P11303525897017740729

/-! ## A122792.P2657962224726964238

`A097197(n)/A139135(n)*A139136(n)`
-/

namespace A122792.P2657962224726964238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097197 n : ℚ) / (A139135 n : ℚ) * (A139136 n : ℚ)

end

end A122792.P2657962224726964238

/-! ## A122792.P16663817544861205333

`A139136(n)*A293306(n)/A385520(n)`
-/

namespace A122792.P16663817544861205333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139136 n * A293306 n : ℚ) / (A385520 n : ℚ)

end

end A122792.P16663817544861205333

/-! ## A122792.P11477082594535965095

`A139136(n)/A320098(n)*A320968(n)`
-/

namespace A122792.P11477082594535965095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139136 n : ℚ) / (A320098 n : ℚ) * (A320968 n : ℚ)

end

end A122792.P11477082594535965095

/-! ## A122792.P12474508879598084751

`A252706(n)/A057079(4*n)`
-/

namespace A122792.P12474508879598084751
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A252706 n : ℚ) / (A057079 (4 * n) : ℚ)

end

end A122792.P12474508879598084751

/-!
# A122793: Connell sum sequence (partial sums of the Connell sequence).

The programs for A122793, the canonical program `A122793.P1326162538501970736` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122793 has offset 1).

The definition of A122793 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122793.P15240811703570334146

`∑[∑[gcd(2, T(n-1,k))]]` with `a(0)=1`
-/

namespace A122793.P15240811703570334146
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  Nat.gcd 2 (SequenceMachineLib.triUp f2 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122793.P15240811703570334146

namespace A122793

/-- `∑[∑[gcd(2, T(n-1,k))]]` -/
def P15240811703570334146.Spec : Prop :=
  ∀ n, (P15240811703570334146.a n : ℤ) = A122793 (n + 1)

end A122793

/-! ## A122793.P13775673986069850929

`∑[∑[2-char[∑[n]]]]`
-/

namespace A122793.P13775673986069850929
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122793.P13775673986069850929

namespace A122793

/-- `∑[∑[2-char[∑[n]]]]` -/
def P13775673986069850929.Spec : Prop :=
  ∀ n, P13775673986069850929.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P472053116516572247

`(1+n)²-∑[row(n)]`
-/

namespace A122793.P472053116516572247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A122793.P472053116516572247

namespace A122793

/-- `(1+n)²-∑[row(n)]` -/
def P472053116516572247.Spec : Prop :=
  ∀ n, P472053116516572247.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P380719075684841787

`abs(∑[Δ[n²]-row(n)])`
-/

namespace A122793.P380719075684841787
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - (SequenceMachineLib.triRow n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A122793.P380719075684841787

namespace A122793

/-- `abs(∑[Δ[n²]-row(n)])` -/
def P380719075684841787.Spec : Prop :=
  ∀ n, P380719075684841787.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P1670614025482876951

`-∑[row(n)-Δ[n²]]`
-/

namespace A122793.P1670614025482876951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122793.P1670614025482876951

namespace A122793

/-- `-∑[row(n)-Δ[n²]]` -/
def P1670614025482876951.Spec : Prop :=
  ∀ n, P1670614025482876951.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P5792443595911562044

`∑[fp[comp[∑[n+1]]]]+∑[n]`
-/

namespace A122793.P5792443595911562044
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f5 j

end

end A122793.P5792443595911562044

namespace A122793

/-- `∑[fp[comp[∑[n+1]]]]+∑[n]` -/
def P5792443595911562044.Spec : Prop :=
  ∀ n, (P5792443595911562044.a n : ℤ) = A122793 (n + 1)

end A122793

/-! ## A122793.P13018024449172364015

`∑[2*n]-∑[row(n)-1]`
-/

namespace A122793.P13018024449172364015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A122793.P13018024449172364015

namespace A122793

/-- `∑[2*n]-∑[row(n)-1]` -/
def P13018024449172364015.Spec : Prop :=
  ∀ n, P13018024449172364015.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P17871870409879302227

`abs(∑[row(n)-(n+1)-n])`
-/

namespace A122793.P17871870409879302227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) - (n + 1 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A122793.P17871870409879302227

namespace A122793

/-- `abs(∑[row(n)-(n+1)-n])` -/
def P17871870409879302227.Spec : Prop :=
  ∀ n, P17871870409879302227.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P15122769350460092636

`(n+1)²-∑[fp[∑[n+1]]]`
-/

namespace A122793.P15122769350460092636
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A122793.P15122769350460092636

namespace A122793

/-- `(n+1)²-∑[fp[∑[n+1]]]` -/
def P15122769350460092636.Spec : Prop :=
  ∀ n, P15122769350460092636.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P13209961440651457935

`∑[3*(n+1)]-∑[comp[C(n, 2)]]`
-/

namespace A122793.P13209961440651457935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A122793.P13209961440651457935

namespace A122793

/-- `∑[3*(n+1)]-∑[comp[C(n, 2)]]` -/
def P13209961440651457935.Spec : Prop :=
  ∀ n, P13209961440651457935.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P10063201581501607135

`∑[comp[comp[C(n, 2)]+n]]+n+1`
-/

namespace A122793.P10063201581501607135
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1)

end

end A122793.P10063201581501607135

namespace A122793

/-- `∑[comp[comp[C(n, 2)]+n]]+n+1` -/
def P10063201581501607135.Spec : Prop :=
  ∀ n, (P10063201581501607135.a n : ℤ) = A122793 (n + 1)

end A122793

/-! ## A122793.P11293390314159539382

`(n+1)²-∑[comp[∑[n]]%(n+2)]`
-/

namespace A122793.P11293390314159539382
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n % (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A122793.P11293390314159539382

namespace A122793

/-- `(n+1)²-∑[comp[∑[n]]%(n+2)]` -/
def P11293390314159539382.Spec : Prop :=
  ∀ n, P11293390314159539382.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P18399958089630759591

`∑[4*n+3]%∑[comp[∑[n]]+n]`
-/

namespace A122793.P18399958089630759591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 3

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A122793.P18399958089630759591

namespace A122793

/-- `∑[4*n+3]%∑[comp[∑[n]]+n]` -/
def P18399958089630759591.Spec : Prop :=
  ∀ n, (P18399958089630759591.a n : ℤ) = A122793 (n + 1)

end A122793

/-! ## A122793.P1755225150573770081

`a(n-1)+comp[comp[∑[n]]+n]+1` with `a(0)=1`
-/

namespace A122793.P1755225150573770081
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A122793.P1755225150573770081

namespace A122793

/-- `a(n-1)+comp[comp[∑[n]]+n]+1` -/
def P1755225150573770081.Spec : Prop :=
  ∀ n, (P1755225150573770081.a n : ℤ) = A122793 (n + 1)

end A122793

/-! ## A122793.P8949075100596544671

`∑[2*n+1-fp[∑[n]]]+n+1`
-/

namespace A122793.P8949075100596544671
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - (SequenceMachineLib.nth (fun j => n < f2 j) 0 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1 : ℤ)

end

end A122793.P8949075100596544671

namespace A122793

/-- `∑[2*n+1-fp[∑[n]]]+n+1` -/
def P8949075100596544671.Spec : Prop :=
  ∀ n, P8949075100596544671.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P714684631642852094

`lcm(n+1, n+2)-∑[round(sqrt(2*(n+1)))]`
-/

namespace A122793.P714684631642852094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) (n + 2) : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122793.P714684631642852094

namespace A122793

/-- `lcm(n+1, n+2)-∑[round(sqrt(2*(n+1)))]` -/
def P714684631642852094.Spec : Prop :=
  ∀ n, P714684631642852094.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P1326162538501970736

`(n+1)²-∑[A003056(n)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122793

/-- `(n+1)²-∑[A003056(n)]` -/
def P1326162538501970736.Spec : Prop :=
  ∀ n, P1326162538501970736.a n = A122793 (n + 1)

theorem P1326162538501970736.correct : P1326162538501970736.Spec := by
  intro n
  simp only [A122793, Nat.add_sub_cancel]

end A122793

/-! ## A122793.P6794088426183637314

`(n+1)²-A006463(n+1)`
-/

namespace A122793.P6794088426183637314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A006463 (n + 1)

end

end A122793.P6794088426183637314

namespace A122793

/-- `(n+1)²-A006463(n+1)` -/
def P6794088426183637314.Spec : Prop :=
  ∀ n, P6794088426183637314.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P12900593938767190674

`A001614(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A122793.P12900593938767190674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001614 (n + 1) + a (n - 1)

end

end A122793.P12900593938767190674

namespace A122793

/-- `A001614(n+1)+a(n-1)` -/
def P12900593938767190674.Spec : Prop :=
  ∀ n, P12900593938767190674.a n = A122793 (n + 1)

end A122793

/-! ## A122793.P10158542377759848537

`(n+1)*(n+2)-∑[A002024(n+1)]`
-/

namespace A122793.P10158542377759848537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122793.P10158542377759848537

namespace A122793

/-- `(n+1)*(n+2)-∑[A002024(n+1)]` -/
def P10158542377759848537.Spec : Prop :=
  ∀ n, P10158542377759848537.a n = A122793 (n + 1)

end A122793

/-!
# A122794: Connell (3,2)-sum sequence (partial sums of the (3,2)-Connell sequence).

The programs for A122794, the canonical program `A122794.P6646855538255076634` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122794 has offset 1).

The definition of A122794 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122794.P10855250903651370908

`∑[∑[3-2*char[n²]]]`
-/

namespace A122794.P10855250903651370908
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((2 * (if ∃ j, f3 j = n then 1 else 0) : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122794.P10855250903651370908

namespace A122794

/-- `∑[∑[3-2*char[n²]]]` -/
def P10855250903651370908.Spec : Prop :=
  ∀ n, P10855250903651370908.a n = A122794 (n + 1)

end A122794

/-! ## A122794.P6646855538255076634

`∑[2*(n-floor(sqrt(n)))]+C(n+2, 2)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122794

/-- `∑[2*(n-floor(sqrt(n)))]+C(n+2, 2)` -/
def P6646855538255076634.Spec : Prop :=
  ∀ n, P6646855538255076634.a n = A122794 (n + 1)

theorem P6646855538255076634.correct : P6646855538255076634.Spec := by
  intro n
  simp only [A122794, Nat.add_sub_cancel]

end A122794

/-! ## A122794.P11582744079967798669

`a(n-1)+2*(n-floor(sqrt(n)))+n+1` with `a(0)=1`
-/

namespace A122794.P11582744079967798669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (2 * ((n : ℤ) - (Nat.sqrt n : ℤ)) + (n + 1 : ℤ))

end

end A122794.P11582744079967798669

namespace A122794

/-- `a(n-1)+2*(n-floor(sqrt(n)))+n+1` -/
def P11582744079967798669.Spec : Prop :=
  ∀ n, P11582744079967798669.a n = A122794 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11582744079967798669.correct : P11582744079967798669.Spec := by
  sequence_tactic Tactics.keepers_merged [A122794] [A122794.P11582744079967798669.a, A122794.P6646855538255076634.f1, A122794.P6646855538255076634.a] []

end A122794

/-! ## A122794.P6944634149204812012

`∑[A122800(n+1)]+∑[n]`
-/

namespace A122794.P6944634149204812012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122800 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A122794.P6944634149204812012

namespace A122794

/-- `∑[A122800(n+1)]+∑[n]` -/
def P6944634149204812012.Spec : Prop :=
  ∀ n, P6944634149204812012.a n = A122794 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6944634149204812012.correct : P6944634149204812012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122794] [A122794.P6944634149204812012.f1, A122794.P6944634149204812012.f2, A122794.P6944634149204812012.a, A122794.P6646855538255076634.f1, A122794.P6646855538255076634.a] [A122800, A122800.P16993477240022882628.a, A045928, A045928.P6418909097058057068.a, A028391, A028391.P17198271841435315725.a]

end A122794

/-! ## A122794.P2050793541080735549

`∑[∑[3-A000122(n)]]-(n+1)`
-/

namespace A122794.P2050793541080735549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A000122 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A122794.P2050793541080735549

namespace A122794

/-- `∑[∑[3-A000122(n)]]-(n+1)` -/
def P2050793541080735549.Spec : Prop :=
  ∀ n, P2050793541080735549.a n = A122794 (n + 1)

end A122794

/-! ## A122794.P3908881717867554787

`∑[3*n+2]-∑[A001650(n+1)]`
-/

namespace A122794.P3908881717867554787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A122794.P3908881717867554787

namespace A122794

/-- `∑[3*n+2]-∑[A001650(n+1)]` -/
def P3908881717867554787.Spec : Prop :=
  ∀ n, P3908881717867554787.a n = A122794 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3908881717867554787.correct : P3908881717867554787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122794] [A122794.P3908881717867554787.f1, A122794.P3908881717867554787.f2, A122794.P3908881717867554787.a, A122794.P6646855538255076634.f1, A122794.P6646855538255076634.a] [A001650, A001650.P4146515097473183330.a]

end A122794

/-! ## A122794.P17323688460059487903

`A000217(n+1)+∑[2*(n-floor(sqrt(n)))]`
-/

namespace A122794.P17323688460059487903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - (Nat.sqrt n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122794.P17323688460059487903

namespace A122794

/-- `A000217(n+1)+∑[2*(n-floor(sqrt(n)))]` -/
def P17323688460059487903.Spec : Prop :=
  ∀ n, P17323688460059487903.a n = A122794 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17323688460059487903.correct : P17323688460059487903.Spec := by
  intro n
  simp only [A122794, Nat.add_sub_cancel, A122794.P17323688460059487903.f1, A122794.P17323688460059487903.a, A122794.P6646855538255076634.f1, A122794.P6646855538255076634.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A122794

/-! ## A122794.P1131567702464920280

`3*C(n+2, 2)-A005843(∑[A003059(n+1)])`
-/

namespace A122794.P1131567702464920280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * Nat.choose (n + 2) 2 : ℤ) - A005843 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A122794.P1131567702464920280

namespace A122794

/-- `3*C(n+2, 2)-A005843(∑[A003059(n+1)])` -/
def P1131567702464920280.Spec : Prop :=
  ∀ n, P1131567702464920280.a n = A122794 (n + 1)

end A122794

/-!
# A122795: Connell (5,3)-sum sequence (partial sums of the (5,3)-Connell sequence).

The programs for A122795, the canonical program `A122795.P11848453315705366643` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122795 has offset 1).

The definition of A122795 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122795.P11848453315705366643

`∑[A045929(1+n)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122795

/-- `∑[A045929(1+n)]` -/
def P11848453315705366643.Spec : Prop :=
  ∀ n, P11848453315705366643.a n = A122795 (n + 1)

theorem P11848453315705366643.correct : P11848453315705366643.Spec := by
  intro n
  simp only [A122795, Nat.add_sub_cancel]

end A122795

/-! ## A122795.P8344495520692239439

`∑[A122798(1+n)+n]`
-/

namespace A122795.P8344495520692239439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122798 (1 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P8344495520692239439

namespace A122795

/-- `∑[A122798(1+n)+n]` -/
def P8344495520692239439.Spec : Prop :=
  ∀ n, P8344495520692239439.a n = A122795 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8344495520692239439.correct : P8344495520692239439.Spec := by
  sequence_tactic Tactics.window7_closers_references [A122795] [A122795.P8344495520692239439.f1, A122795.P8344495520692239439.a, A122795.P11848453315705366643.f1, A122795.P11848453315705366643.a] [A045929, A045929.P3688533980739290269.a, A122798, A122798.P2287833048270803522.a]

end A122795

/-! ## A122795.P4148801979398400676

`∑[4*A180446(n)+n+1]`
-/

namespace A122795.P4148801979398400676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A180446 n + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P4148801979398400676

namespace A122795

/-- `∑[4*A180446(n)+n+1]` -/
def P4148801979398400676.Spec : Prop :=
  ∀ n, P4148801979398400676.a n = A122795 (n + 1)

end A122795

/-! ## A122795.P10833812169452615959

`∑[∑[5^(1-char[A000326(n)])]]`
-/

namespace A122795.P10833812169452615959
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 n

open Classical in
def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) ^ (1 - ((if ∃ j, f3 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P10833812169452615959

namespace A122795

/-- `∑[∑[5^(1-char[A000326(n)])]]` -/
def P10833812169452615959.Spec : Prop :=
  ∀ n, P10833812169452615959.a n = (A122795 (n + 1) : ℚ)

end A122795

/-! ## A122795.P4799903790261128625

`A045929(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A122795.P4799903790261128625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A045929 (n + 1) + a (n - 1)

end

end A122795.P4799903790261128625

namespace A122795

/-- `A045929(n+1)+a(n-1)` -/
def P4799903790261128625.Spec : Prop :=
  ∀ n, P4799903790261128625.a n = A122795 (n + 1)

end A122795

/-! ## A122795.P1909742865667703246

`∑[4*(n-A180447(n))+n+1]`
-/

namespace A122795.P1909742865667703246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) - A180447 n) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P1909742865667703246

namespace A122795

/-- `∑[4*(n-A180447(n))+n+1]` -/
def P1909742865667703246.Spec : Prop :=
  ∀ n, P1909742865667703246.a n = A122795 (n + 1)

end A122795

/-! ## A122795.P9564888237909771977

`∑[record[A045929(A331300(n))]]`
-/

namespace A122795.P9564888237909771977
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045929 (A331300 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P9564888237909771977

namespace A122795

/-- `∑[record[A045929(A331300(n))]]` -/
def P9564888237909771977.Spec : Prop :=
  ∀ n, P9564888237909771977.a n = A122795 (n + 1)

end A122795

/-! ## A122795.P12739754357408722723

`∑[A016813(A180446(n))+n]`
-/

namespace A122795.P12739754357408722723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 (A180446 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P12739754357408722723

namespace A122795

/-- `∑[A016813(A180446(n))+n]` -/
def P12739754357408722723.Spec : Prop :=
  ∀ n, P12739754357408722723.a n = A122795 (n + 1)

end A122795

/-! ## A122795.P6724036339306299841

`∑[record[A045929(A133310(n))]]`
-/

namespace A122795.P6724036339306299841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045929 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P6724036339306299841

namespace A122795

/-- `∑[record[A045929(A133310(n))]]` -/
def P6724036339306299841.Spec : Prop :=
  ∀ n, P6724036339306299841.a n = A122795 (n + 1)

end A122795

/-! ## A122795.P9256750101234420466

`∑[A005408(2*A180446(n))+n]`
-/

namespace A122795.P9256750101234420466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (2 * A180446 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122795.P9256750101234420466

namespace A122795

/-- `∑[A005408(2*A180446(n))+n]` -/
def P9256750101234420466.Spec : Prop :=
  ∀ n, P9256750101234420466.a n = A122795 (n + 1)

end A122795

/-!
# A122796: Connell (3,5)-sum sequence (partial sums of the (3,5)-Connell sequence).

The programs for A122796, the canonical program `A122796.P13412129064548751783` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122796 has offset 1).

The definition of A122796 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122796.P13412129064548751783

`∑[A045930(1+n)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122796

/-- `∑[A045930(1+n)]` -/
def P13412129064548751783.Spec : Prop :=
  ∀ n, P13412129064548751783.a n = A122796 (n + 1)

theorem P13412129064548751783.correct : P13412129064548751783.Spec := by
  intro n
  simp only [A122796, Nat.add_sub_cancel]

end A122796

/-! ## A122796.P7836875836103153953

`∑[A122799(1+n)+n]`
-/

namespace A122796.P7836875836103153953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122799 (1 + n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122796.P7836875836103153953

namespace A122796

/-- `∑[A122799(1+n)+n]` -/
def P7836875836103153953.Spec : Prop :=
  ∀ n, P7836875836103153953.a n = A122796 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7836875836103153953.correct : P7836875836103153953.Spec := by
  sequence_tactic Tactics.window7_closers_references [A122796] [A122796.P7836875836103153953.f1, A122796.P7836875836103153953.a, A122796.P13412129064548751783.f1, A122796.P13412129064548751783.a] [A045930, A045930.P14124475909701730393.a, A122799, A122799.P10680246314926975861.a]

end A122796

/-! ## A122796.P991275504905177881

`A045930(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A122796.P991275504905177881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A045930 (n + 1) + a (n - 1)

end

end A122796.P991275504905177881

namespace A122796

/-- `A045930(n+1)+a(n-1)` -/
def P991275504905177881.Spec : Prop :=
  ∀ n, P991275504905177881.a n = A122796 (n + 1)

end A122796

/-! ## A122796.P17357672927793947250

`a(n-1)+A122799(n+1)+n` with `a(0)=1`
-/

namespace A122796.P17357672927793947250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A122799 (n + 1) + (n : ℤ))

end

end A122796.P17357672927793947250

namespace A122796

/-- `a(n-1)+A122799(n+1)+n` -/
def P17357672927793947250.Spec : Prop :=
  ∀ n, P17357672927793947250.a n = A122796 (n + 1)

end A122796

/-! ## A122796.P8772941538297204791

`∑[record[A045930(A291766(n))]]`
-/

namespace A122796.P8772941538297204791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045930 (A291766 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122796.P8772941538297204791

namespace A122796

/-- `∑[record[A045930(A291766(n))]]` -/
def P8772941538297204791.Spec : Prop :=
  ∀ n, P8772941538297204791.a n = A122796 (n + 1)

end A122796

/-! ## A122796.P8118963858357006831

`∑[A016885(n)-2*A183296(n+1)]`
-/

namespace A122796.P8118963858357006831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 n - 2 * A183296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122796.P8118963858357006831

namespace A122796

/-- `∑[A016885(n)-2*A183296(n+1)]` -/
def P8118963858357006831.Spec : Prop :=
  ∀ n, P8118963858357006831.a n = A122796 (n + 1)

end A122796

/-! ## A122796.P6020850363332776832

`∑[A016885(n)-A005843(A183296(n+1))]`
-/

namespace A122796.P6020850363332776832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 n - A005843 (A183296 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122796.P6020850363332776832

namespace A122796

/-- `∑[A016885(n)-A005843(A183296(n+1))]` -/
def P6020850363332776832.Spec : Prop :=
  ∀ n, P6020850363332776832.a n = A122796 (n + 1)

end A122796

/-! ## A122796.P4054777362436623623

`∑[A131507(∑[1-A038569(n)+n])+n]`
-/

namespace A122796.P4054777362436623623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A038569 n + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131507 (∑ j ∈ Finset.range (n + 1), f2 j).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122796.P4054777362436623623

namespace A122796

/-- `∑[A131507(∑[1-A038569(n)+n])+n]` -/
def P4054777362436623623.Spec : Prop :=
  ∀ n, P4054777362436623623.a n = A122796 (n + 1)

end A122796

/-! ## A122796.P2504814705924828238

`∑[∑[A176040(A332015(n))]]`
-/

namespace A122796.P2504814705924828238
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176040 (A332015 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122796.P2504814705924828238

namespace A122796

/-- `∑[∑[A176040(A332015(n))]]` -/
def P2504814705924828238.Spec : Prop :=
  ∀ n, P2504814705924828238.a n = A122796 (n + 1)

end A122796

/-!
# A122797: A P_3-stuttered arithmetic progression with a(n+1) = a(n) if n is a triangular number, a(n+1) = a(n) + 1 otherwise.

The programs for A122797, the canonical program `A122797.P12059737121592676741` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122797 has offset 1).

The definition of A122797 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122797.P12059737121592676741

`A001614(n+1)-n`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122797

/-- `A001614(n+1)-n` -/
def P12059737121592676741.Spec : Prop :=
  ∀ n, P12059737121592676741.a n = A122797 (n + 1)

theorem P12059737121592676741.correct : P12059737121592676741.Spec := by
  intro n
  simp only [A122797, Nat.add_sub_cancel]

end A122797

/-! ## A122797.P1160442948067435583

`fp[comp[∑[n+1]]]`
-/

namespace A122797.P1160442948067435583
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A122797.P1160442948067435583

namespace A122797

/-- `fp[comp[∑[n+1]]]` -/
def P1160442948067435583.Spec : Prop :=
  ∀ n, (P1160442948067435583.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P10949243634509945345

`1+n-row(n)`
-/

namespace A122797.P10949243634509945345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) - (SequenceMachineLib.triRow n : ℤ)

end

end A122797.P10949243634509945345

namespace A122797

/-- `1+n-row(n)` -/
def P10949243634509945345.Spec : Prop :=
  ∀ n, P10949243634509945345.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P585823725892864368

`1-(row(n)-n)`
-/

namespace A122797.P585823725892864368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((SequenceMachineLib.triRow n : ℤ) - (n : ℤ))

end

end A122797.P585823725892864368

namespace A122797

/-- `1-(row(n)-n)` -/
def P585823725892864368.Spec : Prop :=
  ∀ n, P585823725892864368.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P17408441421700082715

`∑[T(n-1,k)^T(n-1,k+1)]` with `a(0)=1, a(1)=0`
-/

namespace A122797.P17408441421700082715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n ^ SequenceMachineLib.triUpRight f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122797.P17408441421700082715

namespace A122797

/-- `∑[T(n-1,k)^T(n-1,k+1)]` -/
def P17408441421700082715.Spec : Prop :=
  ∀ n, (P17408441421700082715.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P12428320046182018504

`∑[gcd(T(n-1,k), T(n-1,k-1))]` with `a(0)=1, a(1)=0`
-/

namespace A122797.P12428320046182018504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  Nat.gcd (SequenceMachineLib.triUp f1 n) (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122797.P12428320046182018504

namespace A122797

/-- `∑[gcd(T(n-1,k), T(n-1,k-1))]` -/
def P12428320046182018504.Spec : Prop :=
  ∀ n, (P12428320046182018504.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P7813034572708351458

`∑[gcd(col(n), T(n,k-1))]` with `a(0)=1`
-/

namespace A122797.P7813034572708351458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  Nat.gcd (SequenceMachineLib.triCol n) (SequenceMachineLib.triLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122797.P7813034572708351458

namespace A122797

/-- `∑[gcd(col(n), T(n,k-1))]` -/
def P7813034572708351458.Spec : Prop :=
  ∀ n, (P7813034572708351458.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P7828762965804723777

`n-∑[abs(T(n-1,k))]` with `a(0)=-1`
-/

namespace A122797.P7828762965804723777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  |SequenceMachineLib.triUp f1 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122797.P7828762965804723777

namespace A122797

/-- `n-∑[abs(T(n-1,k))]` -/
def P7828762965804723777.Spec : Prop :=
  ∀ n, P7828762965804723777.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P14747415308339886035

`n+2-fp[∑[n]]`
-/

namespace A122797.P14747415308339886035
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ)

end

end A122797.P14747415308339886035

namespace A122797

/-- `n+2-fp[∑[n]]` -/
def P14747415308339886035.Spec : Prop :=
  ∀ n, P14747415308339886035.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P4606134062899207870

`∑[char[comp[∑[n+1]]]]`
-/

namespace A122797.P4606134062899207870
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122797.P4606134062899207870

namespace A122797

/-- `∑[char[comp[∑[n+1]]]]` -/
def P4606134062899207870.Spec : Prop :=
  ∀ n, (P4606134062899207870.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P12233403996377036378

`∑[xor(1, char[∑[n]])]+1`
-/

namespace A122797.P12233403996377036378
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A122797.P12233403996377036378

namespace A122797

/-- `∑[xor(1, char[∑[n]])]+1` -/
def P12233403996377036378.Spec : Prop :=
  ∀ n, (P12233403996377036378.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P4474017872880921419

`(2*n+3)%comp[∑[n]]`
-/

namespace A122797.P4474017872880921419
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 3) % SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A122797.P4474017872880921419

namespace A122797

/-- `(2*n+3)%comp[∑[n]]` -/
def P4474017872880921419.Spec : Prop :=
  ∀ n, (P4474017872880921419.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P12395192485348252254

`n+2-∑[char[C(n, 2)]]`
-/

namespace A122797.P12395192485348252254
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A122797.P12395192485348252254

namespace A122797

/-- `n+2-∑[char[C(n, 2)]]` -/
def P12395192485348252254.Spec : Prop :=
  ∀ n, P12395192485348252254.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P407327218995633166

`∑[2-char[C(n, 2)]]-n`
-/

namespace A122797.P407327218995633166
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A122797.P407327218995633166

namespace A122797

/-- `∑[2-char[C(n, 2)]]-n` -/
def P407327218995633166.Spec : Prop :=
  ∀ n, P407327218995633166.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P4440773869965101566

`∑[dr(11-char[∑[n]])]-n`
-/

namespace A122797.P4440773869965101566
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (11 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A122797.P4440773869965101566

namespace A122797

/-- `∑[dr(11-char[∑[n]])]-n` -/
def P4440773869965101566.Spec : Prop :=
  ∀ n, P4440773869965101566.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P2076908706591113919

`col(n)+1+C(row(n), 2)`
-/

namespace A122797.P2076908706591113919
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1 + Nat.choose (SequenceMachineLib.triRow n) 2

end

end A122797.P2076908706591113919

namespace A122797

/-- `col(n)+1+C(row(n), 2)` -/
def P2076908706591113919.Spec : Prop :=
  ∀ n, (P2076908706591113919.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P13777027367249239074

`3-(comp[C(n, 2)]-n)+n`
-/

namespace A122797.P13777027367249239074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)) + (n : ℤ)

end

end A122797.P13777027367249239074

namespace A122797

/-- `3-(comp[C(n, 2)]-n)+n` -/
def P13777027367249239074.Spec : Prop :=
  ∀ n, P13777027367249239074.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P17765139041741435178

`3-(comp[C(n, 2)]-n-n)`
-/

namespace A122797.P17765139041741435178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) - (n : ℤ))

end

end A122797.P17765139041741435178

namespace A122797

/-- `3-(comp[C(n, 2)]-n-n)` -/
def P17765139041741435178.Spec : Prop :=
  ∀ n, P17765139041741435178.a n = A122797 (n + 1)

end A122797

/-! ## A122797.P13561005097342286782

`fp[fp[∑[n]]+n+1]+1`
-/

namespace A122797.P13561005097342286782
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + 1

end

end A122797.P13561005097342286782

namespace A122797

/-- `fp[fp[∑[n]]+n+1]+1` -/
def P13561005097342286782.Spec : Prop :=
  ∀ n, (P13561005097342286782.a n : ℤ) = A122797 (n + 1)

end A122797

/-! ## A122797.P10615531847513641642

`a(n-1)+1-char[∑[n]]` with `a(0)=1`
-/

namespace A122797.P10615531847513641642
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A122797.P10615531847513641642

namespace A122797

/-- `a(n-1)+1-char[∑[n]]` -/
def P10615531847513641642.Spec : Prop :=
  ∀ n, P10615531847513641642.a n = A122797 (n + 1)

end A122797

/-!
# A122798: A P_5-stuttered arithmetic progression with a(n+1) = a(n) if n is a pentagonal number, a(n+1) = a(n)+4 otherwise.

The programs for A122798, the canonical program `A122798.P2287833048270803522` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122798 has offset 1).

The definition of A122798 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122798.P2287833048270803522

`A045929(n+1)-n`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122798

/-- `A045929(n+1)-n` -/
def P2287833048270803522.Spec : Prop :=
  ∀ n, P2287833048270803522.a n = A122798 (n + 1)

theorem P2287833048270803522.correct : P2287833048270803522.Spec := by
  intro n
  simp only [A122798, Nat.add_sub_cancel]

end A122798

/-! ## A122798.P7843736822784861988

`4*(n-∑[char[∑[3*n+1]]])+1`
-/

namespace A122798.P7843736822784861988
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) + 1

end

end A122798.P7843736822784861988

namespace A122798

/-- `4*(n-∑[char[∑[3*n+1]]])+1` -/
def P7843736822784861988.Spec : Prop :=
  ∀ n, P7843736822784861988.a n = A122798 (n + 1)

end A122798

/-! ## A122798.P3355465676812644773

`A016813(n-floor((sqrt(24*n+1)+1)/6))`
-/

namespace A122798.P3355465676812644773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 ((n : ℤ) - ⌊(Real.sqrt (24 * n + 1 : ℝ) + 1) / 6⌋).toNat

end

end A122798.P3355465676812644773

namespace A122798

/-- `A016813(n-floor((sqrt(24*n+1)+1)/6))` -/
def P3355465676812644773.Spec : Prop :=
  ∀ n, P3355465676812644773.a n = A122798 (n + 1)

end A122798

/-! ## A122798.P2730346868159606256

`A005408(2*A180446(n))`
-/

namespace A122798.P2730346868159606256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (2 * A180446 n).toNat

end

end A122798.P2730346868159606256

namespace A122798

/-- `A005408(2*A180446(n))` -/
def P2730346868159606256.Spec : Prop :=
  ∀ n, P2730346868159606256.a n = A122798 (n + 1)

end A122798

/-! ## A122798.P17344142747807880466

`A168277(∑[gcd(2, A000009(n))])`
-/

namespace A122798.P17344142747807880466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A000009 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168277 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122798.P17344142747807880466

namespace A122798

/-- `A168277(∑[gcd(2, A000009(n))])` -/
def P17344142747807880466.Spec : Prop :=
  ∀ n, P17344142747807880466.a n = A122798 (n + 1)

end A122798

/-! ## A122798.P10055485910524659949

`A004273(A005408(n-A180447(n)))`
-/

namespace A122798.P10055485910524659949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A005408 ((n : ℤ) - A180447 n).toNat).toNat

end

end A122798.P10055485910524659949

namespace A122798

/-- `A004273(A005408(n-A180447(n)))` -/
def P10055485910524659949.Spec : Prop :=
  ∀ n, P10055485910524659949.a n = A122798 (n + 1)

end A122798

/-! ## A122798.P4900089992520526017

`A109613(eq[A003982(3*n+1), A166486(n)])`
-/

namespace A122798.P4900089992520526017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A122798.P4900089992520526017

namespace A122798

/-- `A109613(eq[A003982(3*n+1), A166486(n)])` -/
def P4900089992520526017.Spec : Prop :=
  ∀ n, P4900089992520526017.a n = A122798 (n + 1)

end A122798

/-!
# A122799: A P_7-stuttered arithmetic progression with a(n+1)=a(n) if n is not a heptagonal number, a(n+1)=a(n)+2 otherwise.

The programs for A122799, the canonical program `A122799.P10680246314926975861` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122799 has offset 1).

The definition of A122799 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122799.P10680246314926975861

`A045930(n+1)-n`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122799

/-- `A045930(n+1)-n` -/
def P10680246314926975861.Spec : Prop :=
  ∀ n, P10680246314926975861.a n = A122799 (n + 1)

theorem P10680246314926975861.correct : P10680246314926975861.Spec := by
  intro n
  simp only [A122799, Nat.add_sub_cancel]

end A122799

/-! ## A122799.P10963994668676903248

`record[A045930(A291766(n))]-n`
-/

namespace A122799.P10963994668676903248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045930 (A291766 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n : ℤ)

end

end A122799.P10963994668676903248

namespace A122799

/-- `record[A045930(A291766(n))]-n` -/
def P10963994668676903248.Spec : Prop :=
  ∀ n, P10963994668676903248.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P17117707731935200050

`2*(A005408(n)-A183296(n+1))+1`
-/

namespace A122799.P17117707731935200050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A005408 n - A183296 (n + 1)) + 1

end

end A122799.P17117707731935200050

namespace A122799

/-- `2*(A005408(n)-A183296(n+1))+1` -/
def P17117707731935200050.Spec : Prop :=
  ∀ n, P17117707731935200050.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P9278463202136257839

`A005408(A005408(n)-A183296(n+1))`
-/

namespace A122799.P9278463202136257839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A005408 n - A183296 (n + 1)).toNat

end

end A122799.P9278463202136257839

namespace A122799

/-- `A005408(A005408(n)-A183296(n+1))` -/
def P9278463202136257839.Spec : Prop :=
  ∀ n, P9278463202136257839.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P2629672699193432534

`A122797(n+1)+A045930(n+1)%A001614(n+1)`
-/

namespace A122799.P2629672699193432534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122797 (n + 1) + Int.tmod (A045930 (n + 1)) (A001614 (n + 1))

end

end A122799.P2629672699193432534

namespace A122799

/-- `A122797(n+1)+A045930(n+1)%A001614(n+1)` -/
def P2629672699193432534.Spec : Prop :=
  ∀ n, P2629672699193432534.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P17854514924099675247

`A017137(n)/2-A005843(A183296(n+1))`
-/

namespace A122799.P17854514924099675247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017137 n : ℚ) / 2 - (A005843 (A183296 (n + 1)).toNat : ℚ)

end

end A122799.P17854514924099675247

namespace A122799

/-- `A017137(n)/2-A005843(A183296(n+1))` -/
def P17854514924099675247.Spec : Prop :=
  ∀ n, P17854514924099675247.a n = (A122799 (n + 1) : ℚ)

end A122799

/-! ## A122799.P11315407755873136408

`A016885(n)-(A005843(A183296(n+1))+n)`
-/

namespace A122799.P11315407755873136408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016885 n - (A005843 (A183296 (n + 1)).toNat + (n : ℤ))

end

end A122799.P11315407755873136408

namespace A122799

/-- `A016885(n)-(A005843(A183296(n+1))+n)` -/
def P11315407755873136408.Spec : Prop :=
  ∀ n, P11315407755873136408.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P7649667929685763252

`A016873(n)-(A060747(A183296(n+1))+n)`
-/

namespace A122799.P7649667929685763252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016873 n - (A060747 (A183296 (n + 1)).toNat + (n : ℤ))

end

end A122799.P7649667929685763252

namespace A122799

/-- `A016873(n)-(A060747(A183296(n+1))+n)` -/
def P7649667929685763252.Spec : Prop :=
  ∀ n, P7649667929685763252.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P9290502490653961320

`A023449(A045930(Δ[n²]-n)-A023449(n))`
-/

namespace A122799.P9290502490653961320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023449 (A045930 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat - A023449 n).toNat

end

end A122799.P9290502490653961320

namespace A122799

/-- `A023449(A045930(Δ[n²]-n)-A023449(n))` -/
def P9290502490653961320.Spec : Prop :=
  ∀ n, P9290502490653961320.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P15126971379085238851

`A110654(A017137(n))-A005843(A183296(n+1))`
-/

namespace A122799.P15126971379085238851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A017137 n).toNat - A005843 (A183296 (n + 1)).toNat

end

end A122799.P15126971379085238851

namespace A122799

/-- `A110654(A017137(n))-A005843(A183296(n+1))` -/
def P15126971379085238851.Spec : Prop :=
  ∀ n, P15126971379085238851.a n = A122799 (n + 1)

end A122799

/-! ## A122799.P1342067193565080757

`A131507(∑[1-A038569(n)+n])`
-/

namespace A122799.P1342067193565080757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A038569 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131507 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A122799.P1342067193565080757

namespace A122799

/-- `A131507(∑[1-A038569(n)+n])` -/
def P1342067193565080757.Spec : Prop :=
  ∀ n, P1342067193565080757.a n = A122799 (n + 1)

end A122799

