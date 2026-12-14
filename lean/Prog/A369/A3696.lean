import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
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
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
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
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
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
import SequenceMachineLib.Triangle

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A369600: Expansion of (1/x) * Series_Reversion( x * (1/(1+x)^3 - x^3) ).

The programs for A369600, the canonical program `A369600.P12040555786142126089` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369600 has offset 0).

The definition of A369600 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369600.P12040555786142126089

`1/(n+1)*∑{#}[floor(n/3), C(n+#, #)*C(3*n+3*#+3, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369600

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+#, #)*C(3*n+3*#+3, n-3*#)]` -/
def P12040555786142126089.Spec : Prop :=
  ∀ n, P12040555786142126089.a n = (A369600 n : ℚ)

end A369600

/-! ## A369600.P13608216625275293711

`A058681(n)+∑[A082499(2*n+1)]`
-/

namespace A369600.P13608216625275293711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082499 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058681 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369600.P13608216625275293711

namespace A369600

/-- `A058681(n)+∑[A082499(2*n+1)]` -/
def P13608216625275293711.Spec : Prop :=
  ∀ n, P13608216625275293711.a n = A369600 n

end A369600

/-!
# A369601: Dirichlet convolution of totient function with reduced totient function.

The programs for A369601, there is no canonical definition to state claims against.
-/

/-! ## A369601.P12114974225673870240

`∑{d}[n+1, A000010(#)*A002322((n+1)/#)]`
-/

namespace A369601.P12114974225673870240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A002322 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A369601.P12114974225673870240

/-! ## A369601.P4610079615603825638

`∑{d}[n+1, #*A369700((n+1)/#)]`
-/

namespace A369601.P4610079615603825638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A369700 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A369601.P4610079615603825638

/-! ## A369601.P4072341561181878338

`∑{d}[n+1, A008683(#)*A331314((n+1)/#)]`
-/

namespace A369601.P4072341561181878338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A331314 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A369601.P4072341561181878338

/-! ## A369601.P15710399258095814121

`∑{d}[n+1, A007427(#)*A365648((n+1)/#)]`
-/

namespace A369601.P15710399258095814121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007427 d * A365648 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A369601.P15710399258095814121

/-! ## A369601.P7960220090486341077

`∑{d}[n+1, A158522(#)*A365647((n+1)/#)]`
-/

namespace A369601.P7960220090486341077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A158522 d * A365647 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A369601.P7960220090486341077

/-!
# A369603: S is a "boomerang sequence": adding 9 to each digit of S and following the result with a comma leaves S unchanged.

The programs for A369603, there is no canonical definition to state claims against.
-/

/-! ## A369603.P13832183937155300050

`A103708(A000027(1+n)+200)`
-/

namespace A369603.P13832183937155300050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103708 (A000027 (1 + n) + 200).toNat

end

end A369603.P13832183937155300050

/-! ## A369603.P18365425329671145991

`A129502(n²+8)+A103700(n)`
-/

namespace A369603.P18365425329671145991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129502 (n ^ 2 + 8) + A103700 n

end

end A369603.P18365425329671145991

/-! ## A369603.P4752836593787059388

`A103700(A067180(3*(n+1))+n)`
-/

namespace A369603.P4752836593787059388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103700 (A067180 (3 * (n + 1)) + (n : ℤ)).toNat

end

end A369603.P4752836593787059388

/-! ## A369603.P13507505728606038289

`A103700(A028310(n))+A000007(n)`
-/

namespace A369603.P13507505728606038289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103700 (A028310 n).toNat + A000007 n

end

end A369603.P13507505728606038289

/-! ## A369603.P3634711805234882553

`A256068(A000124(n))+A103700(A028310(n))`
-/

namespace A369603.P3634711805234882553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256068 (A000124 n).toNat + A103700 (A028310 n).toNat

end

end A369603.P3634711805234882553

/-! ## A369603.P16498501070267245624

`A344612(A000217(n))+A103700(A028310(n))`
-/

namespace A369603.P16498501070267245624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344612 (A000217 n).toNat + A103700 (A028310 n).toNat

end

end A369603.P16498501070267245624

/-!
# A369606: Number of inequivalent connected induced subgraphs of the hypercube graph of dimension n.

The programs for A369606, there is no canonical definition to state claims against.
-/

/-! ## A369606.P15987116824962089683

`∑[A100913(n!)]`
-/

namespace A369606.P15987116824962089683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100913 (Nat.factorial n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369606.P15987116824962089683

/-!
# A369607: Greedy solution a(1) < a(2) < ... to 1/a(1) + 1/a(2) + ... = (1 - 1/a(1)) * (1 - 1/a(2)) * ....

The programs for A369607, there is no canonical definition to state claims against.
-/

/-! ## A369607.P12443854248640776254

`1+A000472(n+1)`
-/

namespace A369607.P12443854248640776254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A000472 (n + 1)

end

end A369607.P12443854248640776254

/-!
# A369608: Number of solutions to +- 2 +- 3 +- 5 +- 7 +- ... +- prime(2*n) = prime(2*n).

The programs for A369608, there is no canonical definition to state claims against.
-/

/-! ## A369608.P12782944080101823837

`A060018(A144014(n)+A010120(n))`
-/

namespace A369608.P12782944080101823837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060018 (A144014 n + A010120 n).toNat

end

end A369608.P12782944080101823837

/-! ## A369608.P11194832672835322645

`A054404(A156043(n+1))+A051889(n)`
-/

namespace A369608.P11194832672835322645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054404 (A156043 (n + 1)).toNat + A051889 n

end

end A369608.P11194832672835322645

/-! ## A369608.P4780334927873560078

`A325106(A087949(n))+A035615(n+1)`
-/

namespace A369608.P4780334927873560078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325106 (A087949 n).toNat + A035615 (n + 1)

end

end A369608.P4780334927873560078

/-!
# A369609: Irregular triangle read by rows where row n lists k <= n such that A007947(k) = A007947(n).

The programs for A369609, there is no canonical definition to state claims against.
-/

/-! ## A369609.P12354169378894047799

`A284318(n+1)%A078867(n+1)`
-/

namespace A369609.P12354169378894047799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A284318 (n + 1)) (A078867 (n + 1))

end

end A369609.P12354169378894047799

/-! ## A369609.P3317220176329276399

`gcd(A284318(n+1), A340506(n+1))`
-/

namespace A369609.P3317220176329276399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A284318 (n + 1)) (A340506 (n + 1))

end

end A369609.P3317220176329276399

/-! ## A369609.P2488635557846370706

`and(A152388(n+1), A284318(n+1))`
-/

namespace A369609.P2488635557846370706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A152388 (n + 1)) (A284318 (n + 1))

end

end A369609.P2488635557846370706

/-! ## A369609.P10731431019930962731

`and(A284318(n+1), A383046(n+3))`
-/

namespace A369609.P10731431019930962731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A284318 (n + 1)) (A383046 (n + 3))

end

end A369609.P10731431019930962731

/-! ## A369609.P11289234949518383310

`A284318(n+1)+A000007(A000070(n))`
-/

namespace A369609.P11289234949518383310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284318 (n + 1) + A000007 (A000070 n).toNat

end

end A369609.P11289234949518383310

/-!
# A369610: a(n) is the number of nonprime numbers < prime(n) which are not equal to twice a prime.

The programs for A369610, the canonical program `A369610.P10507155967084453302` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369610 has offset 1).

The definition of A369610 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A079952, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A369610.P10507155967084453302

`A014689(n+1)-A079952(n+1)`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A369610

/-- `A014689(n+1)-A079952(n+1)` -/
def P10507155967084453302.Spec : Prop :=
  ∀ n, P10507155967084453302.a n = A369610 (n + 1)

theorem P10507155967084453302.correct : P10507155967084453302.Spec := by
  intro n
  simp only [A369610, Nat.add_sub_cancel]

end A369610

/-! ## A369610.P11389807217224033899

`Δ[A007504(n)]-A298861(n+1)`
-/

namespace A369610.P11389807217224033899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A298861 (n + 1)

end

end A369610.P11389807217224033899

namespace A369610

/-- `Δ[A007504(n)]-A298861(n+1)` -/
def P11389807217224033899.Spec : Prop :=
  ∀ n, P11389807217224033899.a n = A369610 (n + 1)

end A369610

/-! ## A369610.P3413599272969532414

`A131733(n+1)+A107347(n+1)`
-/

namespace A369610.P3413599272969532414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131733 (n + 1) + A107347 (n + 1)

end

end A369610.P3413599272969532414

namespace A369610

/-- `A131733(n+1)+A107347(n+1)` -/
def P3413599272969532414.Spec : Prop :=
  ∀ n, P3413599272969532414.a n = A369610 (n + 1)

end A369610

/-! ## A369610.P14820221122280447833

`A000040(n+1)-A298861(n+1)`
-/

namespace A369610.P14820221122280447833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A298861 (n + 1)

end

end A369610.P14820221122280447833

namespace A369610

/-- `A000040(n+1)-A298861(n+1)` -/
def P14820221122280447833.Spec : Prop :=
  ∀ n, P14820221122280447833.a n = A369610 (n + 1)

end A369610

/-! ## A369610.P10650706137312652215

`A008578(n+2)-A298861(n+1)`
-/

namespace A369610.P10650706137312652215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) - A298861 (n + 1)

end

end A369610.P10650706137312652215

namespace A369610

/-- `A008578(n+2)-A298861(n+1)` -/
def P10650706137312652215.Spec : Prop :=
  ∀ n, P10650706137312652215.a n = A369610 (n + 1)

end A369610

/-! ## A369610.P12685137948468300694

`comp[A056171(1+n)+n]-n-n`
-/

namespace A369610.P12685137948468300694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056171 (1 + n) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ) - (n : ℤ)

end

end A369610.P12685137948468300694

namespace A369610

/-- `comp[A056171(1+n)+n]-n-n` -/
def P12685137948468300694.Spec : Prop :=
  ∀ n, P12685137948468300694.a n = A369610 (n + 1)

end A369610

/-! ## A369610.P8163556247408927594

`A338361(n+1)-Δ[n²]`
-/

namespace A369610.P8163556247408927594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338361 (n + 1) - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A369610.P8163556247408927594

namespace A369610

/-- `A338361(n+1)-Δ[n²]` -/
def P8163556247408927594.Spec : Prop :=
  ∀ n, P8163556247408927594.a n = A369610 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8163556247408927594.correct : P8163556247408927594.Spec := by
  intro n
  simp only [A369610, Nat.add_sub_cancel, A369610.P8163556247408927594.f1, A369610.P8163556247408927594.a, A369610.P10507155967084453302.a, A014689, A014689.P6286543075765329050.a, A079952, A079952.P4380485692026145180.f1, A079952.P4380485692026145180.a, A338361, A338361.P5965664958947979086.f1, A338361.P5965664958947979086.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A055679, A055679.P10795285082955514772.f2, A055679.P10795285082955514772.f1, A055679.P10795285082955514772.a, A230980, A230980.P7768329975809437652.f2, A230980.P7768329975809437652.f1, A230980.P7768329975809437652.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A369610

/-! ## A369610.P6651786532191273118

`abs(A005843(n)-A338361(n+1)+1)`
-/

namespace A369610.P6651786532191273118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A005843 n - A338361 (n + 1) + 1|

end

end A369610.P6651786532191273118

namespace A369610

/-- `abs(A005843(n)-A338361(n+1)+1)` -/
def P6651786532191273118.Spec : Prop :=
  ∀ n, P6651786532191273118.a n = A369610 (n + 1)

end A369610

/-! ## A369610.P1194511735591054267

`p?[A085118(n+1)]-A298861(n+1)`
-/

namespace A369610.P1194511735591054267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085118 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A298861 (n + 1)

end

end A369610.P1194511735591054267

namespace A369610

/-- `p?[A085118(n+1)]-A298861(n+1)` -/
def P1194511735591054267.Spec : Prop :=
  ∀ n, P1194511735591054267.a n = A369610 (n + 1)

end A369610

/-! ## A369610.P5888138959873276706

`A282029(A000040(n+1))-(n+1)`
-/

namespace A369610.P5888138959873276706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282029 (A000040 (n + 1)).toNat - (n + 1 : ℤ)

end

end A369610.P5888138959873276706

namespace A369610

/-- `A282029(A000040(n+1))-(n+1)` -/
def P5888138959873276706.Spec : Prop :=
  ∀ n, P5888138959873276706.a n = A369610 (n + 1)

end A369610

/-!
# A369611: Tropical version of Somos-7 sequence A006723.

The programs for A369611, the canonical program `A369611.P10938120702056184521` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369611 has offset 0).

The definition of A369611 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369611.P10938120702056184521

`ogf((-1+x^2+x^3)/(1-x^2-x^3+x^7+x^8-x^10))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369611

/-- `ogf((-1+x^2+x^3)/(1-x^2-x^3+x^7+x^8-x^10))` -/
def P10938120702056184521.Spec : Prop :=
  ∀ n, P10938120702056184521.a n = A369611 n

theorem P10938120702056184521.correct : P10938120702056184521.Spec := by
  intro n
  simp only [A369611]

end A369611

/-! ## A369611.P487501228970017901

`∑[A008651(n)]-1-A008651(n)`
-/

namespace A369611.P487501228970017901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1 - A008651 n

end

end A369611.P487501228970017901

namespace A369611

/-- `∑[A008651(n)]-1-A008651(n)` -/
def P487501228970017901.Spec : Prop :=
  ∀ n, P487501228970017901.a n = A369611 n

end A369611

/-! ## A369611.P6460849240629551993

`A025795(n)-(A008676(n)+A008616(n))`
-/

namespace A369611.P6460849240629551993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025795 n - (A008676 n + A008616 n)

end

end A369611.P6460849240629551993

namespace A369611

/-- `A025795(n)-(A008676(n)+A008616(n))` -/
def P6460849240629551993.Spec : Prop :=
  ∀ n, P6460849240629551993.a n = A369611 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6460849240629551993.correct : P6460849240629551993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A369611, Nat.add_sub_cancel, A369611.P6460849240629551993.a, A369611.P10938120702056184521.a, A008616, A008616.P3099504395340432759.a, A008676, A008676.P8444726180595816642.a, A025795, A025795.P10302089686575887336.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [-1, 0, 1, 1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] [1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] [1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, 0, 0, -1, 0, -1, 0, 0, 1] [1, 0, -1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, 0, -1, 0, 0, -1, 0, 1] [1, 0, 0, -1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A369611

/-! ## A369611.P14506722531282679698

`A025795(n+1)-(A008616(n+1)+A008616(n))`
-/

namespace A369611.P14506722531282679698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025795 (n + 1) - (A008616 (n + 1) + A008616 n)

end

end A369611.P14506722531282679698

namespace A369611

/-- `A025795(n+1)-(A008616(n+1)+A008616(n))` -/
def P14506722531282679698.Spec : Prop :=
  ∀ n, P14506722531282679698.a n = A369611 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14506722531282679698.correct : P14506722531282679698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A369611, Nat.add_sub_cancel, A369611.P14506722531282679698.a, A369611.P10938120702056184521.a, A008616, A008616.P3099504395340432759.a, A025795, A025795.P10302089686575887336.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [-1, 0, 1, 1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] [1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] [1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, 0, -1, 0, 0, -1, 0, 1] [1, 0, 0, -1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, 0, -1, 0, 0, -1, 0, 1] [1, 0, 0, -1] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A369611

/-! ## A369611.P11863080144435971384

`A025795(2*n+1)-A000115(n)`
-/

namespace A369611.P11863080144435971384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025795 (2 * n + 1) - A000115 n

end

end A369611.P11863080144435971384

namespace A369611

/-- `A025795(2*n+1)-A000115(n)` -/
def P11863080144435971384.Spec : Prop :=
  ∀ n, P11863080144435971384.a n = A369611 n

end A369611

/-! ## A369611.P5860630175444905347

`∑[A008676(2*n+1)-A008616(n)]`
-/

namespace A369611.P5860630175444905347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008676 (2 * n + 1) - A008616 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369611.P5860630175444905347

namespace A369611

/-- `∑[A008676(2*n+1)-A008616(n)]` -/
def P5860630175444905347.Spec : Prop :=
  ∀ n, P5860630175444905347.a n = A369611 n

end A369611

/-! ## A369611.P2961408830154616525

`A008667(2*n+1)-A008667(2*n)`
-/

namespace A369611.P2961408830154616525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008667 (2 * n + 1) - A008667 (2 * n)

end

end A369611.P2961408830154616525

namespace A369611

/-- `A008667(2*n+1)-A008667(2*n)` -/
def P2961408830154616525.Spec : Prop :=
  ∀ n, P2961408830154616525.a n = A369611 n

end A369611

/-! ## A369611.P6119247257628695738

`A005044(2*n+1)-A025795(2*n)`
-/

namespace A369611.P6119247257628695738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (2 * n + 1) - A025795 (2 * n)

end

end A369611.P6119247257628695738

namespace A369611

/-- `A005044(2*n+1)-A025795(2*n)` -/
def P6119247257628695738.Spec : Prop :=
  ∀ n, P6119247257628695738.a n = A369611 n

end A369611

/-! ## A369611.P11506379205256769076

`A025802(2*n+1)-A008680(2*n)`
-/

namespace A369611.P11506379205256769076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025802 (2 * n + 1) - A008680 (2 * n)

end

end A369611.P11506379205256769076

namespace A369611

/-- `A025802(2*n+1)-A008680(2*n)` -/
def P11506379205256769076.Spec : Prop :=
  ∀ n, P11506379205256769076.a n = A369611 n

end A369611

/-! ## A369611.P49199563166905400

`A025795(2*n+1)-A025802(2*n)`
-/

namespace A369611.P49199563166905400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025795 (2 * n + 1) - A025802 (2 * n)

end

end A369611.P49199563166905400

namespace A369611

/-- `A025795(2*n+1)-A025802(2*n)` -/
def P49199563166905400.Spec : Prop :=
  ∀ n, P49199563166905400.a n = A369611 n

end A369611

/-! ## A369611.P3097246212918738435

`∑[A008680(2*n+1)-A008680(2*n)]`
-/

namespace A369611.P3097246212918738435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008680 (2 * n + 1) - A008680 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369611.P3097246212918738435

namespace A369611

/-- `∑[A008680(2*n+1)-A008680(2*n)]` -/
def P3097246212918738435.Spec : Prop :=
  ∀ n, P3097246212918738435.a n = A369611 n

end A369611

/-!
# A369613: Numbers k such that ceiling(10^k/7) is prime.

The programs for A369613, there is no canonical definition to state claims against.
-/

/-! ## A369613.P13436345703755122394

`A326785(a(n-1))` with `a(0)=1, a(1)=4, a(2)=10`
-/

namespace A369613.P13436345703755122394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 10] fun n a =>
  A326785 (a (n - 1)).toNat

end

end A369613.P13436345703755122394

/-!
# A369614: Maximum size of Condorcet domain on n alternatives.

The programs for A369614, there is no canonical definition to state claims against.
-/

/-! ## A369614.P693148608779110294

`ceil(sqrt(5)*a(n-1))-n%2` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A369614.P693148608779110294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  ⌈Real.sqrt (5 : ℝ) * (a (n - 1) : ℝ)⌉ - ((n % 2 : ℕ) : ℤ)

end

end A369614.P693148608779110294

/-! ## A369614.P5013938642964606713

`floor(sqrt(sqrt(A364195(n))))`
-/

namespace A369614.P5013938642964606713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A364195 n : ℝ))⌋

end

end A369614.P5013938642964606713

/-! ## A369614.P5268493812722085371

`floor(sqrt(sqrt(A106336(3*n))))`
-/

namespace A369614.P5268493812722085371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (Real.sqrt (A106336 (3 * n) : ℝ))⌋

end

end A369614.P5268493812722085371

/-! ## A369614.P15229547959620838689

`round(sqrt(n*A279565(n)+1))`
-/

namespace A369614.P15229547959620838689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((n : ℤ) * A279565 n + 1 : ℝ))

end

end A369614.P15229547959620838689

/-! ## A369614.P10590271885535680765

`floor(A049027(n)/ceil(2^(n-1)))`
-/

namespace A369614.P10590271885535680765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A049027 n : ℚ) / (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℚ)⌋

end

end A369614.P10590271885535680765

/-!
# A369615: Powers of primes (A000961) whose neighbors have a prime number as their greatest odd divisor.

The programs for A369615, there is no canonical definition to state claims against.
-/

/-! ## A369615.P16598197597019565898

`filter[A369329(n+1), A010055(#)]`
-/

namespace A369615.P16598197597019565898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369329 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A369615.P16598197597019565898

/-! ## A369615.P13689155464841381018

`filter[A369329(n+1), A069513(#)]`
-/

namespace A369615.P13689155464841381018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369329 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A369615.P13689155464841381018

/-! ## A369615.P15617209055943794895

`∩[A000961(n+1), A369329(n+1)]`
-/

namespace A369615.P15617209055943794895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369615.P15617209055943794895

/-! ## A369615.P8898923987495335631

`∩[A059046(n+1), A369329(n+1)]`
-/

namespace A369615.P8898923987495335631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369615.P8898923987495335631

/-! ## A369615.P12954445047313652006

`∩[A096165(n+1), A369329(n+1)]`
-/

namespace A369615.P12954445047313652006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096165 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369329 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369615.P12954445047313652006

/-!
# A369616: Expansion of (1/x) * Series_Reversion( x / (1/(1-x)^2 + x) ).

The programs for A369616, the canonical program `A369616.P4943127169261603274` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369616 has offset 0).

The definition of A369616 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369616.P4943127169261603274

`1/(n+1)*∑{#}[n, C(n+1, #)*C(3*n-3*#+1, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369616

/-- `1/(n+1)*∑{#}[n, C(n+1, #)*C(3*n-3*#+1, n-#)]` -/
def P4943127169261603274.Spec : Prop :=
  ∀ n, P4943127169261603274.a n = (A369616 n : ℚ)

end A369616

/-! ## A369616.P4381545794259351205

`∑[A270386(n)]`
-/

namespace A369616.P4381545794259351205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270386 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369616.P4381545794259351205

namespace A369616

/-- `∑[A270386(n)]` -/
def P4381545794259351205.Spec : Prop :=
  ∀ n, P4381545794259351205.a n = A369616 n

end A369616

/-! ## A369616.P3995979162167299500

`∑{#}[n, C(n, #)*A006013(#)]`
-/

namespace A369616.P3995979162167299500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A006013 k

end

end A369616.P3995979162167299500

namespace A369616

/-- `∑{#}[n, C(n, #)*A006013(#)]` -/
def P3995979162167299500.Spec : Prop :=
  ∀ n, P3995979162167299500.a n = A369616 n

end A369616

/-! ## A369616.P2513149448944679147

`A270386(n)+a(A028310(n)-1)` with `a(0)=1`
-/

namespace A369616.P2513149448944679147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A270386 n + a (A028310 n - 1).toNat

end

end A369616.P2513149448944679147

namespace A369616

/-- `A270386(n)+a(A028310(n)-1)` -/
def P2513149448944679147.Spec : Prop :=
  ∀ n, P2513149448944679147.a n = A369616 n

end A369616

/-! ## A369616.P11287480264057142628

`A000027(A270386(n)+a(n-1))` with `a(0)=1`
-/

namespace A369616.P11287480264057142628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000027 (A270386 n + a (n - 1)).toNat

end

end A369616.P11287480264057142628

namespace A369616

/-- `A000027(A270386(n)+a(n-1))` -/
def P11287480264057142628.Spec : Prop :=
  ∀ n, P11287480264057142628.a n = A369616 n

end A369616

/-!
# A369617: Expansion of (1/x) * Series_Reversion( x / (1/(1-x)^3 + x) ).

The programs for A369617, the canonical program `A369617.P17257114536042754455` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369617 has offset 0).

The definition of A369617 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369617.P17257114536042754455

`1/(n+1)*∑{#}[n, C(n+1, #)*C(4*n-4*#+2, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369617

/-- `1/(n+1)*∑{#}[n, C(n+1, #)*C(4*n-4*#+2, n-#)]` -/
def P17257114536042754455.Spec : Prop :=
  ∀ n, P17257114536042754455.a n = (A369617 n : ℚ)

end A369617

/-! ## A369617.P5384501993294979985

`∑[A371483(n)]`
-/

namespace A369617.P5384501993294979985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371483 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369617.P5384501993294979985

namespace A369617

/-- `∑[A371483(n)]` -/
def P5384501993294979985.Spec : Prop :=
  ∀ n, P5384501993294979985.a n = A369617 n

end A369617

/-! ## A369617.P9142325206922165014

`A371483(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A369617.P9142325206922165014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A371483 n + a (A023443 n).toNat

end

end A369617.P9142325206922165014

namespace A369617

/-- `A371483(n)+a(A023443(n))` -/
def P9142325206922165014.Spec : Prop :=
  ∀ n, P9142325206922165014.a n = A369617 n

end A369617

/-!
# A369618: Expansion of (1/x) * Series_Reversion( x / (1/(1-x) + x^2) ).

The programs for A369618, the canonical program `A369618.P17513782454327897351` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369618 has offset 0).

The definition of A369618 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369618.P17513782454327897351

`1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(2*n-3*#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369618

/-- `1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(2*n-3*#, n-2*#)]` -/
def P17513782454327897351.Spec : Prop :=
  ∀ n, P17513782454327897351.a n = (A369618 n : ℚ)

end A369618

/-! ## A369618.P11051381933654177956

`∑{#}[n, C(n, #)*A078623(#)]`
-/

namespace A369618.P11051381933654177956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A078623 k

end

end A369618.P11051381933654177956

namespace A369618

/-- `∑{#}[n, C(n, #)*A078623(#)]` -/
def P11051381933654177956.Spec : Prop :=
  ∀ n, P11051381933654177956.a n = A369618 n

end A369618

/-! ## A369618.P16185934126027740020

`A148814(A073788(n))`
-/

namespace A369618.P16185934126027740020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148814 (A073788 n).toNat

end

end A369618.P16185934126027740020

namespace A369618

/-- `A148814(A073788(n))` -/
def P16185934126027740020.Spec : Prop :=
  ∀ n, P16185934126027740020.a n = A369618 n

end A369618

/-!
# A369619: Expansion of (1/x) * Series_Reversion( x / (1/(1-x)^2 + x^2) ).

The programs for A369619, the canonical program `A369619.P8560297286993140310` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369619 has offset 0).

The definition of A369619 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369619.P8560297286993140310

`1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(3*n-4*#+1, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369619

/-- `1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(3*n-4*#+1, n-2*#)]` -/
def P8560297286993140310.Spec : Prop :=
  ∀ n, P8560297286993140310.a n = (A369619 n : ℚ)

end A369619

/-! ## A369619.P3001994950545996168

`A117451(A248221(n+1)+A084120(n))`
-/

namespace A369619.P3001994950545996168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117451 (A248221 (n + 1) + A084120 n).toNat

end

end A369619.P3001994950545996168

namespace A369619

/-- `A117451(A248221(n+1)+A084120(n))` -/
def P3001994950545996168.Spec : Prop :=
  ∀ n, P3001994950545996168.a n = A369619 n

end A369619

/-!
# A369620: Expansion of (1/x) * Series_Reversion( x / (1/(1-x)^3 + x^2) ).

The programs for A369620, the canonical program `A369620.P2719624269048826798` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369620 has offset 0).

The definition of A369620 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369620.P2719624269048826798

`1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(4*n-5*#+2, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369620

/-- `1/(n+1)*∑{#}[floor(n/2), C(n+1, #)*C(4*n-5*#+2, n-2*#)]` -/
def P2719624269048826798.Spec : Prop :=
  ∀ n, P2719624269048826798.a n = (A369620 n : ℚ)

end A369620

/-!
# A369621: Expansion of (1/x) * Series_Reversion( x / (1/(1-x) + x^3) ).

The programs for A369621, the canonical program `A369621.P16253919743736873125` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369621 has offset 0).

The definition of A369621 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369621.P16253919743736873125

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n-4*#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369621

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(2*n-4*#, n-3*#)]` -/
def P16253919743736873125.Spec : Prop :=
  ∀ n, P16253919743736873125.a n = (A369621 n : ℚ)

end A369621

/-! ## A369621.P5543353849276554586

`A077467(A286955(n))`
-/

namespace A369621.P5543353849276554586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077467 (A286955 n).toNat

end

end A369621.P5543353849276554586

namespace A369621

/-- `A077467(A286955(n))` -/
def P5543353849276554586.Spec : Prop :=
  ∀ n, P5543353849276554586.a n = A369621 n

end A369621

/-! ## A369621.P7897380362838907086

`A132292(A000984(n))+A000085(n)`
-/

namespace A369621.P7897380362838907086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132292 (A000984 n).toNat + A000085 n

end

end A369621.P7897380362838907086

namespace A369621

/-- `A132292(A000984(n))+A000085(n)` -/
def P7897380362838907086.Spec : Prop :=
  ∀ n, P7897380362838907086.a n = A369621 n

end A369621

/-!
# A369622: Expansion of (1/x) * Series_Reversion( x / (1/(1-x)^2 + x^3) ).

The programs for A369622, the canonical program `A369622.P14018588585536573897` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369622 has offset 0).

The definition of A369622 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369622.P14018588585536573897

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(3*n-5*#+1, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369622

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(3*n-5*#+1, n-3*#)]` -/
def P14018588585536573897.Spec : Prop :=
  ∀ n, P14018588585536573897.a n = (A369622 n : ℚ)

end A369622

/-! ## A369622.P13228219747186782463

`Δ[A246694(∑[A367057(n)])]`
-/

namespace A369622.P13228219747186782463
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367057 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246694 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A369622.P13228219747186782463

namespace A369622

/-- `Δ[A246694(∑[A367057(n)])]` -/
def P13228219747186782463.Spec : Prop :=
  ∀ n, P13228219747186782463.a n = A369622 n

end A369622

/-!
# A369623: Expansion of (1/x) * Series_Reversion( x / (1/(1-x)^3 + x^3) ).

The programs for A369623, the canonical program `A369623.P12913457440818621408` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369623 has offset 0).

The definition of A369623 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369623.P12913457440818621408

`1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(4*n-6*#+2, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369623

/-- `1/(n+1)*∑{#}[floor(n/3), C(n+1, #)*C(4*n-6*#+2, n-3*#)]` -/
def P12913457440818621408.Spec : Prop :=
  ∀ n, P12913457440818621408.a n = (A369623 n : ℚ)

end A369623

/-! ## A369623.P2704334062950042117

`A064986(∑[∑[A382523(2*n+1)]])`
-/

namespace A369623.P2704334062950042117
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382523 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064986 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A369623.P2704334062950042117

namespace A369623

/-- `A064986(∑[∑[A382523(2*n+1)]])` -/
def P2704334062950042117.Spec : Prop :=
  ∀ n, P2704334062950042117.a n = A369623 n

end A369623

/-!
# A369626: a(n) is the number of permutations of [n] which avoid the patterns 1234, 1324, and 2413.

The programs for A369626, the canonical program `A369626.P17577102465428849684` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369626 has offset 0).

The definition of A369626 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369626.P15353896075552563849

`ogf((1-6x+11x^2-6x^3+x^4)/(1-7x+16x^2-14x^3+4x^4))`
-/

namespace A369626.P15353896075552563849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 11, -6, 1] [1, -7, 16, -14, 4] n

end

end A369626.P15353896075552563849

namespace A369626

/-- `ogf((1-6x+11x^2-6x^3+x^4)/(1-7x+16x^2-14x^3+4x^4))` -/
def P15353896075552563849.Spec : Prop :=
  ∀ n, P15353896075552563849.a n = A369626 n

/-- Found by the tactic `generating_function`. -/
theorem P15353896075552563849.correct : P15353896075552563849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A369626, Nat.add_sub_cancel, A369626.P15353896075552563849.a, A369626.P17577102465428849684.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A369626

/-! ## A369626.P17577102465428849684

`7*a(n-1)-16*a(n-2)+14*a(n-3)-4*a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=6, a(4)=21`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369626

/-- `7*a(n-1)-16*a(n-2)+14*a(n-3)-4*a(n-4)` -/
def P17577102465428849684.Spec : Prop :=
  ∀ n, P17577102465428849684.a n = A369626 n

theorem P17577102465428849684.correct : P17577102465428849684.Spec := by
  intro n
  simp only [A369626]

end A369626

/-! ## A369626.P11108149345369572591

`A294815(n)-A359326(A189281(n))`
-/

namespace A369626.P11108149345369572591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294815 n - A359326 (A189281 n).toNat

end

end A369626.P11108149345369572591

namespace A369626

/-- `A294815(n)-A359326(A189281(n))` -/
def P11108149345369572591.Spec : Prop :=
  ∀ n, P11108149345369572591.a n = A369626 n

end A369626

/-!
# A369627: Expansion of 1/(1 - x^2/(1-9*x)^(1/3)).

The programs for A369627, there is no canonical definition to state claims against.
-/

/-! ## A369627.P17720101947158427902

`A141099(A150751(n))`
-/

namespace A369627.P17720101947158427902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141099 (A150751 n).toNat

end

end A369627.P17720101947158427902

/-! ## A369627.P2254001732533705260

`A081753(A260530(n))`
-/

namespace A369627.P2254001732533705260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081753 (A260530 n).toNat

end

end A369627.P2254001732533705260

/-!
# A369628: Number of solutions to k_1 + 2*k_2 + ... + n*k_n = 1, where k_i are from {-1,0,1}, i=1..n.

The programs for A369628, there is no canonical definition to state claims against.
-/

/-! ## A369628.P978547555887071110

`A061197(C(1+∑[n+1], 2)+n)`
-/

namespace A369628.P978547555887071110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061197 (Nat.choose (1 + ∑ j ∈ Finset.range (n + 1), f1 j) 2 + n)

end

end A369628.P978547555887071110

/-!
# A369630: Expansion of (1/x) * Series_Reversion( x * (1/(1+x^3) - x) ).

The programs for A369630, the canonical program `A369630.P5949023874191087173` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369630 has offset 0).

The definition of A369630 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369630.P5949023874191087173

`1/(n+1)*∑{#}[floor(n/3), C(2*n-3*#+1, #)*C(2*n-3*#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369630

/-- `1/(n+1)*∑{#}[floor(n/3), C(2*n-3*#+1, #)*C(2*n-3*#, n)]` -/
def P5949023874191087173.Spec : Prop :=
  ∀ n, P5949023874191087173.a n = (A369630 n : ℚ)

end A369630

/-! ## A369630.P8480631744812410749

`A324424(A246080(n+1))+A192540(n+1)`
-/

namespace A369630.P8480631744812410749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324424 (A246080 (n + 1)).toNat + A192540 (n + 1)

end

end A369630.P8480631744812410749

namespace A369630

/-- `A324424(A246080(n+1))+A192540(n+1)` -/
def P8480631744812410749.Spec : Prop :=
  ∀ n, P8480631744812410749.a n = A369630 n

end A369630

/-! ## A369630.P11532489592513862464

`A353480(A015518(n+2))+A192540(n+1)`
-/

namespace A369630.P11532489592513862464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353480 (A015518 (n + 2)).toNat + A192540 (n + 1)

end

end A369630.P11532489592513862464

namespace A369630

/-- `A353480(A015518(n+2))+A192540(n+1)` -/
def P11532489592513862464.Spec : Prop :=
  ∀ n, P11532489592513862464.a n = A369630 n

end A369630

/-! ## A369630.P9754939462346159649

`A359550(A333930(n+4))+A192540(n+1)`
-/

namespace A369630.P9754939462346159649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 (A333930 (n + 4)).toNat + A192540 (n + 1)

end

end A369630.P9754939462346159649

namespace A369630

/-- `A359550(A333930(n+4))+A192540(n+1)` -/
def P9754939462346159649.Spec : Prop :=
  ∀ n, P9754939462346159649.a n = A369630 n

end A369630

/-!
# A369631: Expansion of (1/x) * Series_Reversion( x * (1/(1+x^4) - x) ).

The programs for A369631, the canonical program `A369631.P8382499302643622017` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369631 has offset 0).

The definition of A369631 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369631.P8382499302643622017

`1/(n+1)*∑{#}[floor(n/4), C(2*n-4*#+1, #)*C(2*n-4*#, n)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369631

/-- `1/(n+1)*∑{#}[floor(n/4), C(2*n-4*#+1, #)*C(2*n-4*#, n)]` -/
def P8382499302643622017.Spec : Prop :=
  ∀ n, P8382499302643622017.a n = (A369631 n : ℚ)

end A369631

/-! ## A369631.P9800202607238544189

`A366054(n)+A288314(A000108(n))`
-/

namespace A369631.P9800202607238544189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366054 n + A288314 (A000108 n).toNat

end

end A369631.P9800202607238544189

namespace A369631

/-- `A366054(n)+A288314(A000108(n))` -/
def P9800202607238544189.Spec : Prop :=
  ∀ n, P9800202607238544189.a n = A369631 n

end A369631

/-! ## A369631.P2596288877263051827

`A366073(A366025(n))+A366054(n)`
-/

namespace A369631.P2596288877263051827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366073 (A366025 n).toNat + A366054 n

end

end A369631.P2596288877263051827

namespace A369631

/-- `A366073(A366025(n))+A366054(n)` -/
def P2596288877263051827.Spec : Prop :=
  ∀ n, P2596288877263051827.a n = A369631 n

end A369631

/-! ## A369631.P3359099307021354567

`A366073(A366042(n))+A366054(n)`
-/

namespace A369631.P3359099307021354567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366073 (A366042 n).toNat + A366054 n

end

end A369631.P3359099307021354567

namespace A369631

/-- `A366073(A366042(n))+A366054(n)` -/
def P3359099307021354567.Spec : Prop :=
  ∀ n, P3359099307021354567.a n = A369631 n

end A369631

/-!
# A369636: Powerful numbers k that are neither prime powers nor products of primorials.

The programs for A369636, there is no canonical definition to state claims against.
-/

/-! ## A369636.P3529693315446889425

`∪[A369417(1+n), A369420(n+1)]`
-/

namespace A369636.P3529693315446889425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369417 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A369636.P3529693315446889425

/-! ## A369636.P16316060524285578931

`∪[A387620(n+1), A387958(n+1)]`
-/

namespace A369636.P16316060524285578931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387620 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A369636.P16316060524285578931

/-! ## A369636.P12565660336528807339

`∩[A001694(n+1), A367268(n+1)]`
-/

namespace A369636.P12565660336528807339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369636.P12565660336528807339

/-! ## A369636.P18411226885681113973

`∩[A286708(n+1), A367268(n+1)]`
-/

namespace A369636.P18411226885681113973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367268 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369636.P18411226885681113973

/-! ## A369636.P423143091029068399

`filter[A367268(n+1), A112526(#)]`
-/

namespace A369636.P423143091029068399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367268 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A369636.P423143091029068399

/-!
# A369637: a(n) = 1 if the maximal digit in the primorial base representation of n' is less than the maximal exponent in the prime factorization of n, where n' stands for the arithmetic derivative of n, A003415.

The programs for A369637, the canonical program `A369637.P15149140794816604274` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369637 has offset 1).

The definition of A369637 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369637.P17574421162578094307

`Δ[fp[A351098(n+1)]]`
-/

namespace A369637.P17574421162578094307
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351098 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A369637.P17574421162578094307

namespace A369637

/-- `Δ[fp[A351098(n+1)]]` -/
def P17574421162578094307.Spec : Prop :=
  ∀ n, P17574421162578094307.a n = A369637 (n + 1)

end A369637

/-! ## A369637.P2856133363708248081

`char[A351098(1+n)-1]`
-/

namespace A369637.P2856133363708248081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351098 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369637.P2856133363708248081

namespace A369637

/-- `char[A351098(1+n)-1]` -/
def P2856133363708248081.Spec : Prop :=
  ∀ n, (P2856133363708248081.a n : ℤ) = A369637 (n + 1)

end A369637

/-! ## A369637.P7206844231347879943

`char[lt[A351097(1+n), 0]]`
-/

namespace A369637.P7206844231347879943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351097 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A369637.P7206844231347879943

namespace A369637

/-- `char[lt[A351097(1+n), 0]]` -/
def P7206844231347879943.Spec : Prop :=
  ∀ n, (P7206844231347879943.a n : ℤ) = A369637 (n + 1)

end A369637

/-! ## A369637.P15149140794816604274

`-floor(A351097(n+1)/(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A369637

/-- `-floor(A351097(n+1)/(n+1))` -/
def P15149140794816604274.Spec : Prop :=
  ∀ n, P15149140794816604274.a n = A369637 (n + 1)

theorem P15149140794816604274.correct : P15149140794816604274.Spec := by
  intro n
  simp only [A369637, Nat.add_sub_cancel]

end A369637

/-! ## A369637.P7783616989463098288

`A371270(floor(A351097(n+1)/(n+1))+1)`
-/

namespace A369637.P7783616989463098288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371270 (⌊(A351097 (n + 1) : ℚ) / (n + 1 : ℚ)⌋ + 1).toNat

end

end A369637.P7783616989463098288

namespace A369637

/-- `A371270(floor(A351097(n+1)/(n+1))+1)` -/
def P7783616989463098288.Spec : Prop :=
  ∀ n, P7783616989463098288.a n = A369637 (n + 1)

end A369637

/-!
# A369638: The n-th arithmetic derivative of 2^7.

The programs for A369638, there is no canonical definition to state claims against.
-/

/-! ## A369638.P3779304299568715450

`A003415(a(n-1))` with `a(0)=128`
-/

namespace A369638.P3779304299568715450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [128] fun n a =>
  A003415 (a (n - 1)).toNat

end

end A369638.P3779304299568715450

/-!
# A369639: Numbers k, not squarefree, such that the maximal digit in the primorial base representation of k' is <= 3, where k' stands for the arithmetic derivative of k, A003415.

The programs for A369639, there is no canonical definition to state claims against.
-/

/-! ## A369639.P16034143828500817693

`A013929(comp[A385715(3*n+5)-A397672(n+1)]+1)`
-/

namespace A369639.P16034143828500817693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385715 (3 * n + 5) - A397672 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A369639.P16034143828500817693

/-! ## A369639.P16478518911013503862

`A013929(lt[A224076(2*n+1), A080464(3*n)])`
-/

namespace A369639.P16478518911013503862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224076 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080464 (3 * n + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A369639.P16478518911013503862

/-! ## A369639.P4413589295666485675

`A013929(lt[A340312(n+3), A336485(n+4)])`
-/

namespace A369639.P4413589295666485675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340312 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336485 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A369639.P4413589295666485675

/-! ## A369639.P13926595495109482571

`A013929(lt[A104030(n), A379105(2*n)])`
-/

namespace A369639.P13926595495109482571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104030 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379105 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013929 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A369639.P13926595495109482571

/-!
# A369640: a(n) = 1 if n is composite and n' is a sum of distinct primorial numbers, otherwise 0, where n' stands for the arithmetic derivative of n, A003415.

The programs for A369640, the canonical program `A369640.P17833824119433621960` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369640 has offset 0).

The definition of A369640 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369640.P4106564078823909664

`char[A369641(1+n)]`
-/

namespace A369640.P4106564078823909664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369641 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369640.P4106564078823909664

namespace A369640

/-- `char[A369641(1+n)]` -/
def P4106564078823909664.Spec : Prop :=
  ∀ n, (P4106564078823909664.a n : ℤ) = A369640 n

end A369640

/-! ## A369640.P17833824119433621960

`char[∩[A002808(n+1), A341518(n+1)]]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A369640

/-- `char[∩[A002808(n+1), A341518(n+1)]]` -/
def P17833824119433621960.Spec : Prop :=
  ∀ n, (P17833824119433621960.a n : ℤ) = A369640 n

theorem P17833824119433621960.correct : P17833824119433621960.Spec := by
  intro n
  simp only [A369640]

end A369640

/-! ## A369640.P3082267973249589885

`and(1, A126306(A123125(n+3)))`
-/

namespace A369640.P3082267973249589885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A126306 (A123125 (n + 3)).toNat)

end

end A369640.P3082267973249589885

namespace A369640

/-- `and(1, A126306(A123125(n+3)))` -/
def P3082267973249589885.Spec : Prop :=
  ∀ n, P3082267973249589885.a n = A369640 n

end A369640

/-! ## A369640.P6604829423429836016

`and(A373096(n), A374925(n))`
-/

namespace A369640.P6604829423429836016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A373096 n) (A374925 n)

end

end A369640.P6604829423429836016

namespace A369640

/-- `and(A373096(n), A374925(n))` -/
def P6604829423429836016.Spec : Prop :=
  ∀ n, P6604829423429836016.a n = A369640 n

end A369640

/-! ## A369640.P12078488081464015767

`and(A037801(n+1), A374925(n))`
-/

namespace A369640.P12078488081464015767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A037801 (n + 1)) (A374925 n)

end

end A369640.P12078488081464015767

namespace A369640

/-- `and(A037801(n+1), A374925(n))` -/
def P12078488081464015767.Spec : Prop :=
  ∀ n, P12078488081464015767.a n = A369640 n

end A369640

/-!
# A369641: Composite numbers k such that k' is a sum of distinct primorial numbers, where k' stands for the arithmetic derivative of k, A003415.

The programs for A369641, the canonical program `A369641.P12796366741491319789` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369641 has offset 1).

The definition of A369641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 285 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369641.P2316275169643547804

`filter[A305810(n+1), A369640(#)]`
-/

namespace A369641.P2316275169643547804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P2316275169643547804

namespace A369641

/-- `filter[A305810(n+1), A369640(#)]` -/
def P2316275169643547804.Spec : Prop :=
  ∀ n, P2316275169643547804.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P16374300831250526987

`filter[A305894(n+1), A369640(#)]`
-/

namespace A369641.P16374300831250526987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P16374300831250526987

namespace A369641

/-- `filter[A305894(n+1), A369640(#)]` -/
def P16374300831250526987.Spec : Prop :=
  ∀ n, P16374300831250526987.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P12796366741491319789

`filter[A341518(n+1), A369640(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A369641

/-- `filter[A341518(n+1), A369640(#)]` -/
def P12796366741491319789.Spec : Prop :=
  ∀ n, P12796366741491319789.a n = A369641 (n + 1)

theorem P12796366741491319789.correct : P12796366741491319789.Spec := by
  intro n
  simp only [A369641, Nat.add_sub_cancel]

end A369641

/-! ## A369641.P8040050589570883717

`filter[A305904(n+1), A369640(#)]`
-/

namespace A369641.P8040050589570883717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P8040050589570883717

namespace A369641

/-- `filter[A305904(n+1), A369640(#)]` -/
def P8040050589570883717.Spec : Prop :=
  ∀ n, P8040050589570883717.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P615758317076367729

`filter[A305903(n+1), A369640(#)]`
-/

namespace A369641.P615758317076367729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P615758317076367729

namespace A369641

/-- `filter[A305903(n+1), A369640(#)]` -/
def P615758317076367729.Spec : Prop :=
  ∀ n, P615758317076367729.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P11872887103997068172

`filter[A319705(n+1), A369640(#)]`
-/

namespace A369641.P11872887103997068172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319705 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P11872887103997068172

namespace A369641

/-- `filter[A319705(n+1), A369640(#)]` -/
def P11872887103997068172.Spec : Prop :=
  ∀ n, P11872887103997068172.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P1806715385815145981

`filter[A305800(n+1), A369640(#)]`
-/

namespace A369641.P1806715385815145981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305800 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P1806715385815145981

namespace A369641

/-- `filter[A305800(n+1), A369640(#)]` -/
def P1806715385815145981.Spec : Prop :=
  ∀ n, P1806715385815145981.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P10153305801359423326

`filter[A305801(n+1), A369640(#)]`
-/

namespace A369641.P10153305801359423326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P10153305801359423326

namespace A369641

/-- `filter[A305801(n+1), A369640(#)]` -/
def P10153305801359423326.Spec : Prop :=
  ∀ n, P10153305801359423326.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P11168540430490020961

`filter[A305890(n+1), A369640(#)]`
-/

namespace A369641.P11168540430490020961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P11168540430490020961

namespace A369641

/-- `filter[A305890(n+1), A369640(#)]` -/
def P11168540430490020961.Spec : Prop :=
  ∀ n, P11168540430490020961.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P12624904437916027043

`filter[A305900(n+1), A369640(#)]`
-/

namespace A369641.P12624904437916027043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P12624904437916027043

namespace A369641

/-- `filter[A305900(n+1), A369640(#)]` -/
def P12624904437916027043.Spec : Prop :=
  ∀ n, P12624904437916027043.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P2988154874165777424

`filter[A305976(n+1), A369640(#)]`
-/

namespace A369641.P2988154874165777424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P2988154874165777424

namespace A369641

/-- `filter[A305976(n+1), A369640(#)]` -/
def P2988154874165777424.Spec : Prop :=
  ∀ n, P2988154874165777424.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P8783212303255186338

`filter[A305979(n+1), A369640(#)]`
-/

namespace A369641.P8783212303255186338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P8783212303255186338

namespace A369641

/-- `filter[A305979(n+1), A369640(#)]` -/
def P8783212303255186338.Spec : Prop :=
  ∀ n, P8783212303255186338.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P10217397349678473506

`filter[A319704(n+1), A369640(#)]`
-/

namespace A369641.P10217397349678473506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P10217397349678473506

namespace A369641

/-- `filter[A319704(n+1), A369640(#)]` -/
def P10217397349678473506.Spec : Prop :=
  ∀ n, P10217397349678473506.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P13110666625110088387

`filter[A319707(n+1), A369640(#)]`
-/

namespace A369641.P13110666625110088387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P13110666625110088387

namespace A369641

/-- `filter[A319707(n+1), A369640(#)]` -/
def P13110666625110088387.Spec : Prop :=
  ∀ n, P13110666625110088387.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P9111243873850173281

`filter[A331304(n+1), A369640(#)]`
-/

namespace A369641.P9111243873850173281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331304 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P9111243873850173281

namespace A369641

/-- `filter[A331304(n+1), A369640(#)]` -/
def P9111243873850173281.Spec : Prop :=
  ∀ n, P9111243873850173281.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P11895991739860811267

`filter[A379000(n+1), A369640(#)]`
-/

namespace A369641.P11895991739860811267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379000 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P11895991739860811267

namespace A369641

/-- `filter[A379000(n+1), A369640(#)]` -/
def P11895991739860811267.Spec : Prop :=
  ∀ n, P11895991739860811267.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P7870904050819430243

`filter[A305901(n+1), A369640(#)]`
-/

namespace A369641.P7870904050819430243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305901 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P7870904050819430243

namespace A369641

/-- `filter[A305901(n+1), A369640(#)]` -/
def P7870904050819430243.Spec : Prop :=
  ∀ n, P7870904050819430243.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P16121813817275288557

`filter[A302780(n+1), A369640(#)]`
-/

namespace A369641.P16121813817275288557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302780 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369641.P16121813817275288557

namespace A369641

/-- `filter[A302780(n+1), A369640(#)]` -/
def P16121813817275288557.Spec : Prop :=
  ∀ n, P16121813817275288557.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P1227857530772169879

`filter[A341518(n+2), A066247(#)]`
-/

namespace A369641.P1227857530772169879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341518 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A369641.P1227857530772169879

namespace A369641

/-- `filter[A341518(n+2), A066247(#)]` -/
def P1227857530772169879.Spec : Prop :=
  ∀ n, P1227857530772169879.a n = A369641 (n + 1)

end A369641

/-! ## A369641.P13962173835597821999

`filter[A341518(n+3), A005171(#)]`
-/

namespace A369641.P13962173835597821999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341518 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A369641.P13962173835597821999

namespace A369641

/-- `filter[A341518(n+3), A005171(#)]` -/
def P13962173835597821999.Spec : Prop :=
  ∀ n, P13962173835597821999.a n = A369641 (n + 1)

end A369641

/-!
# A369642: Composite numbers k, not squarefree semiprimes, such that k' is a sum of distinct primorial numbers, where k' stands for the arithmetic derivative of k, A003415.

The programs for A369642, there is no canonical definition to state claims against.
-/

/-! ## A369642.P323932436190478659

`filter[A066423(n+1), A369640(#)]`
-/

namespace A369642.P323932436190478659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066423 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369642.P323932436190478659

/-! ## A369642.P10418794038613810178

`filter[A210994(n+1), A369640(#)]`
-/

namespace A369642.P10418794038613810178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210994 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369642.P10418794038613810178

/-! ## A369642.P15907776074857039037

`filter[A246716(n+1), A369640(#)]`
-/

namespace A369642.P15907776074857039037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246716 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369642.P15907776074857039037

/-! ## A369642.P5292542031130442592

`filter[A289553(n+1), A369640(#)]`
-/

namespace A369642.P5292542031130442592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289553 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369640 (f1 j).toNat = 1) n)

end

end A369642.P5292542031130442592

/-! ## A369642.P13692581218234398411

`∩[A066423(n+1), A341518(n+1)]`
-/

namespace A369642.P13692581218234398411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341518 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369642.P13692581218234398411

/-! ## A369642.P15372608275794720873

`∩[A066423(n+1), A369641(n+1)]`
-/

namespace A369642.P15372608275794720873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066423 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369642.P15372608275794720873

/-! ## A369642.P5635577910349156270

`∩[A210994(n+1), A369641(n+1)]`
-/

namespace A369642.P5635577910349156270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210994 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369642.P5635577910349156270

/-! ## A369642.P5357717683283446155

`∩[A246716(n+1), A369641(n+1)]`
-/

namespace A369642.P5357717683283446155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246716 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369642.P5357717683283446155

/-! ## A369642.P13799781440601265669

`∩[A289553(n+1), A369641(n+1)]`
-/

namespace A369642.P13799781440601265669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289553 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369642.P13799781440601265669

/-!
# A369643: a(n) = 1 if n' / gcd(n,n') is a multiple of 3, otherwise 0. Here n' stands for the arithmetic derivative of n, A003415.

The programs for A369643, the canonical program `A369643.P13743877449333020422` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369643 has offset 1).

The definition of A369643 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369643.P13743877449333020422

`A079978(A083345(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A369643

/-- `A079978(A083345(n+1))` -/
def P13743877449333020422.Spec : Prop :=
  ∀ n, P13743877449333020422.a n = A369643 (n + 1)

theorem P13743877449333020422.correct : P13743877449333020422.Spec := by
  intro n
  simp only [A369643, Nat.add_sub_cancel]

end A369643

/-! ## A369643.P11306215474236130544

`Δ[fp[A369644(n+1)]]`
-/

namespace A369643.P11306215474236130544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A369643.P11306215474236130544

namespace A369643

/-- `Δ[fp[A369644(n+1)]]` -/
def P11306215474236130544.Spec : Prop :=
  ∀ n, P11306215474236130544.a n = A369643 (n + 1)

end A369643

/-! ## A369643.P16407529010911193462

`char[A369644(1+n)-1]`
-/

namespace A369643.P16407529010911193462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369643.P16407529010911193462

namespace A369643

/-- `char[A369644(1+n)-1]` -/
def P16407529010911193462.Spec : Prop :=
  ∀ n, (P16407529010911193462.a n : ℤ) = A369643 (n + 1)

end A369643

/-! ## A369643.P8410593270511159206

`C(gcd(3, A083345(n+1)), 3)`
-/

namespace A369643.P8410593270511159206
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Int.gcd 3 (A083345 (n + 1))) 3

end

end A369643.P8410593270511159206

namespace A369643

/-- `C(gcd(3, A083345(n+1)), 3)` -/
def P8410593270511159206.Spec : Prop :=
  ∀ n, (P8410593270511159206.a n : ℤ) = A369643 (n + 1)

end A369643

/-! ## A369643.P7716992757293532042

`val(3+∑{d}[n+1, A369068(#)]², 3)`
-/

namespace A369643.P7716992757293532042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (3 + (∑ d ∈ Nat.divisors (f1 n), A369068 d) ^ 2).toNat 3

end

end A369643.P7716992757293532042

namespace A369643

/-- `val(3+∑{d}[n+1, A369068(#)]², 3)` -/
def P7716992757293532042.Spec : Prop :=
  ∀ n, (P7716992757293532042.a n : ℤ) = A369643 (n + 1)

end A369643

/-! ## A369643.P14167775102245835560

`A359430(3*A083345(1+n))`
-/

namespace A369643.P14167775102245835560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 (3 * A083345 (1 + n)).toNat

end

end A369643.P14167775102245835560

namespace A369643

/-- `A359430(3*A083345(1+n))` -/
def P14167775102245835560.Spec : Prop :=
  ∀ n, P14167775102245835560.a n = A369643 (n + 1)

end A369643

/-! ## A369643.P11029133467949223694

`A000384(A083345(n+1)+1)%3`
-/

namespace A369643.P11029133467949223694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000384 (A083345 (n + 1) + 1).toNat) 3

end

end A369643.P11029133467949223694

namespace A369643

/-- `A000384(A083345(n+1)+1)%3` -/
def P11029133467949223694.Spec : Prop :=
  ∀ n, P11029133467949223694.a n = A369643 (n + 1)

end A369643

/-! ## A369643.P4895450487402347129

`A373483(A354091(n+1))`
-/

namespace A369643.P4895450487402347129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373483 (A354091 (n + 1)).toNat

end

end A369643.P4895450487402347129

namespace A369643

/-- `A373483(A354091(n+1))` -/
def P4895450487402347129.Spec : Prop :=
  ∀ n, P4895450487402347129.a n = A369643 (n + 1)

end A369643

/-! ## A369643.P13367872769724935831

`A057078(A083345(n+1)²)`
-/

namespace A369643.P13367872769724935831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057078 (A083345 (n + 1) ^ 2).toNat

end

end A369643.P13367872769724935831

namespace A369643

/-- `A057078(A083345(n+1)²)` -/
def P13367872769724935831.Spec : Prop :=
  ∀ n, P13367872769724935831.a n = A369643 (n + 1)

end A369643

/-! ## A369643.P18326383140995289617

`A267418(A083345(n+1)+n²)`
-/

namespace A369643.P18326383140995289617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267418 (A083345 (n + 1) + (n ^ 2 : ℤ)).toNat

end

end A369643.P18326383140995289617

namespace A369643

/-- `A267418(A083345(n+1)+n²)` -/
def P18326383140995289617.Spec : Prop :=
  ∀ n, P18326383140995289617.a n = A369643 (n + 1)

end A369643

/-!
# A369644: Positions of multiples of 3 in A083345.

The programs for A369644, the canonical program `A369644.P3309709740746332705` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369644 has offset 1).

The definition of A369644 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369644.P3309709740746332705

`lt[0, A369643(n+1)]+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A369644

/-- `lt[0, A369643(n+1)]+1` -/
def P3309709740746332705.Spec : Prop :=
  ∀ n, (P3309709740746332705.a n : ℤ) = A369644 (n + 1)

theorem P3309709740746332705.correct : P3309709740746332705.Spec := by
  intro n
  simp only [A369644, Nat.add_sub_cancel]

end A369644

/-! ## A369644.P14677988039507885504

`lt[1, gcd(3, A083345(n+1))]+1`
-/

namespace A369644.P14677988039507885504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A083345 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A369644.P14677988039507885504

namespace A369644

/-- `lt[1, gcd(3, A083345(n+1))]+1` -/
def P14677988039507885504.Spec : Prop :=
  ∀ n, (P14677988039507885504.a n : ℤ) = A369644 (n + 1)

end A369644

/-! ## A369644.P14013859943310689863

`record[1+A369643(n+2)*(n+1)]`
-/

namespace A369644.P14013859943310689863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A369643 (n + 2) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A369644.P14013859943310689863

namespace A369644

/-- `record[1+A369643(n+2)*(n+1)]` -/
def P14013859943310689863.Spec : Prop :=
  ∀ n, P14013859943310689863.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P628767708917958492

`record[A000027(n+1)*A369643(n+1)]`
-/

namespace A369644.P628767708917958492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) * A369643 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A369644.P628767708917958492

namespace A369644

/-- `record[A000027(n+1)*A369643(n+1)]` -/
def P628767708917958492.Spec : Prop :=
  ∀ n, P628767708917958492.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P1727533518769914075

`filter[A305980(n+1), A369643(#)]`
-/

namespace A369644.P1727533518769914075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P1727533518769914075

namespace A369644

/-- `filter[A305980(n+1), A369643(#)]` -/
def P1727533518769914075.Spec : Prop :=
  ∀ n, P1727533518769914075.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P3757646512167554649

`filter[A327863(n+2), A369643(#)]`
-/

namespace A369644.P3757646512167554649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P3757646512167554649

namespace A369644

/-- `filter[A327863(n+2), A369643(#)]` -/
def P3757646512167554649.Spec : Prop :=
  ∀ n, P3757646512167554649.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P13777257570864966806

`filter[A018252(n+1), A369643(#)]`
-/

namespace A369644.P13777257570864966806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P13777257570864966806

namespace A369644

/-- `filter[A018252(n+1), A369643(#)]` -/
def P13777257570864966806.Spec : Prop :=
  ∀ n, P13777257570864966806.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P11798416078220598366

`filter[A141468(n+2), A369643(#)]`
-/

namespace A369644.P11798416078220598366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P11798416078220598366

namespace A369644

/-- `filter[A141468(n+2), A369643(#)]` -/
def P11798416078220598366.Spec : Prop :=
  ∀ n, P11798416078220598366.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P15145751541829941041

`filter[A222307(2*n+1), A369643(#)]`
-/

namespace A369644.P15145751541829941041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P15145751541829941041

namespace A369644

/-- `filter[A222307(2*n+1), A369643(#)]` -/
def P15145751541829941041.Spec : Prop :=
  ∀ n, P15145751541829941041.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P12121480906129599519

`filter[A074232(n+1), A369643(#)]`
-/

namespace A369644.P12121480906129599519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074232 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P12121480906129599519

namespace A369644

/-- `filter[A074232(n+1), A369643(#)]` -/
def P12121480906129599519.Spec : Prop :=
  ∀ n, P12121480906129599519.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P611397396731635358

`filter[A257586(n+1), A369643(#)]`
-/

namespace A369644.P611397396731635358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P611397396731635358

namespace A369644

/-- `filter[A257586(n+1), A369643(#)]` -/
def P611397396731635358.Spec : Prop :=
  ∀ n, P611397396731635358.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P14701719860995974821

`filter[A056653(n+1), A369643(#)]`
-/

namespace A369644.P14701719860995974821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P14701719860995974821

namespace A369644

/-- `filter[A056653(n+1), A369643(#)]` -/
def P14701719860995974821.Spec : Prop :=
  ∀ n, P14701719860995974821.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P8410395321238958396

`filter[A065090(n+1), A369643(#)]`
-/

namespace A369644.P8410395321238958396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P8410395321238958396

namespace A369644

/-- `filter[A065090(n+1), A369643(#)]` -/
def P8410395321238958396.Spec : Prop :=
  ∀ n, P8410395321238958396.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P1212960581490514266

`filter[A171581(n+1), A369643(#)]`
-/

namespace A369644.P1212960581490514266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P1212960581490514266

namespace A369644

/-- `filter[A171581(n+1), A369643(#)]` -/
def P1212960581490514266.Spec : Prop :=
  ∀ n, P1212960581490514266.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P14686649060325888425

`filter[A338924(n+1), A369643(#)]`
-/

namespace A369644.P14686649060325888425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P14686649060325888425

namespace A369644

/-- `filter[A338924(n+1), A369643(#)]` -/
def P14686649060325888425.Spec : Prop :=
  ∀ n, P14686649060325888425.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P11570824397195131876

`filter[A173905(n+2), A369643(#)]`
-/

namespace A369644.P11570824397195131876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P11570824397195131876

namespace A369644

/-- `filter[A173905(n+2), A369643(#)]` -/
def P11570824397195131876.Spec : Prop :=
  ∀ n, P11570824397195131876.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P17345324634144888709

`filter[A073900(n+1), A369643(#)]`
-/

namespace A369644.P17345324634144888709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P17345324634144888709

namespace A369644

/-- `filter[A073900(n+1), A369643(#)]` -/
def P17345324634144888709.Spec : Prop :=
  ∀ n, P17345324634144888709.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P7989374141402420550

`filter[A073899(n+1), A369643(#)]`
-/

namespace A369644.P7989374141402420550
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P7989374141402420550

namespace A369644

/-- `filter[A073899(n+1), A369643(#)]` -/
def P7989374141402420550.Spec : Prop :=
  ∀ n, P7989374141402420550.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P15067263074127211515

`filter[A121543(n+1), A369643(#)]`
-/

namespace A369644.P15067263074127211515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121543 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P15067263074127211515

namespace A369644

/-- `filter[A121543(n+1), A369643(#)]` -/
def P15067263074127211515.Spec : Prop :=
  ∀ n, P15067263074127211515.a n = A369644 (n + 1)

end A369644

/-! ## A369644.P1892352633709275291

`filter[A275974(n+2), A369643(#)]`
-/

namespace A369644.P1892352633709275291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275974 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369643 (f1 j).toNat = 1) n)

end

end A369644.P1892352633709275291

namespace A369644

/-- `filter[A275974(n+2), A369643(#)]` -/
def P1892352633709275291.Spec : Prop :=
  ∀ n, P1892352633709275291.a n = A369644 (n + 1)

end A369644

/-!
# A369645: Numbers k for which the difference A051903(k) - A328114(k) reaches a new maximum in range 1..k, where A051903 is the maximal exponent in the prime factorization of n, and A328114 is the maximal digit in the primorial base expansion of n.

The programs for A369645, there is no canonical definition to state claims against.
-/

/-! ## A369645.P538298755972414361

`A081294(n)*A293980(A054514(n+1))`
-/

namespace A369645.P538298755972414361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081294 n * A293980 (A054514 (n + 1)).toNat

end

end A369645.P538298755972414361

/-! ## A369645.P7414425665273757659

`A062570(∏[∑[A238279(n)]])`
-/

namespace A369645.P7414425665273757659
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238279 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062570 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A369645.P7414425665273757659

/-! ## A369645.P8233238684671456542

`∏[A023135(Δ[A109154(n)])]`
-/

namespace A369645.P8233238684671456542
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109154 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023135 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A369645.P8233238684671456542

/-!
# A369646: Numbers k such that the difference A051903(k) - A328114(A003415(k)) reaches a new maximum in range 1..k, where A051903 is the maximal exponent in the prime factorization of n, A328114 is the maximal digit in the primorial base expansion of n, and A003415 is the arithmetic derivative.

The programs for A369646, there is no canonical definition to state claims against.
-/

/-! ## A369646.P8285327593757872039

`A100631(A027705(n+1))`
-/

namespace A369646.P8285327593757872039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100631 (A027705 (n + 1)).toNat

end

end A369646.P8285327593757872039

/-!
# A369647: Nonzero numbers k in A341518 for which A051903(k) attains novel values.

The programs for A369647, there is no canonical definition to state claims against.
-/

/-! ## A369647.P15780742794909499269

`∑[9+A056851(a(n-1))]` with `a(0)=1, a(1)=1, a(2)=7, a(3)=7`
-/

namespace A369647.P15780742794909499269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7, 7] fun n f1 =>
  9 + A056851 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369647.P15780742794909499269

/-!
# A369649: Numbers k in A276156 (sums of distinct primorial numbers) where the maximal exponent in the prime factorization of k attains a novel value.

The programs for A369649, there is no canonical definition to state claims against.
-/

/-! ## A369649.P15189908340902609251

`A276156(A369648(n+1))`
-/

namespace A369649.P15189908340902609251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276156 (A369648 (n + 1)).toNat

end

end A369649.P15189908340902609251

/-! ## A369649.P7688731794440569332

`A194459(A078531(n)-A101268(n))`
-/

namespace A369649.P7688731794440569332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194459 (A078531 n - A101268 n).toNat

end

end A369649.P7688731794440569332

/-!
# A369650: Numbers k such that A003415(k) = A276085(k), where A003415 is the arithmetic derivative, and A276085 is the primorial base log-function.

The programs for A369650, there is no canonical definition to state claims against.
-/

/-! ## A369650.P4690274351444705359

`A391865(A008812(n))`
-/

namespace A369650.P4690274351444705359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391865 (A008812 n).toNat

end

end A369650.P4690274351444705359

/-!
# A369653: a(n) = 1 if A327860(n) is a multiple of 3, otherwise 0, where A327860 is the arithmetic derivative of the primorial base exp-function.

The programs for A369653, the canonical program `A369653.P5991875843094545787` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369653 has offset 0).

The definition of A369653 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369653.P7834322143893555885

`A359430(A276086(n))`
-/

namespace A369653.P7834322143893555885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 (A276086 n).toNat

end

end A369653.P7834322143893555885

namespace A369653

/-- `A359430(A276086(n))` -/
def P7834322143893555885.Spec : Prop :=
  ∀ n, P7834322143893555885.a n = A369653 n

end A369653

/-! ## A369653.P5991875843094545787

`A079978(A327860(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A369653

/-- `A079978(A327860(n))` -/
def P5991875843094545787.Spec : Prop :=
  ∀ n, P5991875843094545787.a n = A369653 n

theorem P5991875843094545787.correct : P5991875843094545787.Spec := by
  intro n
  simp only [A369653]

end A369653

/-! ## A369653.P2128902540782349026

`char[A369654(n+1)]`
-/

namespace A369653.P2128902540782349026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369654 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369653.P2128902540782349026

namespace A369653

/-- `char[A369654(n+1)]` -/
def P2128902540782349026.Spec : Prop :=
  ∀ n, (P2128902540782349026.a n : ℤ) = A369653 n

end A369653

/-! ## A369653.P6204958417920093078

`C(C(gcd(3, A327860(n)), 2), 3)`
-/

namespace A369653.P6204958417920093078
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose (Int.gcd 3 (A327860 n)) 2) 3

end

end A369653.P6204958417920093078

namespace A369653

/-- `C(C(gcd(3, A327860(n)), 2), 3)` -/
def P6204958417920093078.Spec : Prop :=
  ∀ n, (P6204958417920093078.a n : ℤ) = A369653 n

end A369653

/-! ## A369653.P18349554718317713575

`A000217(A327860(n)+1)%3`
-/

namespace A369653.P18349554718317713575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 (A327860 n + 1).toNat) 3

end

end A369653.P18349554718317713575

namespace A369653

/-- `A000217(A327860(n)+1)%3` -/
def P18349554718317713575.Spec : Prop :=
  ∀ n, P18349554718317713575.a n = A369653 n

end A369653

/-!
# A369654: Positions of multiples of 3 in A327860.

The programs for A369654, the canonical program `A369654.P2538742691615164765` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369654 has offset 1).

The definition of A369654 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369654.P2538742691615164765

`lt[0, A369653(n)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A369654

/-- `lt[0, A369653(n)]` -/
def P2538742691615164765.Spec : Prop :=
  ∀ n, (P2538742691615164765.a n : ℤ) = A369654 (n + 1)

theorem P2538742691615164765.correct : P2538742691615164765.Spec := by
  intro n
  simp only [A369654, Nat.add_sub_cancel]

end A369654

/-! ## A369654.P8256443664700443098

`record[A369653(n+1)*(n+1)]`
-/

namespace A369654.P8256443664700443098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 (n + 1) * (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A369654.P8256443664700443098

namespace A369654

/-- `record[A369653(n+1)*(n+1)]` -/
def P8256443664700443098.Spec : Prop :=
  ∀ n, P8256443664700443098.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P828681478862846621

`lt[2, A040285(A392600(n))]`
-/

namespace A369654.P828681478862846621
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040285 (A392600 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A369654.P828681478862846621

namespace A369654

/-- `lt[2, A040285(A392600(n))]` -/
def P828681478862846621.Spec : Prop :=
  ∀ n, (P828681478862846621.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P2278916905879401176

`filter[A047260(n+1), A369653(#)]`
-/

namespace A369654.P2278916905879401176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P2278916905879401176

namespace A369654

/-- `filter[A047260(n+1), A369653(#)]` -/
def P2278916905879401176.Spec : Prop :=
  ∀ n, P2278916905879401176.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P7482816901200209686

`filter[A047252(n+1), A369653(#)]`
-/

namespace A369654.P7482816901200209686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P7482816901200209686

namespace A369654

/-- `filter[A047252(n+1), A369653(#)]` -/
def P7482816901200209686.Spec : Prop :=
  ∀ n, P7482816901200209686.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P15102575135548350250

`filter[A047263(n+1), A369653(#)]`
-/

namespace A369654.P15102575135548350250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047263 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P15102575135548350250

namespace A369654

/-- `filter[A047263(n+1), A369653(#)]` -/
def P15102575135548350250.Spec : Prop :=
  ∀ n, P15102575135548350250.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P6947302179356727016

`filter[A376919(n), A369653(#)]`
-/

namespace A369654.P6947302179356727016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376919 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P6947302179356727016

namespace A369654

/-- `filter[A376919(n), A369653(#)]` -/
def P6947302179356727016.Spec : Prop :=
  ∀ n, P6947302179356727016.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P17643986478275337328

`filter[A004482(n), A369653(#)]`
-/

namespace A369654.P17643986478275337328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P17643986478275337328

namespace A369654

/-- `filter[A004482(n), A369653(#)]` -/
def P17643986478275337328.Spec : Prop :=
  ∀ n, P17643986478275337328.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P6624270499719930505

`filter[A236348(n), A369653(#)]`
-/

namespace A369654.P6624270499719930505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P6624270499719930505

namespace A369654

/-- `filter[A236348(n), A369653(#)]` -/
def P6624270499719930505.Spec : Prop :=
  ∀ n, P6624270499719930505.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P5767847322216816157

`lt[A327860(n)%3, 1]`
-/

namespace A369654.P5767847322216816157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A327860 n) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A369654.P5767847322216816157

namespace A369654

/-- `lt[A327860(n)%3, 1]` -/
def P5767847322216816157.Spec : Prop :=
  ∀ n, (P5767847322216816157.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P16694868202891535033

`eq[A329684(n), A369653(n)]`
-/

namespace A369654.P16694868202891535033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369654.P16694868202891535033

namespace A369654

/-- `eq[A329684(n), A369653(n)]` -/
def P16694868202891535033.Spec : Prop :=
  ∀ n, (P16694868202891535033.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P17786796996575136084

`eq[A369653(n), A373565(n)]`
-/

namespace A369654.P17786796996575136084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373565 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369654.P17786796996575136084

namespace A369654

/-- `eq[A369653(n), A373565(n)]` -/
def P17786796996575136084.Spec : Prop :=
  ∀ n, (P17786796996575136084.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P299509409572121172

`eq[A121273(n+1), A369653(n)]`
-/

namespace A369654.P299509409572121172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369654.P299509409572121172

namespace A369654

/-- `eq[A121273(n+1), A369653(n)]` -/
def P299509409572121172.Spec : Prop :=
  ∀ n, (P299509409572121172.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P2576165096675139286

`eq[A171624(n+1), A369653(n)]`
-/

namespace A369654.P2576165096675139286
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171624 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369654.P2576165096675139286

namespace A369654

/-- `eq[A171624(n+1), A369653(n)]` -/
def P2576165096675139286.Spec : Prop :=
  ∀ n, (P2576165096675139286.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P17945290946371833545

`eq[A369653(n), A381204(n+2)]`
-/

namespace A369654.P17945290946371833545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381204 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369654.P17945290946371833545

namespace A369654

/-- `eq[A369653(n), A381204(n+2)]` -/
def P17945290946371833545.Spec : Prop :=
  ∀ n, (P17945290946371833545.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P17138610955649782861

`eq[A096285(n+3), A369653(n)]`
-/

namespace A369654.P17138610955649782861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096285 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369653 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369654.P17138610955649782861

namespace A369654

/-- `eq[A096285(n+3), A369653(n)]` -/
def P17138610955649782861.Spec : Prop :=
  ∀ n, (P17138610955649782861.a n : ℤ) = A369654 (n + 1)

end A369654

/-! ## A369654.P6965961181141442227

`filter[A139179(n+1), A369653(#)]`
-/

namespace A369654.P6965961181141442227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139179 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P6965961181141442227

namespace A369654

/-- `filter[A139179(n+1), A369653(#)]` -/
def P6965961181141442227.Spec : Prop :=
  ∀ n, P6965961181141442227.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P14816412841604809977

`filter[A092942(n), A369653(#)]`
-/

namespace A369654.P14816412841604809977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092942 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P14816412841604809977

namespace A369654

/-- `filter[A092942(n), A369653(#)]` -/
def P14816412841604809977.Spec : Prop :=
  ∀ n, P14816412841604809977.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P7133631852106957172

`filter[A057355(2*n+1), A369653(#)]`
-/

namespace A369654.P7133631852106957172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057355 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P7133631852106957172

namespace A369654

/-- `filter[A057355(2*n+1), A369653(#)]` -/
def P7133631852106957172.Spec : Prop :=
  ∀ n, P7133631852106957172.a n = A369654 (n + 1)

end A369654

/-! ## A369654.P7864610582485411768

`filter[A173474(n+1), A369653(#)]`
-/

namespace A369654.P7864610582485411768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173474 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369653 (f1 j).toNat = 1) n)

end

end A369654.P7864610582485411768

namespace A369654

/-- `filter[A173474(n+1), A369653(#)]` -/
def P7864610582485411768.Spec : Prop :=
  ∀ n, P7864610582485411768.a n = A369654 (n + 1)

end A369654

/-!
# A369655: a(n) = 1 if n' is odd and also n'' is odd, otherwise 0, where n' stands for the arithmetic derivative, A003415.

The programs for A369655, the canonical program `A369655.P9734755882445867410` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369655 has offset 0).

The definition of A369655 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A165560, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A369655.P9734755882445867410

`A165560(n)*A165560(A003415(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A369655

/-- `A165560(n)*A165560(A003415(n))` -/
def P9734755882445867410.Spec : Prop :=
  ∀ n, P9734755882445867410.a n = A369655 n

theorem P9734755882445867410.correct : P9734755882445867410.Spec := by
  intro n
  simp only [A369655]

end A369655

/-! ## A369655.P15047781142386027931

`and(A068346(n), A165560(n))`
-/

namespace A369655.P15047781142386027931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A068346 n) (A165560 n)

end

end A369655.P15047781142386027931

namespace A369655

/-- `and(A068346(n), A165560(n))` -/
def P15047781142386027931.Spec : Prop :=
  ∀ n, P15047781142386027931.a n = A369655 n

end A369655

/-! ## A369655.P12612025289776134379

`A165560(A068346(n)%2*n)`
-/

namespace A369655.P12612025289776134379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165560 (Int.tmod (A068346 n) 2 * (n : ℤ)).toNat

end

end A369655.P12612025289776134379

namespace A369655

/-- `A165560(A068346(n)%2*n)` -/
def P12612025289776134379.Spec : Prop :=
  ∀ n, P12612025289776134379.a n = A369655 n

end A369655

/-! ## A369655.P359685077518736916

`A369965(2*A003415(n))`
-/

namespace A369655.P359685077518736916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369965 (2 * A003415 n).toNat

end

end A369655.P359685077518736916

namespace A369655

/-- `A369965(2*A003415(n))` -/
def P359685077518736916.Spec : Prop :=
  ∀ n, P359685077518736916.a n = A369655 n

end A369655

/-! ## A369655.P16976866314516452874

`A370120(n+A168036(n))%2`
-/

namespace A369655.P16976866314516452874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A370120 ((n : ℤ) + A168036 n).toNat) 2

end

end A369655.P16976866314516452874

namespace A369655

/-- `A370120(n+A168036(n))%2` -/
def P16976866314516452874.Spec : Prop :=
  ∀ n, P16976866314516452874.a n = A369655 n

end A369655

/-! ## A369655.P2665721743465362609

`val(A351231(n+A168036(n)), 2)`
-/

namespace A369655.P2665721743465362609
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A351231 ((n : ℤ) + A168036 n).toNat).toNat 2

end

end A369655.P2665721743465362609

namespace A369655

/-- `val(A351231(n+A168036(n)), 2)` -/
def P2665721743465362609.Spec : Prop :=
  ∀ n, (P2665721743465362609.a n : ℤ) = A369655 n

end A369655

/-! ## A369655.P4565144771609231167

`val(A351231(∑{d}[n, A300251(#)]), 2)`
-/

namespace A369655.P4565144771609231167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A351231 (∑ d ∈ Nat.divisors (f1 n), A300251 d).toNat).toNat 2

end

end A369655.P4565144771609231167

namespace A369655

/-- `val(A351231(∑{d}[n, A300251(#)]), 2)` -/
def P4565144771609231167.Spec : Prop :=
  ∀ n, (P4565144771609231167.a n : ℤ) = A369655 n

end A369655

/-! ## A369655.P13756252976600791507

`val(A351231((n-A369052(n))/2), 2)`
-/

namespace A369655.P13756252976600791507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A351231 (SequenceMachineLib.roundAway (((n : ℤ) - A369052 n : ℚ) / 2)).toNat).toNat 2

end

end A369655.P13756252976600791507

namespace A369655

/-- `val(A351231((n-A369052(n))/2), 2)` -/
def P13756252976600791507.Spec : Prop :=
  ∀ n, (P13756252976600791507.a n : ℤ) = A369655 n

end A369655

/-! ## A369655.P247895301296638021

`val(A351231(∑{d}[n, A348976(#)]-n), 2)`
-/

namespace A369655.P247895301296638021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A351231 (∑ d ∈ Nat.divisors (f1 n), A348976 d - (n : ℤ)).toNat).toNat 2

end

end A369655.P247895301296638021

namespace A369655

/-- `val(A351231(∑{d}[n, A348976(#)]-n), 2)` -/
def P247895301296638021.Spec : Prop :=
  ∀ n, (P247895301296638021.a n : ℤ) = A369655 n

end A369655

/-! ## A369655.P4994278502503805142

`A000035(A068346(n*A165560(n)))`
-/

namespace A369655.P4994278502503805142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A068346 ((n : ℤ) * A165560 n).toNat).toNat

end

end A369655.P4994278502503805142

namespace A369655

/-- `A000035(A068346(n*A165560(n)))` -/
def P4994278502503805142.Spec : Prop :=
  ∀ n, P4994278502503805142.a n = A369655 n

end A369655

/-! ## A369655.P12657760752464174405

`char[A369656(n+1)]`
-/

namespace A369655.P12657760752464174405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369656 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369655.P12657760752464174405

namespace A369655

/-- `char[A369656(n+1)]` -/
def P12657760752464174405.Spec : Prop :=
  ∀ n, (P12657760752464174405.a n : ℤ) = A369655 n

end A369655

/-!
# A369656: Numbers k such that k' is odd and also k'' is odd, where k' stands for the arithmetic derivative of k, A003415(k).

The programs for A369656, there is no canonical definition to state claims against.
-/

/-! ## A369656.P3714773702760173563

`lt[0, A369655(n)]`
-/

namespace A369656.P3714773702760173563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369655 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A369656.P3714773702760173563

/-! ## A369656.P15444928430666725152

`filter[A019303(n), A369655(#)]`
-/

namespace A369656.P15444928430666725152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P15444928430666725152

/-! ## A369656.P8891431313298618987

`filter[A026185(n), A369655(#)]`
-/

namespace A369656.P8891431313298618987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026185 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P8891431313298618987

/-! ## A369656.P2780270577292727707

`filter[A027656(n), A369655(#)]`
-/

namespace A369656.P2780270577292727707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P2780270577292727707

/-! ## A369656.P4156823931383128525

`filter[A028360(n), A369655(#)]`
-/

namespace A369656.P4156823931383128525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028360 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P4156823931383128525

/-! ## A369656.P4037864537518599997

`filter[A028392(n), A369655(#)]`
-/

namespace A369656.P4037864537518599997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028392 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P4037864537518599997

/-! ## A369656.P17730582757767050133

`filter[A056847(n), A369655(#)]`
-/

namespace A369656.P17730582757767050133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056847 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P17730582757767050133

/-! ## A369656.P5133699656361030906

`filter[A057716(n), A369655(#)]`
-/

namespace A369656.P5133699656361030906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P5133699656361030906

/-! ## A369656.P3750894046725354839

`filter[A057979(n), A369655(#)]`
-/

namespace A369656.P3750894046725354839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P3750894046725354839

/-! ## A369656.P15982856192855188708

`filter[A072229(n), A369655(#)]`
-/

namespace A369656.P15982856192855188708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369655 (f1 j).toNat = 1) n)

end

end A369656.P15982856192855188708

/-!
# A369657: a(n) = A356253(n) - A003415(n).

The programs for A369657, there is no canonical definition to state claims against.
-/

/-! ## A369657.P5431100441711429720

`A356253(n+1)-A003415(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A369657.P5431100441711429720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356253 (n + 1) - A003415 (n + 1)

end

end A369657.P5431100441711429720

/-! ## A369657.P7343252193933641655

`A003958(n+1)-A339846(n+1)%A321893(n+1)`
-/

namespace A369657.P7343252193933641655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (n + 1) - Int.tmod (A339846 (n + 1)) (A321893 (n + 1))

end

end A369657.P7343252193933641655

/-! ## A369657.P17074374075209376996

`A003958(n+1)-A118914(2*(n+1))%A321893(n+1)`
-/

namespace A369657.P17074374075209376996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (n + 1) - Int.tmod (A118914 (2 * (n + 1))) (A321893 (n + 1))

end

end A369657.P17074374075209376996

/-! ## A369657.P3989256024247408439

`A162325(A346098(n+1))-A001222(n+1)`
-/

namespace A369657.P3989256024247408439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162325 (A346098 (n + 1)).toNat - A001222 (n + 1)

end

end A369657.P3989256024247408439

/-! ## A369657.P5017857931131779127

`(A008683(n+1)-A212619(A301676(2*n)))*A378536(n+1)`
-/

namespace A369657.P5017857931131779127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008683 (n + 1) - A212619 (A301676 (2 * n)).toNat) * A378536 (n + 1)

end

end A369657.P5017857931131779127

/-!
# A369658: a(n) = 1 if n is not multiple of 3, but its arithmetic derivative is, otherwise 0.

The programs for A369658, the canonical program `A369658.P409423305445294084` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369658 has offset 0).

The definition of A369658 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369658.P8096457835264758582

`A011655(n)*A359430(n)`
-/

namespace A369658.P8096457835264758582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 n * A359430 n

end

end A369658.P8096457835264758582

namespace A369658

/-- `A011655(n)*A359430(n)` -/
def P8096457835264758582.Spec : Prop :=
  ∀ n, P8096457835264758582.a n = A369658 n

end A369658

/-! ## A369658.P409423305445294084

`A011655(n)*A079978(A003415(n))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A369658

/-- `A011655(n)*A079978(A003415(n))` -/
def P409423305445294084.Spec : Prop :=
  ∀ n, P409423305445294084.a n = A369658 n

theorem P409423305445294084.correct : P409423305445294084.Spec := by
  intro n
  simp only [A369658]

end A369658

/-! ## A369658.P5145335129443374125

`char[A369659(1+n)]`
-/

namespace A369658.P5145335129443374125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369659 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369658.P5145335129443374125

namespace A369658

/-- `char[A369659(1+n)]` -/
def P5145335129443374125.Spec : Prop :=
  ∀ n, (P5145335129443374125.a n : ℤ) = A369658 n

end A369658

/-! ## A369658.P1377275529690344608

`char[A373475(1+n)]`
-/

namespace A369658.P1377275529690344608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373475 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369658.P1377275529690344608

namespace A369658

/-- `char[A373475(1+n)]` -/
def P1377275529690344608.Spec : Prop :=
  ∀ n, (P1377275529690344608.a n : ℤ) = A369658 n

end A369658

/-! ## A369658.P7329893429978002138

`n²%gcd(3, A003415(n))`
-/

namespace A369658.P7329893429978002138
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % Int.gcd 3 (A003415 n)

end

end A369658.P7329893429978002138

namespace A369658

/-- `n²%gcd(3, A003415(n))` -/
def P7329893429978002138.Spec : Prop :=
  ∀ n, (P7329893429978002138.a n : ℤ) = A369658 n

end A369658

/-! ## A369658.P4904398146524845868

`A359430(n)-A267142(n)`
-/

namespace A369658.P4904398146524845868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 n - A267142 n

end

end A369658.P4904398146524845868

namespace A369658

/-- `A359430(n)-A267142(n)` -/
def P4904398146524845868.Spec : Prop :=
  ∀ n, P4904398146524845868.a n = A369658 n

/-- Found by the tactic `unfold_references`. -/
theorem P4904398146524845868.correct : P4904398146524845868.Spec := by
  intro n
  simp only [A369658, Nat.add_sub_cancel, A369658.P4904398146524845868.a, A369658.P409423305445294084.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A011655, A011655.P15232422005463079339.a, A079978, A079978.P10382542118278163374.a, A267142, A267142.P11373621394525276514.a, A359430, A359430.P332625973379969903.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A369658

/-! ## A369658.P17578148556603324422

`A011655(n*A359430(n))`
-/

namespace A369658.P17578148556603324422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011655 ((n : ℤ) * A359430 n).toNat

end

end A369658.P17578148556603324422

namespace A369658

/-- `A011655(n*A359430(n))` -/
def P17578148556603324422.Spec : Prop :=
  ∀ n, P17578148556603324422.a n = A369658 n

end A369658

/-! ## A369658.P11115017659846704477

`A168182(n*A359430(n))`
-/

namespace A369658.P11115017659846704477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168182 ((n : ℤ) * A359430 n).toNat

end

end A369658.P11115017659846704477

namespace A369658

/-- `A168182(n*A359430(n))` -/
def P11115017659846704477.Spec : Prop :=
  ∀ n, P11115017659846704477.a n = A369658 n

end A369658

/-! ## A369658.P9174873678552045661

`and(A001738(n), A359430(n))`
-/

namespace A369658.P9174873678552045661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A001738 n) (A359430 n)

end

end A369658.P9174873678552045661

namespace A369658

/-- `and(A001738(n), A359430(n))` -/
def P9174873678552045661.Spec : Prop :=
  ∀ n, P9174873678552045661.a n = A369658 n

end A369658

/-! ## A369658.P572897563494447788

`and(A002487(n), A359430(n))`
-/

namespace A369658.P572897563494447788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002487 n) (A359430 n)

end

end A369658.P572897563494447788

namespace A369658

/-- `and(A002487(n), A359430(n))` -/
def P572897563494447788.Spec : Prop :=
  ∀ n, P572897563494447788.a n = A369658 n

end A369658

/-! ## A369658.P994909762803195808

`and(A003893(n), A359430(n))`
-/

namespace A369658.P994909762803195808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003893 n) (A359430 n)

end

end A369658.P994909762803195808

namespace A369658

/-- `and(A003893(n), A359430(n))` -/
def P994909762803195808.Spec : Prop :=
  ∀ n, P994909762803195808.a n = A369658 n

end A369658

/-! ## A369658.P4337211253581903884

`and(A004396(n), A359430(n))`
-/

namespace A369658.P4337211253581903884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004396 n) (A359430 n)

end

end A369658.P4337211253581903884

namespace A369658

/-- `and(A004396(n), A359430(n))` -/
def P4337211253581903884.Spec : Prop :=
  ∀ n, P4337211253581903884.a n = A369658 n

end A369658

/-! ## A369658.P17707025634591912685

`and(A005590(n), A359430(n))`
-/

namespace A369658.P17707025634591912685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A005590 n) (A359430 n)

end

end A369658.P17707025634591912685

namespace A369658

/-- `and(A005590(n), A359430(n))` -/
def P17707025634591912685.Spec : Prop :=
  ∀ n, P17707025634591912685.a n = A369658 n

end A369658

/-! ## A369658.P4279491403751055690

`and(A006288(n), A359430(n))`
-/

namespace A369658.P4279491403751055690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006288 n) (A359430 n)

end

end A369658.P4279491403751055690

namespace A369658

/-- `and(A006288(n), A359430(n))` -/
def P4279491403751055690.Spec : Prop :=
  ∀ n, P4279491403751055690.a n = A369658 n

end A369658

/-! ## A369658.P357326827832853817

`and(A006369(n), A359430(n))`
-/

namespace A369658.P357326827832853817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A006369 n) (A359430 n)

end

end A369658.P357326827832853817

namespace A369658

/-- `and(A006369(n), A359430(n))` -/
def P357326827832853817.Spec : Prop :=
  ∀ n, P357326827832853817.a n = A369658 n

end A369658

/-! ## A369658.P15897773622941719184

`and(A010074(n), A359430(n))`
-/

namespace A369658.P15897773622941719184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010074 n) (A359430 n)

end

end A369658.P15897773622941719184

namespace A369658

/-- `and(A010074(n), A359430(n))` -/
def P15897773622941719184.Spec : Prop :=
  ∀ n, P15897773622941719184.a n = A369658 n

end A369658

/-! ## A369658.P16901244735431425212

`and(A010076(n), A359430(n))`
-/

namespace A369658.P16901244735431425212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A010076 n) (A359430 n)

end

end A369658.P16901244735431425212

namespace A369658

/-- `and(A010076(n), A359430(n))` -/
def P16901244735431425212.Spec : Prop :=
  ∀ n, P16901244735431425212.a n = A369658 n

end A369658

/-! ## A369658.P2255309542275086442

`A168182(n)+A359430(n)-1`
-/

namespace A369658.P2255309542275086442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168182 n + (A359430 n - 1)

end

end A369658.P2255309542275086442

namespace A369658

/-- `A168182(n)+A359430(n)-1` -/
def P2255309542275086442.Spec : Prop :=
  ∀ n, P2255309542275086442.a n = A369658 n

end A369658

/-! ## A369658.P3113666563601007296

`(1-A079978(n))*A359430(n)`
-/

namespace A369658.P3113666563601007296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A079978 n) * A359430 n

end

end A369658.P3113666563601007296

namespace A369658

/-- `(1-A079978(n))*A359430(n)` -/
def P3113666563601007296.Spec : Prop :=
  ∀ n, P3113666563601007296.a n = A369658 n

end A369658

/-! ## A369658.P12527169936937520692

`A204418(n+1)*A359430(n)`
-/

namespace A369658.P12527169936937520692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204418 (n + 1) * A359430 n

end

end A369658.P12527169936937520692

namespace A369658

/-- `A204418(n+1)*A359430(n)` -/
def P12527169936937520692.Spec : Prop :=
  ∀ n, P12527169936937520692.a n = A369658 n

end A369658

/-!
# A369659: Non-multiples of 3 whose arithmetic derivative, or equally, the sum of prime factors (with multiplicity) is a multiple of 3.

The programs for A369659, the canonical program `A369659.P4114768482975404549` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369659 has offset 1).

The definition of A369659 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369659.P4114768482975404549

`eq[1, A369658(n)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A369659

/-- `eq[1, A369658(n)]` -/
def P4114768482975404549.Spec : Prop :=
  ∀ n, (P4114768482975404549.a n : ℤ) = A369659 (n + 1)

theorem P4114768482975404549.correct : P4114768482975404549.Spec := by
  intro n
  simp only [A369659, Nat.add_sub_cancel]

end A369659

/-! ## A369659.P1721333041824077325

`record[(n+1)*A369658(n+1)]`
-/

namespace A369659.P1721333041824077325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A369658 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A369659.P1721333041824077325

namespace A369659

/-- `record[(n+1)*A369658(n+1)]` -/
def P1721333041824077325.Spec : Prop :=
  ∀ n, P1721333041824077325.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P7718668275503838683

`filter[n+ceil((n+1)/2), A359430(#)]`
-/

namespace A369659.P7718668275503838683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌈(n + 1 : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359430 (f1 j).toNat = 1) n)

end

end A369659.P7718668275503838683

namespace A369659

/-- `filter[n+ceil((n+1)/2), A359430(#)]` -/
def P7718668275503838683.Spec : Prop :=
  ∀ n, P7718668275503838683.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P15048399998851386661

`filter[A373475(n+1), A014578(#)]`
-/

namespace A369659.P15048399998851386661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373475 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A014578 (f1 j).toNat = 1) n)

end

end A369659.P15048399998851386661

namespace A369659

/-- `filter[A373475(n+1), A014578(#)]` -/
def P15048399998851386661.Spec : Prop :=
  ∀ n, P15048399998851386661.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P1388424276053714557

`filter[A319701(n+1), A369658(#)]`
-/

namespace A369659.P1388424276053714557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319701 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P1388424276053714557

namespace A369659

/-- `filter[A319701(n+1), A369658(#)]` -/
def P1388424276053714557.Spec : Prop :=
  ∀ n, P1388424276053714557.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P16224549051398136317

`filter[A319702(n+1), A369658(#)]`
-/

namespace A369659.P16224549051398136317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P16224549051398136317

namespace A369659

/-- `filter[A319702(n+1), A369658(#)]` -/
def P16224549051398136317.Spec : Prop :=
  ∀ n, P16224549051398136317.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P3269721619752598551

`filter[A373475(n+1), A369658(#)]`
-/

namespace A369659.P3269721619752598551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373475 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P3269721619752598551

namespace A369659

/-- `filter[A373475(n+1), A369658(#)]` -/
def P3269721619752598551.Spec : Prop :=
  ∀ n, P3269721619752598551.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P16381755615448486505

`filter[A373478(n+1), A369658(#)]`
-/

namespace A369659.P16381755615448486505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373478 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P16381755615448486505

namespace A369659

/-- `filter[A373478(n+1), A369658(#)]` -/
def P16381755615448486505.Spec : Prop :=
  ∀ n, P16381755615448486505.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P12635002380070921801

`lt[A369658(2*n), A369658(n)]`
-/

namespace A369659.P12635002380070921801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A369659.P12635002380070921801

namespace A369659

/-- `lt[A369658(2*n), A369658(n)]` -/
def P12635002380070921801.Spec : Prop :=
  ∀ n, (P12635002380070921801.a n : ℤ) = A369659 (n + 1)

end A369659

/-! ## A369659.P11204536478653307911

`lt[A370122(n)/2, A369658(n)]`
-/

namespace A369659.P11204536478653307911
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370122 n : ℚ) / 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A369659.P11204536478653307911

namespace A369659

/-- `lt[A370122(n)/2, A369658(n)]` -/
def P11204536478653307911.Spec : Prop :=
  ∀ n, (P11204536478653307911.a n : ℤ) = A369659 (n + 1)

end A369659

/-! ## A369659.P12677659822420838228

`∩[n+ceil((n+1)/2), A369644(n+1)]`
-/

namespace A369659.P12677659822420838228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌈(n + 1 : ℚ) / 2⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369659.P12677659822420838228

namespace A369659

/-- `∩[n+ceil((n+1)/2), A369644(n+1)]` -/
def P12677659822420838228.Spec : Prop :=
  ∀ n, (P12677659822420838228.a n : ℤ) = A369659 (n + 1)

end A369659

/-! ## A369659.P9277593163853771821

`filter[A369644(n+1), A369658(#)]`
-/

namespace A369659.P9277593163853771821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369644 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P9277593163853771821

namespace A369659

/-- `filter[A369644(n+1), A369658(#)]` -/
def P9277593163853771821.Spec : Prop :=
  ∀ n, P9277593163853771821.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P3584645084269802114

`filter[A305980(n+1), A369658(#)]`
-/

namespace A369659.P3584645084269802114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305980 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P3584645084269802114

namespace A369659

/-- `filter[A305980(n+1), A369658(#)]` -/
def P3584645084269802114.Spec : Prop :=
  ∀ n, P3584645084269802114.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P11606790696722585215

`filter[A326201(n+1), A369658(#)]`
-/

namespace A369659.P11606790696722585215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326201 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P11606790696722585215

namespace A369659

/-- `filter[A326201(n+1), A369658(#)]` -/
def P11606790696722585215.Spec : Prop :=
  ∀ n, P11606790696722585215.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P9130040402441529878

`∩[floor(n/2)+n+1, A289142(n+1)]`
-/

namespace A369659.P9130040402441529878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + (n + 1 : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369659.P9130040402441529878

namespace A369659

/-- `∩[floor(n/2)+n+1, A289142(n+1)]` -/
def P9130040402441529878.Spec : Prop :=
  ∀ n, (P9130040402441529878.a n : ℤ) = A369659 (n + 1)

end A369659

/-! ## A369659.P10155158083305470074

`filter[A289142(n+1), A369658(#)]`
-/

namespace A369659.P10155158083305470074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289142 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P10155158083305470074

namespace A369659

/-- `filter[A289142(n+1), A369658(#)]` -/
def P10155158083305470074.Spec : Prop :=
  ∀ n, P10155158083305470074.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P4516571471159370840

`∩[n+ceil((n+1)/2), A327863(n+1)]`
-/

namespace A369659.P4516571471159370840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + ⌈(n + 1 : ℚ) / 2⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369659.P4516571471159370840

namespace A369659

/-- `∩[n+ceil((n+1)/2), A327863(n+1)]` -/
def P4516571471159370840.Spec : Prop :=
  ∀ n, (P4516571471159370840.a n : ℤ) = A369659 (n + 1)

end A369659

/-! ## A369659.P5656562511646813062

`filter[A327863(n+1), A369658(#)]`
-/

namespace A369659.P5656562511646813062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369658 (f1 j).toNat = 1) n)

end

end A369659.P5656562511646813062

namespace A369659

/-- `filter[A327863(n+1), A369658(#)]` -/
def P5656562511646813062.Spec : Prop :=
  ∀ n, P5656562511646813062.a n = A369659 (n + 1)

end A369659

/-! ## A369659.P5350781903937482033

`eq[A010125(n), A359430(n)]`
-/

namespace A369659.P5350781903937482033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010125 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369659.P5350781903937482033

namespace A369659

/-- `eq[A010125(n), A359430(n)]` -/
def P5350781903937482033.Spec : Prop :=
  ∀ n, (P5350781903937482033.a n : ℤ) = A369659 (n + 1)

end A369659

/-! ## A369659.P696292141546120450

`eq[A010142(n), A359430(n)]`
-/

namespace A369659.P696292141546120450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010142 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A369659.P696292141546120450

namespace A369659

/-- `eq[A010142(n), A359430(n)]` -/
def P696292141546120450.Spec : Prop :=
  ∀ n, (P696292141546120450.a n : ℤ) = A369659 (n + 1)

end A369659

/-!
# A369660: a(n) = 1 if n' is of the form 4k+2, and n' has an even number of prime factors, otherwise a(n) = 0, where n' stands for the arithmetic derivative of n, A003415.

The programs for A369660, the canonical program `A369660.P11962281434868844871` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369660 has offset 0).

The definition of A369660 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A369965, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A369660.P11962281434868844871

`A369965(A003415(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A369660

/-- `A369965(A003415(n))` -/
def P11962281434868844871.Spec : Prop :=
  ∀ n, P11962281434868844871.a n = A369660 n

theorem P11962281434868844871.correct : P11962281434868844871.Spec := by
  intro n
  simp only [A369660]

end A369660

/-! ## A369660.P12287890999907094921

`char[A369661(1+n)]`
-/

namespace A369660.P12287890999907094921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369661 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369660.P12287890999907094921

namespace A369660

/-- `char[A369661(1+n)]` -/
def P12287890999907094921.Spec : Prop :=
  ∀ n, (P12287890999907094921.a n : ℤ) = A369660 n

end A369660

/-! ## A369660.P7065423191534918107

`A353555((A351230(n)+1)%2+A168036(n)+n)`
-/

namespace A369660.P7065423191534918107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353555 (Int.tmod (A351230 n + 1) 2 + (A168036 n + (n : ℤ))).toNat

end

end A369660.P7065423191534918107

namespace A369660

/-- `A353555((A351230(n)+1)%2+A168036(n)+n)` -/
def P7065423191534918107.Spec : Prop :=
  ∀ n, P7065423191534918107.a n = A369660 n

end A369660

/-! ## A369660.P10779917575046356462

`and(A099345(A058263(3*n+2)), A353495(n))`
-/

namespace A369660.P10779917575046356462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A099345 (A058263 (3 * n + 2)).toNat) (A353495 n)

end

end A369660.P10779917575046356462

namespace A369660

/-- `and(A099345(A058263(3*n+2)), A353495(n))` -/
def P10779917575046356462.Spec : Prop :=
  ∀ n, P10779917575046356462.a n = A369660 n

end A369660

/-! ## A369660.P8962531859476959696

`and(A276234(A253551(n+1)), A353495(n))`
-/

namespace A369660.P8962531859476959696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A276234 (A253551 (n + 1)).toNat) (A353495 n)

end

end A369660.P8962531859476959696

namespace A369660

/-- `and(A276234(A253551(n+1)), A353495(n))` -/
def P8962531859476959696.Spec : Prop :=
  ∀ n, P8962531859476959696.a n = A369660 n

end A369660

/-!
# A369661: Numbers k whose arithmetic derivative k' is of the form 4m+2, and k' has an even number of prime factors.

The programs for A369661, the canonical program `A369661.P17000659773055454271` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369661 has offset 1).

The definition of A369661 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6313 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369661.P17000659773055454271

`filter[2*n+1, A369660(#)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A369661

/-- `filter[2*n+1, A369660(#)]` -/
def P17000659773055454271.Spec : Prop :=
  ∀ n, (P17000659773055454271.a n : ℤ) = A369661 (n + 1)

theorem P17000659773055454271.correct : P17000659773055454271.Spec := by
  intro n
  simp only [A369661, Nat.add_sub_cancel]

end A369661

/-! ## A369661.P8893494129587242920

`eq[1, A369660(n)]`
-/

namespace A369661.P8893494129587242920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369660 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A369661.P8893494129587242920

namespace A369661

/-- `eq[1, A369660(n)]` -/
def P8893494129587242920.Spec : Prop :=
  ∀ n, (P8893494129587242920.a n : ℤ) = A369661 (n + 1)

end A369661

/-! ## A369661.P5182577128556365598

`comp[A369965(A276086(n)-A373849(n))+n]`
-/

namespace A369661.P5182577128556365598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369965 (A276086 n - A373849 n).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A369661.P5182577128556365598

namespace A369661

/-- `comp[A369965(A276086(n)-A373849(n))+n]` -/
def P5182577128556365598.Spec : Prop :=
  ∀ n, (P5182577128556365598.a n : ℤ) = A369661 (n + 1)

end A369661

/-! ## A369661.P13584061990290366488

`filter[A270569(n), A368701(#)]`
-/

namespace A369661.P13584061990290366488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270569 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A369661.P13584061990290366488

namespace A369661

/-- `filter[A270569(n), A368701(#)]` -/
def P13584061990290366488.Spec : Prop :=
  ∀ n, P13584061990290366488.a n = A369661 (n + 1)

end A369661

/-! ## A369661.P11513627720414088376

`filter[A065530(n+1), A368701(#)]`
-/

namespace A369661.P11513627720414088376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A369661.P11513627720414088376

namespace A369661

/-- `filter[A065530(n+1), A368701(#)]` -/
def P11513627720414088376.Spec : Prop :=
  ∀ n, P11513627720414088376.a n = A369661 (n + 1)

end A369661

/-!
# A369662: Numbers k whose arithmetic derivative k' is of the form 4m+2, and k' has an odd number of prime factors.

The programs for A369662, there is no canonical definition to state claims against.
-/

/-! ## A369662.P2508136083252309173

`A364729(n+5)-A199005(A199005(n+1))`
-/

namespace A369662.P2508136083252309173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364729 (n + 5) - A199005 (A199005 (n + 1)).toNat

end

end A369662.P2508136083252309173

/-!
# A369663: Numbers k of the form 4m+3, whose arithmetic derivative k' is of the form 4u+2, and k' has an even number of prime factors.

The programs for A369663, the canonical program `A369663.P9662238559183058676` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369663 has offset 1).

The definition of A369663 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1184 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369663.P18183257010888739726

`filter[A369661(n+1), A359162(#)]`
-/

namespace A369663.P18183257010888739726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359162 (f1 j).toNat = 1) n)

end

end A369663.P18183257010888739726

namespace A369663

/-- `filter[A369661(n+1), A359162(#)]` -/
def P18183257010888739726.Spec : Prop :=
  ∀ n, P18183257010888739726.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P11705183012800543507

`filter[A369661(n+1), A369665(#)]`
-/

namespace A369663.P11705183012800543507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369663.P11705183012800543507

namespace A369663

/-- `filter[A369661(n+1), A369665(#)]` -/
def P11705183012800543507.Spec : Prop :=
  ∀ n, P11705183012800543507.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P1739367220884966495

`filter[A369661(n+1), A373979(#)]`
-/

namespace A369663.P1739367220884966495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373979 (f1 j).toNat = 1) n)

end

end A369663.P1739367220884966495

namespace A369663

/-- `filter[A369661(n+1), A373979(#)]` -/
def P1739367220884966495.Spec : Prop :=
  ∀ n, P1739367220884966495.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P8413491925991258922

`filter[A359163(n+1), A369660(#)]`
-/

namespace A369663.P8413491925991258922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359163 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P8413491925991258922

namespace A369663

/-- `filter[A359163(n+1), A369660(#)]` -/
def P8413491925991258922.Spec : Prop :=
  ∀ n, P8413491925991258922.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P9662238559183058676

`∩[A359163(n+1), A369661(n+1)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A369663

/-- `∩[A359163(n+1), A369661(n+1)]` -/
def P9662238559183058676.Spec : Prop :=
  ∀ n, (P9662238559183058676.a n : ℤ) = A369663 (n + 1)

theorem P9662238559183058676.correct : P9662238559183058676.Spec := by
  intro n
  simp only [A369663, Nat.add_sub_cancel]

end A369663

/-! ## A369663.P6871902833392498135

`filter[A369661(n+1), A354035(#)]`
-/

namespace A369663.P6871902833392498135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369661 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354035 (f1 j).toNat = 1) n)

end

end A369663.P6871902833392498135

namespace A369663

/-- `filter[A369661(n+1), A354035(#)]` -/
def P6871902833392498135.Spec : Prop :=
  ∀ n, P6871902833392498135.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P14559814726394053602

`filter[A091236(n+1), A369660(#)]`
-/

namespace A369663.P14559814726394053602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P14559814726394053602

namespace A369663

/-- `filter[A091236(n+1), A369660(#)]` -/
def P14559814726394053602.Spec : Prop :=
  ∀ n, P14559814726394053602.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P1787896567239516410

`∩[A091236(n+1), A369661(n+1)]`
-/

namespace A369663.P1787896567239516410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369661 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369663.P1787896567239516410

namespace A369663

/-- `∩[A091236(n+1), A369661(n+1)]` -/
def P1787896567239516410.Spec : Prop :=
  ∀ n, (P1787896567239516410.a n : ℤ) = A369663 (n + 1)

end A369663

/-! ## A369663.P10977085523782875298

`filter[A324909(n+1), A369660(#)]`
-/

namespace A369663.P10977085523782875298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324909 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P10977085523782875298

namespace A369663

/-- `filter[A324909(n+1), A369660(#)]` -/
def P10977085523782875298.Spec : Prop :=
  ∀ n, P10977085523782875298.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P7454054049812875058

`filter[A004767(n), A369660(#)]`
-/

namespace A369663.P7454054049812875058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P7454054049812875058

namespace A369663

/-- `filter[A004767(n), A369660(#)]` -/
def P7454054049812875058.Spec : Prop :=
  ∀ n, P7454054049812875058.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P8504215199492893625

`filter[A217585(n), A369660(#)]`
-/

namespace A369663.P8504215199492893625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P8504215199492893625

namespace A369663

/-- `filter[A217585(n), A369660(#)]` -/
def P8504215199492893625.Spec : Prop :=
  ∀ n, P8504215199492893625.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P2721164021934362180

`filter[A131098(n+1), A369660(#)]`
-/

namespace A369663.P2721164021934362180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131098 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P2721164021934362180

namespace A369663

/-- `filter[A131098(n+1), A369660(#)]` -/
def P2721164021934362180.Spec : Prop :=
  ∀ n, P2721164021934362180.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P10370824853106524911

`∩[A369661(n+1), A004767(n)]`
-/

namespace A369663.P10370824853106524911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369661 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369663.P10370824853106524911

namespace A369663

/-- `∩[A369661(n+1), A004767(n)]` -/
def P10370824853106524911.Spec : Prop :=
  ∀ n, (P10370824853106524911.a n : ℤ) = A369663 (n + 1)

end A369663

/-! ## A369663.P6376141684641610545

`filter[A369666(n+1), A369660(#)]`
-/

namespace A369663.P6376141684641610545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369666 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P6376141684641610545

namespace A369663

/-- `filter[A369666(n+1), A369660(#)]` -/
def P6376141684641610545.Spec : Prop :=
  ∀ n, P6376141684641610545.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P1177846239539846939

`filter[A055050(n+1), A369660(#)]`
-/

namespace A369663.P1177846239539846939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P1177846239539846939

namespace A369663

/-- `filter[A055050(n+1), A369660(#)]` -/
def P1177846239539846939.Spec : Prop :=
  ∀ n, P1177846239539846939.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P97195161129814193

`filter[A047528(n+1), A369660(#)]`
-/

namespace A369663.P97195161129814193
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047528 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P97195161129814193

namespace A369663

/-- `filter[A047528(n+1), A369660(#)]` -/
def P97195161129814193.Spec : Prop :=
  ∀ n, P97195161129814193.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P12549382386592558437

`filter[A047531(n+1), A369660(#)]`
-/

namespace A369663.P12549382386592558437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047531 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P12549382386592558437

namespace A369663

/-- `filter[A047531(n+1), A369660(#)]` -/
def P12549382386592558437.Spec : Prop :=
  ∀ n, P12549382386592558437.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P1024388109541447882

`filter[A047543(n+1), A369660(#)]`
-/

namespace A369663.P1024388109541447882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047543 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P1024388109541447882

namespace A369663

/-- `filter[A047543(n+1), A369660(#)]` -/
def P1024388109541447882.Spec : Prop :=
  ∀ n, P1024388109541447882.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P4792993248340228443

`filter[A047556(n+1), A369660(#)]`
-/

namespace A369663.P4792993248340228443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047556 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P4792993248340228443

namespace A369663

/-- `filter[A047556(n+1), A369660(#)]` -/
def P4792993248340228443.Spec : Prop :=
  ∀ n, P4792993248340228443.a n = A369663 (n + 1)

end A369663

/-! ## A369663.P14146298696963887126

`filter[A380875(n+1), A369660(#)]`
-/

namespace A369663.P14146298696963887126
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380875 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369660 (f1 j).toNat = 1) n)

end

end A369663.P14146298696963887126

namespace A369663

/-- `filter[A380875(n+1), A369660(#)]` -/
def P14146298696963887126.Spec : Prop :=
  ∀ n, P14146298696963887126.a n = A369663 (n + 1)

end A369663

/-!
# A369664: Numbers k of the form 4m+1, whose arithmetic derivative k' is of the form 4u+2, and k' has an odd number of prime factors.

The programs for A369664, there is no canonical definition to state claims against.
-/

/-! ## A369664.P16627986128281907896

`filter[A369662(1+n), A359160(#)]`
-/

namespace A369664.P16627986128281907896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359160 (f1 j).toNat = 1) n)

end

end A369664.P16627986128281907896

/-! ## A369664.P13841304684040477673

`filter[A369662(1+n), A369665(#)]`
-/

namespace A369664.P13841304684040477673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369664.P13841304684040477673

/-! ## A369664.P13981727458578953458

`filter[A369662(1+n), A373978(#)]`
-/

namespace A369664.P13981727458578953458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373978 (f1 j).toNat = 1) n)

end

end A369664.P13981727458578953458

/-! ## A369664.P11446821959693485387

`∩[A359161(n+1), A369662(n+1)]`
-/

namespace A369664.P11446821959693485387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P11446821959693485387

/-! ## A369664.P16082838833782884006

`filter[A369662(n+1), A354036(#)]`
-/

namespace A369664.P16082838833782884006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354036 (f1 j).toNat = 1) n)

end

end A369664.P16082838833782884006

/-! ## A369664.P12463403398496357433

`∩[A091113(n+1), A369662(n+1)]`
-/

namespace A369664.P12463403398496357433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P12463403398496357433

/-! ## A369664.P4747821378724353178

`∩[A369662(n+1), A016813(n)]`
-/

namespace A369664.P4747821378724353178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P4747821378724353178

/-! ## A369664.P9959335291730490311

`∩[A369662(n+1), A222945(n)]`
-/

namespace A369664.P9959335291730490311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222945 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P9959335291730490311

/-! ## A369664.P15162361374628085639

`∩[A004766(n+1), A369662(n+1)]`
-/

namespace A369664.P15162361374628085639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004766 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P15162361374628085639

/-! ## A369664.P17209722367315762034

`∩[A145285(n+1), A369662(n+1)]`
-/

namespace A369664.P17209722367315762034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145285 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P17209722367315762034

/-! ## A369664.P15858674080095441450

`∩[A354039(n+1), A369662(n+1)]`
-/

namespace A369664.P15858674080095441450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P15858674080095441450

/-! ## A369664.P17547547140652101066

`∩[A369662(n+1), A369666(n+1)]`
-/

namespace A369664.P17547547140652101066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369666 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P17547547140652101066

/-! ## A369664.P2134470359880005818

`∩[A338763(n+1), A369662(n+1)]`
-/

namespace A369664.P2134470359880005818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P2134470359880005818

/-! ## A369664.P305305344546536332

`∩[A277549(n+1), A369662(n+1)]`
-/

namespace A369664.P305305344546536332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P305305344546536332

/-! ## A369664.P17699616074201496977

`∩[A304868(n+1), A369662(n+1)]`
-/

namespace A369664.P17699616074201496977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304868 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P17699616074201496977

/-! ## A369664.P4517281890468156851

`∩[A026448(n+1), A369662(n+1)]`
-/

namespace A369664.P4517281890468156851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026448 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P4517281890468156851

/-! ## A369664.P16637805942508318473

`∩[A047438(n+1), A369662(n+1)]`
-/

namespace A369664.P16637805942508318473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P16637805942508318473

/-! ## A369664.P18295766101318193226

`∩[A047610(n+1), A369662(n+1)]`
-/

namespace A369664.P18295766101318193226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047610 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P18295766101318193226

/-! ## A369664.P6369881650780168869

`∩[A047619(n+1), A369662(n+1)]`
-/

namespace A369664.P6369881650780168869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047619 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P6369881650780168869

/-! ## A369664.P9495193726023619960

`∩[A047616(n+1), A369662(n+1)]`
-/

namespace A369664.P9495193726023619960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369664.P9495193726023619960

/-!
# A369665: a(n) = 1 if n > 1 and A276085(A003415(n)) == n (mod 4), otherwise 0, where A003415 is the arithmetic derivative, and A276085 is the primorial base log-function.

The programs for A369665, there is no canonical definition to state claims against.
-/

/-! ## A369665.P4294084941572010733

`char[A369666(1+n)]`
-/

namespace A369665.P4294084941572010733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369666 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369665.P4294084941572010733

/-! ## A369665.P6576922246479046789

`A359550(A015840(2*(n+2))*A072437(n+1))`
-/

namespace A369665.P6576922246479046789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359550 (A015840 (2 * (n + 2)) * A072437 (n + 1)).toNat

end

end A369665.P6576922246479046789

/-! ## A369665.P6138365115267528270

`A080110(A111144(n+1))`
-/

namespace A369665.P6138365115267528270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080110 (A111144 (n + 1)).toNat

end

end A369665.P6138365115267528270

/-! ## A369665.P7169451535232230548

`and(A188367(n+1), A302777(n+1))`
-/

namespace A369665.P7169451535232230548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A188367 (n + 1)) (A302777 (n + 1))

end

end A369665.P7169451535232230548

/-! ## A369665.P1665856304525240699

`and(A188367(n+1), A349167(n+1))`
-/

namespace A369665.P1665856304525240699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A188367 (n + 1)) (A349167 (n + 1))

end

end A369665.P1665856304525240699

/-!
# A369666: Numbers k > 1 for which A276085(A003415(k)) == k (mod 4), where A003415 is the arithmetic derivative, and A276085 is the primorial base log-function.

The programs for A369666, there is no canonical definition to state claims against.
-/

/-! ## A369666.P6118537865675833851

`lt[0, A369665(n)]`
-/

namespace A369666.P6118537865675833851
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369665 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A369666.P6118537865675833851

/-! ## A369666.P5949502843099065731

`filter[gcd(n, floor(n/2)), A369665(#)]`
-/

namespace A369666.P5949502843099065731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j) = 1) n)

end

end A369666.P5949502843099065731

/-! ## A369666.P845254079768491501

`filter[A002808(n+1), A369665(#)]`
-/

namespace A369666.P845254079768491501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002808 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P845254079768491501

/-! ## A369666.P2419959315097449066

`filter[A018252(n+1), A369665(#)]`
-/

namespace A369666.P2419959315097449066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P2419959315097449066

/-! ## A369666.P13609239957271298732

`filter[A141468(n+1), A369665(#)]`
-/

namespace A369666.P13609239957271298732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P13609239957271298732

/-! ## A369666.P12674932859204920152

`filter[A080257(n+1), A369665(#)]`
-/

namespace A369666.P12674932859204920152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080257 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P12674932859204920152

/-! ## A369666.P9509516418492393467

`filter[A056653(n+1), A369665(#)]`
-/

namespace A369666.P9509516418492393467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P9509516418492393467

/-! ## A369666.P14391872719151513885

`filter[A065090(n+1), A369665(#)]`
-/

namespace A369666.P14391872719151513885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P14391872719151513885

/-! ## A369666.P3204805041616474417

`filter[A171581(n+1), A369665(#)]`
-/

namespace A369666.P3204805041616474417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P3204805041616474417

/-! ## A369666.P7251398665091328269

`filter[A173905(n+1), A369665(#)]`
-/

namespace A369666.P7251398665091328269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P7251398665091328269

/-! ## A369666.P13105172447904662662

`filter[A338924(n+1), A369665(#)]`
-/

namespace A369666.P13105172447904662662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P13105172447904662662

/-! ## A369666.P7171390134184445255

`filter[A073900(n+1), A369665(#)]`
-/

namespace A369666.P7171390134184445255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P7171390134184445255

/-! ## A369666.P8756174854628363843

`filter[A073899(n+1), A369665(#)]`
-/

namespace A369666.P8756174854628363843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073899 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P8756174854628363843

/-! ## A369666.P5089766516632561883

`filter[A121543(n+1), A369665(#)]`
-/

namespace A369666.P5089766516632561883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121543 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P5089766516632561883

/-! ## A369666.P431977158073107093

`filter[A275974(n+1), A369665(#)]`
-/

namespace A369666.P431977158073107093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275974 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P431977158073107093

/-! ## A369666.P11891846077525260825

`filter[A073884(n+1), A369665(#)]`
-/

namespace A369666.P11891846077525260825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073884 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P11891846077525260825

/-! ## A369666.P4882677276196678997

`filter[A089088(n), A369665(#)]`
-/

namespace A369666.P4882677276196678997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P4882677276196678997

/-! ## A369666.P3100029824678213715

`filter[A045762(n+1), A369665(#)]`
-/

namespace A369666.P3100029824678213715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369665 (f1 j).toNat = 1) n)

end

end A369666.P3100029824678213715

/-! ## A369666.P11492242570660130522

`eq[1, A369665(A028310(n))]`
-/

namespace A369666.P11492242570660130522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369665 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A369666.P11492242570660130522

/-! ## A369666.P5511172531100411118

`eq[1, A369665(A131516(n))]`
-/

namespace A369666.P5511172531100411118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369665 (A131516 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A369666.P5511172531100411118

/-!
# A369667: a(n) = 1 if n' == 3 (mod 4) and n has an even number of prime factors with multiplicity, otherwise 0. Here n' stands for the arithmetic derivative of n, A003415(n).

The programs for A369667, the canonical program `A369667.P16264775839379106798` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369667 has offset 0).

The definition of A369667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369667.P17180432327607437475

`char[A369668(1+n)]`
-/

namespace A369667.P17180432327607437475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369668 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369667.P17180432327607437475

namespace A369667

/-- `char[A369668(1+n)]` -/
def P17180432327607437475.Spec : Prop :=
  ∀ n, (P17180432327607437475.a n : ℤ) = A369667 n

end A369667

/-! ## A369667.P3359245592059206343

`char[2*A359151(n+1)]`
-/

namespace A369667.P3359245592059206343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A359151 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A369667.P3359245592059206343

namespace A369667

/-- `char[2*A359151(n+1)]` -/
def P3359245592059206343.Spec : Prop :=
  ∀ n, (P3359245592059206343.a n : ℤ) = A369667 n

end A369667

/-! ## A369667.P16264775839379106798

`A369965(n*A358773(n))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A369667

/-- `A369965(n*A358773(n))` -/
def P16264775839379106798.Spec : Prop :=
  ∀ n, P16264775839379106798.a n = A369667 n

theorem P16264775839379106798.correct : P16264775839379106798.Spec := by
  intro n
  simp only [A369667]

end A369667

/-! ## A369667.P13785141132095373961

`and(A213289(n), A369965(n))`
-/

namespace A369667.P13785141132095373961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A213289 n) (A369965 n)

end

end A369667.P13785141132095373961

namespace A369667

/-- `and(A213289(n), A369965(n))` -/
def P13785141132095373961.Spec : Prop :=
  ∀ n, P13785141132095373961.a n = A369667 n

end A369667

/-! ## A369667.P4541640278646069697

`and(A358773(n), A370306(n))`
-/

namespace A369667.P4541640278646069697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A358773 n) (A370306 n)

end

end A369667.P4541640278646069697

namespace A369667

/-- `and(A358773(n), A370306(n))` -/
def P4541640278646069697.Spec : Prop :=
  ∀ n, P4541640278646069697.a n = A369667 n

end A369667

/-! ## A369667.P4814234706425491819

`and(A369965(n), A370306(n))`
-/

namespace A369667.P4814234706425491819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A369965 n) (A370306 n)

end

end A369667.P4814234706425491819

namespace A369667

/-- `and(A369965(n), A370306(n))` -/
def P4814234706425491819.Spec : Prop :=
  ∀ n, P4814234706425491819.a n = A369667 n

end A369667

/-! ## A369667.P18169230311306135549

`and(A055250(n), A369965(n))`
-/

namespace A369667.P18169230311306135549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A055250 n) (A369965 n)

end

end A369667.P18169230311306135549

namespace A369667

/-- `and(A055250(n), A369965(n))` -/
def P18169230311306135549.Spec : Prop :=
  ∀ n, P18169230311306135549.a n = A369667 n

end A369667

/-! ## A369667.P15765764690564495258

`and(A294693(n), A369965(n))`
-/

namespace A369667.P15765764690564495258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A294693 n) (A369965 n)

end

end A369667.P15765764690564495258

namespace A369667

/-- `and(A294693(n), A369965(n))` -/
def P15765764690564495258.Spec : Prop :=
  ∀ n, P15765764690564495258.a n = A369667 n

end A369667

/-! ## A369667.P1297864355891433604

`and(A294698(n), A369965(n))`
-/

namespace A369667.P1297864355891433604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A294698 n) (A369965 n)

end

end A369667.P1297864355891433604

namespace A369667

/-- `and(A294698(n), A369965(n))` -/
def P1297864355891433604.Spec : Prop :=
  ∀ n, P1297864355891433604.a n = A369667 n

end A369667

/-! ## A369667.P4316393859652901668

`and(A055251(n), A358773(n))`
-/

namespace A369667.P4316393859652901668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A055251 n) (A358773 n)

end

end A369667.P4316393859652901668

namespace A369667

/-- `and(A055251(n), A358773(n))` -/
def P4316393859652901668.Spec : Prop :=
  ∀ n, P4316393859652901668.a n = A369667 n

end A369667

/-! ## A369667.P14468106819649146887

`and(A041074(n), A369965(n))`
-/

namespace A369667.P14468106819649146887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A041074 n) (A369965 n)

end

end A369667.P14468106819649146887

namespace A369667

/-- `and(A041074(n), A369965(n))` -/
def P14468106819649146887.Spec : Prop :=
  ∀ n, P14468106819649146887.a n = A369667 n

end A369667

/-! ## A369667.P5973346003510400737

`and(A358773(n), A375165(n))`
-/

namespace A369667.P5973346003510400737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A358773 n) (A375165 n)

end

end A369667.P5973346003510400737

namespace A369667

/-- `and(A358773(n), A375165(n))` -/
def P5973346003510400737.Spec : Prop :=
  ∀ n, P5973346003510400737.a n = A369667 n

end A369667

/-! ## A369667.P17632615790111691952

`and(A369965(n), A375165(n))`
-/

namespace A369667.P17632615790111691952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A369965 n) (A375165 n)

end

end A369667.P17632615790111691952

namespace A369667

/-- `and(A369965(n), A375165(n))` -/
def P17632615790111691952.Spec : Prop :=
  ∀ n, P17632615790111691952.a n = A369667 n

end A369667

/-! ## A369667.P13100234784928302926

`and(A073375(n), A358773(n))`
-/

namespace A369667.P13100234784928302926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A073375 n) (A358773 n)

end

end A369667.P13100234784928302926

namespace A369667

/-- `and(A073375(n), A358773(n))` -/
def P13100234784928302926.Spec : Prop :=
  ∀ n, P13100234784928302926.a n = A369667 n

end A369667

/-! ## A369667.P9094088731474919998

`and(A073375(n), A369965(n))`
-/

namespace A369667.P9094088731474919998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A073375 n) (A369965 n)

end

end A369667.P9094088731474919998

namespace A369667

/-- `and(A073375(n), A369965(n))` -/
def P9094088731474919998.Spec : Prop :=
  ∀ n, P9094088731474919998.a n = A369667 n

end A369667

/-! ## A369667.P8506830303798032131

`and(A110151(n), A369965(n))`
-/

namespace A369667.P8506830303798032131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A110151 n) (A369965 n)

end

end A369667.P8506830303798032131

namespace A369667

/-- `and(A110151(n), A369965(n))` -/
def P8506830303798032131.Spec : Prop :=
  ∀ n, P8506830303798032131.a n = A369667 n

end A369667

/-! ## A369667.P293320564891745724

`and(A360047(n), A369965(n))`
-/

namespace A369667.P293320564891745724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A360047 n) (A369965 n)

end

end A369667.P293320564891745724

namespace A369667

/-- `and(A360047(n), A369965(n))` -/
def P293320564891745724.Spec : Prop :=
  ∀ n, P293320564891745724.a n = A369667 n

end A369667

/-! ## A369667.P13598233063285688079

`and(A369965(n), A374508(n))`
-/

namespace A369667.P13598233063285688079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A369965 n) (A374508 n)

end

end A369667.P13598233063285688079

namespace A369667

/-- `and(A369965(n), A374508(n))` -/
def P13598233063285688079.Spec : Prop :=
  ∀ n, P13598233063285688079.a n = A369667 n

end A369667

/-! ## A369667.P9888316350573636730

`and(A030270(n), A369965(n))`
-/

namespace A369667.P9888316350573636730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A030270 n) (A369965 n)

end

end A369667.P9888316350573636730

namespace A369667

/-- `and(A030270(n), A369965(n))` -/
def P9888316350573636730.Spec : Prop :=
  ∀ n, P9888316350573636730.a n = A369667 n

end A369667

/-! ## A369667.P17434314351168351900

`and(A108360(n), A358773(n))`
-/

namespace A369667.P17434314351168351900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A108360 n) (A358773 n)

end

end A369667.P17434314351168351900

namespace A369667

/-- `and(A108360(n), A358773(n))` -/
def P17434314351168351900.Spec : Prop :=
  ∀ n, P17434314351168351900.a n = A369667 n

end A369667

/-!
# A369668: Numbers that have an even number of prime factors with multiplicity and whose arithmetic derivative is of the form 4k+3.

The programs for A369668, the canonical program `A369668.P5612230000554155073` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369668 has offset 1).

The definition of A369668 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A359151, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A369668.P5612230000554155073

`2*A359151(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A369668

/-- `2*A359151(n+1)` -/
def P5612230000554155073.Spec : Prop :=
  ∀ n, P5612230000554155073.a n = A369668 (n + 1)

theorem P5612230000554155073.correct : P5612230000554155073.Spec := by
  intro n
  simp only [A369668, Nat.add_sub_cancel]

end A369668

/-! ## A369668.P6178063329539387392

`2*filter[4*n+1, A354035(#)]`
-/

namespace A369668.P6178063329539387392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => A354035 (f1 j) = 1) n)

end

end A369668.P6178063329539387392

namespace A369668

/-- `2*filter[4*n+1, A354035(#)]` -/
def P6178063329539387392.Spec : Prop :=
  ∀ n, (P6178063329539387392.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P1718377005759848124

`filter[2*n, A369667(#)]`
-/

namespace A369668.P1718377005759848124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369667 (f1 j) = 1) n)

end

end A369668.P1718377005759848124

namespace A369668

/-- `filter[2*n, A369667(#)]` -/
def P1718377005759848124.Spec : Prop :=
  ∀ n, (P1718377005759848124.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P12664677033498851009

`filter[2+8*n, A358775(#)]`
-/

namespace A369668.P12664677033498851009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + 8 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358775 (f1 j) = 1) n)

end

end A369668.P12664677033498851009

namespace A369668

/-- `filter[2+8*n, A358775(#)]` -/
def P12664677033498851009.Spec : Prop :=
  ∀ n, (P12664677033498851009.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P13094946765955281247

`filter[a(n-1)+8, A369965(#)]` with `a(0)=2`
-/

namespace A369668.P13094946765955281247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 8

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369965 (f1 j) = 1) n)

end

end A369668.P13094946765955281247

namespace A369668

/-- `filter[a(n-1)+8, A369965(#)]` -/
def P13094946765955281247.Spec : Prop :=
  ∀ n, (P13094946765955281247.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P12413117547658273177

`filter[A016825(2*n), A358773(#)]`
-/

namespace A369668.P12413117547658273177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A369668.P12413117547658273177

namespace A369668

/-- `filter[A016825(2*n), A358773(#)]` -/
def P12413117547658273177.Spec : Prop :=
  ∀ n, P12413117547658273177.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P16917481608775515805

`filter[A016825(2*n), A359370(#)]`
-/

namespace A369668.P16917481608775515805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359370 (f1 j).toNat = 1) n)

end

end A369668.P16917481608775515805

namespace A369668

/-- `filter[A016825(2*n), A359370(#)]` -/
def P16917481608775515805.Spec : Prop :=
  ∀ n, P16917481608775515805.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P1698327985690722074

`filter[A017089(n), A358773(#)]`
-/

namespace A369668.P1698327985690722074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A369668.P1698327985690722074

namespace A369668

/-- `filter[A017089(n), A358773(#)]` -/
def P1698327985690722074.Spec : Prop :=
  ∀ n, P1698327985690722074.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P9118233341612281656

`filter[A017089(n), A359370(#)]`
-/

namespace A369668.P9118233341612281656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359370 (f1 j).toNat = 1) n)

end

end A369668.P9118233341612281656

namespace A369668

/-- `filter[A017089(n), A359370(#)]` -/
def P9118233341612281656.Spec : Prop :=
  ∀ n, P9118233341612281656.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P2616363045209832283

`filter[A019427(n), A358773(#)]`
-/

namespace A369668.P2616363045209832283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A369668.P2616363045209832283

namespace A369668

/-- `filter[A019427(n), A358773(#)]` -/
def P2616363045209832283.Spec : Prop :=
  ∀ n, P2616363045209832283.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P8422922932780098050

`filter[A017089(n), A369965(#)]`
-/

namespace A369668.P8422922932780098050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369965 (f1 j).toNat = 1) n)

end

end A369668.P8422922932780098050

namespace A369668

/-- `filter[A017089(n), A369965(#)]` -/
def P8422922932780098050.Spec : Prop :=
  ∀ n, P8422922932780098050.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P10027950270223913909

`filter[A369966(n+1), A358773(#)]`
-/

namespace A369668.P10027950270223913909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358773 (f1 j).toNat = 1) n)

end

end A369668.P10027950270223913909

namespace A369668

/-- `filter[A369966(n+1), A358773(#)]` -/
def P10027950270223913909.Spec : Prop :=
  ∀ n, P10027950270223913909.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P15615079470867523335

`∩[A369966(n+1), A017089(n)]`
-/

namespace A369668.P15615079470867523335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369966 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369668.P15615079470867523335

namespace A369668

/-- `∩[A369966(n+1), A017089(n)]` -/
def P15615079470867523335.Spec : Prop :=
  ∀ n, (P15615079470867523335.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P14834781305612324986

`2*∩[A067019(n+1), A016813(n)]`
-/

namespace A369668.P14834781305612324986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067019 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369668.P14834781305612324986

namespace A369668

/-- `2*∩[A067019(n+1), A016813(n)]` -/
def P14834781305612324986.Spec : Prop :=
  ∀ n, (P14834781305612324986.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P14684868092679902875

`filter[2+8*n, A065043(#)]`
-/

namespace A369668.P14684868092679902875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + 8 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A065043 (f1 j) = 1) n)

end

end A369668.P14684868092679902875

namespace A369668

/-- `filter[2+8*n, A065043(#)]` -/
def P14684868092679902875.Spec : Prop :=
  ∀ n, (P14684868092679902875.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P2380164807800579802

`filter[8*n+2, A353669(#)]`
-/

namespace A369668.P2380164807800579802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353669 (f1 j) = 1) n)

end

end A369668.P2380164807800579802

namespace A369668

/-- `filter[8*n+2, A353669(#)]` -/
def P2380164807800579802.Spec : Prop :=
  ∀ n, (P2380164807800579802.a n : ℤ) = A369668 (n + 1)

end A369668

/-! ## A369668.P12094674128327686937

`filter[A017089(n), A353555(#)]`
-/

namespace A369668.P12094674128327686937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353555 (f1 j).toNat = 1) n)

end

end A369668.P12094674128327686937

namespace A369668

/-- `filter[A017089(n), A353555(#)]` -/
def P12094674128327686937.Spec : Prop :=
  ∀ n, P12094674128327686937.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P16720553923409056503

`filter[A369966(n+1), A353491(#)]`
-/

namespace A369668.P16720553923409056503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353491 (f1 j).toNat = 1) n)

end

end A369668.P16720553923409056503

namespace A369668

/-- `filter[A369966(n+1), A353491(#)]` -/
def P16720553923409056503.Spec : Prop :=
  ∀ n, P16720553923409056503.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P7559651812385572746

`filter[A016825(2*n), A353555(#)]`
-/

namespace A369668.P7559651812385572746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353555 (f1 j).toNat = 1) n)

end

end A369668.P7559651812385572746

namespace A369668

/-- `filter[A016825(2*n), A353555(#)]` -/
def P7559651812385572746.Spec : Prop :=
  ∀ n, P7559651812385572746.a n = A369668 (n + 1)

end A369668

/-! ## A369668.P9949015289554473391

`∩[A017089(n), A358776(n+1)]`
-/

namespace A369668.P9949015289554473391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017089 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A369668.P9949015289554473391

namespace A369668

/-- `∩[A017089(n), A358776(n+1)]` -/
def P9949015289554473391.Spec : Prop :=
  ∀ n, (P9949015289554473391.a n : ℤ) = A369668 (n + 1)

end A369668

/-!
# A369669: The greatest common divisor of the first and the second arithmetic derivative of n.

The programs for A369669, the canonical program `A369669.P5620005508573429478` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369669 has offset 0).

The definition of A369669 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369669.P5620005508573429478

`gcd(A003415(n), A068346(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A369669

/-- `gcd(A003415(n), A068346(n))` -/
def P5620005508573429478.Spec : Prop :=
  ∀ n, (P5620005508573429478.a n : ℤ) = A369669 n

theorem P5620005508573429478.correct : P5620005508573429478.Spec := by
  intro n
  simp only [A369669]

end A369669

/-! ## A369669.P23632017077889077

`gcd(A368921(n), A368922(n))`
-/

namespace A369669.P23632017077889077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A368921 n) (A368922 n)

end

end A369669.P23632017077889077

namespace A369669

/-- `gcd(A368921(n), A368922(n))` -/
def P23632017077889077.Spec : Prop :=
  ∀ n, (P23632017077889077.a n : ℤ) = A369669 n

end A369669

/-! ## A369669.P1620988148415927322

`∑{d}[A003415(n), A400249(#)]`
-/

namespace A369669.P1620988148415927322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A400249 d

end

end A369669.P1620988148415927322

namespace A369669

/-- `∑{d}[A003415(n), A400249(#)]` -/
def P1620988148415927322.Spec : Prop :=
  ∀ n, P1620988148415927322.a n = A369669 n

end A369669

/-! ## A369669.P17920469834857109263

`∑{d}[A168036(n)+n, A400249(#)]`
-/

namespace A369669.P17920469834857109263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168036 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A400249 d

end

end A369669.P17920469834857109263

namespace A369669

/-- `∑{d}[A168036(n)+n, A400249(#)]` -/
def P17920469834857109263.Spec : Prop :=
  ∀ n, P17920469834857109263.a n = A369669 n

end A369669

/-! ## A369669.P14258156064265020647

`A003415(n)/∏{p}[A327965(n), #]`
-/

namespace A369669.P14258156064265020647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327965 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003415 n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, p : ℕ) : ℚ)

end

end A369669.P14258156064265020647

namespace A369669

/-- `A003415(n)/∏{p}[A327965(n), #]` -/
def P14258156064265020647.Spec : Prop :=
  ∀ n, P14258156064265020647.a n = (A369669 n : ℚ)

end A369669

/-! ## A369669.P7536153395787632193

`∑{d}[∑{d}[n, A300251(#)], A400249(#)]`
-/

namespace A369669.P7536153395787632193
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A300251 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A400249 d

end

end A369669.P7536153395787632193

namespace A369669

/-- `∑{d}[∑{d}[n, A300251(#)], A400249(#)]` -/
def P7536153395787632193.Spec : Prop :=
  ∀ n, P7536153395787632193.a n = A369669 n

end A369669

/-! ## A369669.P8472928182514534667

`gcd(A129283(n)-n, A068346(A028310(n)))`
-/

namespace A369669.P8472928182514534667
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A129283 n - (n : ℤ)) (A068346 (A028310 n).toNat)

end

end A369669.P8472928182514534667

namespace A369669

/-- `gcd(A129283(n)-n, A068346(A028310(n)))` -/
def P8472928182514534667.Spec : Prop :=
  ∀ n, (P8472928182514534667.a n : ℤ) = A369669 n

end A369669

/-! ## A369669.P13435226731067635627

`∑{d}[A276086(n)-A373849(n), A400249(#)]`
-/

namespace A369669.P13435226731067635627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n - A373849 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A400249 d

end

end A369669.P13435226731067635627

namespace A369669

/-- `∑{d}[A276086(n)-A373849(n), A400249(#)]` -/
def P13435226731067635627.Spec : Prop :=
  ∀ n, P13435226731067635627.a n = A369669 n

end A369669

/-! ## A369669.P18023028705258238473

`∑{d}[2*A368921(n)-A368922(n), A400249(#)]`
-/

namespace A369669.P18023028705258238473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A368921 n - A368922 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A400249 d

end

end A369669.P18023028705258238473

namespace A369669

/-- `∑{d}[2*A368921(n)-A368922(n), A400249(#)]` -/
def P18023028705258238473.Spec : Prop :=
  ∀ n, P18023028705258238473.a n = A369669 n

end A369669

/-! ## A369669.P11371168520727205913

`gcd(A319703(n-(1-n)%(n+1)+1), A368921(A028310(n)))`
-/

namespace A369669.P11371168520727205913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A319703 ((n : ℤ) - Int.tmod (1 - (n : ℤ)) (n + 1 : ℤ) + 1).toNat) (A368921 (A028310 n).toNat)

end

end A369669.P11371168520727205913

namespace A369669

/-- `gcd(A319703(n-(1-n)%(n+1)+1), A368921(A028310(n)))` -/
def P11371168520727205913.Spec : Prop :=
  ∀ n, (P11371168520727205913.a n : ℤ) = A369669 n

end A369669

/-! ## A369669.P4490316848969941081

`gcd(n+A168036(n), A003415(A003415(n)))`
-/

namespace A369669.P4490316848969941081
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) + A168036 n) (A003415 (A003415 n).toNat)

end

end A369669.P4490316848969941081

namespace A369669

/-- `gcd(n+A168036(n), A003415(A003415(n)))` -/
def P4490316848969941081.Spec : Prop :=
  ∀ n, (P4490316848969941081.a n : ℤ) = A369669 n

/-- Found by the tactic `unfold_references`. -/
theorem P4490316848969941081.correct : P4490316848969941081.Spec := by
  intro n
  simp only [A369669, Nat.add_sub_cancel, A369669.P4490316848969941081.a, A369669.P5620005508573429478.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A068346, A068346.P16736836852944168196.a, A168036, A168036.P2098310487666722677.a, A349394, A349394.P210516795435731064.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A369669

/-!
# A369670: Integers k such that k, k + 1 and 2 k + 1 all have the same number of prime factors, counted with multiplicity.

The programs for A369670, the canonical program `A369670.P3668638831264101544` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369670 has offset 1).

The definition of A369670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1578 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A369670.P3668638831264101544

`∩[A045920(n+1), A117360(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A369670

/-- `∩[A045920(n+1), A117360(n+1)]` -/
def P3668638831264101544.Spec : Prop :=
  ∀ n, (P3668638831264101544.a n : ℤ) = A369670 (n + 1)

theorem P3668638831264101544.correct : P3668638831264101544.Spec := by
  intro n
  simp only [A369670, Nat.add_sub_cancel]

end A369670

/-!
# A369671: Expansion of g.f. A(x) satisfying Sum_{n=-oo..+oo} (x^n - 4*A(x))^n = theta_4(x).

The programs for A369671, there is no canonical definition to state claims against.
-/

/-! ## A369671.P14439163612351956634

`row(A037144(10^n))`
-/

namespace A369671.P14439163612351956634
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A037144 (10 ^ n)).toNat

end

end A369671.P14439163612351956634

/-!
# A369673: a(n) = Product_{k=0..n} (2^k + 2^(n-k)).

The programs for A369673, there is no canonical definition to state claims against.
-/

/-! ## A369673.P17389533161144552585

`A045661(2^n)`
-/

namespace A369673.P17389533161144552585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045661 (2 ^ n)

end

end A369673.P17389533161144552585

/-!
# A369682: Expansion of g.f. A(x) satisfying Sum_{n>=0} (-1)^n * x^n * Product_{k=0..n} (x^k + A(x)) = theta_2(x^(1/2)) / x^(1/8).

The programs for A369682, there is no canonical definition to state claims against.
-/

/-! ## A369682.P17971092930559807475

`A030349(A290721(n+1))`
-/

namespace A369682.P17971092930559807475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030349 (A290721 (n + 1)).toNat

end

end A369682.P17971092930559807475

/-! ## A369682.P3059142154763376827

`A048105(A007696(n))+A003946(n)`
-/

namespace A369682.P3059142154763376827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (A007696 n).toNat + A003946 n

end

end A369682.P3059142154763376827

/-!
# A369683: Expansion of g.f. A(x) satisfying Sum_{n>=0} (-1)^n * x^n * Product_{k=0..n} (x^(2*k+1) + A(x)) = theta_3(x).

The programs for A369683, there is no canonical definition to state claims against.
-/

/-! ## A369683.P3867175222095225269

`A248170(A383582(n))`
-/

namespace A369683.P3867175222095225269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248170 (A383582 n).toNat

end

end A369683.P3867175222095225269

/-! ## A369683.P4298217421503599065

`A000267(A150524(n)-A285263(n))`
-/

namespace A369683.P4298217421503599065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000267 (A150524 n - A285263 n).toNat

end

end A369683.P4298217421503599065

/-! ## A369683.P9909180594319130929

`A124794(n+1)+A065712(A160506(n+1))`
-/

namespace A369683.P9909180594319130929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124794 (n + 1) + A065712 (A160506 (n + 1)).toNat

end

end A369683.P9909180594319130929

/-! ## A369683.P17402730975128352119

`∑[A342791(A247139(n+1))]-A079559(3*n+2)`
-/

namespace A369683.P17402730975128352119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342791 (A247139 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A079559 (3 * n + 2)

end

end A369683.P17402730975128352119

/-!
# A369685: Least common multiple of the first n terms of A359804.

The programs for A369685, there is no canonical definition to state claims against.
-/

/-! ## A369685.P14801752510534356224

`lcm(A359804(n), a(n-1))` with `a(0)=1`
-/

namespace A369685.P14801752510534356224
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Int.lcm (A359804 n) (a (n - 1) : ℤ)

end

end A369685.P14801752510534356224

/-! ## A369685.P12897745293559367857

`a(n-1)*A369686(n)` with `a(0)=1`
-/

namespace A369685.P12897745293559367857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A369686 n

end

end A369685.P12897745293559367857

/-! ## A369685.P9683671642811395473

`∏[A369686(n+1)]/A369686(n+1)`
-/

namespace A369685.P9683671642811395473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369686 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A369686 (n + 1) : ℚ)

end

end A369685.P9683671642811395473

/-! ## A369685.P15099241674104178189

`A278234(A124378(n+1)*A268571(n+1))`
-/

namespace A369685.P15099241674104178189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278234 (A124378 (n + 1) * A268571 (n + 1)).toNat

end

end A369685.P15099241674104178189

/-!
# A369686: LCM-transform of A359804 (see Comment and links).

The programs for A369686, there is no canonical definition to state claims against.
-/

/-! ## A369686.P13284770250459320434

`A369685(n+1)/A369685(n)`
-/

namespace A369686.P13284770250459320434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A369685 (n + 1) : ℚ) / (A369685 n : ℚ)

end

end A369686.P13284770250459320434

/-! ## A369686.P605463301257295915

`ratio[A369685(n)]`
-/

namespace A369686.P605463301257295915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369685 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A369686.P605463301257295915

/-!
# A369688: G.f. satisfies A(x) = 1 + x*A(x) + x^2*(1-x)^3*A(x)^5.

The programs for A369688, the canonical program `A369688.P15662974387302526935` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369688 has offset 0).

The definition of A369688 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369688.P15662974387302526935

`∑{#}[floor(n/2), C(n, 2*#)*C(5*#, #)/(4*#+1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369688

/-- `∑{#}[floor(n/2), C(n, 2*#)*C(5*#, #)/(4*#+1)]` -/
def P15662974387302526935.Spec : Prop :=
  ∀ n, P15662974387302526935.a n = (A369688 n : ℚ)

end A369688

/-! ## A369688.P13470561911928730223

`A007898(A302180(n))`
-/

namespace A369688.P13470561911928730223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007898 (A302180 n).toNat

end

end A369688.P13470561911928730223

namespace A369688

/-- `A007898(A302180(n))` -/
def P13470561911928730223.Spec : Prop :=
  ∀ n, P13470561911928730223.a n = A369688 n

end A369688

/-! ## A369688.P14171006637442642558

`A226190(A193111(n)+A081123(n))`
-/

namespace A369688.P14171006637442642558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A193111 n + A081123 n).toNat

end

end A369688.P14171006637442642558

namespace A369688

/-- `A226190(A193111(n)+A081123(n))` -/
def P14171006637442642558.Spec : Prop :=
  ∀ n, P14171006637442642558.a n = A369688 n

end A369688

/-!
# A369690: a(n) = max(A119288(n), A053669(n)).

The programs for A369690, the canonical program `A369690.P4428068973763237894` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369690 has offset 1).

The definition of A369690 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A119288, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A369690.P4428068973763237894

`max(A119288(n+1), A053669(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A369690

/-- `max(A119288(n+1), A053669(n+1))` -/
def P4428068973763237894.Spec : Prop :=
  ∀ n, P4428068973763237894.a n = A369690 (n + 1)

theorem P4428068973763237894.correct : P4428068973763237894.Spec := by
  intro n
  simp only [A369690, Nat.add_sub_cancel]

end A369690

/-! ## A369690.P1935056317851097769

`A006530(A053669(n+1)*A119288(n+1))`
-/

namespace A369690.P1935056317851097769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A053669 (n + 1) * A119288 (n + 1)).toNat

end

end A369690.P1935056317851097769

namespace A369690

/-- `A006530(A053669(n+1)*A119288(n+1))` -/
def P1935056317851097769.Spec : Prop :=
  ∀ n, P1935056317851097769.a n = A369690 (n + 1)

end A369690

/-! ## A369690.P12993172282632400190

`A140271(A053669(n+1)*A119288(n+1))`
-/

namespace A369690.P12993172282632400190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140271 (A053669 (n + 1) * A119288 (n + 1)).toNat

end

end A369690.P12993172282632400190

namespace A369690

/-- `A140271(A053669(n+1)*A119288(n+1))` -/
def P12993172282632400190.Spec : Prop :=
  ∀ n, P12993172282632400190.a n = A369690 (n + 1)

end A369690

/-! ## A369690.P15272673542979265749

`A112047(A080160(n+1))`
-/

namespace A369690.P15272673542979265749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112047 (A080160 (n + 1)).toNat

end

end A369690.P15272673542979265749

namespace A369690

/-- `A112047(A080160(n+1))` -/
def P15272673542979265749.Spec : Prop :=
  ∀ n, P15272673542979265749.a n = A369690 (n + 1)

end A369690

/-! ## A369690.P8918331530569256807

`A374516(A269695(n+1))`
-/

namespace A369690.P8918331530569256807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374516 (A269695 (n + 1)).toNat

end

end A369690.P8918331530569256807

namespace A369690

/-- `A374516(A269695(n+1))` -/
def P8918331530569256807.Spec : Prop :=
  ∀ n, P8918331530569256807.a n = A369690 (n + 1)

end A369690

/-!
# A369691: G.f. satisfies A(x) = 1/(1-x)^3 + x^3*A(x)^3.

The programs for A369691, the canonical program `A369691.P15576742322344830780` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369691 has offset 0).

The definition of A369691 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369691.P15576742322344830780

`∑{#}[floor(n/3), C(n+3*#+2, n-3*#)*C(3*#, #)/(2*#+1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369691

/-- `∑{#}[floor(n/3), C(n+3*#+2, n-3*#)*C(3*#, #)/(2*#+1)]` -/
def P15576742322344830780.Spec : Prop :=
  ∀ n, P15576742322344830780.a n = (A369691 n : ℚ)

end A369691

/-! ## A369691.P3660585402928179582

`∑[A350799(A212961(n))+n]`
-/

namespace A369691.P3660585402928179582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350799 (A212961 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369691.P3660585402928179582

namespace A369691

/-- `∑[A350799(A212961(n))+n]` -/
def P3660585402928179582.Spec : Prop :=
  ∀ n, P3660585402928179582.a n = A369691 n

end A369691

/-! ## A369691.P3003772750735521565

`∑[A331593(A308113(n))+n]`
-/

namespace A369691.P3003772750735521565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331593 (A308113 n).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A369691.P3003772750735521565

namespace A369691

/-- `∑[A331593(A308113(n))+n]` -/
def P3003772750735521565.Spec : Prop :=
  ∀ n, P3003772750735521565.a n = A369691 n

end A369691

/-!
# A369692: Connected domination number of the n X n grid graph.

The programs for A369692, there is no canonical definition to state claims against.
-/

/-! ## A369692.P7201848949165857852

`(n+1)²-A320666(n+1)`
-/

namespace A369692.P7201848949165857852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A320666 (n + 1)

end

end A369692.P7201848949165857852

/-! ## A369692.P14045730134773672803

`A381475((n+1)²+n²)`
-/

namespace A369692.P14045730134773672803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381475 ((n + 1) ^ 2 + n ^ 2)

end

end A369692.P14045730134773672803

/-! ## A369692.P15034276625759227342

`record[gcd(A114327(n), A381475(n+1))]`
-/

namespace A369692.P15034276625759227342
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A381475 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A369692.P15034276625759227342

/-!
# A369693: G.f. satisfies A(x) = 1/(1-x)^4 + x^4*A(x)^4.

The programs for A369693, the canonical program `A369693.P5510914426927810995` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369693 has offset 0).

The definition of A369693 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369693.P5510914426927810995

`∑{#}[floor(n/4), C(n+8*#+3, n-4*#)*C(4*#, #)/(3*#+1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369693

/-- `∑{#}[floor(n/4), C(n+8*#+3, n-4*#)*C(4*#, #)/(3*#+1)]` -/
def P5510914426927810995.Spec : Prop :=
  ∀ n, P5510914426927810995.a n = (A369693 n : ℚ)

end A369693

/-!
# A369694: Expansion of (1/x) * Series_Reversion( x * ((1-x)^3-x^2) ).

The programs for A369694, the canonical program `A369694.P14254156926648132804` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369694 has offset 0).

The definition of A369694 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369694.P14254156926648132804

`1/(n+1)*∑{#}[floor(n/2), C(n+#, #)*C(4*n+#+2, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369694

/-- `1/(n+1)*∑{#}[floor(n/2), C(n+#, #)*C(4*n+#+2, n-2*#)]` -/
def P14254156926648132804.Spec : Prop :=
  ∀ n, P14254156926648132804.a n = (A369694 n : ℚ)

end A369694

/-! ## A369694.P10337389172133722855

`A331381(n)+A121930(A210478(2*n+1))`
-/

namespace A369694.P10337389172133722855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331381 n + A121930 (A210478 (2 * n + 1)).toNat

end

end A369694.P10337389172133722855

namespace A369694

/-- `A331381(n)+A121930(A210478(2*n+1))` -/
def P10337389172133722855.Spec : Prop :=
  ∀ n, P10337389172133722855.a n = A369694 n

end A369694

/-!
# A369695: Number of ordered pairs (p,q) of partitions of n such that the set of parts in q is equal to the set of parts in p.

The programs for A369695, there is no canonical definition to state claims against.
-/

/-! ## A369695.P14170169751927730086

`2*A369697(n)+A000041(n)`
-/

namespace A369695.P14170169751927730086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A369697 n + A000041 n

end

end A369695.P14170169751927730086

/-! ## A369695.P17730970049883476957

`2*A369696(n)-A000041(n)`
-/

namespace A369695.P17730970049883476957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A369696 n - A000041 n

end

end A369695.P17730970049883476957

/-! ## A369695.P12697794113101315681

`A369697(n)+A369696(n)`
-/

namespace A369695.P12697794113101315681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369697 n + A369696 n

end

end A369695.P12697794113101315681

/-! ## A369695.P6220838131208567693

`A369704(n)-A369910(n)`
-/

namespace A369695.P6220838131208567693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369704 n - A369910 n

end

end A369695.P6220838131208567693

/-! ## A369695.P11805764212580121819

`A000041(n)+A369707(n)-A369910(n)`
-/

namespace A369695.P11805764212580121819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n + (A369707 n - A369910 n)

end

end A369695.P11805764212580121819

/-!
# A369696: Number of unordered pairs (p,q) of partitions of n such that the set of parts in q is equal to the set of parts in p.

The programs for A369696, there is no canonical definition to state claims against.
-/

/-! ## A369696.P7133573789678804902

`(A000041(n)+A369695(n))/2`
-/

namespace A369696.P7133573789678804902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 n + A369695 n : ℚ) / 2

end

end A369696.P7133573789678804902

/-! ## A369696.P7983481006708834650

`A369697(n)+A000041(n)`
-/

namespace A369696.P7983481006708834650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369697 n + A000041 n

end

end A369696.P7983481006708834650

/-! ## A369696.P11470921610988278049

`A369695(n)-A369697(n)`
-/

namespace A369696.P11470921610988278049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369695 n - A369697 n

end

end A369696.P11470921610988278049

/-! ## A369696.P11550770037158825480

`A369697(n)+A369704(n)-A369707(n)`
-/

namespace A369696.P11550770037158825480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369697 n + (A369704 n - A369707 n)

end

end A369696.P11550770037158825480

/-! ## A369696.P2296489268121979976

`A369704(n)-(A369910(n)+A369697(n))`
-/

namespace A369696.P2296489268121979976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369704 n - (A369910 n + A369697 n)

end

end A369696.P2296489268121979976

/-! ## A369696.P12245089196088555587

`A000041(n)+(A369707(n)-A369910(n))/2`
-/

namespace A369696.P12245089196088555587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000041 n : ℚ) + (A369707 n - A369910 n : ℚ) / 2

end

end A369696.P12245089196088555587

/-! ## A369696.P12786755608408399787

`A369697(n)+A256193(∑[n])`
-/

namespace A369696.P12786755608408399787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369697 n + A256193 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A369696.P12786755608408399787

/-! ## A369696.P9805324525925808078

`A369697(n)+A241736(n)+A241735(n)`
-/

namespace A369696.P9805324525925808078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369697 n + A241736 n + A241735 n

end

end A369696.P9805324525925808078

/-! ## A369696.P2583931809341278504

`A369697(n)+A241761(n)+A241760(n)`
-/

namespace A369696.P2583931809341278504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369697 n + A241761 n + A241760 n

end

end A369696.P2583931809341278504

/-!
# A369697: Number of unordered pairs (p,q) of distinct partitions of n such that the set of parts in q is equal to the set of parts in p.

The programs for A369697, there is no canonical definition to state claims against.
-/

/-! ## A369697.P3041608084862727982

`(A369695(n)-A000041(n))/2`
-/

namespace A369697.P3041608084862727982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A369695 n - A000041 n : ℚ) / 2

end

end A369697.P3041608084862727982

/-! ## A369697.P951099534465842850

`A369696(n)-A000041(n)`
-/

namespace A369697.P951099534465842850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369696 n - A000041 n

end

end A369697.P951099534465842850

/-! ## A369697.P17899380769335077250

`A369695(n)-A369696(n)`
-/

namespace A369697.P17899380769335077250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369695 n - A369696 n

end

end A369697.P17899380769335077250

/-! ## A369697.P17660908891746931589

`(A369707(n)-A369910(n))/2`
-/

namespace A369697.P17660908891746931589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A369707 n - A369910 n : ℚ) / 2

end

end A369697.P17660908891746931589

/-! ## A369697.P9757808099651361063

`A004525(A369695(n)-A000041(n))`
-/

namespace A369697.P9757808099651361063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A369695 n - A000041 n).toNat

end

end A369697.P9757808099651361063

/-!
# A369698: AGM transform of positive cubes.

The programs for A369698, the canonical program `A369698.P8059329653668936442` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A369698 has offset 1).

The definition of A369698 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A369698.P8059329653668936442

`((n+1)*(n+2)/2)^(2*(n+1))-(n+1)^(n+1)*(n+1)!^3`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A369698

/-- `((n+1)*(n+2)/2)^(2*(n+1))-(n+1)^(n+1)*(n+1)!^3` -/
def P8059329653668936442.Spec : Prop :=
  ∀ n, P8059329653668936442.a n = (A369698 (n + 1) : ℚ)

end A369698

/-!
# A369699: a(n) = ( Product_{k=2..n-1} k^k )^2*2^n.

The programs for A369699, there is no canonical definition to state claims against.
-/

/-! ## A369699.P4559087559719191479

`∏[A343110(A237755(n+1)!)]`
-/

namespace A369699.P4559087559719191479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343110 (Nat.factorial (A237755 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A369699.P4559087559719191479

