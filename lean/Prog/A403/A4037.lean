import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C010
import Seq.B000.C025
import Seq.B000.C048
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C005
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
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
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C019
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.generating_function

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A403700: Lucky Ulam numbers.

The programs for A403700, there is no canonical definition to state claims against.
-/

/-! ## A403700.P11430863314812969036

`∩[A000959(n+1), A382797(n+1)]`
-/

namespace A403700.P11430863314812969036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382797 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403700.P11430863314812969036

/-! ## A403700.P3955184951979140594

`∩[A000959(n+1), A002858(n+1)]`
-/

namespace A403700.P3955184951979140594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403700.P3955184951979140594

/-! ## A403700.P2776272063694652671

`filter[A002858(n+1), A145649(#)]`
-/

namespace A403700.P2776272063694652671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002858 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145649 (f1 j).toNat = 1) n)

end

end A403700.P2776272063694652671

/-! ## A403700.P3394905764210226832

`filter[A382797(n+1), A145649(#)]`
-/

namespace A403700.P3394905764210226832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382797 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145649 (f1 j).toNat = 1) n)

end

end A403700.P3394905764210226832

/-!
# A403710: Generalized superior highly composite numbers for sigma_{-2}: integers k > 1 for which there is an e > 0 such that sigma_{-2}(k)/k^e >= sigma_{-2}(m)/m^e for all m >= 1.

The programs for A403710, there is no canonical definition to state claims against.
-/

/-! ## A403710.P11769990583755198723

`∩[A163264(n+1), A309233(n+1)]`
-/

namespace A403710.P11769990583755198723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163264 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403710.P11769990583755198723

/-! ## A403710.P13391679546735377899

`filter[A309233(n+1), A285080(#)]`
-/

namespace A403710.P13391679546735377899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309233 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A285080 (f1 j).toNat = 1) n)

end

end A403710.P13391679546735377899

/-! ## A403710.P3317762689741392207

`filter[A309233(n+2), A190239(#)]`
-/

namespace A403710.P3317762689741392207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309233 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A190239 (f1 j).toNat = 1) n)

end

end A403710.P3317762689741392207

/-! ## A403710.P10314168317830801408

`∩[A067698(n+1), A309233(n+1)]`
-/

namespace A403710.P10314168317830801408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067698 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309233 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A403710.P10314168317830801408

/-!
# A403711: Generalized superior highly composite numbers for sigma_{-3}: integers k > 1 for which there is an e > 0 such that sigma_{-3}(k)/k^e >= sigma_{-3}(m)/m^e for all m >= 1.

The programs for A403711, there is no canonical definition to state claims against.
-/

/-! ## A403711.P16002004082520864559

`filter[A138570(n+1), A049240(#)]`
-/

namespace A403711.P16002004082520864559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A403711.P16002004082520864559

/-! ## A403711.P12431211294692620558

`filter[A138570(n+1), A117567(#)]`
-/

namespace A403711.P12431211294692620558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A117567 (f1 j).toNat = 1) n)

end

end A403711.P12431211294692620558

/-! ## A403711.P18313328028499837580

`filter[A138570(n+1), A178226(#)]`
-/

namespace A403711.P18313328028499837580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178226 (f1 j).toNat = 1) n)

end

end A403711.P18313328028499837580

/-! ## A403711.P2894910755040844815

`filter[A138570(n+1), A254377(#)]`
-/

namespace A403711.P2894910755040844815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A254377 (f1 j).toNat = 1) n)

end

end A403711.P2894910755040844815

/-! ## A403711.P10943175983535023370

`filter[A138570(n+1), A327532(#)]`
-/

namespace A403711.P10943175983535023370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138570 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A327532 (f1 j).toNat = 1) n)

end

end A403711.P10943175983535023370

/-!
# A403717: Expansion of Product_{k>=1} 1/(((1 - x^(5*k-3))*(1 - x^(5*k-2)))^11*(1 - x^(5*k-4))*(1 - x^(5*k-1))).

The programs for A403717, there is no canonical definition to state claims against.
-/

/-! ## A403717.P11130449157816829153

`A403716(n+2)-11*A121591(n+2)`
-/

namespace A403717.P11130449157816829153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403716 (n + 2) - 11 * A121591 (n + 2)

end

end A403717.P11130449157816829153

/-!
# A403718: Expansion of Product_{k>=1} (1 - x^(5*k))*(1 - x^(5*k-4))*(1 - x^(5*k-1))/((1 - x^(5*k-3))*(1 - x^(5*k-2)))^2.

The programs for A403718, there is no canonical definition to state claims against.
-/

/-! ## A403718.P7613435460106161307

`A053263(n)-3*A053267(n+1)`
-/

namespace A403718.P7613435460106161307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053263 n - 3 * A053267 (n + 1)

end

end A403718.P7613435460106161307

/-!
# A403727: Number of fixed points of the radius-2 majority cellular automaton on a ring of n cells.

The programs for A403727, the canonical program `A403727.P8602057365631195391` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403727 has offset 1).

The definition of A403727 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403727.P8602057365631195391

`ogf((2-6x^2+4x^3+6x^5-8x^7)/(1-2x+2x^3-x^4-x^6+x^8))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A403727

/-- `ogf((2-6x^2+4x^3+6x^5-8x^7)/(1-2x+2x^3-x^4-x^6+x^8))` -/
def P8602057365631195391.Spec : Prop :=
  ∀ n, P8602057365631195391.a n = A403727 (n + 1)

theorem P8602057365631195391.correct : P8602057365631195391.Spec := by
  intro n
  simp only [A403727, Nat.add_sub_cancel]

end A403727

/-! ## A403727.P15523777226875814701

`2*a(n-1)-2*a(n-3)+a(n-4)+a(n-6)-a(n-8)` with `a(0)=2, a(1)=4, a(2)=2, a(3)=4, a(4)=2, a(5)=10, a(6)=16, a(7)=28`
-/

namespace A403727.P15523777226875814701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 2, 4, 2, 10, 16, 28] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) + a (n - 6) - a (n - 8)

end

end A403727.P15523777226875814701

namespace A403727

/-- `2*a(n-1)-2*a(n-3)+a(n-4)+a(n-6)-a(n-8)` -/
def P15523777226875814701.Spec : Prop :=
  ∀ n, P15523777226875814701.a n = A403727 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15523777226875814701.correct : P15523777226875814701.Spec := by
  sequence_tactic Tactics.generating_function [A403727] [A403727.P15523777226875814701.a, A403727.P8602057365631195391.a] [] {numerator := [2, 0, -6, 4, 0, 6, 0, -8], denominator := [1, -2, 0, 2, -1, 0, -1, 0, 1], expansion := "canonical", seeds := 8, shifts := [1, 3, 4, 6, 8], features := []}

end A403727

/-!
# A403728: Symmetric array read by antidiagonals: A(n,m) is the distinguishing number of the action of the Cartesian product of two symmetric groups S_n × S_m on [n] × [m].

The programs for A403728, there is no canonical definition to state claims against.
-/

/-! ## A403728.P4578801251915015239

`A124748(A143088(n))`
-/

namespace A403728.P4578801251915015239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124748 (A143088 n).toNat

end

end A403728.P4578801251915015239

/-! ## A403728.P12215576118879157518

`A363489(A317644(n))`
-/

namespace A403728.P12215576118879157518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363489 (A317644 n).toNat

end

end A403728.P12215576118879157518

/-! ## A403728.P13157335023678271797

`A067132(A220800(n+1))`
-/

namespace A403728.P13157335023678271797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067132 (A220800 (n + 1)).toNat

end

end A403728.P13157335023678271797

/-! ## A403728.P6557245044670450736

`A402435(A350771(n+1))`
-/

namespace A403728.P6557245044670450736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402435 (A350771 (n + 1)).toNat

end

end A403728.P6557245044670450736

/-!
# A403738: Numbers k such that k! + 1 is divisible by at least two distinct primes.

The programs for A403738, there is no canonical definition to state claims against.
-/

/-! ## A403738.P10073602449223665807

`A088331(A009005(n+1))`
-/

namespace A403738.P10073602449223665807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088331 (A009005 (n + 1)).toNat

end

end A403738.P10073602449223665807

/-!
# A403753: Number of n X n (0,1)-matrices with permanent equal to 2.

The programs for A403753, there is no canonical definition to state claims against.
-/

/-! ## A403753.P5538875889073692641

`n!*A402337(n)/2`
-/

namespace A403753.P5538875889073692641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial n : ℤ) * A402337 n : ℚ) / 2

end

end A403753.P5538875889073692641

/-!
# A403756: a(n) = phi(2*n+1)/2^omega(2*n+1).

The programs for A403756, the canonical program `A403756.P14358462317592260215` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A403756 has offset 0).

The definition of A403756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A403756.P14358462317592260215

`A000010(2*n+1)/2^A001221(2*n+1)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A403756

/-- `A000010(2*n+1)/2^A001221(2*n+1)` -/
def P14358462317592260215.Spec : Prop :=
  ∀ n, P14358462317592260215.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P4624373254025940035

`A037225(n)/A100007(n+1)`
-/

namespace A403756.P4624373254025940035
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037225 n : ℚ) / (A100007 (n + 1) : ℚ)

end

end A403756.P4624373254025940035

namespace A403756

/-- `A037225(n)/A100007(n+1)` -/
def P4624373254025940035.Spec : Prop :=
  ∀ n, P4624373254025940035.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P17417287076858685553

`A000010(2*n+1)/A100007(n+1)`
-/

namespace A403756.P17417287076858685553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A100007 (n + 1) : ℚ)

end

end A403756.P17417287076858685553

namespace A403756

/-- `A000010(2*n+1)/A100007(n+1)` -/
def P17417287076858685553.Spec : Prop :=
  ∀ n, P17417287076858685553.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P17771607196517191695

`A046073(Δ[n²])`
-/

namespace A403756.P17771607196517191695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046073 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A403756.P17771607196517191695

namespace A403756

/-- `A046073(Δ[n²])` -/
def P17771607196517191695.Spec : Prop :=
  ∀ n, P17771607196517191695.a n = A403756 n

end A403756

/-! ## A403756.P7834684446303017313

`A089692(Δ[n²])`
-/

namespace A403756.P7834684446303017313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089692 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A403756.P7834684446303017313

namespace A403756

/-- `A089692(Δ[n²])` -/
def P7834684446303017313.Spec : Prop :=
  ∀ n, P7834684446303017313.a n = A403756 n

end A403756

/-! ## A403756.P7544981796913742686

`A070306(Δ[n²])/2`
-/

namespace A403756.P7544981796913742686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070306 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A403756.P7544981796913742686

namespace A403756

/-- `A070306(Δ[n²])/2` -/
def P7544981796913742686.Spec : Prop :=
  ∀ n, P7544981796913742686.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P11016914992059340215

`A248003(2*n+1)/(2*n+1)`
-/

namespace A403756.P11016914992059340215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248003 (2 * n + 1) : ℚ) / (2 * n + 1 : ℚ)

end

end A403756.P11016914992059340215

namespace A403756

/-- `A248003(2*n+1)/(2*n+1)` -/
def P11016914992059340215.Spec : Prop :=
  ∀ n, P11016914992059340215.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P2034112251091807010

`A037225(n)/A034444(2*n+1)`
-/

namespace A403756.P2034112251091807010
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037225 n : ℚ) / (A034444 (2 * n + 1) : ℚ)

end

end A403756.P2034112251091807010

namespace A403756

/-- `A037225(n)/A034444(2*n+1)` -/
def P2034112251091807010.Spec : Prop :=
  ∀ n, P2034112251091807010.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P18191630333851667

`A060839(2*n+1)*A293483(2*n+1)`
-/

namespace A403756.P18191630333851667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060839 (2 * n + 1) * A293483 (2 * n + 1)

end

end A403756.P18191630333851667

namespace A403756

/-- `A060839(2*n+1)*A293483(2*n+1)` -/
def P18191630333851667.Spec : Prop :=
  ∀ n, P18191630333851667.a n = A403756 n

end A403756

/-! ## A403756.P5654414648631200827

`A000010(2*n+1)/A034444(2*n+1)`
-/

namespace A403756.P5654414648631200827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A034444 (2 * n + 1) : ℚ)

end

end A403756.P5654414648631200827

namespace A403756

/-- `A000010(2*n+1)/A034444(2*n+1)` -/
def P5654414648631200827.Spec : Prop :=
  ∀ n, P5654414648631200827.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P5626824540214733982

`A000010(2*n+1)/A060594(2*n+1)`
-/

namespace A403756.P5626824540214733982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A060594 (2 * n + 1) : ℚ)

end

end A403756.P5626824540214733982

namespace A403756

/-- `A000010(2*n+1)/A060594(2*n+1)` -/
def P5626824540214733982.Spec : Prop :=
  ∀ n, P5626824540214733982.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P16757100217769388696

`A062570(2*n+1)/A034444(2*n+1)`
-/

namespace A403756.P16757100217769388696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062570 (2 * n + 1) : ℚ) / (A034444 (2 * n + 1) : ℚ)

end

end A403756.P16757100217769388696

namespace A403756

/-- `A062570(2*n+1)/A034444(2*n+1)` -/
def P16757100217769388696.Spec : Prop :=
  ∀ n, P16757100217769388696.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P10362439070016962339

`A090780(2*n+1)/A007947(2*n+1)`
-/

namespace A403756.P10362439070016962339
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090780 (2 * n + 1) : ℚ) / (A007947 (2 * n + 1) : ℚ)

end

end A403756.P10362439070016962339

namespace A403756

/-- `A090780(2*n+1)/A007947(2*n+1)` -/
def P10362439070016962339.Spec : Prop :=
  ∀ n, P10362439070016962339.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P5366512290937795813

`A062570(2*n+1)/A060594(2*n+1)`
-/

namespace A403756.P5366512290937795813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062570 (2 * n + 1) : ℚ) / (A060594 (2 * n + 1) : ℚ)

end

end A403756.P5366512290937795813

namespace A403756

/-- `A062570(2*n+1)/A060594(2*n+1)` -/
def P5366512290937795813.Spec : Prop :=
  ∀ n, P5366512290937795813.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P11362933042530214076

`A000010(2*n+1)/A327730(2*n+1)`
-/

namespace A403756.P11362933042530214076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (2 * n + 1) : ℚ) / (A327730 (2 * n + 1) : ℚ)

end

end A403756.P11362933042530214076

namespace A403756

/-- `A000010(2*n+1)/A327730(2*n+1)` -/
def P11362933042530214076.Spec : Prop :=
  ∀ n, P11362933042530214076.a n = (A403756 n : ℚ)

end A403756

/-! ## A403756.P4975121144131914456

`A070306(4*n+2)`
-/

namespace A403756.P4975121144131914456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070306 (4 * n + 2)

end

end A403756.P4975121144131914456

namespace A403756

/-- `A070306(4*n+2)` -/
def P4975121144131914456.Spec : Prop :=
  ∀ n, P4975121144131914456.a n = A403756 n

end A403756

/-!
# A403775: a(n) = A003823(5*n), where A003823 gives the coefficients of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403775, there is no canonical definition to state claims against.
-/

/-! ## A403775.P16906778700563239657

`A003823(5*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403775.P16906778700563239657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003823 (5 * n)

end

end A403775.P16906778700563239657

/-! ## A403775.P11632955369001817429

`A291678(A262221(n))`
-/

namespace A403775.P11632955369001817429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291678 (A262221 n).toNat

end

end A403775.P11632955369001817429

/-! ## A403775.P10806270181687276490

`A115180(A195308(n+2))`
-/

namespace A403775.P10806270181687276490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115180 (A195308 (n + 2)).toNat

end

end A403775.P10806270181687276490

/-! ## A403775.P16330828208499327466

`A226635(A062399(n))`
-/

namespace A403775.P16330828208499327466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226635 (A062399 n).toNat

end

end A403775.P16330828208499327466

/-! ## A403775.P16023893478666485053

`A089867(A226635(n))`
-/

namespace A403775.P16023893478666485053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A226635 n).toNat

end

end A403775.P16023893478666485053

/-!
# A403776: a(n) = A003823(5*n+1), where A003823 gives the coefficients of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403776, there is no canonical definition to state claims against.
-/

/-! ## A403776.P959731370516085605

`A003823(5*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403776.P959731370516085605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003823 (5 * n + 1)

end

end A403776.P959731370516085605

/-!
# A403777: a(n) = A003823(5*n+2), where A003823 gives the coefficients of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403777, there is no canonical definition to state claims against.
-/

/-! ## A403777.P4508133095828684072

`A003823(5*n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403777.P4508133095828684072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003823 (5 * n + 2)

end

end A403777.P4508133095828684072

/-!
# A403778: a(n) = A003823(5*n+3), where A003823 gives the coefficients of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403778, there is no canonical definition to state claims against.
-/

/-! ## A403778.P14497931277797383559

`A003823(5*n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403778.P14497931277797383559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003823 (5 * n + 3)

end

end A403778.P14497931277797383559

/-! ## A403778.P10355628276371068036

`A002865(n)-(A194439(n+2)+A194439(n+2))`
-/

namespace A403778.P10355628276371068036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n - (A194439 (n + 2) + A194439 (n + 2))

end

end A403778.P10355628276371068036

/-! ## A403778.P16154855769457110786

`A128664(A016885(n))`
-/

namespace A403778.P16154855769457110786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128664 (A016885 n).toNat

end

end A403778.P16154855769457110786

/-!
# A403779: a(n) = A003823(5*n+4), where A003823 gives the coefficients of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403779, there is no canonical definition to state claims against.
-/

/-! ## A403779.P14397210812801272600

`A003823(5*n+4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403779.P14397210812801272600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003823 (5 * n + 4)

end

end A403779.P14397210812801272600

/-!
# A403780: a(n) = A007325(5*n), where A007325 gives the coefficients of the reciprocal of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403780, there is no canonical definition to state claims against.
-/

/-! ## A403780.P7065158709172725938

`A007325(5*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403780.P7065158709172725938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 (5 * n)

end

end A403780.P7065158709172725938

/-! ## A403780.P4746954573603281540

`abs(record[A007325(n+1)])`
-/

namespace A403780.P4746954573603281540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A403780.P4746954573603281540

/-! ## A403780.P9965895285057909255

`A286509(A262221(n))`
-/

namespace A403780.P9965895285057909255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286509 (A262221 n).toNat

end

end A403780.P9965895285057909255

/-! ## A403780.P10189224223304314888

`A216455(A385010(n))`
-/

namespace A403780.P10189224223304314888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216455 (A385010 n).toNat

end

end A403780.P10189224223304314888

/-! ## A403780.P5022763064571699860

`A295866(A118036(n+1))`
-/

namespace A403780.P5022763064571699860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295866 (A118036 (n + 1)).toNat

end

end A403780.P5022763064571699860

/-!
# A403781: a(n) = A007325(5*n+1), where A007325 gives the coefficients of the reciprocal of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403781, there is no canonical definition to state claims against.
-/

/-! ## A403781.P2028318300368555888

`A007325(5*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403781.P2028318300368555888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 (5 * n + 1)

end

end A403781.P2028318300368555888

/-! ## A403781.P5316884793956493228

`A027336(n)-(A194439(n+2)+A194439(n+2))`
-/

namespace A403781.P5316884793956493228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027336 n - (A194439 (n + 2) + A194439 (n + 2))

end

end A403781.P5316884793956493228

/-! ## A403781.P1196834819540729240

`A274687(A139582(n))`
-/

namespace A403781.P1196834819540729240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274687 (A139582 n).toNat

end

end A403781.P1196834819540729240

/-!
# A403782: a(n) = A007325(5*n+2), where A007325 gives the coefficients of the reciprocal of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403782, there is no canonical definition to state claims against.
-/

/-! ## A403782.P5762297466575740370

`A007325(5*n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403782.P5762297466575740370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 (5 * n + 2)

end

end A403782.P5762297466575740370

/-! ## A403782.P16452346118742173271

`A329548(A218004(n))`
-/

namespace A403782.P16452346118742173271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329548 (A218004 n).toNat

end

end A403782.P16452346118742173271

/-! ## A403782.P17489240069181051422

`A252474(A000041(n))`
-/

namespace A403782.P17489240069181051422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252474 (A000041 n).toNat

end

end A403782.P17489240069181051422

/-! ## A403782.P2072693237261028918

`A373298(A062399(n))`
-/

namespace A403782.P2072693237261028918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373298 (A062399 n).toNat

end

end A403782.P2072693237261028918

/-! ## A403782.P17927292862016041779

`A227394(A001521(n+1))`
-/

namespace A403782.P17927292862016041779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227394 (A001521 (n + 1)).toNat

end

end A403782.P17927292862016041779

/-!
# A403783: a(n) = A007325(5*n+3), where A007325 gives the coefficients of the reciprocal of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403783, there is no canonical definition to state claims against.
-/

/-! ## A403783.P17400442478638293620

`A007325(5*n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403783.P17400442478638293620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 (5 * n + 3)

end

end A403783.P17400442478638293620

/-!
# A403784: a(n) = A007325(5*n+4), where A007325 gives the coefficients of the reciprocal of the Rogers-Ramanujan continued fraction 1 + x/(1 + x^2/(1 + x^3/(1 + ...))).

The programs for A403784, there is no canonical definition to state claims against.
-/

/-! ## A403784.P6049774711346637446

`A007325(5*n+4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403784.P6049774711346637446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007325 (5 * n + 4)

end

end A403784.P6049774711346637446

/-! ## A403784.P7828728834916597475

`A386586(A325534(n+1))-A336106(n+1)`
-/

namespace A403784.P7828728834916597475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386586 (A325534 (n + 1)).toNat - A336106 (n + 1)

end

end A403784.P7828728834916597475

/-!
# A403796: a(n) is the least k such that the binary expansion of the k-th triangular number has exactly n zeros.

The programs for A403796, there is no canonical definition to state claims against.
-/

/-! ## A403796.P18088832983440436718

`fo[A403608(n)]`
-/

namespace A403796.P18088832983440436718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A403608 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A403796.P18088832983440436718

