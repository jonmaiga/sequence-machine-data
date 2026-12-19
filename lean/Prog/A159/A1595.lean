import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C014
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C045
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C011
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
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
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A159547: Smallest number b such that the number whose digits are n in base b is a skinny number.

The programs for A159547, there is no canonical definition to state claims against.
-/

/-! ## A159547.P1818646634687286603

`A352598(n+1)+A208879(A079218(n))`
-/

namespace A159547.P1818646634687286603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352598 (n + 1) + A208879 (A079218 n).toNat

end

end A159547.P1818646634687286603

/-! ## A159547.P15689972787854755954

`A352598(n+1)+A175685(A215136(n+1))`
-/

namespace A159547.P15689972787854755954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352598 (n + 1) + A175685 (A215136 (n + 1)).toNat

end

end A159547.P15689972787854755954

/-! ## A159547.P7953436518545557013

`A352598(n+1)+A030598((n+1)*Δ[n^3])`
-/

namespace A159547.P7953436518545557013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352598 (n + 1) + A030598 ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A159547.P7953436518545557013

/-! ## A159547.P13390964435706734851

`A010054(A000220(n+1))+A003132(n+1)`
-/

namespace A159547.P13390964435706734851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (A000220 (n + 1)).toNat + A003132 (n + 1)

end

end A159547.P13390964435706734851

/-! ## A159547.P5802403812989834574

`A062331(n+1)+A033999(A088011(3*(n+1)))`
-/

namespace A159547.P5802403812989834574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062331 (n + 1) + A033999 (A088011 (3 * (n + 1))).toNat

end

end A159547.P5802403812989834574

/-!
# A159548: Positive numbers y such that y^2 is of the form x^2+(x+199)^2 with integer x.

The programs for A159548, the canonical program `A159548.P4541955225460855441` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159548 has offset 1).

The definition of A159548 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A159548.P4541955225460855441

`ogf((181+199x+221x^2-221x^3-199x^4-181x^5)/(1-6x^3+x^6))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A159548

/-- `ogf((181+199x+221x^2-221x^3-199x^4-181x^5)/(1-6x^3+x^6))` -/
def P4541955225460855441.Spec : Prop :=
  ∀ n, P4541955225460855441.a n = A159548 (n + 1)

theorem P4541955225460855441.correct : P4541955225460855441.Spec := by
  intro n
  simp only [A159548, Nat.add_sub_cancel]

end A159548

/-!
# A159551: a(n) = 101*n + 10.

The programs for A159551, the canonical program `A159551.P10438509804483078032` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159551 has offset 0).

The definition of A159551 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `101*n+10` (program `A159551.P10438509804483078032`, by `A159551.P10438509804483078032.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A159551.P10438509804483078032

`101*n+10`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A159551

/-- `101*n+10` -/
def P10438509804483078032.Spec : Prop :=
  ∀ n, (P10438509804483078032.a n : ℤ) = A159551 n

theorem P10438509804483078032.correct : P10438509804483078032.Spec := by
  intro n
  simp only [A159551]

end A159551

/-!
# A159553: a(n) = Sum_{k=0..n} binomial(n,k) * gcd(n,k).

The programs for A159553, the canonical program `A159553.P6609674736620110600` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159553 has offset 1).

The definition of A159553 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n+1, C(n+1, #)*gcd(n+1, #)]` (program `A159553.P6609674736620110600`, by `A159553.P6609674736620110600.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A159553.P1613638877878603596

`A159068(n+1)+n+1`
-/

namespace A159553.P1613638877878603596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159068 (n + 1) + (n + 1 : ℤ)

end

end A159553.P1613638877878603596

namespace A159553

/-- `A159068(n+1)+n+1` -/
def P1613638877878603596.Spec : Prop :=
  ∀ n, P1613638877878603596.a n = A159553 (n + 1)

end A159553

/-! ## A159553.P6609674736620110600

`∑{#}[n+1, C(n+1, #)*gcd(n+1, #)]`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A159553

/-- `∑{#}[n+1, C(n+1, #)*gcd(n+1, #)]` -/
def P6609674736620110600.Spec : Prop :=
  ∀ n, (P6609674736620110600.a n : ℤ) = A159553 (n + 1)

theorem P6609674736620110600.correct : P6609674736620110600.Spec := by
  intro n
  simp only [A159553, Nat.add_sub_cancel]

end A159553

/-! ## A159553.P6698378819444553115

`1+A159068(1+n)+n`
-/

namespace A159553.P6698378819444553115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (A159068 (1 + n) + (n : ℤ))

end

end A159553.P6698378819444553115

namespace A159553

/-- `1+A159068(1+n)+n` -/
def P6698378819444553115.Spec : Prop :=
  ∀ n, P6698378819444553115.a n = A159553 (n + 1)

end A159553

/-! ## A159553.P2892392652215065033

`(1+n)*A159554(n+1)`
-/

namespace A159553.P2892392652215065033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A159554 (n + 1)

end

end A159553.P2892392652215065033

namespace A159553

/-- `(1+n)*A159554(n+1)` -/
def P2892392652215065033.Spec : Prop :=
  ∀ n, P2892392652215065033.a n = A159553 (n + 1)

end A159553

/-! ## A159553.P14018362974875180912

`(n+1)*(A159069(n+1)+1)`
-/

namespace A159553.P14018362974875180912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A159069 (n + 1) + 1)

end

end A159553.P14018362974875180912

namespace A159553

/-- `(n+1)*(A159069(n+1)+1)` -/
def P14018362974875180912.Spec : Prop :=
  ∀ n, P14018362974875180912.a n = A159553 (n + 1)

end A159553

/-!
# A159554: a(n) = A159553(n)/n.

The programs for A159554, the canonical program `A159554.P17486129621723674390` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159554 has offset 1).

The definition of A159554 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A159554.P17486129621723674390

`A159553(n+1)/(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A159554

/-- `A159553(n+1)/(n+1)` -/
def P17486129621723674390.Spec : Prop :=
  ∀ n, P17486129621723674390.a n = (A159554 (n + 1) : ℚ)

end A159554

/-! ## A159554.P10493505283322827924

`A159069(1+n)+1`
-/

namespace A159554.P10493505283322827924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159069 (1 + n) + 1

end

end A159554.P10493505283322827924

namespace A159554

/-- `A159069(1+n)+1` -/
def P10493505283322827924.Spec : Prop :=
  ∀ n, P10493505283322827924.a n = A159554 (n + 1)

end A159554

/-! ## A159554.P13160774853742600938

`A159068(n+1)/(n+1)+1`
-/

namespace A159554.P13160774853742600938
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159068 (n + 1) : ℚ) / (n + 1 : ℚ) + 1

end

end A159554.P13160774853742600938

namespace A159554

/-- `A159068(n+1)/(n+1)+1` -/
def P13160774853742600938.Spec : Prop :=
  ∀ n, P13160774853742600938.a n = (A159554 (n + 1) : ℚ)

end A159554

/-! ## A159554.P16011257445146923820

`A020725(A159069(n+1))`
-/

namespace A159554.P16011257445146923820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A159069 (n + 1)).toNat

end

end A159554.P16011257445146923820

namespace A159554

/-- `A020725(A159069(n+1))` -/
def P16011257445146923820.Spec : Prop :=
  ∀ n, P16011257445146923820.a n = A159554 (n + 1)

end A159554

/-!
# A159555: Numbers m where m^2 divides A159553(m), where A159553(m) = Sum_{k=0..m} binomial(m,k) * gcd(m,k).

The programs for A159555, there is no canonical definition to state claims against.
-/

/-! ## A159555.P12625567111653359916

`A078173(A205968(n))`
-/

namespace A159555.P12625567111653359916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078173 (A205968 n).toNat

end

end A159555.P12625567111653359916

/-!
# A159556: Numbers that are the sum of distinct Fibonacci primes.

The programs for A159556, there is no canonical definition to state claims against.
-/

/-! ## A159556.P14807972261337891338

`lt[A323186(∑[3*(n+1)+2]), 1]+1`
-/

namespace A159556.P14807972261337891338
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323186 (∑ j ∈ Finset.range (n + 1), f2 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n + 1

end

end A159556.P14807972261337891338

/-! ## A159556.P10537205263035200812

`A351831(A188015(n+2))`
-/

namespace A159556.P10537205263035200812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351831 (A188015 (n + 2)).toNat

end

end A159556.P10537205263035200812

/-! ## A159556.P1230018331452638774

`∑[A230643(A060611(n+2))]`
-/

namespace A159556.P1230018331452638774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230643 (A060611 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A159556.P1230018331452638774

/-! ## A159556.P3913979555301360762

`∑[A374998(A100484(n+2))]`
-/

namespace A159556.P3913979555301360762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374998 (A100484 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A159556.P3913979555301360762

/-! ## A159556.P16267848341087157676

`record[A078908(A050291(n+1))]`
-/

namespace A159556.P16267848341087157676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078908 (A050291 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A159556.P16267848341087157676

/-!
# A159557: Number of elements in the mutation class of a quiver of type D_n.

The programs for A159557, there is no canonical definition to state claims against.
-/

/-! ## A159557.P10412774508279605942

`A003239(n+3)-A126988(A210981(n+4))`
-/

namespace A159557.P10412774508279605942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003239 (n + 3) - A126988 (A210981 (n + 4)).toNat

end

end A159557.P10412774508279605942

/-! ## A159557.P10332510865644979856

`A003239(n+3)-and(A034856(n+1), A128183(2*n+3))`
-/

namespace A159557.P10332510865644979856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003239 (n + 3) - Int.land (A034856 (n + 1)) (A128183 (2 * n + 3))

end

end A159557.P10332510865644979856

/-! ## A159557.P16375108815459406020

`A003239(n+3)-and(A000040(3*n+1), A128183(2*n+3))`
-/

namespace A159557.P16375108815459406020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003239 (n + 3) - Int.land (A000040 (3 * n + 1)) (A128183 (2 * n + 3))

end

end A159557.P16375108815459406020

/-! ## A159557.P3341102255761688802

`A003239(n+3)-and(A000010(3*n+4), A128183(2*n+3))`
-/

namespace A159557.P3341102255761688802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003239 (n + 3) - Int.land (A000010 (3 * n + 4)) (A128183 (2 * n + 3))

end

end A159557.P3341102255761688802

/-! ## A159557.P16324936722838880908

`A003239(n+3)-A279082(A185956(n+1))`
-/

namespace A159557.P16324936722838880908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003239 (n + 3) - A279082 (A185956 (n + 1)).toNat

end

end A159557.P16324936722838880908

/-!
# A159558: a(n) = 2^(n^2+n) * C(n-1 + 1/2^n, n) = [x^n] 1/(1 - 2^(n+1)*x)^(1/2^n).

The programs for A159558, there is no canonical definition to state claims against.
-/

/-! ## A159558.P17675539909701493005

`A001316(n)*A134097(n)`
-/

namespace A159558.P17675539909701493005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n * A134097 n

end

end A159558.P17675539909701493005

/-! ## A159558.P4302536395882453365

`(A038573(n)+1)*A134097(n)`
-/

namespace A159558.P4302536395882453365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A038573 n + 1) * A134097 n

end

end A159558.P4302536395882453365

/-! ## A159558.P15391405572433066791

`A048896(2*n)*A134097(n)`
-/

namespace A159558.P15391405572433066791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048896 (2 * n) * A134097 n

end

end A159558.P15391405572433066791

/-! ## A159558.P17033051779662583048

`gcd(8, A106184(n))*A134097(n)`
-/

namespace A159558.P17033051779662583048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 8 (A106184 n) : ℤ) * A134097 n

end

end A159558.P17033051779662583048

/-! ## A159558.P6748810823500429179

`A106184(n)*A134097(n)/A268433(n)`
-/

namespace A159558.P6748810823500429179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106184 n * A134097 n : ℚ) / (A268433 n : ℚ)

end

end A159558.P6748810823500429179

/-!
# A159560: Minimal recursive sequence beginning with 3 such that A001221(a(n)) = A001221(n).

The programs for A159560, there is no canonical definition to state claims against.
-/

/-! ## A159560.P16278516167516310832

`record[A183024(n+5)+A027750(n+1)]`
-/

namespace A159560.P16278516167516310832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183024 (n + 5) + A027750 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A159560.P16278516167516310832

/-! ## A159560.P13607269679354448468

`lt[A135220(n+1), A224976(A118302(2*(n+2)))]`
-/

namespace A159560.P13607269679354448468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135220 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224976 (A118302 (2 * (n + 2))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A159560.P13607269679354448468

/-! ## A159560.P7387384738211854337

`lt[Δ[A005614(3*n+4)], A372821(3*n+4)]`
-/

namespace A159560.P7387384738211854337
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 (3 * n + 4)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372821 (3 * n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A159560.P7387384738211854337

/-! ## A159560.P4980660686661073885

`∑[A090822((A155212(n)+12)*A098763(n))]`
-/

namespace A159560.P4980660686661073885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090822 ((A155212 n + 12) * A098763 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A159560.P4980660686661073885

/-! ## A159560.P11147600012160511194

`lt[A098508(A033185(3*n+5)), A098508(2*n+1)]`
-/

namespace A159560.P11147600012160511194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098508 (A033185 (3 * n + 5)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098508 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A159560.P11147600012160511194

/-!
# A159565: Positive numbers y such that y^2 is of the form x^2+(x+241)^2 with integer x.

The programs for A159565, the canonical program `A159565.P15895891128297282895` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159565 has offset 1).

The definition of A159565 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A159565.P15895891128297282895

`ogf((221+241x+265x^2-265x^3-241x^4-221x^5)/(1-6x^3+x^6))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A159565

/-- `ogf((221+241x+265x^2-265x^3-241x^4-221x^5)/(1-6x^3+x^6))` -/
def P15895891128297282895.Spec : Prop :=
  ∀ n, P15895891128297282895.a n = A159565 (n + 1)

theorem P15895891128297282895.correct : P15895891128297282895.Spec := by
  intro n
  simp only [A159565, Nat.add_sub_cancel]

end A159565

/-!
# A159571: Fifth diagonal in Table A159572; previous diagonals are A000012, A000217, A000330 and A086602.

The programs for A159571, there is no canonical definition to state claims against.
-/

/-! ## A159571.P3094831898068912556

`A159572(A155212(n)+13)`
-/

namespace A159571.P3094831898068912556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159572 (A155212 n + 13).toNat

end

end A159571.P3094831898068912556

/-!
# A159574: Positive numbers y such that y^2 is of the form x^2+(x+337)^2 with integer x.

The programs for A159574, the canonical program `A159574.P5748925574555608007` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159574 has offset 1).

The definition of A159574 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A159574.P5748925574555608007

`ogf((313+337x+365x^2-365x^3-337x^4-313x^5)/(1-6x^3+x^6))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A159574

/-- `ogf((313+337x+365x^2-365x^3-337x^4-313x^5)/(1-6x^3+x^6))` -/
def P5748925574555608007.Spec : Prop :=
  ∀ n, P5748925574555608007.a n = A159574 (n + 1)

theorem P5748925574555608007.correct : P5748925574555608007.Spec := by
  intro n
  simp only [A159574, Nat.add_sub_cancel]

end A159574

/-! ## A159574.P5253754803609108267

`A159893(n+1)+A159589(n+1)-A159896(n+1)`
-/

namespace A159574.P5253754803609108267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159893 (n + 1) + A159589 (n + 1) - A159896 (n + 1)

end

end A159574.P5253754803609108267

namespace A159574

/-- `A159893(n+1)+A159589(n+1)-A159896(n+1)` -/
def P5253754803609108267.Spec : Prop :=
  ∀ n, P5253754803609108267.a n = A159574 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5253754803609108267.correct : P5253754803609108267.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A159574, Nat.add_sub_cancel, A159574.P5253754803609108267.a, A159574.P5748925574555608007.a, A159589, A159589.P10076675371509453205.a, A159893, A159893.P7087289460113041815.a, A159896, A159896.P9667497785749430751.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [313, 337, 365, -365, -337, -313] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [785, 839, 901, -901, -839, -785] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [677, 727, 785, -785, -727, -677] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [421, 449, 481, -481, -449, -421] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A159574

/-!
# A159578: Dividend associated with A116536.

The programs for A159578, there is no canonical definition to state claims against.
-/

/-! ## A159578.P6723760524678057014

`A002110(A051838(n+1))`
-/

namespace A159578.P6723760524678057014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A051838 (n + 1)).toNat

end

end A159578.P6723760524678057014

/-! ## A159578.P12183608789341916777

`A116536(n+1)*A140763(n+1)`
-/

namespace A159578.P12183608789341916777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116536 (n + 1) * A140763 (n + 1)

end

end A159578.P12183608789341916777

/-! ## A159578.P17731278973123588589

`A007504(A051838(n+1))*A116536(n+1)`
-/

namespace A159578.P17731278973123588589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A051838 (n + 1)).toNat * A116536 (n + 1)

end

end A159578.P17731278973123588589

/-! ## A159578.P5130110050072584890

`A067111(A051838(n+1))*A140763(n+1)`
-/

namespace A159578.P5130110050072584890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067111 (A051838 (n + 1)).toNat * A140763 (n + 1)

end

end A159578.P5130110050072584890

/-!
# A159580: Integral quotients occur consecutively this many times (in sequence associated with A051838 and A116536).

The programs for A159580, there is no canonical definition to state claims against.
-/

/-! ## A159580.P7323454408624602660

`p?[lcm(A128920(n+1), A128920(n+4))%4]`
-/

namespace A159580.P7323454408624602660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A128920 (n + 1)) (A128920 (n + 4)) % 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A159580.P7323454408624602660

/-! ## A159580.P10003802802876026889

`A288106(A175789(3*n+5))+2`
-/

namespace A159580.P10003802802876026889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288106 (A175789 (3 * n + 5)).toNat + 2

end

end A159580.P10003802802876026889

/-! ## A159580.P817551889113946959

`p?[A069010(A164296(9*∑{d}[n+1, #]))]`
-/

namespace A159580.P817551889113946959
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069010 (A164296 (9 * (∑ d ∈ Nat.divisors (f2 n), d))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A159580.P817551889113946959

/-! ## A159580.P4538917071102205579

`gcd(n+1, A194598(A236936(n+9)))+1`
-/

namespace A159580.P4538917071102205579
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A194598 (A236936 (n + 9)).toNat) + 1

end

end A159580.P4538917071102205579

/-! ## A159580.P7247271428637215761

`A143182(gcd(A130556(n+1), A156368(n)))`
-/

namespace A159580.P7247271428637215761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143182 (Int.gcd (A130556 (n + 1)) (A156368 n))

end

end A159580.P7247271428637215761

/-!
# A159582: Expansion of (1+6*x+x^2-2*x^3)/((x^2+2*x-1)*(x^2-2*x-1)), bisection is NSW numbers.

The programs for A159582, the canonical program `A159582.P6226825804534915431` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159582 has offset 0).

The definition of A159582 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+6x+x^2-2x^3)/(1-6x^2+x^4))` (program `A159582.P6226825804534915431`, by `A159582.P6226825804534915431.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A159582.P6226825804534915431

`ogf((1+6x+x^2-2x^3)/(1-6x^2+x^4))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A159582

/-- `ogf((1+6x+x^2-2x^3)/(1-6x^2+x^4))` -/
def P6226825804534915431.Spec : Prop :=
  ∀ n, P6226825804534915431.a n = A159582 n

theorem P6226825804534915431.correct : P6226825804534915431.Spec := by
  intro n
  simp only [A159582]

end A159582

/-! ## A159582.P3032679351292986317

`6*a(n-2)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=7, a(3)=34`
-/

namespace A159582.P3032679351292986317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 7, 34] fun n a =>
  6 * a (n - 2) - a (n - 4)

end

end A159582.P3032679351292986317

namespace A159582

/-- `6*a(n-2)-a(n-4)` -/
def P3032679351292986317.Spec : Prop :=
  ∀ n, P3032679351292986317.a n = A159582 n

/-- Found by the tactic `generating_function`. -/
theorem P3032679351292986317.correct : P3032679351292986317.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A159582, Nat.add_sub_cancel, A159582.P3032679351292986317.a, A159582.P6226825804534915431.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A159582

/-! ## A159582.P12390102713509636455

`3*A078057(n)/2-(-1)^n*A078057(n)/2`
-/

namespace A159582.P12390102713509636455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A078057 n : ℚ) / 2 - ((-1) ^ n * A078057 n : ℚ) / 2

end

end A159582.P12390102713509636455

namespace A159582

/-- `3*A078057(n)/2-(-1)^n*A078057(n)/2` -/
def P12390102713509636455.Spec : Prop :=
  ∀ n, P12390102713509636455.a n = (A159582 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12390102713509636455.correct : P12390102713509636455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P12390102713509636455.a, A159582.P6226825804534915431.a] [A078057, A078057.P11711622473166393026.a]

end A159582

/-! ## A159582.P11614453135047377940

`(1+n%2)*A078057(n)`
-/

namespace A159582.P11614453135047377940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2 : ℕ) : ℤ) * A078057 n

end

end A159582.P11614453135047377940

namespace A159582

/-- `(1+n%2)*A078057(n)` -/
def P11614453135047377940.Spec : Prop :=
  ∀ n, P11614453135047377940.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11614453135047377940.correct : P11614453135047377940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P11614453135047377940.a, A159582.P6226825804534915431.a] [A078057, A078057.P11711622473166393026.a]

end A159582

/-! ## A159582.P6772771212734251629

`A002203(n+1)/gcd(2, n)`
-/

namespace A159582.P6772771212734251629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002203 (n + 1) : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A159582.P6772771212734251629

namespace A159582

/-- `A002203(n+1)/gcd(2, n)` -/
def P6772771212734251629.Spec : Prop :=
  ∀ n, P6772771212734251629.a n = (A159582 n : ℚ)

end A159582

/-! ## A159582.P10838561919416975381

`A000034(n)*A078057(n)`
-/

namespace A159582.P10838561919416975381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A078057 n

end

end A159582.P10838561919416975381

namespace A159582

/-- `A000034(n)*A078057(n)` -/
def P10838561919416975381.Spec : Prop :=
  ∀ n, P10838561919416975381.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10838561919416975381.correct : P10838561919416975381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P10838561919416975381.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A078057, A078057.P11711622473166393026.a]

end A159582

/-! ## A159582.P18278921621697971127

`∑[A052542(n)]*A000034(n)`
-/

namespace A159582.P18278921621697971127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000034 n

end

end A159582.P18278921621697971127

namespace A159582

/-- `∑[A052542(n)]*A000034(n)` -/
def P18278921621697971127.Spec : Prop :=
  ∀ n, P18278921621697971127.a n = A159582 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P18278921621697971127.correct : P18278921621697971127.Spec := by
  sequence_tactic Tactics.window7_closers_references [A159582] [A159582.P18278921621697971127.f1, A159582.P18278921621697971127.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A052542, A052542.P15719751164566101536.a]

end A159582

/-! ## A159582.P16598025524269452731

`A001333(n+1)*A000034(n)`
-/

namespace A159582.P16598025524269452731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) * A000034 n

end

end A159582.P16598025524269452731

namespace A159582

/-- `A001333(n+1)*A000034(n)` -/
def P16598025524269452731.Spec : Prop :=
  ∀ n, P16598025524269452731.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16598025524269452731.correct : P16598025524269452731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P16598025524269452731.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A001333, A001333.P7655660048620087713.a]

end A159582

/-! ## A159582.P15856018828507742757

`(A182780(n)-1)*A000034(n)`
-/

namespace A159582.P15856018828507742757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A182780 n - 1) * A000034 n

end

end A159582.P15856018828507742757

namespace A159582

/-- `(A182780(n)-1)*A000034(n)` -/
def P15856018828507742757.Spec : Prop :=
  ∀ n, P15856018828507742757.a n = A159582 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15856018828507742757.correct : P15856018828507742757.Spec := by
  sequence_tactic Tactics.window7_closers_references [A159582] [A159582.P15856018828507742757.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A182780, A182780.P10178326781014421717.a]

end A159582

/-! ## A159582.P11233302348461683341

`Δ[A000129(n+1)]*A000034(n)`
-/

namespace A159582.P11233302348461683341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000034 n

end

end A159582.P11233302348461683341

namespace A159582

/-- `Δ[A000129(n+1)]*A000034(n)` -/
def P11233302348461683341.Spec : Prop :=
  ∀ n, P11233302348461683341.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11233302348461683341.correct : P11233302348461683341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P11233302348461683341.f1, A159582.P11233302348461683341.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A000129, A000129.P3563729298025900801.a]

end A159582

/-! ## A159582.P10893956050277848020

`∑[A052542(n)]*A176895(2*n)`
-/

namespace A159582.P10893956050277848020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A176895 (2 * n)

end

end A159582.P10893956050277848020

namespace A159582

/-- `∑[A052542(n)]*A176895(2*n)` -/
def P10893956050277848020.Spec : Prop :=
  ∀ n, P10893956050277848020.a n = A159582 n

end A159582

/-! ## A159582.P12708316740856429679

`A077985(n)+Δ[lcm(2, A077985(n))]`
-/

namespace A159582.P12708316740856429679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A077985 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077985 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A159582.P12708316740856429679

namespace A159582

/-- `A077985(n)+Δ[lcm(2, A077985(n))]` -/
def P12708316740856429679.Spec : Prop :=
  ∀ n, P12708316740856429679.a n = A159582 n

end A159582

/-! ## A159582.P8385521651451389572

`(A000035(n)+1)*A001333(n+1)`
-/

namespace A159582.P8385521651451389572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n + 1) * A001333 (n + 1)

end

end A159582.P8385521651451389572

namespace A159582

/-- `(A000035(n)+1)*A001333(n+1)` -/
def P8385521651451389572.Spec : Prop :=
  ∀ n, P8385521651451389572.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8385521651451389572.correct : P8385521651451389572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P8385521651451389572.a, A159582.P6226825804534915431.a] [A000035, A000035.P2023072528413494694.a, A001333, A001333.P7655660048620087713.a]

end A159582

/-! ## A159582.P1460266588935017772

`A001333(n+1)*A040001(n+1)`
-/

namespace A159582.P1460266588935017772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) * A040001 (n + 1)

end

end A159582.P1460266588935017772

namespace A159582

/-- `A001333(n+1)*A040001(n+1)` -/
def P1460266588935017772.Spec : Prop :=
  ∀ n, P1460266588935017772.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1460266588935017772.correct : P1460266588935017772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P1460266588935017772.a, A159582.P6226825804534915431.a] [A001333, A001333.P7655660048620087713.a, A040001, A040001.P3736219326973752799.a]

end A159582

/-! ## A159582.P7460162118753133627

`A001333(n+1)*A134451(n+1)`
-/

namespace A159582.P7460162118753133627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) * A134451 (n + 1)

end

end A159582.P7460162118753133627

namespace A159582

/-- `A001333(n+1)*A134451(n+1)` -/
def P7460162118753133627.Spec : Prop :=
  ∀ n, P7460162118753133627.a n = A159582 n

end A159582

/-! ## A159582.P9594789485384443037

`A002203(n+1)/A000034(n+1)`
-/

namespace A159582.P9594789485384443037
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002203 (n + 1) : ℚ) / (A000034 (n + 1) : ℚ)

end

end A159582.P9594789485384443037

namespace A159582

/-- `A002203(n+1)/A000034(n+1)` -/
def P9594789485384443037.Spec : Prop :=
  ∀ n, P9594789485384443037.a n = (A159582 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P9594789485384443037.correct : P9594789485384443037.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A159582] [A159582.P9594789485384443037.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A002203, A002203.P17775519618444720850.a]

end A159582

/-! ## A159582.P6300882233877002561

`A002203(n+1)/(A059841(n)+1)`
-/

namespace A159582.P6300882233877002561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002203 (n + 1) : ℚ) / (A059841 n + 1 : ℚ)

end

end A159582.P6300882233877002561

namespace A159582

/-- `A002203(n+1)/(A059841(n)+1)` -/
def P6300882233877002561.Spec : Prop :=
  ∀ n, P6300882233877002561.a n = (A159582 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6300882233877002561.correct : P6300882233877002561.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A159582] [A159582.P6300882233877002561.a, A159582.P6226825804534915431.a] [A002203, A002203.P17775519618444720850.a, A059841, A059841.P7264174615531153985.a]

end A159582

/-! ## A159582.P7865716240026163259

`A099425(n+1)/A000034(n+1)`
-/

namespace A159582.P7865716240026163259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099425 (n + 1) : ℚ) / (A000034 (n + 1) : ℚ)

end

end A159582.P7865716240026163259

namespace A159582

/-- `A099425(n+1)/A000034(n+1)` -/
def P7865716240026163259.Spec : Prop :=
  ∀ n, P7865716240026163259.a n = (A159582 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7865716240026163259.correct : P7865716240026163259.Spec := by
  sequence_tactic Tactics.window7_closers_references [A159582] [A159582.P7865716240026163259.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A099425, A099425.P6176128933877223829.a]

end A159582

/-! ## A159582.P15796464105896651463

`A116558(2*n+1)+A000129(n)`
-/

namespace A159582.P15796464105896651463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116558 (2 * n + 1) + A000129 n

end

end A159582.P15796464105896651463

namespace A159582

/-- `A116558(2*n+1)+A000129(n)` -/
def P15796464105896651463.Spec : Prop :=
  ∀ n, P15796464105896651463.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15796464105896651463.correct : P15796464105896651463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P15796464105896651463.a, A159582.P6226825804534915431.a] [A000129, A000129.P3563729298025900801.a, A116558, A116558.P11988201399129338597.a]

end A159582

/-! ## A159582.P10734324069966460727

`A000034(n)*A002965(2*n+3)`
-/

namespace A159582.P10734324069966460727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A002965 (2 * n + 3)

end

end A159582.P10734324069966460727

namespace A159582

/-- `A000034(n)*A002965(2*n+3)` -/
def P10734324069966460727.Spec : Prop :=
  ∀ n, P10734324069966460727.a n = A159582 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10734324069966460727.correct : P10734324069966460727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A159582] [A159582.P10734324069966460727.a, A159582.P6226825804534915431.a] [A000034, A000034.P10773112074177680709.a, A002965, A002965.P15097078351005189053.a]

end A159582

/-!
# A159583: Values of A110391(5n)/A110391(n).

The programs for A159583, there is no canonical definition to state claims against.
-/

/-! ## A159583.P15546200439075153641

`A110391(5*n)/A110391(n)`
-/

namespace A159583.P15546200439075153641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110391 (5 * n) : ℚ) / (A110391 n : ℚ)

end

end A159583.P15546200439075153641

/-! ## A159583.P13769549846173561115

`A110391(A008587(n))/abs(3-A075150(n))`
-/

namespace A159583.P13769549846173561115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110391 (A008587 n).toNat : ℚ) / (|3 - A075150 n| : ℚ)

end

end A159583.P13769549846173561115

/-! ## A159583.P13805668620058065382

`A110391(A008587(n))/(A005248(n)-(-1)^n)`
-/

namespace A159583.P13805668620058065382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110391 (A008587 n).toNat : ℚ) / (A005248 n - (-1) ^ n : ℚ)

end

end A159583.P13805668620058065382

/-! ## A159583.P9159523629140385058

`A110391(A008587(n))/(A010684(n)+A004146(n))`
-/

namespace A159583.P9159523629140385058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110391 (A008587 n).toNat : ℚ) / (A010684 n + A004146 n : ℚ)

end

end A159583.P9159523629140385058

/-! ## A159583.P17649958167189188649

`A110391(A008587(n))/(A081714(n)+A001519(n))`
-/

namespace A159583.P17649958167189188649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110391 (A008587 n).toNat : ℚ) / (A081714 n + A001519 n : ℚ)

end

end A159583.P17649958167189188649

/-!
# A159584: Coefficients in expansion of eta(2z)^3*eta(6z)^3/theta(3z).

The programs for A159584, there is no canonical definition to state claims against.
-/

/-! ## A159584.P3877140710806767442

`A033999(A000129(n))*A257653(n)`
-/

namespace A159584.P3877140710806767442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A000129 n).toNat * A257653 n

end

end A159584.P3877140710806767442

/-! ## A159584.P4391810491401587307

`A011583(A135092(n))*A257653(n)`
-/

namespace A159584.P4391810491401587307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011583 (A135092 n).toNat * A257653 n

end

end A159584.P4391810491401587307

/-! ## A159584.P14453760589723008509

`A033999(A212134(n))*A257653(n)`
-/

namespace A159584.P14453760589723008509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A212134 n).toNat * A257653 n

end

end A159584.P14453760589723008509

/-! ## A159584.P13999402822277705150

`A257653(n)/A057077(A027187(3*n+2))`
-/

namespace A159584.P13999402822277705150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257653 n : ℚ) / (A057077 (A027187 (3 * n + 2)).toNat : ℚ)

end

end A159584.P13999402822277705150

/-!
# A159586: a(n) is the smallest number not yet used such that n*a(n) is a square, but n != a(n).

The programs for A159586, there is no canonical definition to state claims against.
-/

/-! ## A159586.P15468122210262131103

`A014681(A000188(n+1))²*A007913(n+1)`
-/

namespace A159586.P15468122210262131103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A000188 (n + 1)).toNat ^ 2 * A007913 (n + 1)

end

end A159586.P15468122210262131103

/-! ## A159586.P11943881208124326291

`gcd(A072905(n+1), A233583(A158071(n+1)))`
-/

namespace A159586.P11943881208124326291
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072905 (n + 1)) (A233583 (A158071 (n + 1)).toNat)

end

end A159586.P11943881208124326291

/-! ## A159586.P11848049467553969797

`gcd(A072905(n+1), A304380(A077168(n)))`
-/

namespace A159586.P11848049467553969797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072905 (n + 1)) (A304380 (A077168 n).toNat)

end

end A159586.P11848049467553969797

/-! ## A159586.P8051021610367559501

`A072905(n+1)%A072905(A333652(2*(n+2)))`
-/

namespace A159586.P8051021610367559501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072905 (n + 1)) (A072905 (A333652 (2 * (n + 2))).toNat)

end

end A159586.P8051021610367559501

/-! ## A159586.P3627110695486461640

`gcd(A067722(n+1)+1+n, A000290(A000578(2*(n+1))))`
-/

namespace A159586.P3627110695486461640
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A067722 (n + 1) + 1 + (n : ℤ)) (A000290 (A000578 (2 * (n + 1))).toNat)

end

end A159586.P3627110695486461640

/-!
# A159589: Positive numbers y such that y^2 is of the form x^2+(x+449)^2 with integer x.

The programs for A159589, the canonical program `A159589.P10076675371509453205` is in `Seq.B000.C027`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A159589 has offset 1).

The definition of A159589 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A159589.P10076675371509453205

`ogf((421+449x+481x^2-481x^3-449x^4-421x^5)/(1-6x^3+x^6))`

The canonical program, it is in `Seq.B000.C027`.
-/

namespace A159589

/-- `ogf((421+449x+481x^2-481x^3-449x^4-421x^5)/(1-6x^3+x^6))` -/
def P10076675371509453205.Spec : Prop :=
  ∀ n, P10076675371509453205.a n = A159589 (n + 1)

theorem P10076675371509453205.correct : P10076675371509453205.Spec := by
  intro n
  simp only [A159589, Nat.add_sub_cancel]

end A159589

/-! ## A159589.P16193436397814884193

`A159896(n+1)+A159574(n+1)-A159893(n+1)`
-/

namespace A159589.P16193436397814884193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159896 (n + 1) + A159574 (n + 1) - A159893 (n + 1)

end

end A159589.P16193436397814884193

namespace A159589

/-- `A159896(n+1)+A159574(n+1)-A159893(n+1)` -/
def P16193436397814884193.Spec : Prop :=
  ∀ n, P16193436397814884193.a n = A159589 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16193436397814884193.correct : P16193436397814884193.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A159589, Nat.add_sub_cancel, A159589.P16193436397814884193.a, A159589.P10076675371509453205.a, A159574, A159574.P5748925574555608007.a, A159893, A159893.P7087289460113041815.a, A159896, A159896.P9667497785749430751.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [421, 449, 481, -481, -449, -421] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [785, 839, 901, -901, -839, -785] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [677, 727, 785, -785, -727, -677] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [313, 337, 365, -365, -337, -313] [1, 0, 0, -6, 0, 0, 1] [1] [1, 0, 0, -6, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A159589

/-!
# A159592: G.f.: Sum_{n>=0} a(n)*x^n/2^(n(n-1)/2) = exp( Sum_{n>=1} A(x/2^n)^n*x^n/n ).

The programs for A159592, there is no canonical definition to state claims against.
-/

/-! ## A159592.P2454376684735180883

`A256991(2*A126443(n))`
-/

namespace A159592.P2454376684735180883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256991 (2 * A126443 n).toNat

end

end A159592.P2454376684735180883

/-! ## A159592.P2740990791223982354

`xor(A028832(A001187(n)), A126443(n))`
-/

namespace A159592.P2740990791223982354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A028832 (A001187 n).toNat) (A126443 n)

end

end A159592.P2740990791223982354

/-!
# A159593: G.f.: A(x) = exp( Sum_{n>=1} A(3^n*x)^n * x^n/n ).

The programs for A159593, there is no canonical definition to state claims against.
-/

/-! ## A159593.P18300142194455581041

`A105107(∏[n!])-1`
-/

namespace A159593.P18300142194455581041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105107 (∏ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A159593.P18300142194455581041

/-!
# A159594: G.f.: A(x) = x*exp( Sum_{n>=1} [ D^n A(x) ]^n/n ), where differential operator D = x*d/dx.

The programs for A159594, there is no canonical definition to state claims against.
-/

/-! ## A159594.P15264236717249844946

`A306866((n+1)^(n-1))`
-/

namespace A159594.P15264236717249844946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306866 (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat

end

end A159594.P15264236717249844946

/-! ## A159594.P10261292243553006554

`A222251(or(n, A246527(n)))`
-/

namespace A159594.P10261292243553006554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222251 (Int.lor (n : ℤ) (A246527 n)).toNat

end

end A159594.P10261292243553006554

/-!
# A159595: G.f.: A(x) = exp( Sum_{n>=1} [ Sum_{k>=1} sigma(k,n)*x^k ]^n/n ).

The programs for A159595, there is no canonical definition to state claims against.
-/

/-! ## A159595.P15429457179181453419

`floor(∏[log2(A240802(n+3))])`
-/

namespace A159595.P15429457179181453419
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A240802 (n + 3) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∏ j ∈ Finset.range (n + 1), f1 j⌋

end

end A159595.P15429457179181453419

/-! ## A159595.P7272578344110790849

`A157271(A076176(n))`
-/

namespace A159595.P7272578344110790849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A076176 n).toNat

end

end A159595.P7272578344110790849

/-!
# A159596: G.f.: A(x) = exp( Sum_{n>=1} [ D^n x/(1-x)^2 ]^n/n ), where differential operator D = x*d/dx.

The programs for A159596, there is no canonical definition to state claims against.
-/

/-! ## A159596.P13423309456359470217

`A279361(n)+A008616(A279358(n))`
-/

namespace A159596.P13423309456359470217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279361 n + A008616 (A279358 n).toNat

end

end A159596.P13423309456359470217

/-! ## A159596.P1637429926908230771

`A008619(A018080(n)*A293492(n))`
-/

namespace A159596.P1637429926908230771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A018080 n * A293492 n).toNat

end

end A159596.P1637429926908230771

/-!
# A159597: G.f.: A(x) = exp( Sum_{n>=1} [ D^n x/(1-x)^3 ]^n/n ), where differential operator D = x*d/dx.

The programs for A159597, there is no canonical definition to state claims against.
-/

/-! ## A159597.P17718374604894354246

`A329825(A091346(n)+A038499(n))`
-/

namespace A159597.P17718374604894354246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329825 (A091346 n + A038499 n).toNat

end

end A159597.P17718374604894354246

/-! ## A159597.P7623107744437728242

`A069321(n)+∑[A111894(A205596(n))]`
-/

namespace A159597.P7623107744437728242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111894 (A205596 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069321 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A159597.P7623107744437728242

/-!
# A159598: G.f.: A(x) = exp( Sum_{n>=1} [ D^n x(1+x)/(1-x)^3 ]^n/n ), where differential operator D = x*d/dx.

The programs for A159598, there is no canonical definition to state claims against.
-/

/-! ## A159598.P7004939454605249709

`A166098((n+1)^n)-n`
-/

namespace A159598.P7004939454605249709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166098 ((n + 1) ^ n) - (n : ℤ)

end

end A159598.P7004939454605249709

/-!
# A159599: E.g.f.: A(x) = exp( Sum_{n>=1} [ D^n exp(x) ]^n/n ), where differential operator D = x*d/dx.

The programs for A159599, there is no canonical definition to state claims against.
-/

/-! ## A159599.P9941286771142488947

`A136119(or(A005251(n), A230317(n)))`
-/

namespace A159599.P9941286771142488947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136119 (Int.lor (A005251 n) (A230317 n)).toNat

end

end A159599.P9941286771142488947

