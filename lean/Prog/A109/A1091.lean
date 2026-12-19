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
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A109100: Numbers k such that k! is the product of exactly 2 smaller factorials (greater than 1).

The programs for A109100, there is no canonical definition to state claims against.
-/

/-! ## A109100.P6224336726055420737

`eq[2, A034876(n+1)]+1`
-/

namespace A109100.P6224336726055420737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034876 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A109100.P6224336726055420737

/-! ## A109100.P1573118768599784171

`eq[2, A034876(gcd(n, C(2, n²)))]`
-/

namespace A109100.P1573118768599784171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034876 (Nat.gcd n (Nat.choose 2 (n ^ 2)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109100.P1573118768599784171

/-! ## A109100.P363307248052020809

`eq[2, A034876(A028310(n))]`
-/

namespace A109100.P363307248052020809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034876 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109100.P363307248052020809

/-! ## A109100.P4857493336669629679

`A020725(eq[2, A034876(n+1)])`
-/

namespace A109100.P4857493336669629679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034876 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A109100.P4857493336669629679

/-! ## A109100.P1802449765340436090

`eq[2, A034876(A000038(n)+n)]`
-/

namespace A109100.P1802449765340436090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034876 (A000038 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109100.P1802449765340436090

/-!
# A109101: Numbers k such that k! is the product of exactly 3 smaller factorials (greater than 1).

The programs for A109101, there is no canonical definition to state claims against.
-/

/-! ## A109101.P10463659852516600244

`A001013(eq[3, A034876(A034878(n+1))])`
-/

namespace A109101.P10463659852516600244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034876 (A034878 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001013 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A109101.P10463659852516600244

/-! ## A109101.P10689415302495364693

`record[A002246(lcm(57, A158814(n+1)))]`
-/

namespace A109101.P10689415302495364693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002246 (Int.lcm 57 (A158814 (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109101.P10689415302495364693

/-!
# A109104: Numbers k such that k! can be expressed as the product of the factorials of prime numbers, repetitions allowed.

The programs for A109104, there is no canonical definition to state claims against.
-/

/-! ## A109104.P16135737194373577252

`∩[A000961(n+1)+1, A034878(n+1)]`
-/

namespace A109104.P16135737194373577252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109104.P16135737194373577252

/-! ## A109104.P6027206099950694961

`∩[A034878(n+1), A118955(n+1)]`
-/

namespace A109104.P6027206099950694961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109104.P6027206099950694961

/-! ## A109104.P16473590751004693219

`∩[A034878(n+1), A326837(n+1)+1]`
-/

namespace A109104.P16473590751004693219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034878 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326837 (n + 1) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A109104.P16473590751004693219

/-! ## A109104.P7009586290293410805

`∩[record[A062854(2*(n+1))], A034878(n+1)]`
-/

namespace A109104.P7009586290293410805
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062854 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034878 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A109104.P7009586290293410805

/-!
# A109105: a(n) = (8*sqrt(5)/25)((sqrt(5) + 2)((15 + 5*sqrt(5))/2)^n + (sqrt(5) - 2)((15 - 5*sqrt(5))/2)^n).

The programs for A109105, there is no canonical definition to state claims against.
-/

/-! ## A109105.P5892458352144380515

`Δ[5^n]*A055819(n+3)`
-/

namespace A109105.P5892458352144380515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A055819 (n + 3)

end

end A109105.P5892458352144380515

/-! ## A109105.P15566079429745402890

`Δ[5*a(n-1)]*A048575(n+1)` with `a(0)=2`
-/

namespace A109105.P15566079429745402890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A048575 (n + 1)

end

end A109105.P15566079429745402890

/-! ## A109105.P9795435456152801193

`8*A048575(n+1)*A000351(n)`
-/

namespace A109105.P9795435456152801193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A048575 (n + 1) * A000351 n

end

end A109105.P9795435456152801193

/-! ## A109105.P10682491681163434272

`A020701(Δ[n²])*Δ[A020699(n+1)]`
-/

namespace A109105.P10682491681163434272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * (f2 (n + 1) - f2 n)

end

end A109105.P10682491681163434272

/-! ## A109105.P16082017157834799469

`8*5^n*A000045(A004273(n+3))`
-/

namespace A109105.P16082017157834799469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * 5 ^ n : ℤ) * A000045 (A004273 (n + 3)).toNat

end

end A109105.P16082017157834799469

/-! ## A109105.P10961870988039135780

`Δ[A020701(2*n)]*Δ[A020699(n+1)]`
-/

namespace A109105.P10961870988039135780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A109105.P10961870988039135780

/-! ## A109105.P14280848727425971932

`A136775(A005843(n+2))-A093131(A005843(n))`
-/

namespace A109105.P14280848727425971932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136775 (A005843 (n + 2)).toNat - A093131 (A005843 n).toNat

end

end A109105.P14280848727425971932

/-! ## A109105.P14651026139921888941

`A264129(n+1)/2`
-/

namespace A109105.P14651026139921888941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264129 (n + 1) : ℚ) / 2

end

end A109105.P14651026139921888941

/-!
# A109106: a(n) = (1/sqrt(5))*((sqrt(5) + 1)*((15 + 5*sqrt(5))/2)^(n-1) + (sqrt(5) - 1)*((15 - 5*sqrt(5))/2)^(n-1)).

The programs for A109106, the canonical program `A109106.P9669753518214612395` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109106 has offset 1).

The definition of A109106 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109106.P9669753518214612395

`A178381(4*n+2)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109106

/-- `A178381(4*n+2)` -/
def P9669753518214612395.Spec : Prop :=
  ∀ n, P9669753518214612395.a n = A109106 (n + 1)

theorem P9669753518214612395.correct : P9669753518214612395.Spec := by
  intro n
  simp only [A109106, Nat.add_sub_cancel]

end A109106

/-! ## A109106.P17204512087556105440

`2*5^n*A000045(2*(n+1)-1)`
-/

namespace A109106.P17204512087556105440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * 5 ^ n : ℤ) * A000045 (2 * (n + 1) - 1)

end

end A109106.P17204512087556105440

namespace A109106

/-- `2*5^n*A000045(2*(n+1)-1)` -/
def P17204512087556105440.Spec : Prop :=
  ∀ n, P17204512087556105440.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17204512087556105440.correct : P17204512087556105440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P17204512087556105440.a, A109106.P9669753518214612395.a] [A000045, A000045.P11838749114346432762.a, A178381, A178381.P7048481444014556393.a]

end A109106

/-! ## A109106.P3415724934509108774

`ogf((2-10x)/(1-15x+25x^2))`
-/

namespace A109106.P3415724934509108774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -10] [1, -15, 25] n

end

end A109106.P3415724934509108774

namespace A109106

/-- `ogf((2-10x)/(1-15x+25x^2))` -/
def P3415724934509108774.Spec : Prop :=
  ∀ n, P3415724934509108774.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3415724934509108774.correct : P3415724934509108774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P3415724934509108774.a, A109106.P9669753518214612395.a] [A178381, A178381.P7048481444014556393.a]

end A109106

/-! ## A109106.P13853793919072254544

`2*A123358(n)`
-/

namespace A109106.P13853793919072254544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A123358 n

end

end A109106.P13853793919072254544

namespace A109106

/-- `2*A123358(n)` -/
def P13853793919072254544.Spec : Prop :=
  ∀ n, P13853793919072254544.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13853793919072254544.correct : P13853793919072254544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P13853793919072254544.a, A109106.P9669753518214612395.a] [A123358, A123358.P8414249925965946807.a, A178381, A178381.P7048481444014556393.a, A001519, A001519.P3024448327137573148.a]

end A109106

/-! ## A109106.P805417906721249931

`A147748(Δ[n²])`
-/

namespace A109106.P805417906721249931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147748 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A109106.P805417906721249931

namespace A109106

/-- `A147748(Δ[n²])` -/
def P805417906721249931.Spec : Prop :=
  ∀ n, P805417906721249931.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P805417906721249931.correct : P805417906721249931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P805417906721249931.f1, A109106.P805417906721249931.a, A109106.P9669753518214612395.a] [A147748, A147748.P16670640506720066159.a, A178381, A178381.P7048481444014556393.a]

end A109106

/-! ## A109106.P4222495441939778461

`2*A081567(2*n)`
-/

namespace A109106.P4222495441939778461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081567 (2 * n)

end

end A109106.P4222495441939778461

namespace A109106

/-- `2*A081567(2*n)` -/
def P4222495441939778461.Spec : Prop :=
  ∀ n, P4222495441939778461.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4222495441939778461.correct : P4222495441939778461.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P4222495441939778461.a, A109106.P9669753518214612395.a] [A081567, A081567.P17864537435507841872.a, A178381, A178381.P7048481444014556393.a]

end A109106

/-! ## A109106.P16502213625430343248

`2*5^n*A001519(n+1)`
-/

namespace A109106.P16502213625430343248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * 5 ^ n : ℤ) * A001519 (n + 1)

end

end A109106.P16502213625430343248

namespace A109106

/-- `2*5^n*A001519(n+1)` -/
def P16502213625430343248.Spec : Prop :=
  ∀ n, P16502213625430343248.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16502213625430343248.correct : P16502213625430343248.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P16502213625430343248.a, A109106.P9669753518214612395.a] [A001519, A001519.P3024448327137573148.a, A178381, A178381.P7048481444014556393.a]

end A109106

/-! ## A109106.P5532843646488771848

`2*A000045(Δ[n²])*5^n`
-/

namespace A109106.P5532843646488771848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * (5 ^ n : ℤ)

end

end A109106.P5532843646488771848

namespace A109106

/-- `2*A000045(Δ[n²])*5^n` -/
def P5532843646488771848.Spec : Prop :=
  ∀ n, P5532843646488771848.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5532843646488771848.correct : P5532843646488771848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P5532843646488771848.f1, A109106.P5532843646488771848.a, A109106.P9669753518214612395.a] [A000045, A000045.P11838749114346432762.a, A178381, A178381.P7048481444014556393.a]

end A109106

/-! ## A109106.P2264295537299596538

`2*Δ[A000045(2*n)]*5^n`
-/

namespace A109106.P2264295537299596538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) * (5 ^ n : ℤ)

end

end A109106.P2264295537299596538

namespace A109106

/-- `2*Δ[A000045(2*n)]*5^n` -/
def P2264295537299596538.Spec : Prop :=
  ∀ n, P2264295537299596538.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2264295537299596538.correct : P2264295537299596538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P2264295537299596538.f1, A109106.P2264295537299596538.a, A109106.P9669753518214612395.a] [A000045, A000045.P11838749114346432762.a, A178381, A178381.P7048481444014556393.a]

end A109106

/-! ## A109106.P11219192335760216390

`A093131(2*n)+A020876(2*n)`
-/

namespace A109106.P11219192335760216390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093131 (2 * n) + A020876 (2 * n)

end

end A109106.P11219192335760216390

namespace A109106

/-- `A093131(2*n)+A020876(2*n)` -/
def P11219192335760216390.Spec : Prop :=
  ∀ n, P11219192335760216390.a n = A109106 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11219192335760216390.correct : P11219192335760216390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109106] [A109106.P11219192335760216390.a, A109106.P9669753518214612395.a] [A020876, A020876.P14077743003153328435.a, A093131, A093131.P6839280013415824059.a, A178381, A178381.P7048481444014556393.a]

end A109106

/-!
# A109107: a(n) = (1/sqrt(26))((5+sqrt(26))^(n+1)-(5-sqrt(26))^(n+1)).

The programs for A109107, the canonical program `A109107.P7363746056114359497` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109107 has offset 0).

The definition of A109107 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109107.P7363746056114359497

`2*A041041(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109107

/-- `2*A041041(n)` -/
def P7363746056114359497.Spec : Prop :=
  ∀ n, P7363746056114359497.a n = A109107 n

theorem P7363746056114359497.correct : P7363746056114359497.Spec := by
  intro n
  simp only [A109107]

end A109107

/-! ## A109107.P5899515207578075580

`1/sqrt(26)*((5+sqrt(26))^(n+1)-(5-sqrt(26))^(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A109107.P5899515207578075580
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  1 / Real.sqrt (26 : ℝ) * ((5 + Real.sqrt (26 : ℝ)) ^ (n + 1) - (5 - Real.sqrt (26 : ℝ)) ^ (n + 1))

end

end A109107.P5899515207578075580

namespace A109107

/-- `1/sqrt(26)*((5+sqrt(26))^(n+1)-(5-sqrt(26))^(n+1))` -/
def P5899515207578075580.Spec : Prop :=
  ∀ n, P5899515207578075580.a n = (A109107 n : ℝ)

end A109107

/-! ## A109107.P8046497807329869904

`ogf(2/(1-10x-x^2))`
-/

namespace A109107.P8046497807329869904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2] [1, -10, -1] n

end

end A109107.P8046497807329869904

namespace A109107

/-- `ogf(2/(1-10x-x^2))` -/
def P8046497807329869904.Spec : Prop :=
  ∀ n, P8046497807329869904.a n = A109107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8046497807329869904.correct : P8046497807329869904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P8046497807329869904.a, A109107.P7363746056114359497.a] [A041041, A041041.P520631316830593483.a]

end A109107

/-! ## A109107.P16171059744025372750

`10*a(n-1)+a(n-2)` with `a(0)=2, a(1)=20`
-/

namespace A109107.P16171059744025372750
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 20] fun n a =>
  10 * a (n - 1) + a (n - 2)

end

end A109107.P16171059744025372750

namespace A109107

/-- `10*a(n-1)+a(n-2)` -/
def P16171059744025372750.Spec : Prop :=
  ∀ n, (P16171059744025372750.a n : ℤ) = A109107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16171059744025372750.correct : P16171059744025372750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P16171059744025372750.a, A109107.P7363746056114359497.a] [A041041, A041041.P520631316830593483.a]

end A109107

/-! ## A109107.P7566544520713951140

`∑[2*A109108(n)]`
-/

namespace A109107.P7566544520713951140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109107.P7566544520713951140

namespace A109107

/-- `∑[2*A109108(n)]` -/
def P7566544520713951140.Spec : Prop :=
  ∀ n, P7566544520713951140.a n = A109107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7566544520713951140.correct : P7566544520713951140.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P7566544520713951140.f1, A109107.P7566544520713951140.a, A109107.P7363746056114359497.a] [A041041, A041041.P520631316830593483.a, A109108, A109108.P9287316300867995994.a]

end A109107

/-! ## A109107.P3446020819956685987

`A041041(n)+∑[A109108(n)]`
-/

namespace A109107.P3446020819956685987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109108 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041041 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109107.P3446020819956685987

namespace A109107

/-- `A041041(n)+∑[A109108(n)]` -/
def P3446020819956685987.Spec : Prop :=
  ∀ n, P3446020819956685987.a n = A109107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3446020819956685987.correct : P3446020819956685987.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P3446020819956685987.f1, A109107.P3446020819956685987.a, A109107.P7363746056114359497.a] [A041041, A041041.P520631316830593483.a, A109108, A109108.P9287316300867995994.a]

end A109107

/-! ## A109107.P5018323868927316577

`A086927(n)+Δ[A015456(n)]`
-/

namespace A109107.P5018323868927316577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015456 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086927 n + (f1 (n + 1) - f1 n)

end

end A109107.P5018323868927316577

namespace A109107

/-- `A086927(n)+Δ[A015456(n)]` -/
def P5018323868927316577.Spec : Prop :=
  ∀ n, P5018323868927316577.a n = A109107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5018323868927316577.correct : P5018323868927316577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P5018323868927316577.f1, A109107.P5018323868927316577.a, A109107.P7363746056114359497.a] [A015456, A015456.P7826078047961667005.a, A041041, A041041.P520631316830593483.a, A086927, A086927.P15227786678038446849.a]

end A109107

/-! ## A109107.P6773369282072738640

`A109108(n)+A015456(n+1)`
-/

namespace A109107.P6773369282072738640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109108 n + A015456 (n + 1)

end

end A109107.P6773369282072738640

namespace A109107

/-- `A109108(n)+A015456(n+1)` -/
def P6773369282072738640.Spec : Prop :=
  ∀ n, P6773369282072738640.a n = A109107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6773369282072738640.correct : P6773369282072738640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P6773369282072738640.a, A109107.P7363746056114359497.a] [A015456, A015456.P7826078047961667005.a, A041041, A041041.P520631316830593483.a, A109108, A109108.P9287316300867995994.a]

end A109107

/-! ## A109107.P8106927211463760913

`(Δ[A041041(n)]-A041040(n))/2`
-/

namespace A109107.P8106927211463760913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041041 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - A041040 n : ℚ) / 2

end

end A109107.P8106927211463760913

namespace A109107

/-- `(Δ[A041041(n)]-A041040(n))/2` -/
def P8106927211463760913.Spec : Prop :=
  ∀ n, P8106927211463760913.a n = (A109107 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8106927211463760913.correct : P8106927211463760913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P8106927211463760913.f1, A109107.P8106927211463760913.a, A109107.P7363746056114359497.a] [A041040, A041040.P14067790208061608995.a, A041041, A041041.P520631316830593483.a]

end A109107

/-! ## A109107.P3092772753033182004

`(A109108(n+1)-A088320(n+1))/2`
-/

namespace A109107.P3092772753033182004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109108 (n + 1) - A088320 (n + 1) : ℚ) / 2

end

end A109107.P3092772753033182004

namespace A109107

/-- `(A109108(n+1)-A088320(n+1))/2` -/
def P3092772753033182004.Spec : Prop :=
  ∀ n, P3092772753033182004.a n = (A109107 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3092772753033182004.correct : P3092772753033182004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109107] [A109107.P3092772753033182004.a, A109107.P7363746056114359497.a] [A041041, A041041.P520631316830593483.a, A088320, A088320.P965863681850005009.a, A109108, A109108.P9287316300867995994.a]

end A109107

/-!
# A109108: a(n) = 10a(n-1) + a(n-2), a(0)=1, a(1)=9.

The programs for A109108, the canonical program `A109108.P9287316300867995994` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109108 has offset 0).

The definition of A109108 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)+a(n-2)` (program `A109108.P9287316300867995994`, by `A109108.P9287316300867995994.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109108.P9287316300867995994

`10*a(n-1)+a(n-2)` with `a(0)=1, a(1)=9`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109108

/-- `10*a(n-1)+a(n-2)` -/
def P9287316300867995994.Spec : Prop :=
  ∀ n, (P9287316300867995994.a n : ℤ) = A109108 n

theorem P9287316300867995994.correct : P9287316300867995994.Spec := by
  intro n
  simp only [A109108]

end A109108

/-! ## A109108.P17893977169358231635

`ogf((-1+x)/(-1+10x+x^2))`
-/

namespace A109108.P17893977169358231635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -10, -1] n

end

end A109108.P17893977169358231635

namespace A109108

/-- `ogf((-1+x)/(-1+10x+x^2))` -/
def P17893977169358231635.Spec : Prop :=
  ∀ n, P17893977169358231635.a n = A109108 n

/-- Found by the tactic `generating_function`. -/
theorem P17893977169358231635.correct : P17893977169358231635.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109108, Nat.add_sub_cancel, A109108.P17893977169358231635.a, A109108.P9287316300867995994.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109108

/-! ## A109108.P3746423777625006623

`a(n-2)+lcm(10, a(n-1))` with `a(0)=1, a(1)=9`
-/

namespace A109108.P3746423777625006623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 9] fun n a =>
  a (n - 2) + Nat.lcm 10 (a (n - 1))

end

end A109108.P3746423777625006623

namespace A109108

/-- `a(n-2)+lcm(10, a(n-1))` -/
def P3746423777625006623.Spec : Prop :=
  ∀ n, (P3746423777625006623.a n : ℤ) = A109108 n

end A109108

/-! ## A109108.P5772416328775900646

`∑[2*A109109(n)]-1`
-/

namespace A109108.P5772416328775900646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109109 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A109108.P5772416328775900646

namespace A109108

/-- `∑[2*A109109(n)]-1` -/
def P5772416328775900646.Spec : Prop :=
  ∀ n, P5772416328775900646.a n = A109108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5772416328775900646.correct : P5772416328775900646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109108] [A109108.P5772416328775900646.f1, A109108.P5772416328775900646.a, A109108.P9287316300867995994.a] [A109109, A109109.P6067259653215600034.a]

end A109108

/-! ## A109108.P5423984255247569514

`A086927(n)-A015456(n)`
-/

namespace A109108.P5423984255247569514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086927 n - A015456 n

end

end A109108.P5423984255247569514

namespace A109108

/-- `A086927(n)-A015456(n)` -/
def P5423984255247569514.Spec : Prop :=
  ∀ n, P5423984255247569514.a n = A109108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5423984255247569514.correct : P5423984255247569514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109108] [A109108.P5423984255247569514.a, A109108.P9287316300867995994.a] [A015456, A015456.P7826078047961667005.a, A086927, A086927.P15227786678038446849.a]

end A109108

/-! ## A109108.P7514031926158179524

`A041041(n)+A041041(n)-A015456(n+1)`
-/

namespace A109108.P7514031926158179524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041041 n + (A041041 n - A015456 (n + 1))

end

end A109108.P7514031926158179524

namespace A109108

/-- `A041041(n)+A041041(n)-A015456(n+1)` -/
def P7514031926158179524.Spec : Prop :=
  ∀ n, P7514031926158179524.a n = A109108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7514031926158179524.correct : P7514031926158179524.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109108] [A109108.P7514031926158179524.a, A109108.P9287316300867995994.a] [A015456, A015456.P7826078047961667005.a, A041041, A041041.P520631316830593483.a]

end A109108

/-! ## A109108.P17885712507460175027

`Δ[A041040(n)%A041041(n)]`
-/

namespace A109108.P17885712507460175027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A041040 n) (A041041 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109108.P17885712507460175027

namespace A109108

/-- `Δ[A041040(n)%A041041(n)]` -/
def P17885712507460175027.Spec : Prop :=
  ∀ n, P17885712507460175027.a n = A109108 n

end A109108

/-! ## A109108.P4145014546381026583

`Δ[sqrt(A099374(n))]`
-/

namespace A109108.P4145014546381026583
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A099374 n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109108.P4145014546381026583

namespace A109108

/-- `Δ[sqrt(A099374(n))]` -/
def P4145014546381026583.Spec : Prop :=
  ∀ n, P4145014546381026583.a n = (A109108 n : ℝ)

end A109108

/-!
# A109109: a(0)=1, a(1)=4, a(n) = 10a(n-1) + a(n-2).

The programs for A109109, the canonical program `A109109.P6067259653215600034` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109109 has offset 0).

The definition of A109109 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)+a(n-2)` (program `A109109.P6067259653215600034`, by `A109109.P6067259653215600034.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109109.P11771372641787328572

`ogf((1-6x)/(1-10x-x^2))`
-/

namespace A109109.P11771372641787328572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6] [1, -10, -1] n

end

end A109109.P11771372641787328572

namespace A109109

/-- `ogf((1-6x)/(1-10x-x^2))` -/
def P11771372641787328572.Spec : Prop :=
  ∀ n, P11771372641787328572.a n = A109109 n

/-- Found by the tactic `generating_function`. -/
theorem P11771372641787328572.correct : P11771372641787328572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109109, Nat.add_sub_cancel, A109109.P11771372641787328572.a, A109109.P6067259653215600034.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109109

/-! ## A109109.P6067259653215600034

`10*a(n-1)+a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109109

/-- `10*a(n-1)+a(n-2)` -/
def P6067259653215600034.Spec : Prop :=
  ∀ n, (P6067259653215600034.a n : ℤ) = A109109 n

theorem P6067259653215600034.correct : P6067259653215600034.Spec := by
  intro n
  simp only [A109109]

end A109109

/-! ## A109109.P2079131768719540369

`10*a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A109109.P2079131768719540369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  10 * a (n - 1) - (-a (n - 2))

end

end A109109.P2079131768719540369

namespace A109109

/-- `10*a(n-1)-floor(-a(n-2))` -/
def P2079131768719540369.Spec : Prop :=
  ∀ n, P2079131768719540369.a n = A109109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2079131768719540369.correct : P2079131768719540369.Spec := by
  sequence_tactic Tactics.keepers_merged [A109109] [A109109.P2079131768719540369.a, A109109.P6067259653215600034.a] []

end A109109

/-! ## A109109.P1269699542404593657

`11*a(n-1)-(a(n-1)-a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A109109.P1269699542404593657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  11 * a (n - 1) - (a (n - 1) - a (n - 2))

end

end A109109.P1269699542404593657

namespace A109109

/-- `11*a(n-1)-(a(n-1)-a(n-2))` -/
def P1269699542404593657.Spec : Prop :=
  ∀ n, P1269699542404593657.a n = A109109 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1269699542404593657.correct : P1269699542404593657.Spec := by
  sequence_tactic Tactics.keepers_merged [A109109] [A109109.P1269699542404593657.a, A109109.P6067259653215600034.a] []

end A109109

/-! ## A109109.P2475714939101307335

`A088320(n)+A109108(n)-A041041(n)`
-/

namespace A109109.P2475714939101307335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088320 n + (A109108 n - A041041 n)

end

end A109109.P2475714939101307335

namespace A109109

/-- `A088320(n)+A109108(n)-A041041(n)` -/
def P2475714939101307335.Spec : Prop :=
  ∀ n, P2475714939101307335.a n = A109109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2475714939101307335.correct : P2475714939101307335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109109] [A109109.P2475714939101307335.a, A109109.P6067259653215600034.a] [A041041, A041041.P520631316830593483.a, A088320, A088320.P965863681850005009.a, A109108, A109108.P9287316300867995994.a]

end A109109

/-! ## A109109.P17891333656825431628

`A041041(n)-A041040(n)%A109108(n)`
-/

namespace A109109.P17891333656825431628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041041 n - Int.tmod (A041040 n) (A109108 n)

end

end A109109.P17891333656825431628

namespace A109109

/-- `A041041(n)-A041040(n)%A109108(n)` -/
def P17891333656825431628.Spec : Prop :=
  ∀ n, P17891333656825431628.a n = A109109 n

end A109109

/-! ## A109109.P4457019765697092948

`A088320(n)-A174768(n+1)/A086927(n)`
-/

namespace A109109.P4457019765697092948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088320 n : ℚ) - (A174768 (n + 1) : ℚ) / (A086927 n : ℚ)

end

end A109109.P4457019765697092948

namespace A109109

/-- `A088320(n)-A174768(n+1)/A086927(n)` -/
def P4457019765697092948.Spec : Prop :=
  ∀ n, P4457019765697092948.a n = (A109109 n : ℚ)

end A109109

/-!
# A109110: a(n) = 2a(n-1) + a(n-2) - a(n-3); a(0)=4, a(1)=9, a(2)=20.

The programs for A109110, the canonical program `A109110.P1652708490820209914` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109110 has offset 0).

The definition of A109110 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(n-2)-a(n-3)` (program `A109110.P1652708490820209914`, by `A109110.P1652708490820209914.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109110.P1652708490820209914

`2*a(n-1)+a(n-2)-a(n-3)` with `a(0)=4, a(1)=9, a(2)=20`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109110

/-- `2*a(n-1)+a(n-2)-a(n-3)` -/
def P1652708490820209914.Spec : Prop :=
  ∀ n, P1652708490820209914.a n = A109110 n

theorem P1652708490820209914.correct : P1652708490820209914.Spec := by
  intro n
  simp only [A109110]

end A109110

/-! ## A109110.P9572090711953162531

`A052534(n+2)`
-/

namespace A109110.P9572090711953162531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052534 (n + 2)

end

end A109110.P9572090711953162531

namespace A109110

/-- `A052534(n+2)` -/
def P9572090711953162531.Spec : Prop :=
  ∀ n, P9572090711953162531.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9572090711953162531.correct : P9572090711953162531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P9572090711953162531.a, A109110.P1652708490820209914.a] [A052534, A052534.P16324848332930477974.a]

end A109110

/-! ## A109110.P2680879046487800768

`ogf((4+x-2x^2)/(1-2x-x^2+x^3))`
-/

namespace A109110.P2680879046487800768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 1, -2] [1, -2, -1, 1] n

end

end A109110.P2680879046487800768

namespace A109110

/-- `ogf((4+x-2x^2)/(1-2x-x^2+x^3))` -/
def P2680879046487800768.Spec : Prop :=
  ∀ n, P2680879046487800768.a n = A109110 n

/-- Found by the tactic `generating_function`. -/
theorem P2680879046487800768.correct : P2680879046487800768.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109110, Nat.add_sub_cancel, A109110.P2680879046487800768.a, A109110.P1652708490820209914.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109110

/-! ## A109110.P7571647351089835044

`A077850(1+n)+1`
-/

namespace A109110.P7571647351089835044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077850 (1 + n) + 1

end

end A109110.P7571647351089835044

namespace A109110

/-- `A077850(1+n)+1` -/
def P7571647351089835044.Spec : Prop :=
  ∀ n, P7571647351089835044.a n = A109110 n

end A109110

/-! ## A109110.P15219872208842717792

`A187069(2*n+7)`
-/

namespace A109110.P15219872208842717792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187069 (2 * n + 7)

end

end A109110.P15219872208842717792

namespace A109110

/-- `A187069(2*n+7)` -/
def P15219872208842717792.Spec : Prop :=
  ∀ n, P15219872208842717792.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15219872208842717792.correct : P15219872208842717792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P15219872208842717792.a, A109110.P1652708490820209914.a] [A187069, A187069.P13047079450201232051.a]

end A109110

/-! ## A109110.P16408047435111202332

`record[A052534(abs(2-n))]`
-/

namespace A109110.P16408047435111202332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052534 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109110.P16408047435111202332

namespace A109110

/-- `record[A052534(abs(2-n))]` -/
def P16408047435111202332.Spec : Prop :=
  ∀ n, P16408047435111202332.a n = A109110 n

end A109110

/-! ## A109110.P6057260171114352676

`record[Δ[A370377(n+2)]]`
-/

namespace A109110.P6057260171114352676
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370377 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109110.P6057260171114352676

namespace A109110

/-- `record[Δ[A370377(n+2)]]` -/
def P6057260171114352676.Spec : Prop :=
  ∀ n, P6057260171114352676.a n = A109110 n

end A109110

/-! ## A109110.P7747467511750491694

`∑[A106805(n+1)]+2`
-/

namespace A109110.P7747467511750491694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A109110.P7747467511750491694

namespace A109110

/-- `∑[A106805(n+1)]+2` -/
def P7747467511750491694.Spec : Prop :=
  ∀ n, P7747467511750491694.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7747467511750491694.correct : P7747467511750491694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P7747467511750491694.f1, A109110.P7747467511750491694.a, A109110.P1652708490820209914.a] [A106805, A106805.P10230369565004288492.a]

end A109110

/-! ## A109110.P8774283276540207707

`∑[A006054(n+3)]+2`
-/

namespace A109110.P8774283276540207707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006054 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A109110.P8774283276540207707

namespace A109110

/-- `∑[A006054(n+3)]+2` -/
def P8774283276540207707.Spec : Prop :=
  ∀ n, P8774283276540207707.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8774283276540207707.correct : P8774283276540207707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P8774283276540207707.f1, A109110.P8774283276540207707.a, A109110.P1652708490820209914.a] [A006054, A006054.P6995981439893481194.a]

end A109110

/-! ## A109110.P8280567965550331799

`∑[∑[A006356(n)]]+n+3`
-/

namespace A109110.P8280567965550331799
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006356 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 3 : ℤ)

end

end A109110.P8280567965550331799

namespace A109110

/-- `∑[∑[A006356(n)]]+n+3` -/
def P8280567965550331799.Spec : Prop :=
  ∀ n, P8280567965550331799.a n = A109110 n

end A109110

/-! ## A109110.P8793636662411720849

`∑[A271485(2*n+1)]+2`
-/

namespace A109110.P8793636662411720849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271485 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A109110.P8793636662411720849

namespace A109110

/-- `∑[A271485(2*n+1)]+2` -/
def P8793636662411720849.Spec : Prop :=
  ∀ n, P8793636662411720849.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8793636662411720849.correct : P8793636662411720849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P8793636662411720849.f1, A109110.P8793636662411720849.a, A109110.P1652708490820209914.a] [A271485, A271485.P8147869538673840856.a]

end A109110

/-! ## A109110.P899058740666120892

`A286062(n+2)-a(n-1)` with `a(0)=4`
-/

namespace A109110.P899058740666120892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A286062 (n + 2) - a (n - 1)

end

end A109110.P899058740666120892

namespace A109110

/-- `A286062(n+2)-a(n-1)` -/
def P899058740666120892.Spec : Prop :=
  ∀ n, P899058740666120892.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P899058740666120892.correct : P899058740666120892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P899058740666120892.a, A109110.P1652708490820209914.a] [A286062, A286062.P15920094241405070862.a]

end A109110

/-! ## A109110.P15700210134996441225

`A006356(n+1)+A006356(n)`
-/

namespace A109110.P15700210134996441225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006356 (n + 1) + A006356 n

end

end A109110.P15700210134996441225

namespace A109110

/-- `A006356(n+1)+A006356(n)` -/
def P15700210134996441225.Spec : Prop :=
  ∀ n, P15700210134996441225.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15700210134996441225.correct : P15700210134996441225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P15700210134996441225.a, A109110.P1652708490820209914.a] [A006356, A006356.P9763101395776818287.a]

end A109110

/-! ## A109110.P9386793668917351604

`A219788(n+2)+A077998(n)`
-/

namespace A109110.P9386793668917351604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219788 (n + 2) + A077998 n

end

end A109110.P9386793668917351604

namespace A109110

/-- `A219788(n+2)+A077998(n)` -/
def P9386793668917351604.Spec : Prop :=
  ∀ n, P9386793668917351604.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9386793668917351604.correct : P9386793668917351604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P9386793668917351604.a, A109110.P1652708490820209914.a] [A077998, A077998.P10353918802167166776.a, A219788, A219788.P7710788993451539248.a]

end A109110

/-! ## A109110.P10020259184936053455

`A106805(n+2)-A106805(n)`
-/

namespace A109110.P10020259184936053455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106805 (n + 2) - A106805 n

end

end A109110.P10020259184936053455

namespace A109110

/-- `A106805(n+2)-A106805(n)` -/
def P10020259184936053455.Spec : Prop :=
  ∀ n, P10020259184936053455.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10020259184936053455.correct : P10020259184936053455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P10020259184936053455.a, A109110.P1652708490820209914.a] [A106805, A106805.P10230369565004288492.a]

end A109110

/-! ## A109110.P2011126886661502557

`A033303(n)+∑[A033303(n)]+2`
-/

namespace A109110.P2011126886661502557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033303 n + (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A109110.P2011126886661502557

namespace A109110

/-- `A033303(n)+∑[A033303(n)]+2` -/
def P2011126886661502557.Spec : Prop :=
  ∀ n, P2011126886661502557.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2011126886661502557.correct : P2011126886661502557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P2011126886661502557.f1, A109110.P2011126886661502557.a, A109110.P1652708490820209914.a] [A033303, A033303.P11075330293987578888.a]

end A109110

/-! ## A109110.P5931793524965221991

`A106805(n+1)+Δ[A033303(n)]`
-/

namespace A109110.P5931793524965221991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106805 (n + 1) + (f1 (n + 1) - f1 n)

end

end A109110.P5931793524965221991

namespace A109110

/-- `A106805(n+1)+Δ[A033303(n)]` -/
def P5931793524965221991.Spec : Prop :=
  ∀ n, P5931793524965221991.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5931793524965221991.correct : P5931793524965221991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P5931793524965221991.f1, A109110.P5931793524965221991.a, A109110.P1652708490820209914.a] [A033303, A033303.P11075330293987578888.a, A106805, A106805.P10230369565004288492.a]

end A109110

/-! ## A109110.P16135845067777327165

`A286062(n+1)+Δ[A286062(n)]`
-/

namespace A109110.P16135845067777327165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286062 (n + 1) + (f1 (n + 1) - f1 n)

end

end A109110.P16135845067777327165

namespace A109110

/-- `A286062(n+1)+Δ[A286062(n)]` -/
def P16135845067777327165.Spec : Prop :=
  ∀ n, P16135845067777327165.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16135845067777327165.correct : P16135845067777327165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P16135845067777327165.f1, A109110.P16135845067777327165.a, A109110.P1652708490820209914.a] [A286062, A286062.P15920094241405070862.a]

end A109110

/-! ## A109110.P9133850598324951688

`A033304(n+1)-A052994(n+1)`
-/

namespace A109110.P9133850598324951688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033304 (n + 1) - A052994 (n + 1)

end

end A109110.P9133850598324951688

namespace A109110

/-- `A033304(n+1)-A052994(n+1)` -/
def P9133850598324951688.Spec : Prop :=
  ∀ n, P9133850598324951688.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9133850598324951688.correct : P9133850598324951688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P9133850598324951688.a, A109110.P1652708490820209914.a] [A033304, A033304.P2578425182462046637.a, A052994, A052994.P13708226293346517540.a]

end A109110

/-! ## A109110.P10157305060405146228

`A077998(n+1)+A077998(n+2)`
-/

namespace A109110.P10157305060405146228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077998 (n + 1) + A077998 (n + 2)

end

end A109110.P10157305060405146228

namespace A109110

/-- `A077998(n+1)+A077998(n+2)` -/
def P10157305060405146228.Spec : Prop :=
  ∀ n, P10157305060405146228.a n = A109110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10157305060405146228.correct : P10157305060405146228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109110] [A109110.P10157305060405146228.a, A109110.P1652708490820209914.a] [A077998, A077998.P10353918802167166776.a]

end A109110

/-!
# A109111: a(n) = (1/sqrt(595))*((sqrt(595) + 26)*(125 + 5*sqrt(595))^n + (sqrt(595) - 26)*(125 - 5*sqrt(595))^n).

The programs for A109111, the canonical program `A109111.P4265961640432866962` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109111 has offset 0).

The definition of A109111 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109111.P4265961640432866962

`1/sqrt(595)*((sqrt(595)+26)*(125+5*sqrt(595))^n+(sqrt(595)-26)*(125-5*sqrt(595))^n)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109111

/-- `1/sqrt(595)*((sqrt(595)+26)*(125+5*sqrt(595))^n+(sqrt(595)-26)*(125-5*sqrt(595))^n)` -/
def P4265961640432866962.Spec : Prop :=
  ∀ n, P4265961640432866962.a n = (A109111 n : ℝ)

end A109111

/-!
# A109112: a(n) = 6*a(n-1) - 3*a(n-2), a(0)=2, a(1)=13.

The programs for A109112, the canonical program `A109112.P10825247783719812752` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109112 has offset 0).

The definition of A109112 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)-3*a(n-2)` (program `A109112.P10825247783719812752`, by `A109112.P10825247783719812752.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109112.P10825247783719812752

`6*a(n-1)-3*a(n-2)` with `a(0)=2, a(1)=13`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109112

/-- `6*a(n-1)-3*a(n-2)` -/
def P10825247783719812752.Spec : Prop :=
  ∀ n, P10825247783719812752.a n = A109112 n

theorem P10825247783719812752.correct : P10825247783719812752.Spec := by
  intro n
  simp only [A109112]

end A109112

/-! ## A109112.P15919987854984726510

`ogf((2+x)/(1-6x+3x^2))`
-/

namespace A109112.P15919987854984726510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1] [1, -6, 3] n

end

end A109112.P15919987854984726510

namespace A109112

/-- `ogf((2+x)/(1-6x+3x^2))` -/
def P15919987854984726510.Spec : Prop :=
  ∀ n, P15919987854984726510.a n = A109112 n

/-- Found by the tactic `generating_function`. -/
theorem P15919987854984726510.correct : P15919987854984726510.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109112, Nat.add_sub_cancel, A109112.P15919987854984726510.a, A109112.P10825247783719812752.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109112

/-! ## A109112.P8036387673841648545

`A164550(n)+∑[A158869(n)]`
-/

namespace A109112.P8036387673841648545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158869 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164550 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109112.P8036387673841648545

namespace A109112

/-- `A164550(n)+∑[A158869(n)]` -/
def P8036387673841648545.Spec : Prop :=
  ∀ n, P8036387673841648545.a n = A109112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8036387673841648545.correct : P8036387673841648545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109112] [A109112.P8036387673841648545.f1, A109112.P8036387673841648545.a, A109112.P10825247783719812752.a] [A158869, A158869.P10866109770096228640.a, A164550, A164550.P7686346270340897055.a]

end A109112

/-! ## A109112.P3206551835229524694

`A164550(n)+A138395(n+1)`
-/

namespace A109112.P3206551835229524694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164550 n + A138395 (n + 1)

end

end A109112.P3206551835229524694

namespace A109112

/-- `A164550(n)+A138395(n+1)` -/
def P3206551835229524694.Spec : Prop :=
  ∀ n, P3206551835229524694.a n = A109112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3206551835229524694.correct : P3206551835229524694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109112] [A109112.P3206551835229524694.a, A109112.P10825247783719812752.a] [A138395, A138395.P13020747131087724218.a, A164550, A164550.P7686346270340897055.a]

end A109112

/-! ## A109112.P11901726983005022303

`3*A138395(n+1)-A158869(n)`
-/

namespace A109112.P11901726983005022303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A138395 (n + 1) - A158869 n

end

end A109112.P11901726983005022303

namespace A109112

/-- `3*A138395(n+1)-A158869(n)` -/
def P11901726983005022303.Spec : Prop :=
  ∀ n, P11901726983005022303.a n = A109112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11901726983005022303.correct : P11901726983005022303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109112] [A109112.P11901726983005022303.a, A109112.P10825247783719812752.a] [A138395, A138395.P13020747131087724218.a, A158869, A158869.P10866109770096228640.a]

end A109112

/-! ## A109112.P273425035867564500

`A164550(n)+∑[A084120(n+1)/3]`
-/

namespace A109112.P273425035867564500
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A084120 (n + 1) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A164550 n : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109112.P273425035867564500

namespace A109112

/-- `A164550(n)+∑[A084120(n+1)/3]` -/
def P273425035867564500.Spec : Prop :=
  ∀ n, P273425035867564500.a n = (A109112 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P273425035867564500.correct : P273425035867564500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109112] [A109112.P273425035867564500.f1, A109112.P273425035867564500.a, A109112.P10825247783719812752.a] [A084120, A084120.P16212794635267177132.a, A164550, A164550.P7686346270340897055.a]

end A109112

/-! ## A109112.P2549822483802143690

`A164550(n)+Δ[A077288(n)]*A056449(n)`
-/

namespace A109112.P2549822483802143690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164550 n + (f1 (n + 1) - f1 n) * A056449 n

end

end A109112.P2549822483802143690

namespace A109112

/-- `A164550(n)+Δ[A077288(n)]*A056449(n)` -/
def P2549822483802143690.Spec : Prop :=
  ∀ n, P2549822483802143690.a n = A109112 n

end A109112

/-!
# A109113: a(n) = 6*a(n-1) + 3*a(n-2), a(0)=2, a(1)=14.

The programs for A109113, the canonical program `A109113.P2288526901597345057` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109113 has offset 0).

The definition of A109113 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)+3*a(n-2)` (program `A109113.P2288526901597345057`, by `A109113.P2288526901597345057.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109113.P2288526901597345057

`6*a(n-1)+3*a(n-2)` with `a(0)=2, a(1)=14`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109113

/-- `6*a(n-1)+3*a(n-2)` -/
def P2288526901597345057.Spec : Prop :=
  ∀ n, (P2288526901597345057.a n : ℤ) = A109113 n

theorem P2288526901597345057.correct : P2288526901597345057.Spec := by
  intro n
  simp only [A109113]

end A109113

/-! ## A109113.P7691582432426962959

`((3+2*sqrt(3))^(n+1)+(3-2*sqrt(3))^(n+1))/3`
-/

namespace A109113.P7691582432426962959
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((3 + 2 * Real.sqrt (3 : ℝ)) ^ (n + 1) + (3 - 2 * Real.sqrt (3 : ℝ)) ^ (n + 1)) / 3

end

end A109113.P7691582432426962959

namespace A109113

/-- `((3+2*sqrt(3))^(n+1)+(3-2*sqrt(3))^(n+1))/3` -/
def P7691582432426962959.Spec : Prop :=
  ∀ n, P7691582432426962959.a n = (A109113 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7691582432426962959.correct : P7691582432426962959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A109113, Nat.add_sub_cancel, A109113.P7691582432426962959.a, A109113.P2288526901597345057.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A109113, Nat.add_sub_cancel, A109113.P7691582432426962959.a, A109113.P2288526901597345057.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A109113

/-! ## A109113.P10446354316683578772

`2*abs(A099842(n))`
-/

namespace A109113.P10446354316683578772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * |A099842 n|

end

end A109113.P10446354316683578772

namespace A109113

/-- `2*abs(A099842(n))` -/
def P10446354316683578772.Spec : Prop :=
  ∀ n, P10446354316683578772.a n = A109113 n

end A109113

/-! ## A109113.P3228823311524539718

`ogf((2+2x)/(1-6x-3x^2))`
-/

namespace A109113.P3228823311524539718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2] [1, -6, -3] n

end

end A109113.P3228823311524539718

namespace A109113

/-- `ogf((2+2x)/(1-6x-3x^2))` -/
def P3228823311524539718.Spec : Prop :=
  ∀ n, P3228823311524539718.a n = A109113 n

/-- Found by the tactic `generating_function`. -/
theorem P3228823311524539718.correct : P3228823311524539718.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109113, Nat.add_sub_cancel, A109113.P3228823311524539718.a, A109113.P2288526901597345057.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109113

/-! ## A109113.P6688941764046971492

`3*(2-(2*(1-a(n-1))-a(n-2)))` with `a(0)=2, a(1)=14`
-/

namespace A109113.P6688941764046971492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 14] fun n a =>
  3 * (2 - (2 * (1 - a (n - 1)) - a (n - 2)))

end

end A109113.P6688941764046971492

namespace A109113

/-- `3*(2-(2*(1-a(n-1))-a(n-2)))` -/
def P6688941764046971492.Spec : Prop :=
  ∀ n, P6688941764046971492.a n = A109113 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6688941764046971492.correct : P6688941764046971492.Spec := by
  sequence_tactic Tactics.keepers_merged [A109113] [A109113.P6688941764046971492.a, A109113.P2288526901597345057.a] []

end A109113

/-! ## A109113.P9503989209922336852

`2*A287811(n)`
-/

namespace A109113.P9503989209922336852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A287811 n

end

end A109113.P9503989209922336852

namespace A109113

/-- `2*A287811(n)` -/
def P9503989209922336852.Spec : Prop :=
  ∀ n, P9503989209922336852.a n = A109113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9503989209922336852.correct : P9503989209922336852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109113] [A109113.P9503989209922336852.a, A109113.P2288526901597345057.a] [A287811, A287811.P17171642624206598939.a]

end A109113

/-! ## A109113.P437224042310758700

`lcm(2, A099842(n))`
-/

namespace A109113.P437224042310758700
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A099842 n)

end

end A109113.P437224042310758700

namespace A109113

/-- `lcm(2, A099842(n))` -/
def P437224042310758700.Spec : Prop :=
  ∀ n, (P437224042310758700.a n : ℤ) = A109113 n

end A109113

/-! ## A109113.P271772409365439237

`2*A027151(2*n)`
-/

namespace A109113.P271772409365439237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A027151 (2 * n)

end

end A109113.P271772409365439237

namespace A109113

/-- `2*A027151(2*n)` -/
def P271772409365439237.Spec : Prop :=
  ∀ n, P271772409365439237.a n = A109113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P271772409365439237.correct : P271772409365439237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109113] [A109113.P271772409365439237.a, A109113.P2288526901597345057.a] [A027151, A027151.P7554063545568390627.a]

end A109113

/-! ## A109113.P13943172685540177562

`2/3*A141041(n+1)`
-/

namespace A109113.P13943172685540177562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A141041 (n + 1) : ℚ)

end

end A109113.P13943172685540177562

namespace A109113

/-- `2/3*A141041(n+1)` -/
def P13943172685540177562.Spec : Prop :=
  ∀ n, P13943172685540177562.a n = (A109113 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13943172685540177562.correct : P13943172685540177562.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109113] [A109113.P13943172685540177562.a, A109113.P2288526901597345057.a] [A141041, A141041.P1206500589209288269.a]

end A109113

/-! ## A109113.P7930312785530182451

`A141041(n+1)-A287811(n)`
-/

namespace A109113.P7930312785530182451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141041 (n + 1) - A287811 n

end

end A109113.P7930312785530182451

namespace A109113

/-- `A141041(n+1)-A287811(n)` -/
def P7930312785530182451.Spec : Prop :=
  ∀ n, P7930312785530182451.a n = A109113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7930312785530182451.correct : P7930312785530182451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109113] [A109113.P7930312785530182451.a, A109113.P2288526901597345057.a] [A141041, A141041.P1206500589209288269.a, A287811, A287811.P17171642624206598939.a]

end A109113

/-! ## A109113.P13669168899055455256

`A141041(n+1)-abs(A099842(n))`
-/

namespace A109113.P13669168899055455256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141041 (n + 1) - |A099842 n|

end

end A109113.P13669168899055455256

namespace A109113

/-- `A141041(n+1)-abs(A099842(n))` -/
def P13669168899055455256.Spec : Prop :=
  ∀ n, P13669168899055455256.a n = A109113 n

end A109113

/-! ## A109113.P2103942785290280823

`2*ratio[A057077(n)]*A099842(n)`
-/

namespace A109113.P2103942785290280823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A099842 n : ℚ))

end

end A109113.P2103942785290280823

namespace A109113

/-- `2*ratio[A057077(n)]*A099842(n)` -/
def P2103942785290280823.Spec : Prop :=
  ∀ n, P2103942785290280823.a n = (A109113 n : ℚ)

end A109113

/-!
# A109114: a(n) = 5*a(n-1) - 3*a(n-2), a(0)=1, a(1)=6.

The programs for A109114, the canonical program `A109114.P6754740154203123611` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109114 has offset 0).

The definition of A109114 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)-3*a(n-2)` (program `A109114.P6754740154203123611`, by `A109114.P6754740154203123611.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109114.P6754740154203123611

`5*a(n-1)-3*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109114

/-- `5*a(n-1)-3*a(n-2)` -/
def P6754740154203123611.Spec : Prop :=
  ∀ n, P6754740154203123611.a n = A109114 n

theorem P6754740154203123611.correct : P6754740154203123611.Spec := by
  intro n
  simp only [A109114]

end A109114

/-! ## A109114.P16122354040532876782

`((sqrt(13)+7)*((5+sqrt(13))/2)^n+(sqrt(13)-7)*((5-sqrt(13))/2)^n)/(2*sqrt(13))`
-/

namespace A109114.P16122354040532876782
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Real.sqrt (13 : ℝ) + 7) * ((5 + Real.sqrt (13 : ℝ)) / 2) ^ n + (Real.sqrt (13 : ℝ) - 7) * ((5 - Real.sqrt (13 : ℝ)) / 2) ^ n) / (2 * Real.sqrt (13 : ℝ))

end

end A109114.P16122354040532876782

namespace A109114

/-- `((sqrt(13)+7)*((5+sqrt(13))/2)^n+(sqrt(13)-7)*((5-sqrt(13))/2)^n)/(2*sqrt(13))` -/
def P16122354040532876782.Spec : Prop :=
  ∀ n, P16122354040532876782.a n = (A109114 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P16122354040532876782.correct : P16122354040532876782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A109114, Nat.add_sub_cancel, A109114.P16122354040532876782.a, A109114.P6754740154203123611.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A109114, Nat.add_sub_cancel, A109114.P16122354040532876782.a, A109114.P6754740154203123611.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A109114

/-! ## A109114.P14574475583075792582

`ogf((1+x)/(1-5x+3x^2))`
-/

namespace A109114.P14574475583075792582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -5, 3] n

end

end A109114.P14574475583075792582

namespace A109114

/-- `ogf((1+x)/(1-5x+3x^2))` -/
def P14574475583075792582.Spec : Prop :=
  ∀ n, P14574475583075792582.a n = A109114 n

/-- Found by the tactic `generating_function`. -/
theorem P14574475583075792582.correct : P14574475583075792582.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109114, Nat.add_sub_cancel, A109114.P14574475583075792582.a, A109114.P6754740154203123611.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109114

/-! ## A109114.P13372406515562793459

`A188707(n)+a(n-1)` with `a(0)=1`
-/

namespace A109114.P13372406515562793459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A188707 n + a (n - 1)

end

end A109114.P13372406515562793459

namespace A109114

/-- `A188707(n)+a(n-1)` -/
def P13372406515562793459.Spec : Prop :=
  ∀ n, P13372406515562793459.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13372406515562793459.correct : P13372406515562793459.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P13372406515562793459.a, A109114.P6754740154203123611.a] [A188707, A188707.P2231757960933125635.a]

end A109114

/-! ## A109114.P12149980453901032794

`∑{#}[n, C(n, #)*A108300(#)]`
-/

namespace A109114.P12149980453901032794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A108300 k

end

end A109114.P12149980453901032794

namespace A109114

/-- `∑{#}[n, C(n, #)*A108300(#)]` -/
def P12149980453901032794.Spec : Prop :=
  ∀ n, P12149980453901032794.a n = A109114 n

end A109114

/-! ## A109114.P12597995128283552622

`A081704(n)-A106732(n)`
-/

namespace A109114.P12597995128283552622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 n - A106732 n

end

end A109114.P12597995128283552622

namespace A109114

/-- `A081704(n)-A106732(n)` -/
def P12597995128283552622.Spec : Prop :=
  ∀ n, P12597995128283552622.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12597995128283552622.correct : P12597995128283552622.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P12597995128283552622.a, A109114.P6754740154203123611.a] [A081704, A081704.P18299888481502434258.a, A106732, A106732.P6829274941132407595.a]

end A109114

/-! ## A109114.P17716441447265415678

`A095939(n)*A122553(n)`
-/

namespace A109114.P17716441447265415678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 n * A122553 n

end

end A109114.P17716441447265415678

namespace A109114

/-- `A095939(n)*A122553(n)` -/
def P17716441447265415678.Spec : Prop :=
  ∀ n, P17716441447265415678.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17716441447265415678.correct : P17716441447265415678.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P17716441447265415678.a, A109114.P6754740154203123611.a] [A095939, A095939.P15158776874180774160.a, A122553, A122553.P3927573479016407879.a]

end A109114

/-! ## A109114.P3193366305637195481

`∑[A095940(n)+A018902(n)]`
-/

namespace A109114.P3193366305637195481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095940 n + A018902 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109114.P3193366305637195481

namespace A109114

/-- `∑[A095940(n)+A018902(n)]` -/
def P3193366305637195481.Spec : Prop :=
  ∀ n, P3193366305637195481.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3193366305637195481.correct : P3193366305637195481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P3193366305637195481.f1, A109114.P3193366305637195481.a, A109114.P6754740154203123611.a] [A018902, A018902.P6341118804113423850.a, A095940, A095940.P10942198118752155456.a]

end A109114

/-! ## A109114.P17961081238874875857

`A010903(n)-A052961(n+1)`
-/

namespace A109114.P17961081238874875857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010903 n - A052961 (n + 1)

end

end A109114.P17961081238874875857

namespace A109114

/-- `A010903(n)-A052961(n+1)` -/
def P17961081238874875857.Spec : Prop :=
  ∀ n, P17961081238874875857.a n = A109114 n

end A109114

/-! ## A109114.P4666989558076919460

`A095939(n+1)-A081704(n)`
-/

namespace A109114.P4666989558076919460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 (n + 1) - A081704 n

end

end A109114.P4666989558076919460

namespace A109114

/-- `A095939(n+1)-A081704(n)` -/
def P4666989558076919460.Spec : Prop :=
  ∀ n, P4666989558076919460.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4666989558076919460.correct : P4666989558076919460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P4666989558076919460.a, A109114.P6754740154203123611.a] [A081704, A081704.P18299888481502434258.a, A095939, A095939.P15158776874180774160.a]

end A109114

/-! ## A109114.P18210061606490364831

`A228791(n+1)-A095939(n)`
-/

namespace A109114.P18210061606490364831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228791 (n + 1) - A095939 n

end

end A109114.P18210061606490364831

namespace A109114

/-- `A228791(n+1)-A095939(n)` -/
def P18210061606490364831.Spec : Prop :=
  ∀ n, P18210061606490364831.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18210061606490364831.correct : P18210061606490364831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P18210061606490364831.a, A109114.P6754740154203123611.a] [A095939, A095939.P15158776874180774160.a, A228791, A228791.P173227971381520964.a]

end A109114

/-! ## A109114.P7559531920884620230

`(A040002(n)-1)*A095939(n)`
-/

namespace A109114.P7559531920884620230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A040002 n - 1) * A095939 n

end

end A109114.P7559531920884620230

namespace A109114

/-- `(A040002(n)-1)*A095939(n)` -/
def P7559531920884620230.Spec : Prop :=
  ∀ n, P7559531920884620230.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7559531920884620230.correct : P7559531920884620230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P7559531920884620230.a, A109114.P6754740154203123611.a] [A040002, A040002.P1122124363744800785.a, A095939, A095939.P15158776874180774160.a]

end A109114

/-! ## A109114.P18376620126771239503

`2*A018902(n)-A052961(n)`
-/

namespace A109114.P18376620126771239503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A018902 n - A052961 n

end

end A109114.P18376620126771239503

namespace A109114

/-- `2*A018902(n)-A052961(n)` -/
def P18376620126771239503.Spec : Prop :=
  ∀ n, P18376620126771239503.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18376620126771239503.correct : P18376620126771239503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P18376620126771239503.a, A109114.P6754740154203123611.a] [A018902, A018902.P6341118804113423850.a, A052961, A052961.P8721943041283331526.a]

end A109114

/-! ## A109114.P5654314745092187313

`2*A116415(n)-A018902(n)`
-/

namespace A109114.P5654314745092187313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A116415 n - A018902 n

end

end A109114.P5654314745092187313

namespace A109114

/-- `2*A116415(n)-A018902(n)` -/
def P5654314745092187313.Spec : Prop :=
  ∀ n, P5654314745092187313.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5654314745092187313.correct : P5654314745092187313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P5654314745092187313.a, A109114.P6754740154203123611.a] [A018902, A018902.P6341118804113423850.a, A116415, A116415.P6847874345185300665.a]

end A109114

/-! ## A109114.P3079199466843029996

`∑[A095940(n)+∑[A095934(n)]]`
-/

namespace A109114.P3079199466843029996
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095934 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095940 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109114.P3079199466843029996

namespace A109114

/-- `∑[A095940(n)+∑[A095934(n)]]` -/
def P3079199466843029996.Spec : Prop :=
  ∀ n, P3079199466843029996.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3079199466843029996.correct : P3079199466843029996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P3079199466843029996.f2, A109114.P3079199466843029996.f1, A109114.P3079199466843029996.a, A109114.P6754740154203123611.a] [A095934, A095934.P10930955321186613232.a, A095940, A095940.P10942198118752155456.a]

end A109114

/-! ## A109114.P3537505822117961069

`∑[A095940(n+1)+A095940(n)]`
-/

namespace A109114.P3537505822117961069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095940 (n + 1) + A095940 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109114.P3537505822117961069

namespace A109114

/-- `∑[A095940(n+1)+A095940(n)]` -/
def P3537505822117961069.Spec : Prop :=
  ∀ n, P3537505822117961069.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3537505822117961069.correct : P3537505822117961069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P3537505822117961069.f1, A109114.P3537505822117961069.a, A109114.P6754740154203123611.a] [A095940, A095940.P10942198118752155456.a]

end A109114

/-! ## A109114.P17688454953660927462

`A095939(n+1)-∑[A095939(n)]`
-/

namespace A109114.P17688454953660927462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095939 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109114.P17688454953660927462

namespace A109114

/-- `A095939(n+1)-∑[A095939(n)]` -/
def P17688454953660927462.Spec : Prop :=
  ∀ n, P17688454953660927462.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17688454953660927462.correct : P17688454953660927462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P17688454953660927462.f1, A109114.P17688454953660927462.a, A109114.P6754740154203123611.a] [A095939, A095939.P15158776874180774160.a]

end A109114

/-! ## A109114.P7375062706937391868

`A095934(n+1)-A052961(n+1)`
-/

namespace A109114.P7375062706937391868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095934 (n + 1) - A052961 (n + 1)

end

end A109114.P7375062706937391868

namespace A109114

/-- `A095934(n+1)-A052961(n+1)` -/
def P7375062706937391868.Spec : Prop :=
  ∀ n, P7375062706937391868.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7375062706937391868.correct : P7375062706937391868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P7375062706937391868.a, A109114.P6754740154203123611.a] [A052961, A052961.P8721943041283331526.a, A095934, A095934.P10930955321186613232.a]

end A109114

/-! ## A109114.P17088039862151174466

`A081704(n+1)-2*A081704(n)`
-/

namespace A109114.P17088039862151174466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081704 (n + 1) - 2 * A081704 n

end

end A109114.P17088039862151174466

namespace A109114

/-- `A081704(n+1)-2*A081704(n)` -/
def P17088039862151174466.Spec : Prop :=
  ∀ n, P17088039862151174466.a n = A109114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17088039862151174466.correct : P17088039862151174466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109114] [A109114.P17088039862151174466.a, A109114.P6754740154203123611.a] [A081704, A081704.P18299888481502434258.a]

end A109114

/-! ## A109114.P10641516972543336833

`A014963(A048883(n))*A095939(n)`
-/

namespace A109114.P10641516972543336833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A048883 n).toNat * A095939 n

end

end A109114.P10641516972543336833

namespace A109114

/-- `A014963(A048883(n))*A095939(n)` -/
def P10641516972543336833.Spec : Prop :=
  ∀ n, P10641516972543336833.a n = A109114 n

end A109114

/-!
# A109115: a(n) = 4*a(n-1) + 3*a(n-2), a(0)=1, a(1)=6.

The programs for A109115, the canonical program `A109115.P8297353484505165164` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109115 has offset 0).

The definition of A109115 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+3*a(n-2)` (program `A109115.P8297353484505165164`, by `A109115.P8297353484505165164.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109115.P8297353484505165164

`4*a(n-1)+3*a(n-2)` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109115

/-- `4*a(n-1)+3*a(n-2)` -/
def P8297353484505165164.Spec : Prop :=
  ∀ n, (P8297353484505165164.a n : ℤ) = A109115 n

theorem P8297353484505165164.correct : P8297353484505165164.Spec := by
  intro n
  simp only [A109115]

end A109115

/-! ## A109115.P12341520694883055432

`A015530(n+1)+2*A015530(n)`
-/

namespace A109115.P12341520694883055432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 (n + 1) + 2 * A015530 n

end

end A109115.P12341520694883055432

namespace A109115

/-- `A015530(n+1)+2*A015530(n)` -/
def P12341520694883055432.Spec : Prop :=
  ∀ n, P12341520694883055432.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12341520694883055432.correct : P12341520694883055432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P12341520694883055432.a, A109115.P8297353484505165164.a] [A015530, A015530.P11160955813405680773.a]

end A109115

/-! ## A109115.P8832622859074401131

`((sqrt(7)+4)*(2+sqrt(7))^n+(sqrt(7)-4)*(2-sqrt(7))^n)/(2*sqrt(7))`
-/

namespace A109115.P8832622859074401131
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Real.sqrt (7 : ℝ) + 4) * (2 + Real.sqrt (7 : ℝ)) ^ n + (Real.sqrt (7 : ℝ) - 4) * (2 - Real.sqrt (7 : ℝ)) ^ n) / (2 * Real.sqrt (7 : ℝ))

end

end A109115.P8832622859074401131

namespace A109115

/-- `((sqrt(7)+4)*(2+sqrt(7))^n+(sqrt(7)-4)*(2-sqrt(7))^n)/(2*sqrt(7))` -/
def P8832622859074401131.Spec : Prop :=
  ∀ n, P8832622859074401131.a n = (A109115 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P8832622859074401131.correct : P8832622859074401131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A109115, Nat.add_sub_cancel, A109115.P8832622859074401131.a, A109115.P8297353484505165164.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A109115, Nat.add_sub_cancel, A109115.P8832622859074401131.a, A109115.P8297353484505165164.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A109115

/-! ## A109115.P4016461501061659033

`ogf((1+2x)/(1-4x-3x^2))`
-/

namespace A109115.P4016461501061659033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -4, -3] n

end

end A109115.P4016461501061659033

namespace A109115

/-- `ogf((1+2x)/(1-4x-3x^2))` -/
def P4016461501061659033.Spec : Prop :=
  ∀ n, P4016461501061659033.a n = A109115 n

/-- Found by the tactic `generating_function`. -/
theorem P4016461501061659033.correct : P4016461501061659033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109115, Nat.add_sub_cancel, A109115.P4016461501061659033.a, A109115.P8297353484505165164.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109115

/-! ## A109115.P1267949429853236300

`Δ[A122558(n)/2]`
-/

namespace A109115.P1267949429853236300
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122558 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109115.P1267949429853236300

namespace A109115

/-- `Δ[A122558(n)/2]` -/
def P1267949429853236300.Spec : Prop :=
  ∀ n, P1267949429853236300.a n = (A109115 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1267949429853236300.correct : P1267949429853236300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P1267949429853236300.f1, A109115.P1267949429853236300.a, A109115.P8297353484505165164.a] [A122558, A122558.P17538861966145011951.a]

end A109115

/-! ## A109115.P12643647753533591511

`∑{#}[n, C(n, #)*A307469(#)]`
-/

namespace A109115.P12643647753533591511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A307469 k

end

end A109115.P12643647753533591511

namespace A109115

/-- `∑{#}[n, C(n, #)*A307469(#)]` -/
def P12643647753533591511.Spec : Prop :=
  ∀ n, P12643647753533591511.a n = A109115 n

end A109115

/-! ## A109115.P3434691390788499173

`A126473(n)+A015530(n)`
-/

namespace A109115.P3434691390788499173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126473 n + A015530 n

end

end A109115.P3434691390788499173

namespace A109115

/-- `A126473(n)+A015530(n)` -/
def P3434691390788499173.Spec : Prop :=
  ∀ n, P3434691390788499173.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3434691390788499173.correct : P3434691390788499173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P3434691390788499173.a, A109115.P8297353484505165164.a] [A015530, A015530.P11160955813405680773.a, A126473, A126473.P14569683567544178466.a]

end A109115

/-! ## A109115.P5819959010881832264

`A122558(n)+A106570(n)`
-/

namespace A109115.P5819959010881832264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122558 n + A106570 n

end

end A109115.P5819959010881832264

namespace A109115

/-- `A122558(n)+A106570(n)` -/
def P5819959010881832264.Spec : Prop :=
  ∀ n, P5819959010881832264.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5819959010881832264.correct : P5819959010881832264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P5819959010881832264.a, A109115.P8297353484505165164.a] [A106570, A106570.P11024944614505999392.a, A122558, A122558.P17538861966145011951.a]

end A109115

/-! ## A109115.P6563375807730138658

`A106570(n)+Δ[A015530(n)]`
-/

namespace A109115.P6563375807730138658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106570 n + (f1 (n + 1) - f1 n)

end

end A109115.P6563375807730138658

namespace A109115

/-- `A106570(n)+Δ[A015530(n)]` -/
def P6563375807730138658.Spec : Prop :=
  ∀ n, P6563375807730138658.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6563375807730138658.correct : P6563375807730138658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P6563375807730138658.f1, A109115.P6563375807730138658.a, A109115.P8297353484505165164.a] [A015530, A015530.P11160955813405680773.a, A106570, A106570.P11024944614505999392.a]

end A109115

/-! ## A109115.P8857798254078511438

`A108851(n+1)-A126473(n)`
-/

namespace A109115.P8857798254078511438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108851 (n + 1) - A126473 n

end

end A109115.P8857798254078511438

namespace A109115

/-- `A108851(n+1)-A126473(n)` -/
def P8857798254078511438.Spec : Prop :=
  ∀ n, P8857798254078511438.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8857798254078511438.correct : P8857798254078511438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P8857798254078511438.a, A109115.P8297353484505165164.a] [A108851, A108851.P7866226238778174926.a, A126473, A126473.P14569683567544178466.a]

end A109115

/-! ## A109115.P13786835510904218863

`A086901(n+2)-A015530(n)`
-/

namespace A109115.P13786835510904218863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086901 (n + 2) - A015530 n

end

end A109115.P13786835510904218863

namespace A109115

/-- `A086901(n+2)-A015530(n)` -/
def P13786835510904218863.Spec : Prop :=
  ∀ n, P13786835510904218863.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13786835510904218863.correct : P13786835510904218863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P13786835510904218863.a, A109115.P8297353484505165164.a] [A015530, A015530.P11160955813405680773.a, A086901, A086901.P11386476425234754782.a]

end A109115

/-! ## A109115.P13743185975354163356

`A015530(n)+A108851(n)+A106570(n)`
-/

namespace A109115.P13743185975354163356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015530 n + (A108851 n + A106570 n)

end

end A109115.P13743185975354163356

namespace A109115

/-- `A015530(n)+A108851(n)+A106570(n)` -/
def P13743185975354163356.Spec : Prop :=
  ∀ n, P13743185975354163356.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13743185975354163356.correct : P13743185975354163356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P13743185975354163356.a, A109115.P8297353484505165164.a] [A015530, A015530.P11160955813405680773.a, A106570, A106570.P11024944614505999392.a, A108851, A108851.P7866226238778174926.a]

end A109115

/-! ## A109115.P10233830966502789901

`A080042(n)+A106570(n)-A086901(n+1)`
-/

namespace A109115.P10233830966502789901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080042 n + (A106570 n - A086901 (n + 1))

end

end A109115.P10233830966502789901

namespace A109115

/-- `A080042(n)+A106570(n)-A086901(n+1)` -/
def P10233830966502789901.Spec : Prop :=
  ∀ n, P10233830966502789901.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10233830966502789901.correct : P10233830966502789901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P10233830966502789901.a, A109115.P8297353484505165164.a] [A080042, A080042.P11704590359031019841.a, A086901, A086901.P11386476425234754782.a, A106570, A106570.P11024944614505999392.a]

end A109115

/-! ## A109115.P6394346477127340304

`A108851(n+1)-(A108851(n)+A106570(n))`
-/

namespace A109115.P6394346477127340304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108851 (n + 1) - (A108851 n + A106570 n)

end

end A109115.P6394346477127340304

namespace A109115

/-- `A108851(n+1)-(A108851(n)+A106570(n))` -/
def P6394346477127340304.Spec : Prop :=
  ∀ n, P6394346477127340304.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6394346477127340304.correct : P6394346477127340304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P6394346477127340304.a, A109115.P8297353484505165164.a] [A106570, A106570.P11024944614505999392.a, A108851, A108851.P7866226238778174926.a]

end A109115

/-! ## A109115.P7838146553660184208

`A086901(n+1)+A086901(n+2)-A108851(n)`
-/

namespace A109115.P7838146553660184208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086901 (n + 1) + (A086901 (n + 2) - A108851 n)

end

end A109115.P7838146553660184208

namespace A109115

/-- `A086901(n+1)+A086901(n+2)-A108851(n)` -/
def P7838146553660184208.Spec : Prop :=
  ∀ n, P7838146553660184208.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7838146553660184208.correct : P7838146553660184208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P7838146553660184208.a, A109115.P8297353484505165164.a] [A086901, A086901.P11386476425234754782.a, A108851, A108851.P7866226238778174926.a]

end A109115

/-! ## A109115.P275059726963647935

`Δ[A080042(n)/2]-A106570(n)`
-/

namespace A109115.P275059726963647935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080042 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A106570 n : ℚ)

end

end A109115.P275059726963647935

namespace A109115

/-- `Δ[A080042(n)/2]-A106570(n)` -/
def P275059726963647935.Spec : Prop :=
  ∀ n, P275059726963647935.a n = (A109115 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P275059726963647935.correct : P275059726963647935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P275059726963647935.f1, A109115.P275059726963647935.a, A109115.P8297353484505165164.a] [A080042, A080042.P11704590359031019841.a, A106570, A106570.P11024944614505999392.a]

end A109115

/-! ## A109115.P11861313939152854351

`A126473(n+1)-(A126473(n)+A106570(n+1))`
-/

namespace A109115.P11861313939152854351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126473 (n + 1) - (A126473 n + A106570 (n + 1))

end

end A109115.P11861313939152854351

namespace A109115

/-- `A126473(n+1)-(A126473(n)+A106570(n+1))` -/
def P11861313939152854351.Spec : Prop :=
  ∀ n, P11861313939152854351.a n = A109115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11861313939152854351.correct : P11861313939152854351.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109115] [A109115.P11861313939152854351.a, A109115.P8297353484505165164.a] [A106570, A106570.P11024944614505999392.a, A126473, A126473.P14569683567544178466.a]

end A109115

/-!
# A109116: a(n) = (n+1)^3*(n+2)^2*(n+5).

The programs for A109116, the canonical program `A109116.P8440730862832983965` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109116 has offset 0).

The definition of A109116 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)^3*(n+2)²*(n+5)` (program `A109116.P8440730862832983965`, by `A109116.P8440730862832983965.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109116.P8440730862832983965

`(n+1)^3*(n+2)²*(n+5)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109116

/-- `(n+1)^3*(n+2)²*(n+5)` -/
def P8440730862832983965.Spec : Prop :=
  ∀ n, (P8440730862832983965.a n : ℤ) = A109116 n

theorem P8440730862832983965.correct : P8440730862832983965.Spec := by
  intro n
  simp only [A109116]

end A109116

/-! ## A109116.P14783033444010518593

`ogf((20+292x+420x^2+4x^3-16x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A109116.P14783033444010518593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [20, 292, 420, 4, -16] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A109116.P14783033444010518593

namespace A109116

/-- `ogf((20+292x+420x^2+4x^3-16x^4)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14783033444010518593.Spec : Prop :=
  ∀ n, P14783033444010518593.a n = A109116 n

/-- Found by the tactic `generating_function`. -/
theorem P14783033444010518593.correct : P14783033444010518593.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109116, Nat.add_sub_cancel, A109116.P14783033444010518593.a, A109116.P8440730862832983965.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A109116

/-! ## A109116.P11890383897723594936

`∑[A028896(n+1)]²-A046092(n+1)²`
-/

namespace A109116.P11890383897723594936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028896 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - A046092 (n + 1) ^ 2

end

end A109116.P11890383897723594936

namespace A109116

/-- `∑[A028896(n+1)]²-A046092(n+1)²` -/
def P11890383897723594936.Spec : Prop :=
  ∀ n, P11890383897723594936.a n = A109116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11890383897723594936.correct : P11890383897723594936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109116] [A109116.P11890383897723594936.f1, A109116.P11890383897723594936.a, A109116.P8440730862832983965.a] [A028896, A028896.P3776891904721443318.a, A046092, A046092.P16411658895297056450.a]

end A109116

/-! ## A109116.P13947785226614047714

`A058794(Δ[n²])+A058794(n)²-2`
-/

namespace A109116.P13947785226614047714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058794 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + A058794 n ^ 2 - 2

end

end A109116.P13947785226614047714

namespace A109116

/-- `A058794(Δ[n²])+A058794(n)²-2` -/
def P13947785226614047714.Spec : Prop :=
  ∀ n, P13947785226614047714.a n = A109116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13947785226614047714.correct : P13947785226614047714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109116] [A109116.P13947785226614047714.f1, A109116.P13947785226614047714.a, A109116.P8440730862832983965.a] [A058794, A058794.P11529139745090401027.a]

end A109116

/-! ## A109116.P12073063007333895107

`A058794(2*n+1)+A058794(n)²-2`
-/

namespace A109116.P12073063007333895107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058794 (2 * n + 1) + (A058794 n ^ 2 - 2)

end

end A109116.P12073063007333895107

namespace A109116

/-- `A058794(2*n+1)+A058794(n)²-2` -/
def P12073063007333895107.Spec : Prop :=
  ∀ n, P12073063007333895107.a n = A109116 n

/-- Found by the tactic `unfold_references`. -/
theorem P12073063007333895107.correct : P12073063007333895107.Spec := by
  intro n
  simp only [A109116, Nat.add_sub_cancel, A109116.P12073063007333895107.a, A109116.P8440730862832983965.a, A058794, A058794.P11529139745090401027.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109116

/-! ## A109116.P8120662851185883242

`A058794(2*n+1)+A058794(A028347(n+2))`
-/

namespace A109116.P8120662851185883242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058794 (2 * n + 1) + A058794 (A028347 (n + 2)).toNat

end

end A109116.P8120662851185883242

namespace A109116

/-- `A058794(2*n+1)+A058794(A028347(n+2))` -/
def P8120662851185883242.Spec : Prop :=
  ∀ n, P8120662851185883242.a n = A109116 n

end A109116

/-!
# A109117: a(n) = (n+1)^3*(2n+1)(5n+1).

The programs for A109117, the canonical program `A109117.P443423418045758609` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109117 has offset 0).

The definition of A109117 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)^3*(2*n+1)*(5*n+1)` (program `A109117.P443423418045758609`, by `A109117.P443423418045758609.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109117.P16075277598562030213

`(2*n+1)*(5*n+1)*(n+1)^3`
-/

namespace A109117.P16075277598562030213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (5 * n + 1) * (n + 1) ^ 3

end

end A109117.P16075277598562030213

namespace A109117

/-- `(2*n+1)*(5*n+1)*(n+1)^3` -/
def P16075277598562030213.Spec : Prop :=
  ∀ n, (P16075277598562030213.a n : ℤ) = A109117 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16075277598562030213.correct : P16075277598562030213.Spec := by
  intro n
  simp only [A109117, Nat.add_sub_cancel, A109117.P16075277598562030213.a, A109117.P443423418045758609.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A109117

/-! ## A109117.P443423418045758609

`(n+1)^3*(2*n+1)*(5*n+1)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109117

/-- `(n+1)^3*(2*n+1)*(5*n+1)` -/
def P443423418045758609.Spec : Prop :=
  ∀ n, (P443423418045758609.a n : ℤ) = A109117 n

theorem P443423418045758609.correct : P443423418045758609.Spec := by
  intro n
  simp only [A109117]

end A109117

/-! ## A109117.P995030712161747513

`lcm(A033571(n), A400221(n))`
-/

namespace A109117.P995030712161747513
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A033571 n) (A400221 n)

end

end A109117.P995030712161747513

namespace A109117

/-- `lcm(A033571(n), A400221(n))` -/
def P995030712161747513.Spec : Prop :=
  ∀ n, (P995030712161747513.a n : ℤ) = A109117 n

end A109117

/-!
# A109118: a(n) = 2*(n^2 + 3*n + 1)^3.

The programs for A109118, the canonical program `A109118.P764154899245515744` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109118 has offset 0).

The definition of A109118 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n²+3*n+1)^3` (program `A109118.P764154899245515744`, by `A109118.P764154899245515744.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109118.P764154899245515744

`2*(n²+3*n+1)^3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109118

/-- `2*(n²+3*n+1)^3` -/
def P764154899245515744.Spec : Prop :=
  ∀ n, (P764154899245515744.a n : ℤ) = A109118 n

theorem P764154899245515744.correct : P764154899245515744.Spec := by
  intro n
  simp only [A109118]

end A109118

/-! ## A109118.P1370740589558300443

`lcm(2, ((1+n)²+n)^3)`
-/

namespace A109118.P1370740589558300443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (((1 + n) ^ 2 + n) ^ 3)

end

end A109118.P1370740589558300443

namespace A109118

/-- `lcm(2, ((1+n)²+n)^3)` -/
def P1370740589558300443.Spec : Prop :=
  ∀ n, (P1370740589558300443.a n : ℤ) = A109118 n

end A109118

/-! ## A109118.P9453180858428466695

`2*or(1, n*(n+3))^3`
-/

namespace A109118.P9453180858428466695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.lor 1 (n * (n + 3)) ^ 3

end

end A109118.P9453180858428466695

namespace A109118

/-- `2*or(1, n*(n+3))^3` -/
def P9453180858428466695.Spec : Prop :=
  ∀ n, (P9453180858428466695.a n : ℤ) = A109118 n

end A109118

/-! ## A109118.P16122059218945282313

`2*xor(1, n*(n+3))^3`
-/

namespace A109118.P16122059218945282313
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.xor 1 (n * (n + 3)) ^ 3

end

end A109118.P16122059218945282313

namespace A109118

/-- `2*xor(1, n*(n+3))^3` -/
def P16122059218945282313.Spec : Prop :=
  ∀ n, (P16122059218945282313.a n : ℤ) = A109118 n

end A109118

/-! ## A109118.P9323912969243644814

`record[2*((n-3)*n+1)^3]`
-/

namespace A109118.P9323912969243644814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((n : ℤ) - 3) * (n : ℤ) + 1) ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109118.P9323912969243644814

namespace A109118

/-- `record[2*((n-3)*n+1)^3]` -/
def P9323912969243644814.Spec : Prop :=
  ∀ n, P9323912969243644814.a n = A109118 n

end A109118

/-! ## A109118.P1691298653645887783

`2*∑[a(n-1)+2]^3` with `a(0)=1, a(1)=4`
-/

namespace A109118.P1691298653645887783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 3

end

end A109118.P1691298653645887783

namespace A109118

/-- `2*∑[a(n-1)+2]^3` -/
def P1691298653645887783.Spec : Prop :=
  ∀ n, (P1691298653645887783.a n : ℤ) = A109118 n

end A109118

/-! ## A109118.P17500445026427835596

`A090288(n)^3/4`
-/

namespace A109118.P17500445026427835596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090288 n ^ 3 : ℚ) / 4

end

end A109118.P17500445026427835596

namespace A109118

/-- `A090288(n)^3/4` -/
def P17500445026427835596.Spec : Prop :=
  ∀ n, P17500445026427835596.a n = (A109118 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17500445026427835596.correct : P17500445026427835596.Spec := by
  intro n
  simp only [A109118, Nat.add_sub_cancel, A109118.P17500445026427835596.a, A109118.P764154899245515744.a, A090288, A090288.P18129157653264208824.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109118

/-! ## A109118.P15324292285921707446

`4*A028387(n)^3/2`
-/

namespace A109118.P15324292285921707446
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A028387 n ^ 3 : ℚ) / 2

end

end A109118.P15324292285921707446

namespace A109118

/-- `4*A028387(n)^3/2` -/
def P15324292285921707446.Spec : Prop :=
  ∀ n, P15324292285921707446.a n = (A109118 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15324292285921707446.correct : P15324292285921707446.Spec := by
  intro n
  simp only [A109118, Nat.add_sub_cancel, A109118.P15324292285921707446.a, A109118.P764154899245515744.a, A028387, A028387.P5954590561330899546.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109118

/-! ## A109118.P3636374884530831751

`((n+1)²+n)²+((n+1)²+n)²*A059993(n)`
-/

namespace A109118.P3636374884530831751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 + n) ^ 2 : ℤ) + (((n + 1) ^ 2 + n) ^ 2 : ℤ) * A059993 n

end

end A109118.P3636374884530831751

namespace A109118

/-- `((n+1)²+n)²+((n+1)²+n)²*A059993(n)` -/
def P3636374884530831751.Spec : Prop :=
  ∀ n, P3636374884530831751.a n = A109118 n

/-- Found by the tactic `unfold_references`. -/
theorem P3636374884530831751.correct : P3636374884530831751.Spec := by
  intro n
  simp only [A109118, Nat.add_sub_cancel, A109118.P3636374884530831751.a, A109118.P764154899245515744.a, A059993, A059993.P2562257220738069371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109118

/-! ## A109118.P3264329960735296191

`A016827(C(n+2, 2)-1)/4`
-/

namespace A109118.P3264329960735296191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016827 (Nat.choose (n + 2) 2 - 1) : ℚ) / 4

end

end A109118.P3264329960735296191

namespace A109118

/-- `A016827(C(n+2, 2)-1)/4` -/
def P3264329960735296191.Spec : Prop :=
  ∀ n, P3264329960735296191.a n = (A109118 n : ℚ)

end A109118

/-! ## A109118.P9741422195534509456

`A016827(A000096(n))/4`
-/

namespace A109118.P9741422195534509456
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016827 (A000096 n).toNat : ℚ) / 4

end

end A109118.P9741422195534509456

namespace A109118

/-- `A016827(A000096(n))/4` -/
def P9741422195534509456.Spec : Prop :=
  ∀ n, P9741422195534509456.a n = (A109118 n : ℚ)

end A109118

/-!
# A109119: a(n) = 2(5n^2 + 5n + 1)^3.

The programs for A109119, the canonical program `A109119.P15043757018587635707` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109119 has offset 0).

The definition of A109119 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(5*n²+5*n+1)^3` (program `A109119.P15043757018587635707`, by `A109119.P15043757018587635707.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109119.P15043757018587635707

`2*(5*n²+5*n+1)^3`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109119

/-- `2*(5*n²+5*n+1)^3` -/
def P15043757018587635707.Spec : Prop :=
  ∀ n, (P15043757018587635707.a n : ℤ) = A109119 n

theorem P15043757018587635707.correct : P15043757018587635707.Spec := by
  intro n
  simp only [A109119]

end A109119

/-! ## A109119.P7374124648691112347

`A273366(n)^3/4`
-/

namespace A109119.P7374124648691112347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A273366 n ^ 3 : ℚ) / 4

end

end A109119.P7374124648691112347

namespace A109119

/-- `A273366(n)^3/4` -/
def P7374124648691112347.Spec : Prop :=
  ∀ n, P7374124648691112347.a n = (A109119 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7374124648691112347.correct : P7374124648691112347.Spec := by
  intro n
  simp only [A109119, Nat.add_sub_cancel, A109119.P7374124648691112347.a, A109119.P15043757018587635707.a, A273366, A273366.P15027353470211613559.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109119

/-! ## A109119.P6178830377961318541

`lcm(2, A062786(n+1)^3)`
-/

namespace A109119.P6178830377961318541
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A062786 (n + 1) ^ 3)

end

end A109119.P6178830377961318541

namespace A109119

/-- `lcm(2, A062786(n+1)^3)` -/
def P6178830377961318541.Spec : Prop :=
  ∀ n, (P6178830377961318541.a n : ℤ) = A109119 n

end A109119

/-! ## A109119.P10536895705591774653

`lcm(2, A017283(∑[n]))`
-/

namespace A109119.P10536895705591774653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A017283 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A109119.P10536895705591774653

namespace A109119

/-- `lcm(2, A017283(∑[n]))` -/
def P10536895705591774653.Spec : Prop :=
  ∀ n, (P10536895705591774653.a n : ℤ) = A109119 n

end A109119

/-! ## A109119.P7866888893298228962

`A017295(∑[2*n])/4`
-/

namespace A109119.P7866888893298228962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A017295 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / 4

end

end A109119.P7866888893298228962

namespace A109119

/-- `A017295(∑[2*n])/4` -/
def P7866888893298228962.Spec : Prop :=
  ∀ n, P7866888893298228962.a n = (A109119 n : ℚ)

end A109119

/-!
# A109120: a(n) = 10*(n+1)^3*(n+2)*(5*n+7)^2.

The programs for A109120, the canonical program `A109120.P8693466792076022373` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109120 has offset 0).

The definition of A109120 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*(n+1)^3*(n+2)*(5*n+7)²` (program `A109120.P8693466792076022373`, by `A109120.P8693466792076022373.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109120.P8693466792076022373

`10*(n+1)^3*(n+2)*(5*n+7)²`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109120

/-- `10*(n+1)^3*(n+2)*(5*n+7)²` -/
def P8693466792076022373.Spec : Prop :=
  ∀ n, (P8693466792076022373.a n : ℤ) = A109120 n

theorem P8693466792076022373.correct : P8693466792076022373.Spec := by
  intro n
  simp only [A109120]

end A109120

/-!
# A109121: a(n) = 10(n+1)^3*(2n+1)(7n+5)^2.

The programs for A109121, the canonical program `A109121.P2028967225980398880` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109121 has offset 0).

The definition of A109121 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*(n+1)^3*(2*n+1)*(7*n+5)²` (program `A109121.P2028967225980398880`, by `A109121.P2028967225980398880.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109121.P2028967225980398880

`10*(n+1)^3*(2*n+1)*(7*n+5)²`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109121

/-- `10*(n+1)^3*(2*n+1)*(7*n+5)²` -/
def P2028967225980398880.Spec : Prop :=
  ∀ n, (P2028967225980398880.a n : ℤ) = A109121 n

theorem P2028967225980398880.correct : P2028967225980398880.Spec := by
  intro n
  simp only [A109121]

end A109121

/-!
# A109122: a(n) = 4*(n+1)^2*(3*n+1)^2*(12*n^2+20*n+5).

The programs for A109122, the canonical program `A109122.P7381531395743788721` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109122 has offset 0).

The definition of A109122 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n+1)²*(3*n+1)²*(12*n²+20*n+5)` (program `A109122.P7381531395743788721`, by `A109122.P7381531395743788721.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109122.P7381531395743788721

`4*(n+1)²*(3*n+1)²*(12*n²+20*n+5)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109122

/-- `4*(n+1)²*(3*n+1)²*(12*n²+20*n+5)` -/
def P7381531395743788721.Spec : Prop :=
  ∀ n, (P7381531395743788721.a n : ℤ) = A109122 n

theorem P7381531395743788721.correct : P7381531395743788721.Spec := by
  intro n
  simp only [A109122]

end A109122

/-!
# A109123: a(n) = 4*(n+1)^2*(n+3)^2*(5*n^2 + 20*n + 12).

The programs for A109123, the canonical program `A109123.P2147839522421020477` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109123 has offset 0).

The definition of A109123 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(n+1)²*(n+3)²*(5*n²+20*n+12)` (program `A109123.P2147839522421020477`, by `A109123.P2147839522421020477.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109123.P2147839522421020477

`4*(n+1)²*(n+3)²*(5*n²+20*n+12)`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109123

/-- `4*(n+1)²*(n+3)²*(5*n²+20*n+12)` -/
def P2147839522421020477.Spec : Prop :=
  ∀ n, (P2147839522421020477.a n : ℤ) = A109123 n

theorem P2147839522421020477.correct : P2147839522421020477.Spec := by
  intro n
  simp only [A109123]

end A109123

/-!
# A109127: Expansion of q^(-1/8) * (eta(q^3) - eta(q)^3) / 3 in powers of q.

The programs for A109127, the canonical program `A109127.P18227905894387270751` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109127 has offset 1).

The definition of A109127 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109127.P18227905894387270751

`round(-(A010816(1+n)/3))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A109127

/-- `round(-(A010816(1+n)/3))` -/
def P18227905894387270751.Spec : Prop :=
  ∀ n, P18227905894387270751.a n = A109127 (n + 1)

theorem P18227905894387270751.correct : P18227905894387270751.Spec := by
  intro n
  simp only [A109127, Nat.add_sub_cancel]

end A109127

/-! ## A109127.P15065661832042846273

`floor(Δ[A211394(n+1)/3])`
-/

namespace A109127.P15065661832042846273
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211394 (n + 1) : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A109127.P15065661832042846273

namespace A109127

/-- `floor(Δ[A211394(n+1)/3])` -/
def P15065661832042846273.Spec : Prop :=
  ∀ n, P15065661832042846273.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P15275771638410508768

`floor(-∑[Δ[A010816(n)]/3])`
-/

namespace A109127.P15275771638410508768
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010816 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊-(∑ j ∈ Finset.range (n + 1), f1 j)⌋

end

end A109127.P15275771638410508768

namespace A109127

/-- `floor(-∑[Δ[A010816(n)]/3])` -/
def P15275771638410508768.Spec : Prop :=
  ∀ n, P15275771638410508768.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P13828514587879819459

`floor(Δ[A274093(n+1)+2+n]/3)`
-/

namespace A109127.P13828514587879819459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274093 (n + 1) + 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n : ℚ) / 3⌋

end

end A109127.P13828514587879819459

namespace A109127

/-- `floor(Δ[A274093(n+1)+2+n]/3)` -/
def P13828514587879819459.Spec : Prop :=
  ∀ n, P13828514587879819459.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P1845393359820319459

`floor(Δ[A221216(A056023(n+1))]/3)`
-/

namespace A109127.P1845393359820319459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221216 (A056023 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n : ℚ) / 3⌋

end

end A109127.P1845393359820319459

namespace A109127

/-- `floor(Δ[A221216(A056023(n+1))]/3)` -/
def P1845393359820319459.Spec : Prop :=
  ∀ n, P1845393359820319459.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P12316206135097889886

`Δ[A201208(n+1)]*A181019(n+1)`
-/

namespace A109127.P12316206135097889886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201208 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A181019 (n + 1)

end

end A109127.P12316206135097889886

namespace A109127

/-- `Δ[A201208(n+1)]*A181019(n+1)` -/
def P12316206135097889886.Spec : Prop :=
  ∀ n, P12316206135097889886.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P2015997100985289522

`Δ[A201208(n+1)]*A000196(n+2)`
-/

namespace A109127.P2015997100985289522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201208 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000196 (n + 2)

end

end A109127.P2015997100985289522

namespace A109127

/-- `Δ[A201208(n+1)]*A000196(n+2)` -/
def P2015997100985289522.Spec : Prop :=
  ∀ n, P2015997100985289522.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P17142748684688345612

`Δ[A003056(n)%2]*A000196(n+2)`
-/

namespace A109127.P17142748684688345612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003056 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000196 (n + 2)

end

end A109127.P17142748684688345612

namespace A109127

/-- `Δ[A003056(n)%2]*A000196(n+2)` -/
def P17142748684688345612.Spec : Prop :=
  ∀ n, P17142748684688345612.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P14221159339305842851

`A000196(n+2)*A213369(A130123(n))`
-/

namespace A109127.P14221159339305842851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (n + 2) * A213369 (A130123 n).toNat

end

end A109127.P14221159339305842851

namespace A109127

/-- `A000196(n+2)*A213369(A130123(n))` -/
def P14221159339305842851.Spec : Prop :=
  ∀ n, P14221159339305842851.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P410820890876331648

`Δ[A000212(A002024(n+1))]*A065109(n)`
-/

namespace A109127.P410820890876331648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 (A002024 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A065109 n

end

end A109127.P410820890876331648

namespace A109127

/-- `Δ[A000212(A002024(n+1))]*A065109(n)` -/
def P410820890876331648.Spec : Prop :=
  ∀ n, P410820890876331648.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P1214668185807986296

`Δ[A000212(A002024(n+1))]*A066667(n)`
-/

namespace A109127.P1214668185807986296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 (A002024 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A066667 n

end

end A109127.P1214668185807986296

namespace A109127

/-- `Δ[A000212(A002024(n+1))]*A066667(n)` -/
def P1214668185807986296.Spec : Prop :=
  ∀ n, P1214668185807986296.a n = A109127 (n + 1)

end A109127

/-! ## A109127.P13242968244082866381

`A001478(A000196(n+2))*A197870(n+1)`
-/

namespace A109127.P13242968244082866381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (A000196 (n + 2)).toNat * A197870 (n + 1)

end

end A109127.P13242968244082866381

namespace A109127

/-- `A001478(A000196(n+2))*A197870(n+1)` -/
def P13242968244082866381.Spec : Prop :=
  ∀ n, P13242968244082866381.a n = A109127 (n + 1)

end A109127

/-!
# A109128: Triangle read by rows: T(n,k) = T(n-1,k-1) + T(n-1,k) + 1 for 0<k<n, T(n,0) = T(n,n) = 1.

The programs for A109128, the canonical program `A109128.P7867596798531783597` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109128 has offset 0).

The definition of A109128 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109128.P7867596798531783597

`2*C(row(n), col(n))-1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109128

/-- `2*C(row(n), col(n))-1` -/
def P7867596798531783597.Spec : Prop :=
  ∀ n, P7867596798531783597.a n = A109128 n

theorem P7867596798531783597.correct : P7867596798531783597.Spec := by
  intro n
  simp only [A109128]

end A109128

/-! ## A109128.P16916126556452113965

`A014473(C(row(n)+1, 2)+col(n))+A007318(C(row(n)+1, 2)+col(n))`
-/

namespace A109128.P16916126556452113965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014473 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) + A007318 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n)

end

end A109128.P16916126556452113965

namespace A109128

/-- `A014473(C(row(n)+1, 2)+col(n))+A007318(C(row(n)+1, 2)+col(n))` -/
def P16916126556452113965.Spec : Prop :=
  ∀ n, P16916126556452113965.a n = A109128 n

end A109128

/-! ## A109128.P5765485915083874450

`or(1, T(n-1,k)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A109128.P5765485915083874450
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A109128.P5765485915083874450

namespace A109128

/-- `or(1, T(n-1,k)+T(n-1,k-1))` -/
def P5765485915083874450.Spec : Prop :=
  ∀ n, (P5765485915083874450.a n : ℤ) = A109128 n

end A109128

/-! ## A109128.P16409477972962963486

`or(1, T(n-1,k)-floor(-T(n-1,k-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A109128.P16409477972962963486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 (SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n))

end

end A109128.P16409477972962963486

namespace A109128

/-- `or(1, T(n-1,k)-floor(-T(n-1,k-1)))` -/
def P16409477972962963486.Spec : Prop :=
  ∀ n, P16409477972962963486.a n = A109128 n

end A109128

/-! ## A109128.P6317226773038730446

`T(n-1,k)+T(n-1,k-1)+T(n-2,k-1)%2` with `a(0)=1`
-/

namespace A109128.P6317226773038730446
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2Left a n % 2

end

end A109128.P6317226773038730446

namespace A109128

/-- `T(n-1,k)+T(n-1,k-1)+T(n-2,k-1)%2` -/
def P6317226773038730446.Spec : Prop :=
  ∀ n, (P6317226773038730446.a n : ℤ) = A109128 n

end A109128

/-! ## A109128.P1754874725604149515

`and(T(n-1,k)+T(n-1,k-1), -2)+1` with `a(0)=1`
-/

namespace A109128.P1754874725604149515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) (-2) + 1

end

end A109128.P1754874725604149515

namespace A109128

/-- `and(T(n-1,k)+T(n-1,k-1), -2)+1` -/
def P1754874725604149515.Spec : Prop :=
  ∀ n, P1754874725604149515.a n = A109128 n

end A109128

/-! ## A109128.P6000631376401866042

`abs(Δ[T(n-1,k)-T(n-1,k-1)])-1` with `a(0)=-2, a(1)=0`
-/

namespace A109128.P6000631376401866042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| - 1

end

end A109128.P6000631376401866042

namespace A109128

/-- `abs(Δ[T(n-1,k)-T(n-1,k-1)])-1` -/
def P6000631376401866042.Spec : Prop :=
  ∀ n, P6000631376401866042.a n = A109128 n

end A109128

/-! ## A109128.P15904259075449706851

`row(2*C(row(n), col(n))²)`
-/

namespace A109128.P15904259075449706851
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (2 * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) ^ 2)

end

end A109128.P15904259075449706851

namespace A109128

/-- `row(2*C(row(n), col(n))²)` -/
def P15904259075449706851.Spec : Prop :=
  ∀ n, (P15904259075449706851.a n : ℤ) = A109128 n

end A109128

/-! ## A109128.P9891564052610688645

`or(1, 2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k)))` with `a(0)=1`
-/

namespace A109128.P9891564052610688645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 1 (2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n))

end

end A109128.P9891564052610688645

namespace A109128

/-- `or(1, 2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k)))` -/
def P9891564052610688645.Spec : Prop :=
  ∀ n, P9891564052610688645.a n = A109128 n

end A109128

/-! ## A109128.P5361295804516733260

`T(n-1,k)+T(n-1,k-1)+1-(T(n-1,k-1)+T(n-1,k))%2` with `a(0)=1`
-/

namespace A109128.P5361295804516733260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + 1 - Int.tmod (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) 2

end

end A109128.P5361295804516733260

namespace A109128

/-- `T(n-1,k)+T(n-1,k-1)+1-(T(n-1,k-1)+T(n-1,k))%2` -/
def P5361295804516733260.Spec : Prop :=
  ∀ n, P5361295804516733260.a n = A109128 n

end A109128

/-! ## A109128.P9919247478614122713

`T(col(n), T(col(n), T(n-1,k-1)))+T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A109128.P9919247478614122713
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) : ℕ) : ℤ) + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A109128.P9919247478614122713

namespace A109128

/-- `T(col(n), T(col(n), T(n-1,k-1)))+T(n-1,k-1)+T(n-1,k)` -/
def P9919247478614122713.Spec : Prop :=
  ∀ n, (P9919247478614122713.a n : ℤ) = A109128 n

end A109128

/-! ## A109128.P11896187039746255515

`A028326(n)-1`
-/

namespace A109128.P11896187039746255515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - 1

end

end A109128.P11896187039746255515

namespace A109128

/-- `A028326(n)-1` -/
def P11896187039746255515.Spec : Prop :=
  ∀ n, P11896187039746255515.a n = A109128 n

/-- Found by the tactic `unfold_references`. -/
theorem P11896187039746255515.correct : P11896187039746255515.Spec := by
  intro n
  simp only [A109128, Nat.add_sub_cancel, A109128.P11896187039746255515.a, A109128.P7867596798531783597.a, A028326, A028326.P7676793339942299677.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A109128

/-! ## A109128.P5967557874389506504

`or(1, A132731(n))`
-/

namespace A109128.P5967557874389506504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A132731 n)

end

end A109128.P5967557874389506504

namespace A109128

/-- `or(1, A132731(n))` -/
def P5967557874389506504.Spec : Prop :=
  ∀ n, P5967557874389506504.a n = A109128 n

end A109128

/-! ## A109128.P13318304315999541435

`floor(sqrt(A141596(n)))`
-/

namespace A109128.P13318304315999541435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A141596 n)

end

end A109128.P13318304315999541435

namespace A109128

/-- `floor(sqrt(A141596(n)))` -/
def P13318304315999541435.Spec : Prop :=
  ∀ n, P13318304315999541435.a n = A109128 n

end A109128

/-! ## A109128.P16257635490273691498

`ceil(A131061(n)/2)`
-/

namespace A109128.P16257635490273691498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A131061 n : ℚ) / 2⌉

end

end A109128.P16257635490273691498

namespace A109128

/-- `ceil(A131061(n)/2)` -/
def P16257635490273691498.Spec : Prop :=
  ∀ n, P16257635490273691498.a n = A109128 n

end A109128

/-! ## A109128.P10760825457247210348

`ceil(A131065(n)/3)`
-/

namespace A109128.P10760825457247210348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A131065 n : ℚ) / 3⌉

end

end A109128.P10760825457247210348

namespace A109128

/-- `ceil(A131065(n)/3)` -/
def P10760825457247210348.Spec : Prop :=
  ∀ n, P10760825457247210348.a n = A109128 n

end A109128

/-! ## A109128.P14000424734913575303

`2*A014473(n)+1`
-/

namespace A109128.P14000424734913575303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014473 n + 1

end

end A109128.P14000424734913575303

namespace A109128

/-- `2*A014473(n)+1` -/
def P14000424734913575303.Spec : Prop :=
  ∀ n, P14000424734913575303.a n = A109128 n

end A109128

/-! ## A109128.P11831197140942236435

`2*A007318(n)-1`
-/

namespace A109128.P11831197140942236435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007318 n - 1

end

end A109128.P11831197140942236435

namespace A109128

/-- `2*A007318(n)-1` -/
def P11831197140942236435.Spec : Prop :=
  ∀ n, P11831197140942236435.a n = A109128 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11831197140942236435.correct : P11831197140942236435.Spec := by
  sequence_tactic Tactics.offset_window_closers [A109128] [A109128.P11831197140942236435.a, A109128.P7867596798531783597.a] []

end A109128

/-! ## A109128.P9677079009310888877

`(A168625(n)+3)/4`
-/

namespace A109128.P9677079009310888877
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168625 n + 3 : ℚ) / 4

end

end A109128.P9677079009310888877

namespace A109128

/-- `(A168625(n)+3)/4` -/
def P9677079009310888877.Spec : Prop :=
  ∀ n, P9677079009310888877.a n = (A109128 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9677079009310888877.correct : P9677079009310888877.Spec := by
  intro n
  simp only [A109128, Nat.add_sub_cancel, A109128.P9677079009310888877.a, A109128.P7867596798531783597.a, A168625, A168625.P17215245163449372926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A109128

/-! ## A109128.P16306605988750596873

`lcm(2, A124927(n))-1`
-/

namespace A109128.P16306605988750596873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A124927 n) : ℤ) - 1

end

end A109128.P16306605988750596873

namespace A109128

/-- `lcm(2, A124927(n))-1` -/
def P16306605988750596873.Spec : Prop :=
  ∀ n, P16306605988750596873.a n = A109128 n

end A109128

/-!
# A109129: Width (i.e., number of non-root vertices having degree 1) of the rooted tree with Matula-Goebel number n.

The programs for A109129, the canonical program `A109129.P5306028924478752351` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109129 has offset 1).

The definition of A109129 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109129.P5306028924478752351

`val(A324922(1+n), 2)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A109129

/-- `val(A324922(1+n), 2)` -/
def P5306028924478752351.Spec : Prop :=
  ∀ n, (P5306028924478752351.a n : ℤ) = A109129 (n + 1)

theorem P5306028924478752351.correct : P5306028924478752351.Spec := by
  intro n
  simp only [A109129, Nat.add_sub_cancel]

end A109129

/-! ## A109129.P9613187484581504425

`A196050(n+1)-A366388(n+1)`
-/

namespace A109129.P9613187484581504425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (n + 1) - A366388 (n + 1)

end

end A109129.P9613187484581504425

namespace A109129

/-- `A196050(n+1)-A366388(n+1)` -/
def P9613187484581504425.Spec : Prop :=
  ∀ n, P9613187484581504425.a n = A109129 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9613187484581504425.correct : P9613187484581504425.Spec := by
  intro n
  simp only [A109129, Nat.add_sub_cancel, A109129.P9613187484581504425.a, A109129.P5306028924478752351.a, A196050, A196050.P11943135614677890186.a, A324922, A324922.P11869538492641672189.f1, A324922.P11869538492641672189.a, A366388, A366388.P18222890006446978556.a, A003977, A003977.P11857829048812260673.f1, A003977.P11857829048812260673.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A366385, A366385.P9857088472437292857.a, A003963, A003963.P6853423646423809573.a, A052126, A052126.P1944428405920482243.a, A061395, A061395.P8431317036300486107.a, A006530, A006530.P7497384957521200611.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A156552, A156552.P8999755264744801691.a, A243499, A243499.P13821279400790425584.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A109129

/-! ## A109129.P11088708480699628031

`(A061775(n+1)-A342507(n+1))%(n+1)`
-/

namespace A109129.P11088708480699628031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A061775 (n + 1) - A342507 (n + 1)) (n + 1 : ℤ)

end

end A109129.P11088708480699628031

namespace A109129

/-- `(A061775(n+1)-A342507(n+1))%(n+1)` -/
def P11088708480699628031.Spec : Prop :=
  ∀ n, P11088708480699628031.a n = A109129 (n + 1)

end A109129

/-! ## A109129.P11357696457091661747

`A061775(n+1)-A061775(A198328(n+1))`
-/

namespace A109129.P11357696457091661747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - A061775 (A198328 (n + 1)).toNat

end

end A109129.P11357696457091661747

namespace A109129

/-- `A061775(n+1)-A061775(A198328(n+1))` -/
def P11357696457091661747.Spec : Prop :=
  ∀ n, P11357696457091661747.a n = A109129 (n + 1)

end A109129

/-! ## A109129.P16819331188920905979

`A196048(n+1)-A196048(A003963(n+1))`
-/

namespace A109129.P16819331188920905979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196048 (n + 1) - A196048 (A003963 (n + 1)).toNat

end

end A109129.P16819331188920905979

namespace A109129

/-- `A196048(n+1)-A196048(A003963(n+1))` -/
def P16819331188920905979.Spec : Prop :=
  ∀ n, P16819331188920905979.a n = A109129 (n + 1)

end A109129

/-! ## A109129.P15676811349299097510

`A061775(n+1)-A342507(2*(n+1))`
-/

namespace A109129.P15676811349299097510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061775 (n + 1) - A342507 (2 * (n + 1))

end

end A109129.P15676811349299097510

namespace A109129

/-- `A061775(n+1)-A342507(2*(n+1))` -/
def P15676811349299097510.Spec : Prop :=
  ∀ n, P15676811349299097510.a n = A109129 (n + 1)

end A109129

/-! ## A109129.P1518829703295648616

`A196050(n+1)+1-A342507(2*(n+1))`
-/

namespace A109129.P1518829703295648616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196050 (n + 1) + 1 - A342507 (2 * (n + 1))

end

end A109129.P1518829703295648616

namespace A109129

/-- `A196050(n+1)+1-A342507(2*(n+1))` -/
def P1518829703295648616.Spec : Prop :=
  ∀ n, P1518829703295648616.a n = A109129 (n + 1)

end A109129

/-! ## A109129.P8640888573133305335

`A358729(2*(n+1))-A358729(A198328(2*(n+1)))`
-/

namespace A109129.P8640888573133305335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358729 (2 * (n + 1)) - A358729 (A198328 (2 * (n + 1))).toNat

end

end A109129.P8640888573133305335

namespace A109129

/-- `A358729(2*(n+1))-A358729(A198328(2*(n+1)))` -/
def P8640888573133305335.Spec : Prop :=
  ∀ n, P8640888573133305335.a n = A109129 (n + 1)

end A109129

/-! ## A109129.P5073028556071519277

`A196067(n+1)-A010051(n+1)`
-/

namespace A109129.P5073028556071519277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196067 (n + 1) - A010051 (n + 1)

end

end A109129.P5073028556071519277

namespace A109129

/-- `A196067(n+1)-A010051(n+1)` -/
def P5073028556071519277.Spec : Prop :=
  ∀ n, P5073028556071519277.a n = A109129 (n + 1)

end A109129

/-! ## A109129.P9792422156182886478

`A051903(A324922(n+1))`
-/

namespace A109129.P9792422156182886478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (A324922 (n + 1)).toNat

end

end A109129.P9792422156182886478

namespace A109129

/-- `A051903(A324922(n+1))` -/
def P9792422156182886478.Spec : Prop :=
  ∀ n, P9792422156182886478.a n = A109129 (n + 1)

end A109129

/-!
# A109130: Magic constant of smallest order-n perfect magic cube.

The programs for A109130, the canonical program `A109130.P43015991325296352` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109130 has offset 1).

The definition of A109130 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109130.P43015991325296352

`A027441((1+n)*A185114(n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109130

/-- `A027441((1+n)*A185114(n))` -/
def P43015991325296352.Spec : Prop :=
  ∀ n, P43015991325296352.a n = A109130 (n + 1)

theorem P43015991325296352.correct : P43015991325296352.Spec := by
  intro n
  simp only [A109130, Nat.add_sub_cancel]

end A109130

/-! ## A109130.P8837929599166233671

`and(-A185114(n), A027441(n+1))`
-/

namespace A109130.P8837929599166233671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A185114 n) (A027441 (n + 1))

end

end A109130.P8837929599166233671

namespace A109130

/-- `and(-A185114(n), A027441(n+1))` -/
def P8837929599166233671.Spec : Prop :=
  ∀ n, P8837929599166233671.a n = A109130 (n + 1)

end A109130

/-! ## A109130.P16314846016096912289

`∑[A212133(1+n)]*A185114(n)`
-/

namespace A109130.P16314846016096912289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212133 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A185114 n

end

end A109130.P16314846016096912289

namespace A109130

/-- `∑[A212133(1+n)]*A185114(n)` -/
def P16314846016096912289.Spec : Prop :=
  ∀ n, P16314846016096912289.a n = A109130 (n + 1)

end A109130

/-! ## A109130.P10227596126292541502

`A027441(n+1)%A027441(A000040(n+1)-n)`
-/

namespace A109130.P10227596126292541502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A027441 (n + 1)) (A027441 (A000040 (n + 1) - (n : ℤ)).toNat)

end

end A109130.P10227596126292541502

namespace A109130

/-- `A027441(n+1)%A027441(A000040(n+1)-n)` -/
def P10227596126292541502.Spec : Prop :=
  ∀ n, P10227596126292541502.a n = A109130 (n + 1)

end A109130

/-!
# A109133: Numbers k such that (sum of digits)*(number of digits) + 1 is prime.

The programs for A109133, the canonical program `A109133.P7922993941714005852` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109133 has offset 1).

The definition of A109133 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4048 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109133.P7922993941714005852

`eq[1, A001222(A307629(n)+A007953(n)+1)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A109133

/-- `eq[1, A001222(A307629(n)+A007953(n)+1)]` -/
def P7922993941714005852.Spec : Prop :=
  ∀ n, (P7922993941714005852.a n : ℤ) = A109133 (n + 1)

theorem P7922993941714005852.correct : P7922993941714005852.Spec := by
  intro n
  simp only [A109133, Nat.add_sub_cancel]

end A109133

/-! ## A109133.P15746686113289046384

`eq[2, A000005(A307629(n)+A007953(n)+1)]`
-/

namespace A109133.P15746686113289046384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A307629 n + A007953 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109133.P15746686113289046384

namespace A109133

/-- `eq[2, A000005(A307629(n)+A007953(n)+1)]` -/
def P15746686113289046384.Spec : Prop :=
  ∀ n, (P15746686113289046384.a n : ℤ) = A109133 (n + 1)

end A109133

/-! ## A109133.P11692495944724530441

`eq[1, A001222(A007953(n)*A055642(n)+1)]`
-/

namespace A109133.P11692495944724530441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A007953 n * A055642 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109133.P11692495944724530441

namespace A109133

/-- `eq[1, A001222(A007953(n)*A055642(n)+1)]` -/
def P11692495944724530441.Spec : Prop :=
  ∀ n, (P11692495944724530441.a n : ℤ) = A109133 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11692495944724530441.correct : P11692495944724530441.Spec := by
  intro n
  simp only [A109133, Nat.add_sub_cancel, A109133.P11692495944724530441.f1, A109133.P11692495944724530441.f2, A109133.P11692495944724530441.a, A109133.P7922993941714005852.f1, A109133.P7922993941714005852.f2, A109133.P7922993941714005852.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A055642, A055642.P2478179801723442865.a, A307629, A307629.P2074332402500536225.a, A196563, A196563.P12192156625480906411.a, A196564, A196564.P8945567313368503187.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109133

/-! ## A109133.P7104916183974667247

`eq[2, A000005(A007953(n)*A055642(n)+1)]`
-/

namespace A109133.P7104916183974667247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A007953 n * A055642 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109133.P7104916183974667247

namespace A109133

/-- `eq[2, A000005(A007953(n)*A055642(n)+1)]` -/
def P7104916183974667247.Spec : Prop :=
  ∀ n, (P7104916183974667247.a n : ℤ) = A109133 (n + 1)

end A109133

/-! ## A109133.P14818348579318932828

`eq[1, A001222(A307629(10*n)+1)]`
-/

namespace A109133.P14818348579318932828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A307629 (10 * n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109133.P14818348579318932828

namespace A109133

/-- `eq[1, A001222(A307629(10*n)+1)]` -/
def P14818348579318932828.Spec : Prop :=
  ∀ n, (P14818348579318932828.a n : ℤ) = A109133 (n + 1)

end A109133

/-! ## A109133.P14472435708161067841

`eq[2, A000005(A307629(10*n)+1)]`
-/

namespace A109133.P14472435708161067841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A307629 (10 * n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109133.P14472435708161067841

namespace A109133

/-- `eq[2, A000005(A307629(10*n)+1)]` -/
def P14472435708161067841.Spec : Prop :=
  ∀ n, (P14472435708161067841.a n : ℤ) = A109133 (n + 1)

end A109133

/-!
# A109135: Least number whose n-th power is exclusionary (or 0 if no such n exists). An exclusionary n-th power m^n is one made up of digits not appearing in m, which itself consists of distinct digits.

The programs for A109135, there is no canonical definition to state claims against.
-/

/-! ## A109135.P15122847653288429991

`A001221(A080755(A205318(n+1)))*A098725(n)`
-/

namespace A109135.P15122847653288429991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A080755 (A205318 (n + 1)).toNat).toNat * A098725 n

end

end A109135.P15122847653288429991

/-! ## A109135.P4085228408194026723

`A227835(or(3*round(2*n/5)+n, A049479(n+2)))`
-/

namespace A109135.P4085228408194026723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227835 (Int.lor (3 * SequenceMachineLib.roundAway (2 * ((n : ℚ) / 5)) + (n : ℤ)) (A049479 (n + 2))).toNat

end

end A109135.P4085228408194026723

/-! ## A109135.P4920888555867323588

`∑{e}[3-(C(lcm(4, n+1), and(3, n))+1)², #]`
-/

namespace A109135.P4920888555867323588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((Nat.choose (Nat.lcm 4 (n + 1)) (Nat.land 3 n) + 1) ^ 2 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A109135.P4920888555867323588

/-!
# A109136: Even numbers that are not congruent to 1 mod 3 nor are squares nor are the sum of a prime and a square of a prime.

The programs for A109136, there is no canonical definition to state claims against.
-/

/-! ## A109136.P10087745587412884863

`filter[A306394(n+2), A049240(#)]`
-/

namespace A109136.P10087745587412884863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306394 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A049240 (f1 j).toNat = 1) n)

end

end A109136.P10087745587412884863

/-! ## A109136.P9402969126726494215

`filter[A306394(n+2), A380458(#)]`
-/

namespace A109136.P9402969126726494215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306394 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A380458 (f1 j).toNat = 1) n)

end

end A109136.P9402969126726494215

/-! ## A109136.P17789032927642561826

`filter[A306394(n+2), A263804(#)]`
-/

namespace A109136.P17789032927642561826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306394 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A263804 (f1 j).toNat = 1) n)

end

end A109136.P17789032927642561826

/-! ## A109136.P18033617141533128487

`filter[A306394(n+2), A267594(#)]`
-/

namespace A109136.P18033617141533128487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306394 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267594 (f1 j).toNat = 1) n)

end

end A109136.P18033617141533128487

/-! ## A109136.P3361458360512131609

`filter[A306394(n+2), A267635(#)]`
-/

namespace A109136.P3361458360512131609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306394 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267635 (f1 j).toNat = 1) n)

end

end A109136.P3361458360512131609

/-!
# A109137: Numbers k such that k * (10^k - 1) + 1 is prime.

The programs for A109137, there is no canonical definition to state claims against.
-/

/-! ## A109137.P15915101299987571075

`2*A026400(A001160(n+1))`
-/

namespace A109137.P15915101299987571075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A026400 (A001160 (n + 1)).toNat

end

end A109137.P15915101299987571075

/-!
# A109138: Numbers n such that 2^n + 2 is an admirable number (A111592).

The programs for A109138, there is no canonical definition to state claims against.
-/

/-! ## A109138.P10556739326440013517

`A000978(2+n)+1`
-/

namespace A109138.P10556739326440013517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000978 (2 + n) + 1

end

end A109138.P10556739326440013517

/-! ## A109138.P12194035585816117431

`A107036(3+n)+1`
-/

namespace A109138.P12194035585816117431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107036 (3 + n) + 1

end

end A109138.P12194035585816117431

/-! ## A109138.P18229666350316793894

`A127965(2+n)+2`
-/

namespace A109138.P18229666350316793894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127965 (2 + n) + 2

end

end A109138.P18229666350316793894

/-! ## A109138.P2806349350215448925

`2*A127963(n+2)`
-/

namespace A109138.P2806349350215448925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A127963 (n + 2)

end

end A109138.P2806349350215448925

/-! ## A109138.P8354420813307990977

`Δ[A172296(n+1)]+1`
-/

namespace A109138.P8354420813307990977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A109138.P8354420813307990977

/-!
# A109139: Numerators associated with the continued fraction of the differences of consecutive prime numbers.

The programs for A109139, there is no canonical definition to state claims against.
-/

/-! ## A109139.P10481725265582397400

`a(n-2)+a(n-1)*A001223(n)` with `a(0)=1, a(1)=2`
-/

namespace A109139.P10481725265582397400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) * A001223 n

end

end A109139.P10481725265582397400

/-! ## A109139.P1345756949229414240

`a(n-2)+a(n-1)*A075526(n)` with `a(0)=1, a(1)=2`
-/

namespace A109139.P1345756949229414240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) * A075526 n

end

end A109139.P1345756949229414240

/-! ## A109139.P9688576943160152922

`a(n-2)+a(n-1)*A054541(n+1)` with `a(0)=1, a(1)=2`
-/

namespace A109139.P9688576943160152922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) * A054541 (n + 1)

end

end A109139.P9688576943160152922

/-! ## A109139.P924363639599117946

`a(n-2)+a(n-1)*A125266(n+1)` with `a(0)=1, a(1)=2`
-/

namespace A109139.P924363639599117946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) * A125266 (n + 1)

end

end A109139.P924363639599117946

/-! ## A109139.P6342377491531563297

`A028310(a(n-2)+2*gcd(2, n)*a(n-1))` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A109139.P6342377491531563297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  A028310 (a (n - 2) + 2 * ((Nat.gcd 2 n : ℤ) * a (n - 1))).toNat

end

end A109139.P6342377491531563297

/-!
# A109140: Denominators associated with A109139.

The programs for A109140, there is no canonical definition to state claims against.
-/

/-! ## A109140.P6706337501653285877

`a(n-2)+a(n-1)*A001223(n)` with `a(0)=1, a(1)=1`
-/

namespace A109140.P6706337501653285877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A001223 n

end

end A109140.P6706337501653285877

/-! ## A109140.P9453306710949787394

`a(n-2)+a(n-1)*A075526(n)` with `a(0)=1, a(1)=1`
-/

namespace A109140.P9453306710949787394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A075526 n

end

end A109140.P9453306710949787394

/-! ## A109140.P13361124120236217686

`a(n-2)+a(n-1)*A054541(n+1)` with `a(0)=1, a(1)=1`
-/

namespace A109140.P13361124120236217686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A054541 (n + 1)

end

end A109140.P13361124120236217686

/-! ## A109140.P9028953390626614509

`a(n-2)+a(n-1)*A125266(n+1)` with `a(0)=1, a(1)=1`
-/

namespace A109140.P9028953390626614509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A125266 (n + 1)

end

end A109140.P9028953390626614509

/-!
# A109142: G.f.: 18th root of Hamming weight enumerator of [18,9,8] code over GF(4) (cf. A014487).

The programs for A109142, there is no canonical definition to state claims against.
-/

/-! ## A109142.P8556721105342119857

`A109778(2*n)`
-/

namespace A109142.P8556721105342119857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109778 (2 * n)

end

end A109142.P8556721105342119857

/-! ## A109142.P11833588693797027434

`A109778(A004277(n))+A000007(n)`
-/

namespace A109142.P11833588693797027434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109778 (A004277 n).toNat + A000007 n

end

end A109142.P11833588693797027434

/-!
# A109144: G.f.: cube root of theta series of E*_6 lattice (cf. A005129).

The programs for A109144, there is no canonical definition to state claims against.
-/

/-! ## A109144.P6753332928047457095

`(Δ[A324884(A109827(6*n+1))²]-n)*(1-n)^3`
-/

namespace A109144.P6753332928047457095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324884 (A109827 (6 * n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - (n : ℤ)) * (1 - (n : ℤ)) ^ 3

end

end A109144.P6753332928047457095

/-!
# A109145: G.f.: 32nd root of theta series of Quebbemann's 32-dimensional lattice (cf. A002272).

The programs for A109145, there is no canonical definition to state claims against.
-/

/-! ## A109145.P6541498587497143546

`A002272(n)/A071044(A002280(n))`
-/

namespace A109145.P6541498587497143546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002272 n : ℚ) / (A071044 (A002280 n).toNat : ℚ)

end

end A109145.P6541498587497143546

/-!
# A109147: G.f.: 8th root of theta series of lattice in A004673.

The programs for A109147, there is no canonical definition to state claims against.
-/

/-! ## A109147.P6201480172640149863

`A004673(n)/A010076(A004981(n))`
-/

namespace A109147.P6201480172640149863
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004673 n : ℚ) / (A010076 (A004981 n).toNat : ℚ)

end

end A109147.P6201480172640149863

/-! ## A109147.P2055151799725625629

`A004673(n)/A000005(A004677(2*n+3))`
-/

namespace A109147.P2055151799725625629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004673 n : ℚ) / (A000005 (A004677 (2 * n + 3)).toNat : ℚ)

end

end A109147.P2055151799725625629

/-!
# A109148: G.f.: 48th root of theta series of lattice in A004672.

The programs for A109148, there is no canonical definition to state claims against.
-/

/-! ## A109148.P2653976750835815205

`A004672(n)/A319719(A355367(n+6))`
-/

namespace A109148.P2653976750835815205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004672 n : ℚ) / (A319719 (A355367 (n + 6)).toNat : ℚ)

end

end A109148.P2653976750835815205

/-!
# A109149: G.f.: square root of weight enumerator of Kerdock code of length 64 (cf. A028238).

The programs for A109149, there is no canonical definition to state claims against.
-/

/-! ## A109149.P6462789140855163201

`A028238(n)/A020639(A007070(n))`
-/

namespace A109149.P6462789140855163201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028238 n : ℚ) / (A020639 (A007070 n).toNat : ℚ)

end

end A109149.P6462789140855163201

/-! ## A109149.P12618771045035196668

`A028238(n)/A020639(A028270(n))`
-/

namespace A109149.P12618771045035196668
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028238 n : ℚ) / (A020639 (A028270 n).toNat : ℚ)

end

end A109149.P12618771045035196668

/-! ## A109149.P2679501750816753324

`A028238(n)/A020639(A126368(n))`
-/

namespace A109149.P2679501750816753324
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028238 n : ℚ) / (A020639 (A126368 n).toNat : ℚ)

end

end A109149.P2679501750816753324

/-! ## A109149.P12872672364159168179

`A028238(n)/A020639(A225826(n))`
-/

namespace A109149.P12872672364159168179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028238 n : ℚ) / (A020639 (A225826 n).toNat : ℚ)

end

end A109149.P12872672364159168179

/-! ## A109149.P3035427622937588590

`A028238(n)/A020639(A038234(3*n))`
-/

namespace A109149.P3035427622937588590
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028238 n : ℚ) / (A020639 (A038234 (3 * n)).toNat : ℚ)

end

end A109149.P3035427622937588590

/-!
# A109150: Numbers k such that the continued fraction sequence of sqrt(k) is not multiplicative.

The programs for A109150, there is no canonical definition to state claims against.
-/

/-! ## A109150.P15347016699909524291

`comp[A109054(n+1)]`
-/

namespace A109150.P15347016699909524291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109150.P15347016699909524291

/-! ## A109150.P7663031380289261956

`comp[∪[A108575(n+1), n²]]`
-/

namespace A109150.P7663031380289261956
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108575 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A109150.P7663031380289261956

/-! ## A109150.P14163638499959267144

`comp[record[A109054(A028920(n))]]`
-/

namespace A109150.P14163638499959267144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109150.P14163638499959267144

/-! ## A109150.P18241129299808253225

`comp[record[A109054(A102885(n))]]`
-/

namespace A109150.P18241129299808253225
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (A102885 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109150.P18241129299808253225

/-! ## A109150.P13913178778649624690

`comp[record[A109054(A133310(n))]]`
-/

namespace A109150.P13913178778649624690
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (A133310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109150.P13913178778649624690

/-! ## A109150.P12164760082969184999

`comp[record[A109054(A134478(n))]]`
-/

namespace A109150.P12164760082969184999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (A134478 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109150.P12164760082969184999

/-! ## A109150.P7167055701152823244

`comp[record[A109054(A141256(n))]]`
-/

namespace A109150.P7167055701152823244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (A141256 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109150.P7167055701152823244

/-! ## A109150.P15656849592398412222

`comp[record[A109054(A291769(n))]]`
-/

namespace A109150.P15656849592398412222
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109054 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A109150.P15656849592398412222

/-! ## A109150.P2621695683652564882

`eq[char[A108575(n+1)], A000122(n)]`
-/

namespace A109150.P2621695683652564882
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108575 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A109150.P2621695683652564882

/-! ## A109150.P3738198485668355448

`eq[char[A108575(n+1)], A010052(n)]`
-/

namespace A109150.P3738198485668355448
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108575 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A109150.P3738198485668355448

/-!
# A109151: G.f.: square root of weight enumerator of Kerdock code of length 256 (cf. A028240).

The programs for A109151, there is no canonical definition to state claims against.
-/

/-! ## A109151.P1365011729528245719

`A028240(n)/(2-A210709(n))`
-/

namespace A109151.P1365011729528245719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028240 n : ℚ) / (2 - A210709 n : ℚ)

end

end A109151.P1365011729528245719

/-! ## A109151.P4312195260506797738

`A028240(n)/A000032(A210709(n))`
-/

namespace A109151.P4312195260506797738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028240 n : ℚ) / (A000032 (A210709 n).toNat : ℚ)

end

end A109151.P4312195260506797738

/-! ## A109151.P14003476129833867887

`A028240(n)/A276327(A183253(n+1))`
-/

namespace A109151.P14003476129833867887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028240 n : ℚ) / (A276327 (A183253 (n + 1)).toNat : ℚ)

end

end A109151.P14003476129833867887

/-! ## A109151.P7156865315086457307

`A028240(n)/gcd(A040000(n), A210709(n))`
-/

namespace A109151.P7156865315086457307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028240 n : ℚ) / (Int.gcd (A040000 n) (A210709 n) : ℚ)

end

end A109151.P7156865315086457307

/-! ## A109151.P6666624024543857606

`A028240(n)/A006530(A011782(n))`
-/

namespace A109151.P6666624024543857606
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028240 n : ℚ) / (A006530 (A011782 n).toNat : ℚ)

end

end A109151.P6666624024543857606

/-!
# A109152: Triangle T, read by rows, that satisfies: T(n,k) = [T^2](n-1,k) for n>k+1>=1, with T(n,n) = 1 and T(n+1,n) = n+1 for n>=0, where T^2 is the matrix square of T.

The programs for A109152, there is no canonical definition to state claims against.
-/

/-! ## A109152.P16390378710856838657

`A130514(A130469(n+1))%30`
-/

namespace A109152.P16390378710856838657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130514 (A130469 (n + 1)).toNat) 30

end

end A109152.P16390378710856838657

/-!
# A109153: Column 0 of triangle A109152.

The programs for A109153, there is no canonical definition to state claims against.
-/

/-! ## A109153.P2434517029809649136

`A109152(∑[n])`
-/

namespace A109153.P2434517029809649136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109152 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109153.P2434517029809649136

/-!
# A109154: Column 1 of triangle A109152.

The programs for A109154, there is no canonical definition to state claims against.
-/

/-! ## A109154.P1379527066404634211

`A109152(eq[1, col(n)])`
-/

namespace A109154.P1379527066404634211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109152 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A109154.P1379527066404634211

/-! ## A109154.P7741203940457793834

`record[A109152(A014132(n+1))]`
-/

namespace A109154.P7741203940457793834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109152 (A014132 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109154.P7741203940457793834

/-! ## A109154.P11198731064890870016

`record[A109152(comp[A001263(n+1)])]`
-/

namespace A109154.P11198731064890870016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001263 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109152 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109154.P11198731064890870016

/-! ## A109154.P3483934392646507666

`record[gcd(A090181(n), A109152(n+1))]`
-/

namespace A109154.P3483934392646507666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A090181 n) (A109152 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109154.P3483934392646507666

/-!
# A109155: Column 2 of triangle A109152.

The programs for A109155, there is no canonical definition to state claims against.
-/

/-! ## A109155.P12656486124113419314

`A109152(eq[2, col(n)])`
-/

namespace A109155.P12656486124113419314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109152 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A109155.P12656486124113419314

/-! ## A109155.P577608279843313455

`record[A109152(gcd(n, A303913(n)))]`
-/

namespace A109155.P577608279843313455
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109152 (Int.gcd (n : ℤ) (A303913 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109155.P577608279843313455

/-! ## A109155.P994763157541936089

`record[A109152(n+5)%A109152(n+3)]`
-/

namespace A109155.P994763157541936089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A109152 (n + 5)) (A109152 (n + 3))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109155.P994763157541936089

/-!
# A109156: Row sums of triangle A109152.

The programs for A109156, there is no canonical definition to state claims against.
-/

/-! ## A109156.P9570527737511167437

`A157271(A001003(n))+A002104(n)`
-/

namespace A109156.P9570527737511167437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A001003 n).toNat + A002104 n

end

end A109156.P9570527737511167437

/-! ## A109156.P13738928729340218805

`A077773(A371836(n)+A077773(n))`
-/

namespace A109156.P13738928729340218805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077773 (A371836 n + A077773 n).toNat

end

end A109156.P13738928729340218805

/-! ## A109156.P6792072250637919201

`A048673(n+1)+A002264(A150732(n))`
-/

namespace A109156.P6792072250637919201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048673 (n + 1) + A002264 (A150732 n).toNat

end

end A109156.P6792072250637919201

/-!
# A109159: G.f.: 8th root of weight enumerator of Preparata code of length 64 (cf. A028239).

The programs for A109159, there is no canonical definition to state claims against.
-/

/-! ## A109159.P8075659729116964509

`A028239(n)/A046081(A046077(n+1))`
-/

namespace A109159.P8075659729116964509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028239 n : ℚ) / (A046081 (A046077 (n + 1)).toNat : ℚ)

end

end A109159.P8075659729116964509

/-!
# A109160: G.f.: 32nd root of weight enumerator of Preparata code of length 256 (cf. A028241).

The programs for A109160, there is no canonical definition to state claims against.
-/

/-! ## A109160.P8664419021327749584

`A028241(n)/A146089(A124492(n+1))`
-/

namespace A109160.P8664419021327749584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028241 n : ℚ) / (A146089 (A124492 (n + 1)).toNat : ℚ)

end

end A109160.P8664419021327749584

/-!
# A109161: Triangle read by rows: T(n, k) = n*(n+9) + k + 5, with T(0, 0) = 5 and T(1, 0) = 15.

The programs for A109161, the canonical program `A109161.P13598617589553206376` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109161 has offset 1).

The definition of A109161 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `row(n)*(row(n)+9)+col(n)+5` (program `A109161.P13598617589553206376`, by `A109161.P13598617589553206376.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109161.P13598617589553206376

`row(n)*(row(n)+9)+col(n)+5`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109161

/-- `row(n)*(row(n)+9)+col(n)+5` -/
def P13598617589553206376.Spec : Prop :=
  ∀ n, (P13598617589553206376.a n : ℤ) = A109161 (n + 1)

theorem P13598617589553206376.correct : P13598617589553206376.Spec := by
  intro n
  simp only [A109161, Nat.add_sub_cancel]

end A109161

/-! ## A109161.P2196085164522271241

`∑[A233583(T(n-1,k)+1)]-(col(n)+1)` with `a(0)=6, a(1)=10`
-/

namespace A109161.P2196085164522271241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6, 10] fun n f1 =>
  A233583 (SequenceMachineLib.triUp f1 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A109161.P2196085164522271241

namespace A109161

/-- `∑[A233583(T(n-1,k)+1)]-(col(n)+1)` -/
def P2196085164522271241.Spec : Prop :=
  ∀ n, P2196085164522271241.a n = A109161 (n + 1)

end A109161

/-! ## A109161.P8958502350347301229

`A063656(n)+A017221(A003056(n))`
-/

namespace A109161.P8958502350347301229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063656 n + A017221 (A003056 n).toNat

end

end A109161.P8958502350347301229

namespace A109161

/-- `A063656(n)+A017221(A003056(n))` -/
def P8958502350347301229.Spec : Prop :=
  ∀ n, P8958502350347301229.a n = A109161 (n + 1)

end A109161

/-! ## A109161.P15448769918506504998

`A017113(A003056(n))+A004201(n+1)`
-/

namespace A109161.P15448769918506504998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017113 (A003056 n).toNat + A004201 (n + 1)

end

end A109161.P15448769918506504998

namespace A109161

/-- `A017113(A003056(n))+A004201(n+1)` -/
def P15448769918506504998.Spec : Prop :=
  ∀ n, P15448769918506504998.a n = A109161 (n + 1)

end A109161

/-! ## A109161.P8260077850032934781

`A008574(A131507(n))+A004201(n+1)`
-/

namespace A109161.P8260077850032934781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A131507 n).toNat + A004201 (n + 1)

end

end A109161.P8260077850032934781

namespace A109161

/-- `A008574(A131507(n))+A004201(n+1)` -/
def P8260077850032934781.Spec : Prop :=
  ∀ n, P8260077850032934781.a n = A109161 (n + 1)

end A109161

/-! ## A109161.P12806692330196521723

`A189151(n+1)+A008587(A003056(n))`
-/

namespace A109161.P12806692330196521723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189151 (n + 1) + A008587 (A003056 n).toNat

end

end A109161.P12806692330196521723

namespace A109161

/-- `A189151(n+1)+A008587(A003056(n))` -/
def P12806692330196521723.Spec : Prop :=
  ∀ n, P12806692330196521723.a n = A109161 (n + 1)

end A109161

/-! ## A109161.P16498758985662904271

`A217575(n+1)+A008486(A131507(n))`
-/

namespace A109161.P16498758985662904271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217575 (n + 1) + A008486 (A131507 n).toNat

end

end A109161.P16498758985662904271

namespace A109161

/-- `A217575(n+1)+A008486(A131507(n))` -/
def P16498758985662904271.Spec : Prop :=
  ∀ n, P16498758985662904271.a n = A109161 (n + 1)

end A109161

/-! ## A109161.P14435274454015899013

`record[A188134(A000267(n))+n+1]`
-/

namespace A109161.P14435274454015899013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188134 (A000267 n).toNat + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109161.P14435274454015899013

namespace A109161

/-- `record[A188134(A000267(n))+n+1]` -/
def P14435274454015899013.Spec : Prop :=
  ∀ n, P14435274454015899013.a n = A109161 (n + 1)

end A109161

/-! ## A109161.P1627305664966339519

`A166021(n+1)+A047471(A111650(n+1))`
-/

namespace A109161.P1627305664966339519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166021 (n + 1) + A047471 (A111650 (n + 1)).toNat

end

end A109161.P1627305664966339519

namespace A109161

/-- `A166021(n+1)+A047471(A111650(n+1))` -/
def P1627305664966339519.Spec : Prop :=
  ∀ n, P1627305664966339519.a n = A109161 (n + 1)

end A109161

/-!
# A109162: a(1) = 1; for n > 1, a(n) = A019565(a(n-1)).

The programs for A109162, there is no canonical definition to state claims against.
-/

/-! ## A109162.P3186651953822347781

`A019565(a(n-1))` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A109162.P3186651953822347781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019565 (a (n - 1)).toNat

end

end A109162.P3186651953822347781

/-! ## A109162.P5487929386005958144

`A285333(2^n)`
-/

namespace A109162.P5487929386005958144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285333 (2 ^ n)

end

end A109162.P5487929386005958144

/-! ## A109162.P2199806631033599603

`A285332(floor(2^(n-1)))`
-/

namespace A109162.P2199806631033599603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285332 ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋.toNat

end

end A109162.P2199806631033599603

/-! ## A109162.P2085742646861801339

`record[A285332(A048718(n))]`
-/

namespace A109162.P2085742646861801339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285332 (A048718 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109162.P2085742646861801339

/-! ## A109162.P11933850863973850196

`record[A285333(A059268(n))]`
-/

namespace A109162.P11933850863973850196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285333 (A059268 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109162.P11933850863973850196

/-!
# A109163: a(n) = A019565(n-th prime).

The programs for A109163, there is no canonical definition to state claims against.
-/

/-! ## A109163.P194031106657819766

`A019565(p?[xor(1, n)+1])`
-/

namespace A109163.P194031106657819766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A109163.P194031106657819766

/-! ## A109163.P3830849687239054385

`sqrt(A334110(p?[xor(1, n)+1]))`
-/

namespace A109163.P3830849687239054385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A334110 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) : ℝ)

end

end A109163.P3830849687239054385

/-! ## A109163.P8171938183133911892

`A284003(A143292(n+1))`
-/

namespace A109163.P8171938183133911892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284003 (A143292 (n + 1)).toNat

end

end A109163.P8171938183133911892

/-! ## A109163.P6384272926883476474

`A302033(A338524(n+1))`
-/

namespace A109163.P6384272926883476474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302033 (A338524 (n + 1)).toNat

end

end A109163.P6384272926883476474

/-! ## A109163.P10168047413477944313

`A353955(A353719(n+1))`
-/

namespace A109163.P10168047413477944313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353955 (A353719 (n + 1)).toNat

end

end A109163.P10168047413477944313

/-!
# A109164: a(n) = 4*a(n-1) - 4*a(n-2) + a(n-3), n >= 3; a(0)=1, a(1)=6, a(2)=20.

The programs for A109164, the canonical program `A109164.P1664212255385816464` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109164 has offset 0).

The definition of A109164 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-4*a(n-2)+a(n-3)` (program `A109164.P1664212255385816464`, by `A109164.P1664212255385816464.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109164.P4848066296276670698

`ogf((1+2x)/(1-4x+4x^2-x^3))`
-/

namespace A109164.P4848066296276670698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -4, 4, -1] n

end

end A109164.P4848066296276670698

namespace A109164

/-- `ogf((1+2x)/(1-4x+4x^2-x^3))` -/
def P4848066296276670698.Spec : Prop :=
  ∀ n, P4848066296276670698.a n = A109164 n

/-- Found by the tactic `generating_function`. -/
theorem P4848066296276670698.correct : P4848066296276670698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109164, Nat.add_sub_cancel, A109164.P4848066296276670698.a, A109164.P1664212255385816464.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A109164

/-! ## A109164.P1664212255385816464

`4*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=1, a(1)=6, a(2)=20`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109164

/-- `4*a(n-1)-4*a(n-2)+a(n-3)` -/
def P1664212255385816464.Spec : Prop :=
  ∀ n, P1664212255385816464.a n = A109164 n

theorem P1664212255385816464.correct : P1664212255385816464.Spec := by
  intro n
  simp only [A109164]

end A109164

/-! ## A109164.P12045728126495533719

`A027941(n+1)+2*A027941(n)`
-/

namespace A109164.P12045728126495533719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 (n + 1) + 2 * A027941 n

end

end A109164.P12045728126495533719

namespace A109164

/-- `A027941(n+1)+2*A027941(n)` -/
def P12045728126495533719.Spec : Prop :=
  ∀ n, P12045728126495533719.a n = A109164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12045728126495533719.correct : P12045728126495533719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109164] [A109164.P12045728126495533719.a, A109164.P1664212255385816464.a] [A027941, A027941.P8226647174057246379.a, A000045, A000045.P11838749114346432762.a]

end A109164

/-! ## A109164.P10517853209085351849

`∑[ogf((1+2x)/(1-3x+x^2))]`
-/

namespace A109164.P10517853209085351849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P10517853209085351849

namespace A109164

/-- `∑[ogf((1+2x)/(1-3x+x^2))]` -/
def P10517853209085351849.Spec : Prop :=
  ∀ n, P10517853209085351849.a n = A109164 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10517853209085351849.correct : P10517853209085351849.Spec := by
  sequence_tactic Tactics.keepers_merged [A109164] [A109164.P10517853209085351849.f1, A109164.P10517853209085351849.a, A109164.P1664212255385816464.a] []

end A109164

/-! ## A109164.P2769140699612212803

`∑[ceil(ϕ²*a(n-1))]` with `a(0)=1, a(1)=5`
-/

namespace A109164.P2769140699612212803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  ⌈Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P2769140699612212803

namespace A109164

/-- `∑[ceil(ϕ²*a(n-1))]` -/
def P2769140699612212803.Spec : Prop :=
  ∀ n, P2769140699612212803.a n = A109164 n

end A109164

/-! ## A109164.P2414094812376660555

`ceil(ϕ²*a(n-1))+4` with `a(0)=1, a(1)=6`
-/

namespace A109164.P2414094812376660555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  ⌈Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌉ + 4

end

end A109164.P2414094812376660555

namespace A109164

/-- `ceil(ϕ²*a(n-1))+4` -/
def P2414094812376660555.Spec : Prop :=
  ∀ n, P2414094812376660555.a n = A109164 n

end A109164

/-! ## A109164.P5731133796624299187

`∑[ceil(a(n-1)/(2-ϕ))]` with `a(0)=1, a(1)=5`
-/

namespace A109164.P5731133796624299187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  ⌈(f1 (n - 1) : ℝ) / (2 - Real.goldenRatio)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P5731133796624299187

namespace A109164

/-- `∑[ceil(a(n-1)/(2-ϕ))]` -/
def P5731133796624299187.Spec : Prop :=
  ∀ n, P5731133796624299187.a n = A109164 n

end A109164

/-! ## A109164.P13867293892335003813

`∑[ceil(ϕ*ϕ*a(n-1))]` with `a(0)=1, a(1)=5`
-/

namespace A109164.P13867293892335003813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  ⌈Real.goldenRatio * (Real.goldenRatio * (f1 (n - 1) : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P13867293892335003813

namespace A109164

/-- `∑[ceil(ϕ*ϕ*a(n-1))]` -/
def P13867293892335003813.Spec : Prop :=
  ∀ n, P13867293892335003813.a n = A109164 n

end A109164

/-! ## A109164.P11152449601775020492

`∑[3*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=5`
-/

namespace A109164.P11152449601775020492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  3 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P11152449601775020492

namespace A109164

/-- `∑[3*a(n-1)-a(n-2)]` -/
def P11152449601775020492.Spec : Prop :=
  ∀ n, P11152449601775020492.a n = A109164 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11152449601775020492.correct : P11152449601775020492.Spec := by
  sequence_tactic Tactics.keepers_merged [A109164] [A109164.P11152449601775020492.f1, A109164.P11152449601775020492.a, A109164.P1664212255385816464.a] []

end A109164

/-! ## A109164.P8631077254942932127

`3*(a(n-1)+1)-a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A109164.P8631077254942932127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * (a (n - 1) + 1) - a (n - 2)

end

end A109164.P8631077254942932127

namespace A109164

/-- `3*(a(n-1)+1)-a(n-2)` -/
def P8631077254942932127.Spec : Prop :=
  ∀ n, P8631077254942932127.a n = A109164 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8631077254942932127.correct : P8631077254942932127.Spec := by
  sequence_tactic Tactics.keepers_merged [A109164] [A109164.P8631077254942932127.a, A109164.P1664212255385816464.a] []

end A109164

/-! ## A109164.P14885325038492435395

`3*a(n-1)-(a(n-2)-3)` with `a(0)=1, a(1)=6`
-/

namespace A109164.P14885325038492435395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * a (n - 1) - (a (n - 2) - 3)

end

end A109164.P14885325038492435395

namespace A109164

/-- `3*a(n-1)-(a(n-2)-3)` -/
def P14885325038492435395.Spec : Prop :=
  ∀ n, P14885325038492435395.a n = A109164 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14885325038492435395.correct : P14885325038492435395.Spec := by
  sequence_tactic Tactics.keepers_merged [A109164] [A109164.P14885325038492435395.a, A109164.P1664212255385816464.a] []

end A109164

/-! ## A109164.P3444642332206737779

`∑[a(n-1)+a(n-1)+a(n-1)-a(n-2)]` with `a(0)=1, a(1)=5`
-/

namespace A109164.P3444642332206737779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + (f1 (n - 1) - f1 (n - 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P3444642332206737779

namespace A109164

/-- `∑[a(n-1)+a(n-1)+a(n-1)-a(n-2)]` -/
def P3444642332206737779.Spec : Prop :=
  ∀ n, P3444642332206737779.a n = A109164 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3444642332206737779.correct : P3444642332206737779.Spec := by
  sequence_tactic Tactics.offset_window_closers [A109164] [A109164.P3444642332206737779.f1, A109164.P3444642332206737779.a, A109164.P1664212255385816464.a] []

end A109164

/-! ## A109164.P3044563088890557448

`∑[a(n-1)-(a(n-2)-a(n-1)-a(n-1))]` with `a(0)=1, a(1)=5`
-/

namespace A109164.P3044563088890557448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) - (f1 (n - 2) - f1 (n - 1) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P3044563088890557448

namespace A109164

/-- `∑[a(n-1)-(a(n-2)-a(n-1)-a(n-1))]` -/
def P3044563088890557448.Spec : Prop :=
  ∀ n, P3044563088890557448.a n = A109164 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3044563088890557448.correct : P3044563088890557448.Spec := by
  sequence_tactic Tactics.offset_window_closers [A109164] [A109164.P3044563088890557448.f1, A109164.P3044563088890557448.a, A109164.P1664212255385816464.a] []

end A109164

/-! ## A109164.P11862944659664701872

`∑[A054486(n)]`
-/

namespace A109164.P11862944659664701872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054486 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P11862944659664701872

namespace A109164

/-- `∑[A054486(n)]` -/
def P11862944659664701872.Spec : Prop :=
  ∀ n, P11862944659664701872.a n = A109164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11862944659664701872.correct : P11862944659664701872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109164] [A109164.P11862944659664701872.f1, A109164.P11862944659664701872.a, A109164.P1664212255385816464.a] [A054486, A054486.P3700426217166027429.a]

end A109164

/-! ## A109164.P1898726495759336217

`A171516(2*n)`
-/

namespace A109164.P1898726495759336217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171516 (2 * n)

end

end A109164.P1898726495759336217

namespace A109164

/-- `A171516(2*n)` -/
def P1898726495759336217.Spec : Prop :=
  ∀ n, P1898726495759336217.a n = A109164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1898726495759336217.correct : P1898726495759336217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109164] [A109164.P1898726495759336217.a, A109164.P1664212255385816464.a] [A171516, A171516.P3433251004724366765.a]

end A109164

/-! ## A109164.P3365604361513931708

`∑[A000285(2*n)]`
-/

namespace A109164.P3365604361513931708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P3365604361513931708

namespace A109164

/-- `∑[A000285(2*n)]` -/
def P3365604361513931708.Spec : Prop :=
  ∀ n, P3365604361513931708.a n = A109164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3365604361513931708.correct : P3365604361513931708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109164] [A109164.P3365604361513931708.f1, A109164.P3365604361513931708.a, A109164.P1664212255385816464.a] [A000285, A000285.P4375140302630972773.a]

end A109164

/-! ## A109164.P8607071687351072281

`∑[A295717(2*n)]`
-/

namespace A109164.P8607071687351072281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295717 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P8607071687351072281

namespace A109164

/-- `∑[A295717(2*n)]` -/
def P8607071687351072281.Spec : Prop :=
  ∀ n, P8607071687351072281.a n = A109164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8607071687351072281.correct : P8607071687351072281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109164] [A109164.P8607071687351072281.f1, A109164.P8607071687351072281.a, A109164.P1664212255385816464.a] [A295717, A295717.P13414992717580965932.a]

end A109164

/-! ## A109164.P15917777652418291763

`∑[A031506(n)]+n`
-/

namespace A109164.P15917777652418291763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031506 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A109164.P15917777652418291763

namespace A109164

/-- `∑[A031506(n)]+n` -/
def P15917777652418291763.Spec : Prop :=
  ∀ n, P15917777652418291763.a n = A109164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15917777652418291763.correct : P15917777652418291763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109164] [A109164.P15917777652418291763.f1, A109164.P15917777652418291763.a, A109164.P1664212255385816464.a] [A031506, A031506.P10158666197518081574.a]

end A109164

/-! ## A109164.P15862519439313516679

`∑[A104449(Δ[n²])]`
-/

namespace A109164.P15862519439313516679
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104449 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109164.P15862519439313516679

namespace A109164

/-- `∑[A104449(Δ[n²])]` -/
def P15862519439313516679.Spec : Prop :=
  ∀ n, P15862519439313516679.a n = A109164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15862519439313516679.correct : P15862519439313516679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109164] [A109164.P15862519439313516679.f2, A109164.P15862519439313516679.f1, A109164.P15862519439313516679.a, A109164.P1664212255385816464.a] [A104449, A104449.P3916126840219185072.a]

end A109164

/-! ## A109164.P1948026673085116647

`A022308(Δ[n²])-2`
-/

namespace A109164.P1948026673085116647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022308 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 2

end

end A109164.P1948026673085116647

namespace A109164

/-- `A022308(Δ[n²])-2` -/
def P1948026673085116647.Spec : Prop :=
  ∀ n, P1948026673085116647.a n = A109164 n

end A109164

/-!
# A109165: a(n) = 5*a(n-2) - 2*a(n-4), n >= 4.

The programs for A109165, the canonical program `A109165.P2396744782670325972` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109165 has offset 0).

The definition of A109165 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-2)-2*a(n-4)` (program `A109165.P2396744782670325972`, by `A109165.P2396744782670325972.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A109165.P8754144706400420046

`ogf((1+2x)/(1-5x^2+2x^4))`
-/

namespace A109165.P8754144706400420046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, 0, -5, 0, 2] n

end

end A109165.P8754144706400420046

namespace A109165

/-- `ogf((1+2x)/(1-5x^2+2x^4))` -/
def P8754144706400420046.Spec : Prop :=
  ∀ n, P8754144706400420046.a n = A109165 n

/-- Found by the tactic `generating_function`. -/
theorem P8754144706400420046.correct : P8754144706400420046.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A109165, Nat.add_sub_cancel, A109165.P8754144706400420046.a, A109165.P2396744782670325972.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A109165

/-! ## A109165.P2396744782670325972

`5*a(n-2)-2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=10`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109165

/-- `5*a(n-2)-2*a(n-4)` -/
def P2396744782670325972.Spec : Prop :=
  ∀ n, P2396744782670325972.a n = A109165 n

theorem P2396744782670325972.correct : P2396744782670325972.Spec := by
  intro n
  simp only [A109165]

end A109165

/-! ## A109165.P16897667521034010886

`∑[A005824(1+n)]`
-/

namespace A109165.P16897667521034010886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005824 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109165.P16897667521034010886

namespace A109165

/-- `∑[A005824(1+n)]` -/
def P16897667521034010886.Spec : Prop :=
  ∀ n, P16897667521034010886.a n = A109165 n

end A109165

/-! ## A109165.P14181144129623607572

`∑[A249581(2*(n+1))]`
-/

namespace A109165.P14181144129623607572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249581 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109165.P14181144129623607572

namespace A109165

/-- `∑[A249581(2*(n+1))]` -/
def P14181144129623607572.Spec : Prop :=
  ∀ n, P14181144129623607572.a n = A109165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14181144129623607572.correct : P14181144129623607572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109165] [A109165.P14181144129623607572.f1, A109165.P14181144129623607572.a, A109165.P2396744782670325972.a] [A249581, A249581.P18017272305484022439.a]

end A109165

/-! ## A109165.P16689106946837093051

`A005824(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A109165.P16689106946837093051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005824 (n + 1) + a (n - 1)

end

end A109165.P16689106946837093051

namespace A109165

/-- `A005824(n+1)+a(n-1)` -/
def P16689106946837093051.Spec : Prop :=
  ∀ n, P16689106946837093051.a n = A109165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16689106946837093051.correct : P16689106946837093051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109165] [A109165.P16689106946837093051.a, A109165.P2396744782670325972.a] [A005824, A005824.P4946524699460849175.a]

end A109165

/-! ## A109165.P10669088882032053763

`A000034(n)*A107839(floor(n/2))`
-/

namespace A109165.P10669088882032053763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A107839 ⌊(n : ℚ) / 2⌋.toNat

end

end A109165.P10669088882032053763

namespace A109165

/-- `A000034(n)*A107839(floor(n/2))` -/
def P10669088882032053763.Spec : Prop :=
  ∀ n, P10669088882032053763.a n = A109165 n

end A109165

/-! ## A109165.P3457742847940518

`lcm(A000034(n), A107839(A004526(n)))`
-/

namespace A109165.P3457742847940518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A107839 (A004526 n).toNat)

end

end A109165.P3457742847940518

namespace A109165

/-- `lcm(A000034(n), A107839(A004526(n)))` -/
def P3457742847940518.Spec : Prop :=
  ∀ n, (P3457742847940518.a n : ℤ) = A109165 n

end A109165

/-! ## A109165.P18086865846287850628

`∪[A107839(n), A204091(n)]`
-/

namespace A109165.P18086865846287850628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107839 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204091 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A109165.P18086865846287850628

namespace A109165

/-- `∪[A107839(n), A204091(n)]` -/
def P18086865846287850628.Spec : Prop :=
  ∀ n, (P18086865846287850628.a n : ℤ) = A109165 n

end A109165

/-!
# A109167: a(n) = least nonnegative integer such that n appears a(n) times.

The programs for A109167, there is no canonical definition to state claims against.
-/

/-! ## A109167.P6237852570750662258

`A081316(1+n)-1`
-/

namespace A109167.P6237852570750662258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081316 (1 + n) - 1

end

end A109167.P6237852570750662258

/-! ## A109167.P15071965726101305873

`A023444(A081316(n+1)+1)`
-/

namespace A109167.P15071965726101305873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A081316 (n + 1) + 1).toNat

end

end A109167.P15071965726101305873

/-! ## A109167.P13271435672411702760

`A289207(A081316(1+n)+1)`
-/

namespace A109167.P13271435672411702760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A081316 (1 + n) + 1).toNat

end

end A109167.P13271435672411702760

/-! ## A109167.P10511558109437933058

`A023445(A081316(n+1)+2)`
-/

namespace A109167.P10511558109437933058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A081316 (n + 1) + 2).toNat

end

end A109167.P10511558109437933058

/-! ## A109167.P7220759142210481704

`A023446(A081316(n+1)+3)`
-/

namespace A109167.P7220759142210481704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023446 (A081316 (n + 1) + 3).toNat

end

end A109167.P7220759142210481704

/-! ## A109167.P2248139616991898844

`A003056(C(A081316(n+1), 2))`
-/

namespace A109167.P2248139616991898844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (Nat.choose (A081316 (n + 1)).toNat 2)

end

end A109167.P2248139616991898844

/-! ## A109167.P17170256451861745506

`A057918(A081316(n+1)²)`
-/

namespace A109167.P17170256451861745506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057918 (A081316 (n + 1) ^ 2).toNat

end

end A109167.P17170256451861745506

/-! ## A109167.P3450235897888615454

`A259361(A081316(n+1)²)`
-/

namespace A109167.P3450235897888615454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A081316 (n + 1) ^ 2).toNat

end

end A109167.P3450235897888615454

/-! ## A109167.P3195579550192843012

`A053615(A081316(n+1)²+1)`
-/

namespace A109167.P3195579550192843012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053615 (A081316 (n + 1) ^ 2 + 1).toNat

end

end A109167.P3195579550192843012

/-!
# A109168: Continued fraction expansion of the constant x (A109169) such that the continued fraction of 2*x yields the continued fraction of x interleaved with the positive even numbers.

The programs for A109168, the canonical program `A109168.P7922441834976635510` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109168 has offset 1).

The definition of A109168 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109168.P7922441834976635510

`A140472(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109168

/-- `A140472(n+1)` -/
def P7922441834976635510.Spec : Prop :=
  ∀ n, P7922441834976635510.a n = A109168 (n + 1)

theorem P7922441834976635510.correct : P7922441834976635510.Spec := by
  intro n
  simp only [A109168, Nat.add_sub_cancel]

end A109168

/-! ## A109168.P346335626079915499

`A285326(n+1)/2`
-/

namespace A109168.P346335626079915499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A285326 (n + 1) : ℚ) / 2

end

end A109168.P346335626079915499

namespace A109168

/-- `A285326(n+1)/2` -/
def P346335626079915499.Spec : Prop :=
  ∀ n, P346335626079915499.a n = (A109168 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P346335626079915499.correct : P346335626079915499.Spec := by
  intro n
  simp only [A109168, Nat.add_sub_cancel, A109168.P346335626079915499.a, A109168.P7922441834976635510.a, A140472, A140472.P15813874920454231005.a, A285326, A285326.P1726867562295019053.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109168

/-! ## A109168.P4006554177476800543

`ceil(or(1+n, n)/2)`
-/

namespace A109168.P4006554177476800543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.lor (1 + n) n : ℚ) / 2⌉

end

end A109168.P4006554177476800543

namespace A109168

/-- `ceil(or(1+n, n)/2)` -/
def P4006554177476800543.Spec : Prop :=
  ∀ n, P4006554177476800543.a n = A109168 (n + 1)

end A109168

/-! ## A109168.P2425574956487383943

`round(or(1+n, n)/2)`
-/

namespace A109168.P2425574956487383943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor (1 + n) n : ℚ) / 2)

end

end A109168.P2425574956487383943

namespace A109168

/-- `round(or(1+n, n)/2)` -/
def P2425574956487383943.Spec : Prop :=
  ∀ n, P2425574956487383943.a n = A109168 (n + 1)

end A109168

/-! ## A109168.P12265423044721800638

`ceil(cosh(log(or(n, n+1))))`
-/

namespace A109168.P12265423044721800638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (Nat.lor n (n + 1) : ℝ))⌉

end

end A109168.P12265423044721800638

namespace A109168

/-- `ceil(cosh(log(or(n, n+1))))` -/
def P12265423044721800638.Spec : Prop :=
  ∀ n, P12265423044721800638.a n = A109168 (n + 1)

end A109168

/-! ## A109168.P3080162671319077075

`round(cosh(log(or(n, n+1))))`
-/

namespace A109168.P3080162671319077075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log (Nat.lor n (n + 1) : ℝ)))

end

end A109168.P3080162671319077075

namespace A109168

/-- `round(cosh(log(or(n, n+1))))` -/
def P3080162671319077075.Spec : Prop :=
  ∀ n, P3080162671319077075.a n = A109168 (n + 1)

end A109168

/-! ## A109168.P9447184754394670638

`(or(n, n+1)+1)/2`
-/

namespace A109168.P9447184754394670638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (n + 1) + 1 : ℚ) / 2

end

end A109168.P9447184754394670638

namespace A109168

/-- `(or(n, n+1)+1)/2` -/
def P9447184754394670638.Spec : Prop :=
  ∀ n, P9447184754394670638.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P17642898454866289973

`∑[Δ[or(n, n-1)]/2]`
-/

namespace A109168.P17642898454866289973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ((n : ℤ) - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109168.P17642898454866289973

namespace A109168

/-- `∑[Δ[or(n, n-1)]/2]` -/
def P17642898454866289973.Spec : Prop :=
  ∀ n, P17642898454866289973.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P5586497388301969754

`1-and(n, n+1)/2+n`
-/

namespace A109168.P5586497388301969754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (Nat.land n (n + 1) : ℚ) / 2 + (n : ℚ)

end

end A109168.P5586497388301969754

namespace A109168

/-- `1-and(n, n+1)/2+n` -/
def P5586497388301969754.Spec : Prop :=
  ∀ n, P5586497388301969754.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P16878099100664634731

`∑[1-Δ[and(n, n-1)/2]]`
-/

namespace A109168.P16878099100664634731
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) ((n : ℤ) - 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 - (f2 (n + 1) - f2 n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109168.P16878099100664634731

namespace A109168

/-- `∑[1-Δ[and(n, n-1)/2]]` -/
def P16878099100664634731.Spec : Prop :=
  ∀ n, P16878099100664634731.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P16412727218441575549

`(and(n, -(n+2))+n+2)/2`
-/

namespace A109168.P16412727218441575549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-(n + 2 : ℤ)) + (n + 2 : ℤ) : ℚ) / 2

end

end A109168.P16412727218441575549

namespace A109168

/-- `(and(n, -(n+2))+n+2)/2` -/
def P16412727218441575549.Spec : Prop :=
  ∀ n, P16412727218441575549.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P11013645940014633166

`ceil((xor(n, n+1)+2*n)/4)`
-/

namespace A109168.P11013645940014633166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor n (n + 1) + 2 * n : ℚ) / 4⌉

end

end A109168.P11013645940014633166

namespace A109168

/-- `ceil((xor(n, n+1)+2*n)/4)` -/
def P11013645940014633166.Spec : Prop :=
  ∀ n, P11013645940014633166.a n = A109168 (n + 1)

end A109168

/-! ## A109168.P7001320727813193001

`round((xor(n, n+1)+2*n+1)/4)`
-/

namespace A109168.P7001320727813193001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor n (n + 1) + (2 * n + 1) : ℚ) / 4)

end

end A109168.P7001320727813193001

namespace A109168

/-- `round((xor(n, n+1)+2*n+1)/4)` -/
def P7001320727813193001.Spec : Prop :=
  ∀ n, P7001320727813193001.a n = A109168 (n + 1)

end A109168

/-! ## A109168.P15860755114873945106

`(gcd(n+1, and(n, n+1))+n+1)/2`
-/

namespace A109168.P15860755114873945106
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (n + 1) (Nat.land n (n + 1)) + (n + 1) : ℚ) / 2

end

end A109168.P15860755114873945106

namespace A109168

/-- `(gcd(n+1, and(n, n+1))+n+1)/2` -/
def P15860755114873945106.Spec : Prop :=
  ∀ n, P15860755114873945106.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P13511568650101947199

`a(floor((n-1)/2))+a(n-a(n-1))` with `a(0)=1`
-/

namespace A109168.P13511568650101947199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ⌊((n : ℤ) - 1 : ℚ) / 2⌋.toNat + a (n - a (n - 1))

end

end A109168.P13511568650101947199

namespace A109168

/-- `a(floor((n-1)/2))+a(n-a(n-1))` -/
def P13511568650101947199.Spec : Prop :=
  ∀ n, (P13511568650101947199.a n : ℤ) = A109168 (n + 1)

end A109168

/-! ## A109168.P10523539900779715022

`a(n%a(n-1))+a(a(n-1)-gcd(2, n))` with `a(0)=1`
-/

namespace A109168.P10523539900779715022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n % a (n - 1)) + a (a (n - 1) - Nat.gcd 2 n)

end

end A109168.P10523539900779715022

namespace A109168

/-- `a(n%a(n-1))+a(a(n-1)-gcd(2, n))` -/
def P10523539900779715022.Spec : Prop :=
  ∀ n, (P10523539900779715022.a n : ℤ) = A109168 (n + 1)

end A109168

/-! ## A109168.P14116322497548611377

`∑[A214546(n)]`
-/

namespace A109168.P14116322497548611377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214546 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109168.P14116322497548611377

namespace A109168

/-- `∑[A214546(n)]` -/
def P14116322497548611377.Spec : Prop :=
  ∀ n, P14116322497548611377.a n = A109168 (n + 1)

end A109168

/-! ## A109168.P2468731137398564391

`(A341522(n)-n)/2`
-/

namespace A109168.P2468731137398564391
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A341522 n - (n : ℤ) : ℚ) / 2

end

end A109168.P2468731137398564391

namespace A109168

/-- `(A341522(n)-n)/2` -/
def P2468731137398564391.Spec : Prop :=
  ∀ n, P2468731137398564391.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P1746980825409344474

`(A086799(n+1)+1)/2`
-/

namespace A109168.P1746980825409344474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086799 (n + 1) + 1 : ℚ) / 2

end

end A109168.P1746980825409344474

namespace A109168

/-- `(A086799(n+1)+1)/2` -/
def P1746980825409344474.Spec : Prop :=
  ∀ n, P1746980825409344474.a n = (A109168 (n + 1) : ℚ)

end A109168

/-! ## A109168.P7604914855029522670

`1-A104594(n+1)+n`
-/

namespace A109168.P7604914855029522670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A104594 (n + 1) + (n : ℤ)

end

end A109168.P7604914855029522670

namespace A109168

/-- `1-A104594(n+1)+n` -/
def P7604914855029522670.Spec : Prop :=
  ∀ n, P7604914855029522670.a n = A109168 (n + 1)

end A109168

/-!
# A109170: Continued fraction expansion of 2*x which equals the continued fraction of x (A109168) interleaved with positive even numbers.

The programs for A109170, the canonical program `A109170.P12728251423917517613` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109170 has offset 1).

The definition of A109170 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109170.P12728251423917517613

`(or(n, n+1)+1)/(n%2+1)²`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109170

/-- `(or(n, n+1)+1)/(n%2+1)²` -/
def P12728251423917517613.Spec : Prop :=
  ∀ n, P12728251423917517613.a n = (A109170 (n + 1) : ℚ)

end A109170

/-! ## A109170.P18304720626036832466

`(or(n, n+1)+1)/gcd(2, n+1)²`
-/

namespace A109170.P18304720626036832466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (n + 1) + 1 : ℚ) / (Nat.gcd 2 (n + 1) ^ 2 : ℚ)

end

end A109170.P18304720626036832466

namespace A109170

/-- `(or(n, n+1)+1)/gcd(2, n+1)²` -/
def P18304720626036832466.Spec : Prop :=
  ∀ n, P18304720626036832466.a n = (A109170 (n + 1) : ℚ)

end A109170

/-! ## A109170.P6303317216576635379

`(or(n, n+1)+1)/(and(1, n)+1)²`
-/

namespace A109170.P6303317216576635379
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (n + 1) + 1 : ℚ) / ((Nat.land 1 n + 1) ^ 2 : ℚ)

end

end A109170.P6303317216576635379

namespace A109170

/-- `(or(n, n+1)+1)/(and(1, n)+1)²` -/
def P6303317216576635379.Spec : Prop :=
  ∀ n, P6303317216576635379.a n = (A109170 (n + 1) : ℚ)

end A109170

/-! ## A109170.P4645576797572407762

`2^(-1)^n*ceil(or(n, n+1)/2)`
-/

namespace A109170.P4645576797572407762
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((-1) ^ n : ℤ) * (⌈(Nat.lor n (n + 1) : ℚ) / 2⌉ : ℚ)

end

end A109170.P4645576797572407762

namespace A109170

/-- `2^(-1)^n*ceil(or(n, n+1)/2)` -/
def P4645576797572407762.Spec : Prop :=
  ∀ n, P4645576797572407762.a n = (A109170 (n + 1) : ℚ)

end A109170

/-! ## A109170.P1612741768050796004

`(or(n, n+1)+1)/(2-∑[(-1)^n])²`
-/

namespace A109170.P1612741768050796004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor n (n + 1) + 1 : ℚ) / (((2 - ∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℤ) : ℚ)

end

end A109170.P1612741768050796004

namespace A109170

/-- `(or(n, n+1)+1)/(2-∑[(-1)^n])²` -/
def P1612741768050796004.Spec : Prop :=
  ∀ n, P1612741768050796004.a n = (A109170 (n + 1) : ℚ)

end A109170

/-! ## A109170.P603813321042312749

`ratio[n%2+1]*A140472(n+1)`
-/

namespace A109170.P603813321042312749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A140472 (n + 1) : ℚ)

end

end A109170.P603813321042312749

namespace A109170

/-- `ratio[n%2+1]*A140472(n+1)` -/
def P603813321042312749.Spec : Prop :=
  ∀ n, P603813321042312749.a n = (A109170 (n + 1) : ℚ)

end A109170

/-! ## A109170.P7766948048803276053

`((n+1)/2^val(n+1, 2)+1)/2*A001281(2^val(n+1, 2))`
-/

namespace A109170.P7766948048803276053
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) + 1) / 2 * (A001281 (2 ^ SequenceMachineLib.valuation (n + 1) 2) : ℚ)

end

end A109170.P7766948048803276053

namespace A109170

/-- `((n+1)/2^val(n+1, 2)+1)/2*A001281(2^val(n+1, 2))` -/
def P7766948048803276053.Spec : Prop :=
  ∀ n, P7766948048803276053.a n = (A109170 (n + 1) : ℚ)

end A109170

/-! ## A109170.P9968956492563952376

`A109168(A064680(n+1))`
-/

namespace A109170.P9968956492563952376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109168 (A064680 (n + 1)).toNat

end

end A109170.P9968956492563952376

namespace A109170

/-- `A109168(A064680(n+1))` -/
def P9968956492563952376.Spec : Prop :=
  ∀ n, P9968956492563952376.a n = A109170 (n + 1)

end A109170

/-! ## A109170.P399563633361140564

`A140472(A235800(n+1))`
-/

namespace A109170.P399563633361140564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140472 (A235800 (n + 1)).toNat

end

end A109170.P399563633361140564

namespace A109170

/-- `A140472(A235800(n+1))` -/
def P399563633361140564.Spec : Prop :=
  ∀ n, P399563633361140564.a n = A109170 (n + 1)

end A109170

/-! ## A109170.P2139625986117817167

`A001316(Δ[A001316(n)]²)*A003602(n+1)`
-/

namespace A109170.P2139625986117817167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 ((f1 (n + 1) - f1 n) ^ 2).toNat * A003602 (n + 1)

end

end A109170.P2139625986117817167

namespace A109170

/-- `A001316(Δ[A001316(n)]²)*A003602(n+1)` -/
def P2139625986117817167.Spec : Prop :=
  ∀ n, P2139625986117817167.a n = A109170 (n + 1)

end A109170

/-!
# A109172: Recursive form of A109845 without a(2)=3.

The programs for A109172, the canonical program `A109172.P6024543936994708381` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109172 has offset 1).

The definition of A109172 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109172.P6024543936994708381

`a(n-1)²+(-1)^(n+1)*a(n-1)+(-1)^(n+1)` with `a(0)=2`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109172

/-- `a(n-1)²+(-1)^(n+1)*a(n-1)+(-1)^(n+1)` -/
def P6024543936994708381.Spec : Prop :=
  ∀ n, P6024543936994708381.a n = A109172 (n + 1)

theorem P6024543936994708381.correct : P6024543936994708381.Spec := by
  intro n
  simp only [A109172, Nat.add_sub_cancel]

end A109172

/-! ## A109172.P15566263085253897717

`A062157(n)+(A062157(n)+a(n-1))*a(n-1)` with `a(0)=2`
-/

namespace A109172.P15566263085253897717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A062157 n + (A062157 n + a (n - 1)) * a (n - 1)

end

end A109172.P15566263085253897717

namespace A109172

/-- `A062157(n)+(A062157(n)+a(n-1))*a(n-1)` -/
def P15566263085253897717.Spec : Prop :=
  ∀ n, P15566263085253897717.a n = A109172 (n + 1)

end A109172

/-! ## A109172.P5287126540313853864

`(a(n-1)-A033999(n))*a(n-1)-A033999(n)` with `a(0)=2`
-/

namespace A109172.P5287126540313853864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (a (n - 1) - A033999 n) * a (n - 1) - A033999 n

end

end A109172.P5287126540313853864

namespace A109172

/-- `(a(n-1)-A033999(n))*a(n-1)-A033999(n)` -/
def P5287126540313853864.Spec : Prop :=
  ∀ n, P5287126540313853864.a n = A109172 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5287126540313853864.correct : P5287126540313853864.Spec := by
  intro n
  simp only [A109172, Nat.add_sub_cancel, A109172.P5287126540313853864.a, A109172.P6024543936994708381.a, A033999, A033999.P17703899380244199787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A109172

/-!
# A109173: Recursive form of A109845 but with a(1)=1.

The programs for A109173, the canonical program `A109173.P16762717632755622780` is in `Seq.B000.C019`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109173 has offset 1).

The definition of A109173 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109173.P16762717632755622780

`a(n-1)²+(-1)^(n+1)*a(n-1)+(-1)^(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C019`.
-/

namespace A109173

/-- `a(n-1)²+(-1)^(n+1)*a(n-1)+(-1)^(n+1)` -/
def P16762717632755622780.Spec : Prop :=
  ∀ n, P16762717632755622780.a n = A109173 (n + 1)

theorem P16762717632755622780.correct : P16762717632755622780.Spec := by
  intro n
  simp only [A109173, Nat.add_sub_cancel]

end A109173

/-! ## A109173.P1857762169275944999

`or(1, A109845(n+1)-1)`
-/

namespace A109173.P1857762169275944999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A109845 (n + 1) - 1)

end

end A109173.P1857762169275944999

namespace A109173

/-- `or(1, A109845(n+1)-1)` -/
def P1857762169275944999.Spec : Prop :=
  ∀ n, P1857762169275944999.a n = A109173 (n + 1)

end A109173

/-! ## A109173.P11498682496361325182

`A109845(n+1)-A000007(n)`
-/

namespace A109173.P11498682496361325182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109845 (n + 1) - A000007 n

end

end A109173.P11498682496361325182

namespace A109173

/-- `A109845(n+1)-A000007(n)` -/
def P11498682496361325182.Spec : Prop :=
  ∀ n, P11498682496361325182.a n = A109173 (n + 1)

end A109173

/-! ## A109173.P13048792861735400596

`A109845(n+1)-A055641(n)`
-/

namespace A109173.P13048792861735400596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109845 (n + 1) - A055641 n

end

end A109173.P13048792861735400596

namespace A109173

/-- `A109845(n+1)-A055641(n)` -/
def P13048792861735400596.Spec : Prop :=
  ∀ n, P13048792861735400596.a n = A109173 (n + 1)

end A109173

/-! ## A109173.P11178481201389793403

`A109845(n+1)-A243745(n)`
-/

namespace A109173.P11178481201389793403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109845 (n + 1) - A243745 (n + 10)

end

end A109173.P11178481201389793403

namespace A109173

/-- `A109845(n+1)-A243745(n)` -/
def P11178481201389793403.Spec : Prop :=
  ∀ n, P11178481201389793403.a n = A109173 (n + 1)

end A109173

/-!
# A109175: Minimum number of moves to solve the first Panex puzzle of order n of transferring a side tower to the center column.

The programs for A109175, there is no canonical definition to state claims against.
-/

/-! ## A109175.P14421525509837624466

`A115185(n+1)+n%2`
-/

namespace A109175.P14421525509837624466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115185 (n + 1) + ((n % 2 : ℕ) : ℤ)

end

end A109175.P14421525509837624466

/-! ## A109175.P3786945234970970993

`A115185(n+1)+A000035(n)`
-/

namespace A109175.P3786945234970970993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115185 (n + 1) + A000035 n

end

end A109175.P3786945234970970993

/-! ## A109175.P527994214174543947

`A372584(n)+A115185(n+1)`
-/

namespace A109175.P527994214174543947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372584 n + A115185 (n + 1)

end

end A109175.P527994214174543947

/-! ## A109175.P18358777092208955758

`A216188(n+1)+A115185(n+1)`
-/

namespace A109175.P18358777092208955758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216188 (n + 1) + A115185 (n + 1)

end

end A109175.P18358777092208955758

/-! ## A109175.P283592163542036521

`A348213(n+1)+A115185(n+1)`
-/

namespace A109175.P283592163542036521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348213 (n + 1) + A115185 (n + 1)

end

end A109175.P283592163542036521

/-!
# A109176: Five-digit primes which use each of the decimal digits 0 through 4 exactly once.

The programs for A109176, there is no canonical definition to state claims against.
-/

/-! ## A109176.P13777161673320721175

`p?[A199168(n+1)]`
-/

namespace A109176.P13777161673320721175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199168 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109176.P13777161673320721175

/-! ## A109176.P3339727579002796872

`filter[A199168(n+2), A010051(#)]`
-/

namespace A109176.P3339727579002796872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199168 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A109176.P3339727579002796872

/-! ## A109176.P10591594600400140148

`filter[A199168(n+2), A174897(#)]`
-/

namespace A109176.P10591594600400140148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199168 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A174897 (f1 j).toNat = 1) n)

end

end A109176.P10591594600400140148

/-! ## A109176.P8350884365338636681

`filter[A199168(n+2), A257531(#)]`
-/

namespace A109176.P8350884365338636681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199168 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A109176.P8350884365338636681

/-!
# A109177: Eight-digit primes which use each of 0-to-7 decimal digits exactly once.

The programs for A109177, there is no canonical definition to state claims against.
-/

/-! ## A109177.P17683597071849092532

`A187796(n+17)`
-/

namespace A109177.P17683597071849092532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187796 (n + 17)

end

end A109177.P17683597071849092532

/-!
# A109180: The set N of numbers such that each positive integer can be written in the form F + n, where F is a Fibonacci number and n in N, in an even number of ways.

The programs for A109180, there is no canonical definition to state claims against.
-/

/-! ## A109180.P12832070580682348561

`eq[1, A076739(n)%2]`
-/

namespace A109180.P12832070580682348561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A076739 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109180.P12832070580682348561

/-! ## A109180.P12107917158338063768

`eq[1, A000007(val(A076739(n), 2))]`
-/

namespace A109180.P12107917158338063768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (SequenceMachineLib.valuation (A076739 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A109180.P12107917158338063768

/-! ## A109180.P1475842393451760923

`lt[1, A054977(val(A076739(n), 2))]`
-/

namespace A109180.P1475842393451760923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 (SequenceMachineLib.valuation (A076739 n).toNat 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A109180.P1475842393451760923

/-! ## A109180.P16507240033833761175

`lt[A057427(val(A076739(n), 2)), 1]`
-/

namespace A109180.P16507240033833761175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (SequenceMachineLib.valuation (A076739 n).toNat 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A109180.P16507240033833761175

/-! ## A109180.P1657930040693543319

`eq[1, gcd(A000079(n), A076739(n))]`
-/

namespace A109180.P1657930040693543319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000079 n) (A076739 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A109180.P1657930040693543319

/-!
# A109181: a(n) = A003132(A052034(n)).

The programs for A109181, the canonical program `A109181.P10536304723542597617` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109181 has offset 1).

The definition of A109181 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003132, A052034, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A109181.P10536304723542597617

`A003132(A052034(n+1))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A109181

/-- `A003132(A052034(n+1))` -/
def P10536304723542597617.Spec : Prop :=
  ∀ n, P10536304723542597617.a n = A109181 (n + 1)

theorem P10536304723542597617.correct : P10536304723542597617.Spec := by
  intro n
  simp only [A109181, Nat.add_sub_cancel]

end A109181

/-! ## A109181.P17255667204684729139

`∑{digits}[A052034(n+1), #²]`
-/

namespace A109181.P17255667204684729139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052034 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A109181.P17255667204684729139

namespace A109181

/-- `∑{digits}[A052034(n+1), #²]` -/
def P17255667204684729139.Spec : Prop :=
  ∀ n, (P17255667204684729139.a n : ℤ) = A109181 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17255667204684729139.correct : P17255667204684729139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109181] [A109181.P17255667204684729139.f1, A109181.P17255667204684729139.a, A109181.P10536304723542597617.a] [A003132, A003132.P15693766495744030229.f1, A003132.P15693766495744030229.a, A052034, A052034.P8144197428112454324.f1, A052034.P8144197428112454324.a, A108662, A108662.P22450107258134552.f1, A108662.P22450107258134552.f4, A108662.P22450107258134552.f3, A108662.P22450107258134552.f2, A108662.P22450107258134552.a]

end A109181

/-! ## A109181.P16878594404767558453

`p?[∑{digits}[p?[2*n+1], #²]]`
-/

namespace A109181.P16878594404767558453
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x ^ 2).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A109181.P16878594404767558453

namespace A109181

/-- `p?[∑{digits}[p?[2*n+1], #²]]` -/
def P16878594404767558453.Spec : Prop :=
  ∀ n, (P16878594404767558453.a n : ℤ) = A109181 (n + 1)

end A109181

/-! ## A109181.P14731360541611777477

`p?[A376714(n+1)]`
-/

namespace A109181.P14731360541611777477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376714 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P14731360541611777477

namespace A109181

/-- `p?[A376714(n+1)]` -/
def P14731360541611777477.Spec : Prop :=
  ∀ n, P14731360541611777477.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P16707184980418682036

`p?[∑{digits}[A000040(n+1), #²]]`
-/

namespace A109181.P16707184980418682036
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A109181.P16707184980418682036

namespace A109181

/-- `p?[∑{digits}[A000040(n+1), #²]]` -/
def P16707184980418682036.Spec : Prop :=
  ∀ n, (P16707184980418682036.a n : ℤ) = A109181 (n + 1)

end A109181

/-! ## A109181.P1808552644053890953

`A376714(A177149(n+1))`
-/

namespace A109181.P1808552644053890953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376714 (A177149 (n + 1)).toNat

end

end A109181.P1808552644053890953

namespace A109181

/-- `A376714(A177149(n+1))` -/
def P1808552644053890953.Spec : Prop :=
  ∀ n, P1808552644053890953.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P13560615443362023968

`filter[A376714(n+1), A010051(#)]`
-/

namespace A109181.P13560615443362023968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376714 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A109181.P13560615443362023968

namespace A109181

/-- `filter[A376714(n+1), A010051(#)]` -/
def P13560615443362023968.Spec : Prop :=
  ∀ n, P13560615443362023968.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P9204063225235897300

`filter[A376714(n+1), A080339(#)]`
-/

namespace A109181.P9204063225235897300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376714 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A109181.P9204063225235897300

namespace A109181

/-- `filter[A376714(n+1), A080339(#)]` -/
def P9204063225235897300.Spec : Prop :=
  ∀ n, P9204063225235897300.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P18192513738584634243

`p?[∑{digits}[A008578(n+1), #²]]`
-/

namespace A109181.P18192513738584634243
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A109181.P18192513738584634243

namespace A109181

/-- `p?[∑{digits}[A008578(n+1), #²]]` -/
def P18192513738584634243.Spec : Prop :=
  ∀ n, (P18192513738584634243.a n : ℤ) = A109181 (n + 1)

end A109181

/-! ## A109181.P125350460705937212

`∑{digits}[p?[A108662(n+1)], #²]`
-/

namespace A109181.P125350460705937212
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108662 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x ^ 2).sum

end

end A109181.P125350460705937212

namespace A109181

/-- `∑{digits}[p?[A108662(n+1)], #²]` -/
def P125350460705937212.Spec : Prop :=
  ∀ n, (P125350460705937212.a n : ℤ) = A109181 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P125350460705937212.correct : P125350460705937212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109181] [A109181.P125350460705937212.f2, A109181.P125350460705937212.f1, A109181.P125350460705937212.a, A109181.P10536304723542597617.a] [A003132, A003132.P15693766495744030229.f1, A003132.P15693766495744030229.a, A052034, A052034.P8144197428112454324.f1, A052034.P8144197428112454324.a, A108662, A108662.P22450107258134552.f1, A108662.P22450107258134552.f4, A108662.P22450107258134552.f3, A108662.P22450107258134552.f2, A108662.P22450107258134552.a]

end A109181

/-! ## A109181.P11016934364085272322

`p?[A003132(p?[2*n+1])]`
-/

namespace A109181.P11016934364085272322
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P11016934364085272322

namespace A109181

/-- `p?[A003132(p?[2*n+1])]` -/
def P11016934364085272322.Spec : Prop :=
  ∀ n, P11016934364085272322.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P17849551494724998368

`p?[A118585(p?[2*n+1])]`
-/

namespace A109181.P17849551494724998368
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118585 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P17849551494724998368

namespace A109181

/-- `p?[A118585(p?[2*n+1])]` -/
def P17849551494724998368.Spec : Prop :=
  ∀ n, P17849551494724998368.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P502430450630619272

`p?[A003132(A000040(n+1))]`
-/

namespace A109181.P502430450630619272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P502430450630619272

namespace A109181

/-- `p?[A003132(A000040(n+1))]` -/
def P502430450630619272.Spec : Prop :=
  ∀ n, P502430450630619272.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P6674934336741587027

`p?[A003132(A004087(n+1))]`
-/

namespace A109181.P6674934336741587027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A004087 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P6674934336741587027

namespace A109181

/-- `p?[A003132(A004087(n+1))]` -/
def P6674934336741587027.Spec : Prop :=
  ∀ n, P6674934336741587027.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P9820721519270468531

`p?[A003132(A028906(n+1))]`
-/

namespace A109181.P9820721519270468531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A028906 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P9820721519270468531

namespace A109181

/-- `p?[A003132(A028906(n+1))]` -/
def P9820721519270468531.Spec : Prop :=
  ∀ n, P9820721519270468531.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P14488937845515169986

`p?[A003132(A063884(n+1))]`
-/

namespace A109181.P14488937845515169986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A063884 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P14488937845515169986

namespace A109181

/-- `p?[A003132(A063884(n+1))]` -/
def P14488937845515169986.Spec : Prop :=
  ∀ n, P14488937845515169986.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P5011049618462139501

`p?[A003132(A063904(n+1))]`
-/

namespace A109181.P5011049618462139501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 (A063904 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P5011049618462139501

namespace A109181

/-- `p?[A003132(A063904(n+1))]` -/
def P5011049618462139501.Spec : Prop :=
  ∀ n, P5011049618462139501.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P1679839353031897022

`p?[A032741(n)²*A003132(n)]`
-/

namespace A109181.P1679839353031897022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 n ^ 2 * A003132 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P1679839353031897022

namespace A109181

/-- `p?[A032741(n)²*A003132(n)]` -/
def P1679839353031897022.Spec : Prop :=
  ∀ n, P1679839353031897022.a n = A109181 (n + 1)

end A109181

/-! ## A109181.P2252185301081792239

`p?[A105700(n)²*A003132(n)]`
-/

namespace A109181.P2252185301081792239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n ^ 2 * A003132 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A109181.P2252185301081792239

namespace A109181

/-- `p?[A105700(n)²*A003132(n)]` -/
def P2252185301081792239.Spec : Prop :=
  ∀ n, P2252185301081792239.a n = A109181 (n + 1)

end A109181

/-!
# A109182: Numbers k such that the k-th and (k+1)-th primes have the same sum of squares of digits.

The programs for A109182, there is no canonical definition to state claims against.
-/

/-! ## A109182.P8865601024391391122

`∪[A109183(n+1), A342874(n+1)]`
-/

namespace A109182.P8865601024391391122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109183 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342874 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A109182.P8865601024391391122

/-! ## A109182.P16938994832089238212

`A342874(n+1)-A342854(∑[A342854(n)])`
-/

namespace A109182.P16938994832089238212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342854 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342874 (n + 1) - A342854 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A109182.P16938994832089238212

/-!
# A109186: Number of hierarchical orderings of n unlabeled elements where levels are clustered. Labeled analog of A104525.

The programs for A109186, there is no canonical definition to state claims against.
-/

/-! ## A109186.P7064545852542255280

`A052421(A129890(n))+A026615(n)`
-/

namespace A109186.P7064545852542255280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052421 (A129890 n).toNat + A026615 n

end

end A109186.P7064545852542255280

/-!
# A109187: Triangle read by rows: T(n,k) is number of Grand Motzkin paths of length n having k (1,0)-steps.

The programs for A109187, the canonical program `A109187.P2341051230272957120` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109187 has offset 0).

The definition of A109187 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109187.P668171293643003615

`A046854(n)*A108044(n)`
-/

namespace A109187.P668171293643003615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046854 n * A108044 n

end

end A109187.P668171293643003615

namespace A109187

/-- `A046854(n)*A108044(n)` -/
def P668171293643003615.Spec : Prop :=
  ∀ n, P668171293643003615.a n = A109187 n

end A109187

/-! ## A109187.P12600108891490755148

`A061554(n)*A168561(n)`
-/

namespace A109187.P12600108891490755148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061554 n * A168561 n

end

end A109187.P12600108891490755148

namespace A109187

/-- `A061554(n)*A168561(n)` -/
def P12600108891490755148.Spec : Prop :=
  ∀ n, P12600108891490755148.a n = A109187 n

end A109187

/-! ## A109187.P13796423439478884902

`A108044(n)*A134513(n)`
-/

namespace A109187.P13796423439478884902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108044 n * A134513 n

end

end A109187.P13796423439478884902

namespace A109187

/-- `A108044(n)*A134513(n)` -/
def P13796423439478884902.Spec : Prop :=
  ∀ n, P13796423439478884902.a n = A109187 n

end A109187

/-! ## A109187.P13897990901679742168

`A108044(n)*A168561(n)`
-/

namespace A109187.P13897990901679742168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108044 n * A168561 n

end

end A109187.P13897990901679742168

namespace A109187

/-- `A108044(n)*A168561(n)` -/
def P13897990901679742168.Spec : Prop :=
  ∀ n, P13897990901679742168.a n = A109187 n

end A109187

/-! ## A109187.P8081518811017214256

`lcm(A049310(n), A107230(n))`
-/

namespace A109187.P8081518811017214256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A049310 n) (A107230 n)

end

end A109187.P8081518811017214256

namespace A109187

/-- `lcm(A049310(n), A107230(n))` -/
def P8081518811017214256.Spec : Prop :=
  ∀ n, (P8081518811017214256.a n : ℤ) = A109187 n

end A109187

/-! ## A109187.P6354058148653617360

`A030111(n+1)*A053121(n)`
-/

namespace A109187.P6354058148653617360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030111 (n + 1) * A053121 n

end

end A109187.P6354058148653617360

namespace A109187

/-- `A030111(n+1)*A053121(n)` -/
def P6354058148653617360.Spec : Prop :=
  ∀ n, P6354058148653617360.a n = A109187 n

end A109187

/-! ## A109187.P2341051230272957120

`A097610(n)*A115514(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A109187

/-- `A097610(n)*A115514(n+1)` -/
def P2341051230272957120.Spec : Prop :=
  ∀ n, P2341051230272957120.a n = A109187 n

theorem P2341051230272957120.correct : P2341051230272957120.Spec := by
  intro n
  simp only [A109187]

end A109187

/-! ## A109187.P2251119352906420633

`A107230(n)*A128174(n+1)`
-/

namespace A109187.P2251119352906420633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107230 n * A128174 (n + 1)

end

end A109187.P2251119352906420633

namespace A109187

/-- `A107230(n)*A128174(n+1)` -/
def P2251119352906420633.Spec : Prop :=
  ∀ n, P2251119352906420633.a n = A109187 n

end A109187

/-! ## A109187.P17971977569213130124

`A108044(n)*A134505(n+1)`
-/

namespace A109187.P17971977569213130124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108044 n * A134505 (n + 1)

end

end A109187.P17971977569213130124

namespace A109187

/-- `A108044(n)*A134505(n+1)` -/
def P17971977569213130124.Spec : Prop :=
  ∀ n, P17971977569213130124.a n = A109187 n

end A109187

/-! ## A109187.P13881627801004960129

`A097610(n)*A158944(n+1)`
-/

namespace A109187.P13881627801004960129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097610 n * A158944 (n + 1)

end

end A109187.P13881627801004960129

namespace A109187

/-- `A097610(n)*A158944(n+1)` -/
def P13881627801004960129.Spec : Prop :=
  ∀ n, P13881627801004960129.a n = A109187 n

end A109187

/-! ## A109187.P1977311736125542191

`A097610(n)*A209278(n+1)`
-/

namespace A109187.P1977311736125542191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097610 n * A209278 (n + 1)

end

end A109187.P1977311736125542191

namespace A109187

/-- `A097610(n)*A209278(n+1)` -/
def P1977311736125542191.Spec : Prop :=
  ∀ n, P1977311736125542191.a n = A109187 n

end A109187

/-! ## A109187.P3420583945003965413

`A097610(n)*A135840(n+1)`
-/

namespace A109187.P3420583945003965413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097610 n * A135840 (n + 1)

end

end A109187.P3420583945003965413

namespace A109187

/-- `A097610(n)*A135840(n+1)` -/
def P3420583945003965413.Spec : Prop :=
  ∀ n, P3420583945003965413.a n = A109187 n

end A109187

/-! ## A109187.P14243535064161707448

`sqrt(sqrt(A008459(n))*A282252(n))`
-/

namespace A109187.P14243535064161707448
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A008459 n : ℝ) * (A282252 n : ℝ))

end

end A109187.P14243535064161707448

namespace A109187

/-- `sqrt(sqrt(A008459(n))*A282252(n))` -/
def P14243535064161707448.Spec : Prop :=
  ∀ n, P14243535064161707448.a n = (A109187 n : ℝ)

end A109187

/-!
# A109188: Number of (1,0) steps in all Grand Motzkin paths of length n.

The programs for A109188, the canonical program `A109188.P13095165544596426662` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109188 has offset 1).

The definition of A109188 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A109188.P13095165544596426662

`(n+1)*A002426(n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A109188

/-- `(n+1)*A002426(n)` -/
def P13095165544596426662.Spec : Prop :=
  ∀ n, P13095165544596426662.a n = A109188 (n + 1)

theorem P13095165544596426662.correct : P13095165544596426662.Spec := by
  intro n
  simp only [A109188, Nat.add_sub_cancel]

end A109188

/-! ## A109188.P2338864583388978263

`(1+n)*∑{#}[n, C(n, #)*C(#, n-#)]`
-/

namespace A109188.P2338864583388978263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose k ((n : ℤ) - (k : ℤ)).toNat)

end

end A109188.P2338864583388978263

namespace A109188

/-- `(1+n)*∑{#}[n, C(n, #)*C(#, n-#)]` -/
def P2338864583388978263.Spec : Prop :=
  ∀ n, (P2338864583388978263.a n : ℤ) = A109188 (n + 1)

end A109188

/-! ## A109188.P2443413669718948693

`Δ[A102839(n)]`
-/

namespace A109188.P2443413669718948693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102839 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109188.P2443413669718948693

namespace A109188

/-- `Δ[A102839(n)]` -/
def P2443413669718948693.Spec : Prop :=
  ∀ n, P2443413669718948693.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P17380744488474803443

`A005213(2*n)*(n+1)`
-/

namespace A109188.P17380744488474803443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005213 (2 * n) * (n + 1 : ℤ)

end

end A109188.P17380744488474803443

namespace A109188

/-- `A005213(2*n)*(n+1)` -/
def P17380744488474803443.Spec : Prop :=
  ∀ n, P17380744488474803443.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P13672536564874091624

`Δ[∑[n]*A086246(n+1)]`
-/

namespace A109188.P13672536564874091624
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A086246 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A109188.P13672536564874091624

namespace A109188

/-- `Δ[∑[n]*A086246(n+1)]` -/
def P13672536564874091624.Spec : Prop :=
  ∀ n, P13672536564874091624.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P3242434599871963908

`(2*A097861(n)+1)*(n+1)`
-/

namespace A109188.P3242434599871963908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A097861 n + 1) * (n + 1 : ℤ)

end

end A109188.P3242434599871963908

namespace A109188

/-- `(2*A097861(n)+1)*(n+1)` -/
def P3242434599871963908.Spec : Prop :=
  ∀ n, P3242434599871963908.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P799694746986143489

`(n+1)*(2*A257520(n)-1)`
-/

namespace A109188.P799694746986143489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (2 * A257520 n - 1)

end

end A109188.P799694746986143489

namespace A109188

/-- `(n+1)*(2*A257520(n)-1)` -/
def P799694746986143489.Spec : Prop :=
  ∀ n, P799694746986143489.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P16013288586232664161

`A134757(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A109188.P16013288586232664161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A134757 (n + 1) - a (n - 1)

end

end A109188.P16013288586232664161

namespace A109188

/-- `A134757(n+1)-a(n-1)` -/
def P16013288586232664161.Spec : Prop :=
  ∀ n, P16013288586232664161.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P10348200684290472409

`(n+1)*abs(Δ[n*A099323(n)])`
-/

namespace A109188.P10348200684290472409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A099323 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * |f1 (n + 1) - f1 n|

end

end A109188.P10348200684290472409

namespace A109188

/-- `(n+1)*abs(Δ[n*A099323(n)])` -/
def P10348200684290472409.Spec : Prop :=
  ∀ n, P10348200684290472409.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P3727316733146258188

`A391990(n)+A132894(n)`
-/

namespace A109188.P3727316733146258188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391990 n + A132894 n

end

end A109188.P3727316733146258188

namespace A109188

/-- `A391990(n)+A132894(n)` -/
def P3727316733146258188.Spec : Prop :=
  ∀ n, P3727316733146258188.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P3995440759658805244

`record[A005213(n)*A008619(n)]`
-/

namespace A109188.P3995440759658805244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005213 n * A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109188.P3995440759658805244

namespace A109188

/-- `record[A005213(n)*A008619(n)]` -/
def P3995440759658805244.Spec : Prop :=
  ∀ n, P3995440759658805244.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P4024909361226249442

`A102839(n+1)-A102839(n)`
-/

namespace A109188.P4024909361226249442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102839 (n + 1) - A102839 n

end

end A109188.P4024909361226249442

namespace A109188

/-- `A102839(n+1)-A102839(n)` -/
def P4024909361226249442.Spec : Prop :=
  ∀ n, P4024909361226249442.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P621349154277668842

`A002426(n)*A008619(2*n)`
-/

namespace A109188.P621349154277668842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002426 n * A008619 (2 * n)

end

end A109188.P621349154277668842

namespace A109188

/-- `A002426(n)*A008619(2*n)` -/
def P621349154277668842.Spec : Prop :=
  ∀ n, P621349154277668842.a n = A109188 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P621349154277668842.correct : P621349154277668842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A109188] [A109188.P621349154277668842.a, A109188.P13095165544596426662.a] [A002426, A002426.P18316219981098248731.a, A008619, A008619.P16053834178911111118.a]

end A109188

/-! ## A109188.P5003003888661888787

`A163865(n+1)-A002426(n+1)`
-/

namespace A109188.P5003003888661888787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163865 (n + 1) - A002426 (n + 1)

end

end A109188.P5003003888661888787

namespace A109188

/-- `A163865(n+1)-A002426(n+1)` -/
def P5003003888661888787.Spec : Prop :=
  ∀ n, P5003003888661888787.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P14171503688203953894

`(n+1)*A305161(∑[n+3])`
-/

namespace A109188.P14171503688203953894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A305161 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109188.P14171503688203953894

namespace A109188

/-- `(n+1)*A305161(∑[n+3])` -/
def P14171503688203953894.Spec : Prop :=
  ∀ n, P14171503688203953894.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P7166868240385993706

`(n+1)*A094531(∑[n])`
-/

namespace A109188.P7166868240385993706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A094531 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109188.P7166868240385993706

namespace A109188

/-- `(n+1)*A094531(∑[n])` -/
def P7166868240385993706.Spec : Prop :=
  ∀ n, P7166868240385993706.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P4120717702565662419

`(n+1)*A111960(∑[n])`
-/

namespace A109188.P4120717702565662419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A111960 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109188.P4120717702565662419

namespace A109188

/-- `(n+1)*A111960(∑[n])` -/
def P4120717702565662419.Spec : Prop :=
  ∀ n, P4120717702565662419.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P16685482576887848732

`(n+1)*A114422(∑[n])`
-/

namespace A109188.P16685482576887848732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A114422 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109188.P16685482576887848732

namespace A109188

/-- `(n+1)*A114422(∑[n])` -/
def P16685482576887848732.Spec : Prop :=
  ∀ n, P16685482576887848732.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P9122267386405201597

`(n+1)*A115990(∑[n])`
-/

namespace A109188.P9122267386405201597
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A115990 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109188.P9122267386405201597

namespace A109188

/-- `(n+1)*A115990(∑[n])` -/
def P9122267386405201597.Spec : Prop :=
  ∀ n, P9122267386405201597.a n = A109188 (n + 1)

end A109188

/-! ## A109188.P8528121359121543925

`(n+1)*A158793(∑[n])`
-/

namespace A109188.P8528121359121543925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A158793 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109188.P8528121359121543925

namespace A109188

/-- `(n+1)*A158793(∑[n])` -/
def P8528121359121543925.Spec : Prop :=
  ∀ n, P8528121359121543925.a n = A109188 (n + 1)

end A109188

/-!
# A109189: Triangle read by rows: T(n,k) is number of Grand Motzkin paths of length n having k (1,0)-steps at level zero. (A Grand Motzkin path is a path in the half-plane x>=0, starting at (0,0), ending at (n,0) and consisting of steps u=(1,1), d=(1,-1) and h=(1,0).).

The programs for A109189, there is no canonical definition to state claims against.
-/

/-! ## A109189.P16749341320336015522

`A000120(ceil(xor(1, n)/2)*A350212(n))`
-/

namespace A109189.P16749341320336015522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (⌈(Nat.xor 1 n : ℚ) / 2⌉ * A350212 n).toNat

end

end A109189.P16749341320336015522

/-! ## A109189.P12830946972376951208

`A105422(n)*A269624(A119502(n))`
-/

namespace A109189.P12830946972376951208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105422 n * A269624 (A119502 n).toNat

end

end A109189.P12830946972376951208

/-! ## A109189.P8246486500411282816

`A028930(A025581(n)^A106249(n))`
-/

namespace A109189.P8246486500411282816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028930 (SequenceMachineLib.roundAway ((A025581 n : ℚ) ^ (A106249 n : ℤ))).toNat

end

end A109189.P8246486500411282816

/-!
# A109190: Number of (1,0)-steps at level zero in all Grand Motzkin paths of length n.

The programs for A109190, the canonical program `A109190.P17894053808168281911` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109190 has offset 0).

The definition of A109190 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109190.P1184089382355569479

`2*(A188442(n)-a(n-1))` with `a(0)=1`
-/

namespace A109190.P1184089382355569479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (A188442 n - a (n - 1))

end

end A109190.P1184089382355569479

namespace A109190

/-- `2*(A188442(n)-a(n-1))` -/
def P1184089382355569479.Spec : Prop :=
  ∀ n, P1184089382355569479.a n = A109190 n

end A109190

/-! ## A109190.P17894053808168281911

`A111961(n)-A103435(n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A109190

/-- `A111961(n)-A103435(n)` -/
def P17894053808168281911.Spec : Prop :=
  ∀ n, P17894053808168281911.a n = A109190 n

theorem P17894053808168281911.correct : P17894053808168281911.Spec := by
  intro n
  simp only [A109190]

end A109190

/-! ## A109190.P3849829273364408757

`A111961(n)-A000045(n)*A000079(n)`
-/

namespace A109190.P3849829273364408757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111961 n - A000045 n * A000079 n

end

end A109190.P3849829273364408757

namespace A109190

/-- `A111961(n)-A000045(n)*A000079(n)` -/
def P3849829273364408757.Spec : Prop :=
  ∀ n, P3849829273364408757.a n = A109190 n

/-- Found by the tactic `unfold_references`. -/
theorem P3849829273364408757.correct : P3849829273364408757.Spec := by
  intro n
  simp only [A109190, Nat.add_sub_cancel, A109190.P3849829273364408757.a, A109190.P17894053808168281911.a, A000045, A000045.P11838749114346432762.a, A000079, A000079.P10855139691139572931.a, A103435, A103435.P5733607655013083088.a, A111961, A111961.P16461526211303731086.f1, A111961.P16461526211303731086.a, A098615, A098615.P2935660833769635892.f1, A098615.P2935660833769635892.a, A053121, A053121.P3577361133264383159.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A109190

/-! ## A109190.P17545080006904132731

`∑{#}[n, (-1)^(n-#)*C(n, #)*A081696(#)]`
-/

namespace A109190.P17545080006904132731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A081696 k : ℚ)

end

end A109190.P17545080006904132731

namespace A109190

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A081696(#)]` -/
def P17545080006904132731.Spec : Prop :=
  ∀ n, P17545080006904132731.a n = (A109190 n : ℚ)

end A109190

/-! ## A109190.P14851594772882582939

`A109189(∑[n])`
-/

namespace A109190.P14851594772882582939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109189 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109190.P14851594772882582939

namespace A109190

/-- `A109189(∑[n])` -/
def P14851594772882582939.Spec : Prop :=
  ∀ n, P14851594772882582939.a n = A109190 n

end A109190

/-!
# A109191: Triangle read by rows: T(n,k) is number of Grand Motzkin paths of length n having k hills (i.e., ud's starting at level 0). (A Grand Motzkin path is a path in the half-plane x>=0, starting at (0,0), ending at (n,0) and consisting of steps u=(1,1), d=(1,-1) and h=(1,0).).

The programs for A109191, there is no canonical definition to state claims against.
-/

/-! ## A109191.P3123549922541464682

`A261237(A399175(n))`
-/

namespace A109191.P3123549922541464682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261237 (A399175 n).toNat

end

end A109191.P3123549922541464682

/-! ## A109191.P5687167458400473664

`A114294(lt[A346128(n+1), A128210(n+4)])`
-/

namespace A109191.P5687167458400473664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346128 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128210 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114294 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A109191.P5687167458400473664

/-!
# A109192: Number of Grand Motzkin paths of length n and having no hills (i.e., no ud's starting at level 0). (A Grand Motzkin path of length n is a path in the half-plane x >= 0, starting at (0,0), ending at (n,0) and consisting of steps u=(1,1), d=(1,-1) and h=(1,0).)

The programs for A109192, there is no canonical definition to state claims against.
-/

/-! ## A109192.P662872408850120289

`A109191(∑[ceil(n/2)])`
-/

namespace A109192.P662872408850120289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109191 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A109192.P662872408850120289

/-! ## A109192.P10844009891712851010

`A024417(A006189(n))`
-/

namespace A109192.P10844009891712851010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A006189 n).toNat

end

end A109192.P10844009891712851010

/-! ## A109192.P4655988942984690946

`A008626(A172011(n))`
-/

namespace A109192.P4655988942984690946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008626 (A172011 n).toNat

end

end A109192.P4655988942984690946

/-! ## A109192.P6110623228035674239

`A256133(A027826(n))`
-/

namespace A109192.P6110623228035674239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256133 (A027826 n).toNat

end

end A109192.P6110623228035674239

/-!
# A109193: Triangle read by rows: T(n,k) is number of Grand Motzkin paths of length n having k returns to the x-axis (i.e., d or u steps hitting the x-axis).

The programs for A109193, there is no canonical definition to state claims against.
-/

/-! ## A109193.P10019808311051609544

`A000079(A055087(n))*A097612(n)`
-/

namespace A109193.P10019808311051609544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A055087 n).toNat * A097612 n

end

end A109193.P10019808311051609544

/-! ## A109193.P10000597123338175988

`A059268(A091018(n))*A097612(n)`
-/

namespace A109193.P10000597123338175988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (A091018 n).toNat * A097612 n

end

end A109193.P10000597123338175988

/-!
# A109194: Number of returns to the x-axis (i.e., d or u steps hitting the x-axis) in all Grand Motzkin paths of length n. (A Grand Motzkin path of length n is a path in the half-plane x>=0, starting at (0,0), ending at (n,0) and consisting of steps u=(1,1), d=(1,-1) and h=(1,0).).

The programs for A109194, the canonical program `A109194.P14607615481129183684` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109194 has offset 2).

The definition of A109194 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 209 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A109194.P2392276351490338337

`2*A109196(n+2)`
-/

namespace A109194.P2392276351490338337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A109196 (n + 2)

end

end A109194.P2392276351490338337

namespace A109194

/-- `2*A109196(n+2)` -/
def P2392276351490338337.Spec : Prop :=
  ∀ n, P2392276351490338337.a n = A109194 (n + 2)

end A109194

/-! ## A109194.P14607615481129183684

`A275289(3+n)+A055218(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A109194

/-- `A275289(3+n)+A055218(n)` -/
def P14607615481129183684.Spec : Prop :=
  ∀ n, P14607615481129183684.a n = A109194 (n + 2)

theorem P14607615481129183684.correct : P14607615481129183684.Spec := by
  intro n
  simp only [A109194, Nat.add_sub_cancel]

end A109194

/-! ## A109194.P17538215075882665941

`A046717(n+2)-A002426(n+2)`
-/

namespace A109194.P17538215075882665941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046717 (n + 2) - A002426 (n + 2)

end

end A109194.P17538215075882665941

namespace A109194

/-- `A046717(n+2)-A002426(n+2)` -/
def P17538215075882665941.Spec : Prop :=
  ∀ n, P17538215075882665941.a n = A109194 (n + 2)

end A109194

/-! ## A109194.P12239525669434427117

`2*(A055218(n)-A057585(n+1))`
-/

namespace A109194.P12239525669434427117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A055218 n - A057585 (n + 1))

end

end A109194.P12239525669434427117

namespace A109194

/-- `2*(A055218(n)-A057585(n+1))` -/
def P12239525669434427117.Spec : Prop :=
  ∀ n, P12239525669434427117.a n = A109194 (n + 2)

end A109194

/-! ## A109194.P8947934076328862143

`2*(A275289(n+3)+A057585(n+1))`
-/

namespace A109194.P8947934076328862143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A275289 (n + 3) + A057585 (n + 1))

end

end A109194.P8947934076328862143

namespace A109194

/-- `2*(A275289(n+3)+A057585(n+1))` -/
def P8947934076328862143.Spec : Prop :=
  ∀ n, P8947934076328862143.a n = A109194 (n + 2)

end A109194

/-! ## A109194.P8199547118991278144

`2*(A081251(n+1)-∑[A005717(n+1)])`
-/

namespace A109194.P8199547118991278144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A081251 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A109194.P8199547118991278144

namespace A109194

/-- `2*(A081251(n+1)-∑[A005717(n+1)])` -/
def P8199547118991278144.Spec : Prop :=
  ∀ n, P8199547118991278144.a n = A109194 (n + 2)

end A109194

/-!
# A109195: Triangle read by rows: T(n,k) is number of Grand Motzkin paths of length n having k returns to the x-axis from above (i.e., d steps hitting the x-axis).

The programs for A109195, there is no canonical definition to state claims against.
-/

/-! ## A109195.P12635361535732012495

`A122896(comp[n²]+n)`
-/

namespace A109195.P12635361535732012495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122896 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)

end

end A109195.P12635361535732012495

/-! ## A109195.P8921293671129138043

`A064189(2*n-floor(sqrt(n)))`
-/

namespace A109195.P8921293671129138043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064189 (2 * n - Nat.sqrt n)

end

end A109195.P8921293671129138043

/-! ## A109195.P1002632914243691436

`A026300(A056943(comp[n²]+n))`
-/

namespace A109195.P1002632914243691436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026300 (A056943 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n)).toNat

end

end A109195.P1002632914243691436

/-!
# A109196: Number of returns to the x-axis from above (i.e., d steps hitting the x-axis) in all Grand Motzkin paths of length n.

The programs for A109196, the canonical program `A109196.P10916885654328462370` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A109196 has offset 2).

The definition of A109196 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A109194, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A109196.P10916885654328462370

`1/2*A109194(n+2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A109196

/-- `1/2*A109194(n+2)` -/
def P10916885654328462370.Spec : Prop :=
  ∀ n, P10916885654328462370.a n = (A109196 (n + 2) : ℚ)

end A109196

/-! ## A109196.P14525525533467038286

`A109194(2+n)/2`
-/

namespace A109196.P14525525533467038286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109194 (2 + n) : ℚ) / 2

end

end A109196.P14525525533467038286

namespace A109196

/-- `A109194(2+n)/2` -/
def P14525525533467038286.Spec : Prop :=
  ∀ n, P14525525533467038286.a n = (A109196 (n + 2) : ℚ)

end A109196

/-! ## A109196.P12603040276115903367

`A330796(1+n)-a(n-1)` with `a(0)=1`
-/

namespace A109196.P12603040276115903367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A330796 (1 + n) - a (n - 1)

end

end A109196.P12603040276115903367

namespace A109196

/-- `A330796(1+n)-a(n-1)` -/
def P12603040276115903367.Spec : Prop :=
  ∀ n, P12603040276115903367.a n = A109196 (n + 2)

end A109196

/-! ## A109196.P1283983585796552851

`A187306(n)+3*a(n-1)` with `a(0)=1`
-/

namespace A109196.P1283983585796552851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A187306 n + 3 * a (n - 1)

end

end A109196.P1283983585796552851

namespace A109196

/-- `A187306(n)+3*a(n-1)` -/
def P1283983585796552851.Spec : Prop :=
  ∀ n, P1283983585796552851.a n = A109196 (n + 2)

end A109196

/-! ## A109196.P8436614635573738624

`record[A330796(n)-a(n-1)]` with `a(0)=1, a(1)=-2, a(2)=3`
-/

namespace A109196.P8436614635573738624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 3] fun n f1 =>
  A330796 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A109196.P8436614635573738624

namespace A109196

/-- `record[A330796(n)-a(n-1)]` -/
def P8436614635573738624.Spec : Prop :=
  ∀ n, P8436614635573738624.a n = A109196 (n + 2)

end A109196

/-! ## A109196.P8869745210968474476

`A055218(n)-A057585(n+1)`
-/

namespace A109196.P8869745210968474476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055218 n - A057585 (n + 1)

end

end A109196.P8869745210968474476

namespace A109196

/-- `A055218(n)-A057585(n+1)` -/
def P8869745210968474476.Spec : Prop :=
  ∀ n, P8869745210968474476.a n = A109196 (n + 2)

end A109196

/-! ## A109196.P11351790187997728466

`A015518(n+2)-A113682(n+1)`
-/

namespace A109196.P11351790187997728466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015518 (n + 2) - A113682 (n + 1)

end

end A109196.P11351790187997728466

namespace A109196

/-- `A015518(n+2)-A113682(n+1)` -/
def P11351790187997728466.Spec : Prop :=
  ∀ n, P11351790187997728466.a n = A109196 (n + 2)

end A109196

/-! ## A109196.P9183990771071248603

`A275289(n+3)+A057585(n+1)`
-/

namespace A109196.P9183990771071248603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275289 (n + 3) + A057585 (n + 1)

end

end A109196.P9183990771071248603

namespace A109196

/-- `A275289(n+3)+A057585(n+1)` -/
def P9183990771071248603.Spec : Prop :=
  ∀ n, P9183990771071248603.a n = A109196 (n + 2)

end A109196

/-! ## A109196.P8937599433390151420

`(A275289(n+3)+A055218(n))/2`
-/

namespace A109196.P8937599433390151420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275289 (n + 3) + A055218 n : ℚ) / 2

end

end A109196.P8937599433390151420

namespace A109196

/-- `(A275289(n+3)+A055218(n))/2` -/
def P8937599433390151420.Spec : Prop :=
  ∀ n, P8937599433390151420.a n = (A109196 (n + 2) : ℚ)

end A109196

/-! ## A109196.P13167439430087876704

`A081251(n+1)-∑[A005717(n+1)]`
-/

namespace A109196.P13167439430087876704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081251 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A109196.P13167439430087876704

namespace A109196

/-- `A081251(n+1)-∑[A005717(n+1)]` -/
def P13167439430087876704.Spec : Prop :=
  ∀ n, P13167439430087876704.a n = A109196 (n + 2)

end A109196

/-! ## A109196.P1502015004932419640

`A102839(n+1)-A178834(n)`
-/

namespace A109196.P1502015004932419640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102839 (n + 1) - A178834 n

end

end A109196.P1502015004932419640

namespace A109196

/-- `A102839(n+1)-A178834(n)` -/
def P1502015004932419640.Spec : Prop :=
  ∀ n, P1502015004932419640.a n = A109196 (n + 2)

end A109196

