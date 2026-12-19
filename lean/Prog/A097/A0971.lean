import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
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
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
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
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B007.C000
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
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A097101: Numbers m that are the hypotenuse of exactly 7 distinct integer-sided right triangles, i.e., m^2 can be written as a sum of two squares in 7 ways.

The programs for A097101, the canonical program `A097101.P17642704868951540346` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097101 has offset 1).

The definition of A097101 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 154 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097101.P12800314101321347895

`eq[60, A046109(n)]`
-/

namespace A097101.P12800314101321347895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  60

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046109 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097101.P12800314101321347895

namespace A097101

/-- `eq[60, A046109(n)]` -/
def P12800314101321347895.Spec : Prop :=
  ∀ n, (P12800314101321347895.a n : ℤ) = A097101 (n + 1)

end A097101

/-! ## A097101.P17642704868951540346

`eq[7, A046080(A004277(n))]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A097101

/-- `eq[7, A046080(A004277(n))]` -/
def P17642704868951540346.Spec : Prop :=
  ∀ n, (P17642704868951540346.a n : ℤ) = A097101 (n + 1)

theorem P17642704868951540346.correct : P17642704868951540346.Spec := by
  intro n
  simp only [A097101, Nat.add_sub_cancel]

end A097101

/-! ## A097101.P3729844981217687620

`eq[7, A046080(A028310(n))]`
-/

namespace A097101.P3729844981217687620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046080 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097101.P3729844981217687620

namespace A097101

/-- `eq[7, A046080(A028310(n))]` -/
def P3729844981217687620.Spec : Prop :=
  ∀ n, (P3729844981217687620.a n : ℤ) = A097101 (n + 1)

end A097101

/-! ## A097101.P16098708448090477039

`eq[7, A046080(A008486(n))]`
-/

namespace A097101.P16098708448090477039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046080 (A008486 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097101.P16098708448090477039

namespace A097101

/-- `eq[7, A046080(A008486(n))]` -/
def P16098708448090477039.Spec : Prop :=
  ∀ n, (P16098708448090477039.a n : ℤ) = A097101 (n + 1)

end A097101

/-! ## A097101.P15091869137023539948

`eq[7, A046080(A008574(n))]`
-/

namespace A097101.P15091869137023539948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046080 (A008574 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097101.P15091869137023539948

namespace A097101

/-- `eq[7, A046080(A008574(n))]` -/
def P15091869137023539948.Spec : Prop :=
  ∀ n, (P15091869137023539948.a n : ℤ) = A097101 (n + 1)

end A097101

/-!
# A097102: Numbers m that are the hypotenuse of exactly 13 distinct integer-sided right triangles, i.e., m^2 can be written as a sum of two squares in 13 ways.

The programs for A097102, there is no canonical definition to state claims against.
-/

/-! ## A097102.P12420238824491969018

`A007913(A097244(n+1))`
-/

namespace A097102.P12420238824491969018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A097244 (n + 1)).toNat

end

end A097102.P12420238824491969018

/-! ## A097102.P915524302103385665

`record[A348036(A097103(n+1))]`
-/

namespace A097102.P915524302103385665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348036 (A097103 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097102.P915524302103385665

/-! ## A097102.P9666499258695522021

`A007947(lcm(5, A097244(n+1)))`
-/

namespace A097102.P9666499258695522021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (Int.lcm 5 (A097244 (n + 1)))

end

end A097102.P9666499258695522021

/-!
# A097103: Numbers m that are the hypotenuse of exactly 22 distinct integer-sided right triangles, i.e., m^2 can be written as a sum of two squares in 22 ways.

The programs for A097103, there is no canonical definition to state claims against.
-/

/-! ## A097103.P14444183737067969020

`A175068(A025289(n+1))`
-/

namespace A097103.P14444183737067969020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175068 (A025289 (n + 1)).toNat

end

end A097103.P14444183737067969020

/-! ## A097103.P15952207938876520475

`A025297(A000005(5^n))`
-/

namespace A097103.P15952207938876520475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025297 (A000005 (5 ^ n)).toNat

end

end A097103.P15952207938876520475

/-! ## A097103.P11469187606433773162

`A025289(A032551(n+1)+1)`
-/

namespace A097103.P11469187606433773162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025289 (A032551 (n + 1) + 1).toNat

end

end A097103.P11469187606433773162

/-!
# A097104: Start with positive integers in order. At m-th iteration, let a(k) become a(k-1) for m+1<=k<=p_m and let a(m) become a(p_m), where p_m is the m-th prime. Record the limiting sequence.

The programs for A097104, there is no canonical definition to state claims against.
-/

/-! ## A097104.P16797660502139949909

`fo[A100353(n+1)-1]+1`
-/

namespace A097104.P16797660502139949909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100353 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A097104.P16797660502139949909

/-!
# A097106: a(n) = (Smallest prime power >= n) - (greatest prime power <= n).

The programs for A097106, the canonical program `A097106.P14132093488680178125` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097106 has offset 1).

The definition of A097106 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097106.P14088976533453040482

`A000015(n+1)-A031218(n+1)`
-/

namespace A097106.P14088976533453040482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) - A031218 (n + 1)

end

end A097106.P14088976533453040482

namespace A097106

/-- `A000015(n+1)-A031218(n+1)` -/
def P14088976533453040482.Spec : Prop :=
  ∀ n, P14088976533453040482.a n = A097106 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14088976533453040482.correct : P14088976533453040482.Spec := by
  intro n
  simp only [A097106, Nat.add_sub_cancel, A097106.P14088976533453040482.a, A097106.P14132093488680178125.a, A000015, A000015.P2530082583010810879.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A031218, A031218.P11079871404618641815.a, A057820, A057820.P915405789854175386.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097106

/-! ## A097106.P6745867876957261146

`A378457(n+1)+A378370(n+1)`
-/

namespace A097106.P6745867876957261146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378457 (n + 1) + A378370 (n + 1)

end

end A097106.P6745867876957261146

namespace A097106

/-- `A378457(n+1)+A378370(n+1)` -/
def P6745867876957261146.Spec : Prop :=
  ∀ n, P6745867876957261146.a n = A097106 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6745867876957261146.correct : P6745867876957261146.Spec := by
  intro n
  simp only [A097106, Nat.add_sub_cancel, A097106.P6745867876957261146.a, A097106.P14132093488680178125.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A057820, A057820.P915405789854175386.a, A378370, A378370.P12947003761999164007.a, A378457, A378457.P16628396355233593541.a, A000015, A000015.P2530082583010810879.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A276781, A276781.P2604158077506703315.a, A000079, A000079.P10855139691139572931.a, A031218, A031218.P11079871404618641815.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A065515, A065515.P15129427044826637405.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097106

/-! ## A097106.P16153896967032415129

`A000015(n+1)-(n+1-A378457(n+1))`
-/

namespace A097106.P16153896967032415129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) - ((n + 1 : ℤ) - A378457 (n + 1))

end

end A097106.P16153896967032415129

namespace A097106

/-- `A000015(n+1)-(n+1-A378457(n+1))` -/
def P16153896967032415129.Spec : Prop :=
  ∀ n, P16153896967032415129.a n = A097106 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16153896967032415129.correct : P16153896967032415129.Spec := by
  intro n
  simp only [A097106, Nat.add_sub_cancel, A097106.P16153896967032415129.a, A097106.P14132093488680178125.a, A000015, A000015.P2530082583010810879.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A057820, A057820.P915405789854175386.a, A378457, A378457.P16628396355233593541.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A031218, A031218.P11079871404618641815.a, A276781, A276781.P2604158077506703315.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A065515, A065515.P15129427044826637405.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097106

/-! ## A097106.P15121286602632324427

`(A377780(n)+a(n-1))%A052125(n+1)` with `a(0)=0`
-/

namespace A097106.P15121286602632324427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (A377780 n + a (n - 1)) (A052125 (n + 1))

end

end A097106.P15121286602632324427

namespace A097106

/-- `(A377780(n)+a(n-1))%A052125(n+1)` -/
def P15121286602632324427.Spec : Prop :=
  ∀ n, P15121286602632324427.a n = A097106 (n + 1)

end A097106

/-! ## A097106.P11052964962053496466

`A000015(n+1)-A000961(A065515(n+1))`
-/

namespace A097106.P11052964962053496466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) - A000961 (A065515 (n + 1)).toNat

end

end A097106.P11052964962053496466

namespace A097106

/-- `A000015(n+1)-A000961(A065515(n+1))` -/
def P11052964962053496466.Spec : Prop :=
  ∀ n, P11052964962053496466.a n = A097106 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11052964962053496466.correct : P11052964962053496466.Spec := by
  intro n
  simp only [A097106, Nat.add_sub_cancel, A097106.P11052964962053496466.a, A097106.P14132093488680178125.a, A000015, A000015.P2530082583010810879.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A057820, A057820.P915405789854175386.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A031218, A031218.P11079871404618641815.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097106

/-! ## A097106.P12561827529312488392

`A377780(A031218(n+1))-A377780(n+1)`
-/

namespace A097106.P12561827529312488392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377780 (A031218 (n + 1)).toNat - A377780 (n + 1)

end

end A097106.P12561827529312488392

namespace A097106

/-- `A377780(A031218(n+1))-A377780(n+1)` -/
def P12561827529312488392.Spec : Prop :=
  ∀ n, P12561827529312488392.a n = A097106 (n + 1)

end A097106

/-! ## A097106.P4795716612843704052

`A000015(n+1)-A000961(A025528(n+1)+1)`
-/

namespace A097106.P4795716612843704052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) - A000961 (A025528 (n + 1) + 1).toNat

end

end A097106.P4795716612843704052

namespace A097106

/-- `A000015(n+1)-A000961(A025528(n+1)+1)` -/
def P4795716612843704052.Spec : Prop :=
  ∀ n, P4795716612843704052.a n = A097106 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4795716612843704052.correct : P4795716612843704052.Spec := by
  intro n
  simp only [A097106, Nat.add_sub_cancel, A097106.P4795716612843704052.a, A097106.P14132093488680178125.a, A000015, A000015.P2530082583010810879.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A057820, A057820.P915405789854175386.a, A000079, A000079.P10855139691139572931.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A031218, A031218.P11079871404618641815.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A065515, A065515.P15129427044826637405.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a, A073491, A073491.P11977570695969770324.f1, A073491.P11977570695969770324.f2, A073491.P11977570695969770324.a, A340363, A340363.P15438000431600784952.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097106

/-! ## A097106.P14132093488680178125

`(1-A010055(n+1))*A057820(A025528(n+1)+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A097106

/-- `(1-A010055(n+1))*A057820(A025528(n+1)+1)` -/
def P14132093488680178125.Spec : Prop :=
  ∀ n, P14132093488680178125.a n = A097106 (n + 1)

theorem P14132093488680178125.correct : P14132093488680178125.Spec := by
  intro n
  simp only [A097106, Nat.add_sub_cancel]

end A097106

/-! ## A097106.P13686673305667188604

`A000015(n+1)-A136623(A000015(n+2))`
-/

namespace A097106.P13686673305667188604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) - A136623 (A000015 (n + 2)).toNat

end

end A097106.P13686673305667188604

namespace A097106

/-- `A000015(n+1)-A136623(A000015(n+2))` -/
def P13686673305667188604.Spec : Prop :=
  ∀ n, P13686673305667188604.a n = A097106 (n + 1)

end A097106

/-! ## A097106.P17946022673081937669

`A188666(A031218(n+1)+n)-A031218(n+1)`
-/

namespace A097106.P17946022673081937669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188666 (A031218 (n + 1) + (n : ℤ)).toNat - A031218 (n + 1)

end

end A097106.P17946022673081937669

namespace A097106

/-- `A188666(A031218(n+1)+n)-A031218(n+1)` -/
def P17946022673081937669.Spec : Prop :=
  ∀ n, P17946022673081937669.a n = A097106 (n + 1)

end A097106

/-! ## A097106.P10616535981520516623

`A188666(2*n+1)-A031218(n+1)`
-/

namespace A097106.P10616535981520516623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188666 (2 * n + 1) - A031218 (n + 1)

end

end A097106.P10616535981520516623

namespace A097106

/-- `A188666(2*n+1)-A031218(n+1)` -/
def P10616535981520516623.Spec : Prop :=
  ∀ n, P10616535981520516623.a n = A097106 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10616535981520516623.correct : P10616535981520516623.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097106] [A097106.P10616535981520516623.a, A097106.P14132093488680178125.a] [A010055, A010055.P13257247064813316035.f1, A010055.P13257247064813316035.a, A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A031218, A031218.P11079871404618641815.a, A057820, A057820.P915405789854175386.a, A188666, A188666.P7671169508487719153.a, A000015, A000015.P2530082583010810879.a, A000961, A000961.P15008477845107890738.f1, A000961.P15008477845107890738.f2, A000961.P15008477845107890738.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a, A065515, A065515.P15129427044826637405.a, A000079, A000079.P10855139691139572931.a, A061345, A061345.P12671314331313567408.f1, A061345.P12671314331313567408.a, A081061, A081061.P11142281922485975947.f1, A081061.P11142281922485975947.a, A374134, A374134.P15663071369572716484.f1, A374134.P15663071369572716484.a]

end A097106

/-! ## A097106.P15395861831347785399

`A188666(2*n+1)-A136623(A188666(2*(n+1)))`
-/

namespace A097106.P15395861831347785399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188666 (2 * n + 1) - A136623 (A188666 (2 * (n + 1))).toNat

end

end A097106.P15395861831347785399

namespace A097106

/-- `A188666(2*n+1)-A136623(A188666(2*(n+1)))` -/
def P15395861831347785399.Spec : Prop :=
  ∀ n, P15395861831347785399.a n = A097106 (n + 1)

end A097106

/-!
# A097108: If a geodesic dome is made by dividing each triangle of an icosahedron into n^2 identical equilateral triangles and the vertices of those newly created triangles are pushed out from the center to lie on the surface of the sphere in which the icosahedron is inscribed, then this sequence gives the number of different strut lengths that are required to build the dome.

The programs for A097108, the canonical program `A097108.P4330082700137531632` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097108 has offset 1).

The definition of A097108 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097108.P4330082700137531632

`ogf((1+2x+3x^2+4x^3+5x^4+3x^5+4x^6+2x^7)/(1-2x^3+2x^9-x^12))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097108

/-- `ogf((1+2x+3x^2+4x^3+5x^4+3x^5+4x^6+2x^7)/(1-2x^3+2x^9-x^12))` -/
def P4330082700137531632.Spec : Prop :=
  ∀ n, P4330082700137531632.a n = A097108 (n + 1)

theorem P4330082700137531632.correct : P4330082700137531632.Spec := by
  intro n
  simp only [A097108, Nat.add_sub_cancel]

end A097108

/-! ## A097108.P5400944798271563091

`A000601(n)-A181120(A130481(n))`
-/

namespace A097108.P5400944798271563091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000601 n - A181120 (A130481 n).toNat

end

end A097108.P5400944798271563091

namespace A097108

/-- `A000601(n)-A181120(A130481(n))` -/
def P5400944798271563091.Spec : Prop :=
  ∀ n, P5400944798271563091.a n = A097108 (n + 1)

end A097108

/-! ## A097108.P280601123035423179

`∑[A001399(n)]-A181120(A130481(n))`
-/

namespace A097108.P280601123035423179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A181120 (A130481 n).toNat

end

end A097108.P280601123035423179

namespace A097108

/-- `∑[A001399(n)]-A181120(A130481(n))` -/
def P280601123035423179.Spec : Prop :=
  ∀ n, P280601123035423179.a n = A097108 (n + 1)

end A097108

/-! ## A097108.P12248368327226943478

`A181120(n+3)-A181120(A130481(n))`
-/

namespace A097108.P12248368327226943478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181120 (n + 3) - A181120 (A130481 n).toNat

end

end A097108.P12248368327226943478

namespace A097108

/-- `A181120(n+3)-A181120(A130481(n))` -/
def P12248368327226943478.Spec : Prop :=
  ∀ n, P12248368327226943478.a n = A097108 (n + 1)

end A097108

/-! ## A097108.P518076086388546186

`∑[floor(n/2)+1]-A142150(A008747(n))`
-/

namespace A097108.P518076086388546186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A142150 (A008747 n).toNat

end

end A097108.P518076086388546186

namespace A097108

/-- `∑[floor(n/2)+1]-A142150(A008747(n))` -/
def P518076086388546186.Spec : Prop :=
  ∀ n, P518076086388546186.a n = A097108 (n + 1)

end A097108

/-! ## A097108.P8677336532296027678

`A186101(∑[A028242(n)])+A110654(n)`
-/

namespace A097108.P8677336532296027678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186101 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A110654 n

end

end A097108.P8677336532296027678

namespace A097108

/-- `A186101(∑[A028242(n)])+A110654(n)` -/
def P8677336532296027678.Spec : Prop :=
  ∀ n, P8677336532296027678.a n = A097108 (n + 1)

end A097108

/-! ## A097108.P6110023367862633732

`A186101(∑[A028242(n)])+A004526(n+1)`
-/

namespace A097108.P6110023367862633732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186101 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + A004526 (n + 1)

end

end A097108.P6110023367862633732

namespace A097108

/-- `A186101(∑[A028242(n)])+A004526(n+1)` -/
def P6110023367862633732.Spec : Prop :=
  ∀ n, P6110023367862633732.a n = A097108 (n + 1)

end A097108

/-!
# A097109: G.f.: s(2)^2*s(3)^3/(s(1)*s(6)^2), where s(k) = eta(q^k) and eta(q) is Dedekind's function, cf. A010815.

The programs for A097109, there is no canonical definition to state claims against.
-/

/-! ## A097109.P2713938048857856496

`A226535(n)/3^(n%2)`
-/

namespace A097109.P2713938048857856496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (3 ^ (n % 2) : ℚ)

end

end A097109.P2713938048857856496

/-! ## A097109.P18121670226621381771

`A033716(n)/A057079(n)`
-/

namespace A097109.P18121670226621381771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033716 n : ℚ) / (A057079 n : ℚ)

end

end A097109.P18121670226621381771

/-! ## A097109.P10415701043956344754

`A033716(n)/A132954(n)`
-/

namespace A097109.P10415701043956344754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033716 n : ℚ) / (A132954 n : ℚ)

end

end A097109.P10415701043956344754

/-! ## A097109.P12930097969470015050

`A226535(n)/A010684(n)`
-/

namespace A097109.P12930097969470015050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (A010684 n : ℚ)

end

end A097109.P12930097969470015050

/-! ## A097109.P17882554328024942866

`A115978(n)/A131713(n)`
-/

namespace A097109.P17882554328024942866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115978 n : ℚ) / (A131713 n : ℚ)

end

end A097109.P17882554328024942866

/-! ## A097109.P3482444096201501465

`A226535(n)/A167817(n)`
-/

namespace A097109.P3482444096201501465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (A167817 n : ℚ)

end

end A097109.P3482444096201501465

/-! ## A097109.P11560303407865329662

`A226535(n)/A073575(n+1)`
-/

namespace A097109.P11560303407865329662
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (A073575 (n + 1) : ℚ)

end

end A097109.P11560303407865329662

/-! ## A097109.P15637561642981195475

`A226535(n)/A287765(n+1)`
-/

namespace A097109.P15637561642981195475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (A287765 (n + 1) : ℚ)

end

end A097109.P15637561642981195475

/-! ## A097109.P14653982580302456492

`A226535(n)/(2-A033999(n))`
-/

namespace A097109.P14653982580302456492
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (2 - A033999 n : ℚ)

end

end A097109.P14653982580302456492

/-! ## A097109.P1265855603815181920

`A226535(n)/A151044(Δ[A008619(n)])`
-/

namespace A097109.P1265855603815181920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (A151044 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A097109.P1265855603815181920

/-! ## A097109.P14636836344540685722

`A226535(n)/A226535(Δ[A008619(n)])`
-/

namespace A097109.P14636836344540685722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226535 n : ℚ) / (A226535 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A097109.P14636836344540685722

/-! ## A097109.P12192369013896811041

`A005928(n)/A004011(n)*A096727(n)`
-/

namespace A097109.P12192369013896811041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005928 n : ℚ) / (A004011 n : ℚ) * (A096727 n : ℚ)

end

end A097109.P12192369013896811041

/-! ## A097109.P1829087252827800024

`A121443(n+1)/A124449(n+1)*A005928(n)`
-/

namespace A097109.P1829087252827800024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121443 (n + 1) : ℚ) / (A124449 (n + 1) : ℚ) * (A005928 n : ℚ)

end

end A097109.P1829087252827800024

/-! ## A097109.P1573399361449872466

`A005928(n)/A005928(Δ[A004526(n)])`
-/

namespace A097109.P1573399361449872466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005928 n : ℚ) / (A005928 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A097109.P1573399361449872466

/-!
# A097110: Expansion of (1 + 2x - 2x^3) / (1 - 3x^2 + 2x^4).

The programs for A097110, the canonical program `A097110.P16654272147198244145` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097110 has offset 0).

The definition of A097110 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x-2x^3)/(1-3x^2+2x^4))` (program `A097110.P16654272147198244145`, by `A097110.P16654272147198244145.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097110.P16654272147198244145

`ogf((1+2x-2x^3)/(1-3x^2+2x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097110

/-- `ogf((1+2x-2x^3)/(1-3x^2+2x^4))` -/
def P16654272147198244145.Spec : Prop :=
  ∀ n, P16654272147198244145.a n = A097110 n

theorem P16654272147198244145.correct : P16654272147198244145.Spec := by
  intro n
  simp only [A097110]

end A097110

/-! ## A097110.P8303560492558581648

`2^floor((n+2)/2)-1+n%2`
-/

namespace A097110.P8303560492558581648
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n + 2 : ℚ) / 2⌋ : ℤ) - 1 + ((n % 2 : ℕ) : ℚ)

end

end A097110.P8303560492558581648

namespace A097110

/-- `2^floor((n+2)/2)-1+n%2` -/
def P8303560492558581648.Spec : Prop :=
  ∀ n, P8303560492558581648.a n = (A097110 n : ℚ)

end A097110

/-! ## A097110.P2800397386383561413

`a(n-1)+a(n-2)+1-gcd(1+a(n-1), a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A097110.P2800397386383561413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + a (n - 2) + 1 - (Int.gcd (1 + a (n - 1)) (a (n - 2)) : ℤ)

end

end A097110.P2800397386383561413

namespace A097110

/-- `a(n-1)+a(n-2)+1-gcd(1+a(n-1), a(n-2))` -/
def P2800397386383561413.Spec : Prop :=
  ∀ n, P2800397386383561413.a n = A097110 n

end A097110

/-! ## A097110.P6013909291565883576

`3*a(n-2)-2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4`
-/

namespace A097110.P6013909291565883576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3, 4] fun n a =>
  3 * a (n - 2) - 2 * a (n - 4)

end

end A097110.P6013909291565883576

namespace A097110

/-- `3*a(n-2)-2*a(n-4)` -/
def P6013909291565883576.Spec : Prop :=
  ∀ n, P6013909291565883576.a n = A097110 n

/-- Found by the tactic `generating_function`. -/
theorem P6013909291565883576.correct : P6013909291565883576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097110, Nat.add_sub_cancel, A097110.P6013909291565883576.a, A097110.P16654272147198244145.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097110

/-! ## A097110.P7600414264459882214

`∑{#}[n, C(floor(n/2), floor(#/2))]`
-/

namespace A097110.P7600414264459882214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ⌊(n : ℚ) / 2⌋.toNat ⌊(k : ℚ) / 2⌋.toNat

end

end A097110.P7600414264459882214

namespace A097110

/-- `∑{#}[n, C(floor(n/2), floor(#/2))]` -/
def P7600414264459882214.Spec : Prop :=
  ∀ n, (P7600414264459882214.a n : ℤ) = A097110 n

end A097110

/-! ## A097110.P17363784838426988763

`∏[gcd(2, n)]-log2(gcd(2, n))`
-/

namespace A097110.P17363784838426988763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) - Real.logb 2 (Nat.gcd 2 n : ℝ)

end

end A097110.P17363784838426988763

namespace A097110

/-- `∏[gcd(2, n)]-log2(gcd(2, n))` -/
def P17363784838426988763.Spec : Prop :=
  ∀ n, P17363784838426988763.a n = (A097110 n : ℝ)

end A097110

/-! ## A097110.P8460013127062008352

`∏[char[2*n]+1]-char[2*n]`
-/

namespace A097110.P8460013127062008352
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((if ∃ j, f3 j = n then 1 else 0 : ℕ) : ℤ)

end

end A097110.P8460013127062008352

namespace A097110

/-- `∏[char[2*n]+1]-char[2*n]` -/
def P8460013127062008352.Spec : Prop :=
  ∀ n, P8460013127062008352.a n = A097110 n

end A097110

/-! ## A097110.P15055927621675761203

`a(n-2)+2^floor(n/2)` with `a(0)=1, a(1)=2`
-/

namespace A097110.P15055927621675761203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A097110.P15055927621675761203

namespace A097110

/-- `a(n-2)+2^floor(n/2)` -/
def P15055927621675761203.Spec : Prop :=
  ∀ n, P15055927621675761203.a n = (A097110 n : ℚ)

end A097110

/-! ## A097110.P7961172168582034904

`(n+1)%2+2*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A097110.P7961172168582034904
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n + 1) % 2 + 2 * a (n - 2)

end

end A097110.P7961172168582034904

namespace A097110

/-- `(n+1)%2+2*a(n-2)` -/
def P7961172168582034904.Spec : Prop :=
  ∀ n, (P7961172168582034904.a n : ℤ) = A097110 n

/-- Found by the tactic `generating_function`. -/
theorem P7961172168582034904.correct : P7961172168582034904.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097110, Nat.add_sub_cancel, A097110.P7961172168582034904.a, A097110.P16654272147198244145.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097110

/-! ## A097110.P16184238190377047436

`2*a(n-2)-(1-n)%2` with `a(0)=1, a(1)=2`
-/

namespace A097110.P16184238190377047436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 2) - Int.tmod (1 - (n : ℤ)) 2

end

end A097110.P16184238190377047436

namespace A097110

/-- `2*a(n-2)-(1-n)%2` -/
def P16184238190377047436.Spec : Prop :=
  ∀ n, P16184238190377047436.a n = A097110 n

end A097110

/-! ## A097110.P8473201534254691436

`and(1, n+1)+2*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A097110.P8473201534254691436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.land 1 (n + 1) + 2 * a (n - 2)

end

end A097110.P8473201534254691436

namespace A097110

/-- `and(1, n+1)+2*a(n-2)` -/
def P8473201534254691436.Spec : Prop :=
  ∀ n, (P8473201534254691436.a n : ℤ) = A097110 n

end A097110

/-! ## A097110.P13790207790133718941

`floor(a(n-2)+a(n-2)+a(n-2)%2)` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A097110.P13790207790133718941
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (a (n - 2) + a (n - 2) % 2)

end

end A097110.P13790207790133718941

namespace A097110

/-- `floor(a(n-2)+a(n-2)+a(n-2)%2)` -/
def P13790207790133718941.Spec : Prop :=
  ∀ n, (P13790207790133718941.a n : ℤ) = A097110 n

/-- Found by the tactic `generating_function`. -/
theorem P13790207790133718941.correct : P13790207790133718941.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097110, Nat.add_sub_cancel, A097110.P13790207790133718941.a, A097110.P16654272147198244145.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097110

/-! ## A097110.P11871083952252586891

`A106624(xor(1, n+2))`
-/

namespace A097110.P11871083952252586891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106624 (Nat.xor 1 (n + 2))

end

end A097110.P11871083952252586891

namespace A097110

/-- `A106624(xor(1, n+2))` -/
def P11871083952252586891.Spec : Prop :=
  ∀ n, P11871083952252586891.a n = A097110 n

end A097110

/-! ## A097110.P3778352197520036679

`∑[A094024(abs(1-n))]`
-/

namespace A097110.P3778352197520036679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094024 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097110.P3778352197520036679

namespace A097110

/-- `∑[A094024(abs(1-n))]` -/
def P3778352197520036679.Spec : Prop :=
  ∀ n, P3778352197520036679.a n = A097110 n

end A097110

/-! ## A097110.P13891711384155313230

`abs(1-a(n-1)*A280193(n))` with `a(0)=1`
-/

namespace A097110.P13891711384155313230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |1 - a (n - 1) * A280193 n|

end

end A097110.P13891711384155313230

namespace A097110

/-- `abs(1-a(n-1)*A280193(n))` -/
def P13891711384155313230.Spec : Prop :=
  ∀ n, P13891711384155313230.a n = A097110 n

end A097110

/-! ## A097110.P653374071571012298

`xor(A000035(n), A086341(n))`
-/

namespace A097110.P653374071571012298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000035 n) (A086341 n)

end

end A097110.P653374071571012298

namespace A097110

/-- `xor(A000035(n), A086341(n))` -/
def P653374071571012298.Spec : Prop :=
  ∀ n, P653374071571012298.a n = A097110 n

end A097110

/-! ## A097110.P11012558927374638330

`∩[A107684(n), A272919(n+1)]`
-/

namespace A097110.P11012558927374638330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272919 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097110.P11012558927374638330

namespace A097110

/-- `∩[A107684(n), A272919(n+1)]` -/
def P11012558927374638330.Spec : Prop :=
  ∀ n, (P11012558927374638330.a n : ℤ) = A097110 n

end A097110

/-! ## A097110.P17416836157351418646

`∩[A107684(n+1)-1, A107684(n+1)]`
-/

namespace A097110.P17416836157351418646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107684 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107684 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097110.P17416836157351418646

namespace A097110

/-- `∩[A107684(n+1)-1, A107684(n+1)]` -/
def P17416836157351418646.Spec : Prop :=
  ∀ n, (P17416836157351418646.a n : ℤ) = A097110 n

end A097110

/-! ## A097110.P8627855174616982278

`(A072345(n+1)-A059841(n))*A072345(n)`
-/

namespace A097110.P8627855174616982278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A072345 (n + 1) - A059841 n) * A072345 n

end

end A097110.P8627855174616982278

namespace A097110

/-- `(A072345(n+1)-A059841(n))*A072345(n)` -/
def P8627855174616982278.Spec : Prop :=
  ∀ n, P8627855174616982278.a n = A097110 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8627855174616982278.correct : P8627855174616982278.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097110] [A097110.P8627855174616982278.a, A097110.P16654272147198244145.a] [A059841, A059841.P7264174615531153985.a, A072345, A072345.P14018415858760845876.a]

end A097110

/-! ## A097110.P15871273485708512446

`(A072345(n+1)-A000035(n+1))*A072345(n)`
-/

namespace A097110.P15871273485708512446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A072345 (n + 1) - A000035 (n + 1)) * A072345 n

end

end A097110.P15871273485708512446

namespace A097110

/-- `(A072345(n+1)-A000035(n+1))*A072345(n)` -/
def P15871273485708512446.Spec : Prop :=
  ∀ n, P15871273485708512446.a n = A097110 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15871273485708512446.correct : P15871273485708512446.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097110] [A097110.P15871273485708512446.a, A097110.P16654272147198244145.a] [A000035, A000035.P2023072528413494694.a, A072345, A072345.P14018415858760845876.a]

end A097110

/-!
# A097111: Expansion of (1 + 3x - 2x^2 - 12x^3)/(1 - 9x^2 + 20x^4).

The programs for A097111, the canonical program `A097111.P5730656936810080109` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097111 has offset 0).

The definition of A097111 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x-2x^2-12x^3)/(1-9x^2+20x^4))` (program `A097111.P5730656936810080109`, by `A097111.P5730656936810080109.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097111.P3233030524225387878

`∑{#}[n, C(floor(n/2), floor(#/2))*2^#]`
-/

namespace A097111.P3233030524225387878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ⌊(n : ℚ) / 2⌋.toNat ⌊(k : ℚ) / 2⌋.toNat * 2 ^ k

end

end A097111.P3233030524225387878

namespace A097111

/-- `∑{#}[n, C(floor(n/2), floor(#/2))*2^#]` -/
def P3233030524225387878.Spec : Prop :=
  ∀ n, (P3233030524225387878.a n : ℤ) = A097111 n

end A097111

/-! ## A097111.P294302812129316628

`9*a(n-2)-20*a(n-4)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15`
-/

namespace A097111.P294302812129316628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 7, 15] fun n a =>
  9 * a (n - 2) - 20 * a (n - 4)

end

end A097111.P294302812129316628

namespace A097111

/-- `9*a(n-2)-20*a(n-4)` -/
def P294302812129316628.Spec : Prop :=
  ∀ n, P294302812129316628.a n = A097111 n

/-- Found by the tactic `generating_function`. -/
theorem P294302812129316628.correct : P294302812129316628.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097111, Nat.add_sub_cancel, A097111.P294302812129316628.a, A097111.P5730656936810080109.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097111

/-! ## A097111.P5730656936810080109

`ogf((1+3x-2x^2-12x^3)/(1-9x^2+20x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097111

/-- `ogf((1+3x-2x^2-12x^3)/(1-9x^2+20x^4))` -/
def P5730656936810080109.Spec : Prop :=
  ∀ n, P5730656936810080109.a n = A097111 n

theorem P5730656936810080109.correct : P5730656936810080109.Spec := by
  intro n
  simp only [A097111]

end A097111

/-! ## A097111.P6049502405064085051

`a(or(1, n-2))+4*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A097111.P6049502405064085051
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (Int.lor 1 ((n : ℤ) - 2)).toNat + 4 * a (n - 2)

end

end A097111.P6049502405064085051

namespace A097111

/-- `a(or(1, n-2))+4*a(n-2)` -/
def P6049502405064085051.Spec : Prop :=
  ∀ n, (P6049502405064085051.a n : ℤ) = A097111 n

end A097111

/-! ## A097111.P8164410828425299675

`∪[A005517(A008486(n)), 3*5^n-2*4^n]`
-/

namespace A097111.P8164410828425299675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005517 (A008486 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * 5 ^ n : ℤ) - (2 * 4 ^ n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097111.P8164410828425299675

namespace A097111

/-- `∪[A005517(A008486(n)), 3*5^n-2*4^n]` -/
def P8164410828425299675.Spec : Prop :=
  ∀ n, (P8164410828425299675.a n : ℤ) = A097111 n

end A097111

/-! ## A097111.P6303845131129717018

`∪[ceil(3*5^(n-1)), A123685(A166136(n+3)-1)]`
-/

namespace A097111.P6303845131129717018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 * (5 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123685 (A166136 (n + 3) - 1).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097111.P6303845131129717018

namespace A097111

/-- `∪[ceil(3*5^(n-1)), A123685(A166136(n+3)-1)]` -/
def P6303845131129717018.Spec : Prop :=
  ∀ n, (P6303845131129717018.a n : ℤ) = A097111 n

end A097111

/-!
# A097112: Expansion of (1+4x-6x^2-36x^3)/(1-19x^2+90x^4).

The programs for A097112, the canonical program `A097112.P4873828978969266036` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097112 has offset 0).

The definition of A097112 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x-6x^2-36x^3)/(1-19x^2+90x^4))` (program `A097112.P4873828978969266036`, by `A097112.P4873828978969266036.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097112.P15715239980168179626

`19*a(n-2)-90*a(n-4)` with `a(0)=1, a(1)=4, a(2)=13, a(3)=40`
-/

namespace A097112.P15715239980168179626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 13, 40] fun n a =>
  19 * a (n - 2) - 90 * a (n - 4)

end

end A097112.P15715239980168179626

namespace A097112

/-- `19*a(n-2)-90*a(n-4)` -/
def P15715239980168179626.Spec : Prop :=
  ∀ n, P15715239980168179626.a n = A097112 n

/-- Found by the tactic `generating_function`. -/
theorem P15715239980168179626.correct : P15715239980168179626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097112, Nat.add_sub_cancel, A097112.P15715239980168179626.a, A097112.P4873828978969266036.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097112

/-! ## A097112.P4873828978969266036

`ogf((1+4x-6x^2-36x^3)/(1-19x^2+90x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097112

/-- `ogf((1+4x-6x^2-36x^3)/(1-19x^2+90x^4))` -/
def P4873828978969266036.Spec : Prop :=
  ∀ n, P4873828978969266036.a n = A097112 n

theorem P4873828978969266036.correct : P4873828978969266036.Spec := by
  intro n
  simp only [A097112]

end A097112

/-! ## A097112.P15020188931313751879

`A215090(A097113(n))`
-/

namespace A097112.P15020188931313751879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215090 (A097113 n).toNat

end

end A097112.P15020188931313751879

namespace A097112

/-- `A215090(A097113(n))` -/
def P15020188931313751879.Spec : Prop :=
  ∀ n, P15020188931313751879.a n = A097112 n

end A097112

/-!
# A097113: Expansion of (1 + 5*x - 12*x^2 - 80*x^3)/(1 - 33*x^2 + 272*x^4).

The programs for A097113, the canonical program `A097113.P9819139465604388575` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097113 has offset 0).

The definition of A097113 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+5x-12x^2-80x^3)/(1-33x^2+272x^4))` (program `A097113.P9819139465604388575`, by `A097113.P9819139465604388575.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097113.P6768967770004558406

`∑{#}[n, C(floor(n/2), floor(#/2))*4^#]`
-/

namespace A097113.P6768967770004558406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ⌊(n : ℚ) / 2⌋.toNat ⌊(k : ℚ) / 2⌋.toNat * 4 ^ k

end

end A097113.P6768967770004558406

namespace A097113

/-- `∑{#}[n, C(floor(n/2), floor(#/2))*4^#]` -/
def P6768967770004558406.Spec : Prop :=
  ∀ n, (P6768967770004558406.a n : ℤ) = A097113 n

end A097113

/-! ## A097113.P4633757685391591821

`33*a(n-2)-272*a(n-4)` with `a(0)=1, a(1)=5, a(2)=21, a(3)=85`
-/

namespace A097113.P4633757685391591821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 21, 85] fun n a =>
  33 * a (n - 2) - 272 * a (n - 4)

end

end A097113.P4633757685391591821

namespace A097113

/-- `33*a(n-2)-272*a(n-4)` -/
def P4633757685391591821.Spec : Prop :=
  ∀ n, P4633757685391591821.a n = A097113 n

/-- Found by the tactic `generating_function`. -/
theorem P4633757685391591821.correct : P4633757685391591821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097113, Nat.add_sub_cancel, A097113.P4633757685391591821.a, A097113.P9819139465604388575.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097113

/-! ## A097113.P9819139465604388575

`ogf((1+5x-12x^2-80x^3)/(1-33x^2+272x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097113

/-- `ogf((1+5x-12x^2-80x^3)/(1-33x^2+272x^4))` -/
def P9819139465604388575.Spec : Prop :=
  ∀ n, P9819139465604388575.a n = A097113 n

theorem P9819139465604388575.correct : P9819139465604388575.Spec := by
  intro n
  simp only [A097113]

end A097113

/-! ## A097113.P1786483903418208984

`A023705(A097112(n))`
-/

namespace A097113.P1786483903418208984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023705 (A097112 n).toNat

end

end A097113.P1786483903418208984

namespace A097113

/-- `A023705(A097112(n))` -/
def P1786483903418208984.Spec : Prop :=
  ∀ n, P1786483903418208984.a n = A097113 n

end A097113

/-!
# A097114: Expansion of (1 + 8x - 42x^2 - 392x^3)/(1 - 99x^2 + 2450x^4).

The programs for A097114, the canonical program `A097114.P5913447103623280390` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097114 has offset 0).

The definition of A097114 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097114.P5913447103623280390

`∑{#}[n, C(floor(n/2), floor(#/2))*7^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097114

/-- `∑{#}[n, C(floor(n/2), floor(#/2))*7^#]` -/
def P5913447103623280390.Spec : Prop :=
  ∀ n, (P5913447103623280390.a n : ℤ) = A097114 n

theorem P5913447103623280390.correct : P5913447103623280390.Spec := by
  intro n
  simp only [A097114]

end A097114

/-! ## A097114.P11842932226312771118

`A037461(A097113(n))`
-/

namespace A097114.P11842932226312771118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037461 (A097113 n).toNat

end

end A097114.P11842932226312771118

namespace A097114

/-- `A037461(A097113(n))` -/
def P11842932226312771118.Spec : Prop :=
  ∀ n, P11842932226312771118.a n = A097114 n

end A097114

/-!
# A097115: Expansion of (1 + 11*x - 90*x^2 - 1100*x^3)/(1 - 201*x^2 + 10100*x^4).

The programs for A097115, the canonical program `A097115.P10484721097304258364` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097115 has offset 0).

The definition of A097115 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097115.P10484721097304258364

`∑{#}[n, C(floor(n/2), floor(#/2))*10^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097115

/-- `∑{#}[n, C(floor(n/2), floor(#/2))*10^#]` -/
def P10484721097304258364.Spec : Prop :=
  ∀ n, (P10484721097304258364.a n : ℤ) = A097115 n

theorem P10484721097304258364.correct : P10484721097304258364.Spec := by
  intro n
  simp only [A097115]

end A097115

/-! ## A097115.P972744343957641374

`A007932(A097112(n))`
-/

namespace A097115.P972744343957641374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007932 (A097112 n).toNat

end

end A097115.P972744343957641374

namespace A097115

/-- `A007932(A097112(n))` -/
def P972744343957641374.Spec : Prop :=
  ∀ n, P972744343957641374.a n = A097115 n

end A097115

/-! ## A097115.P1001351465495978887

`A007090(A097113(n))`
-/

namespace A097115.P1001351465495978887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007090 (A097113 n).toNat

end

end A097115.P1001351465495978887

namespace A097115

/-- `A007090(A097113(n))` -/
def P1001351465495978887.Spec : Prop :=
  ∀ n, P1001351465495978887.a n = A097115 n

end A097115

/-!
# A097116: Expansion of (1-x)/((1-x)^2-3x^3).

The programs for A097116, the canonical program `A097116.P9732484615850271696` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097116 has offset 0).

The definition of A097116 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x+x^2-3x^3))` (program `A097116.P9732484615850271696`, by `A097116.P9732484615850271696.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097116.P9732484615850271696

`ogf((1-x)/(1-2x+x^2-3x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097116

/-- `ogf((1-x)/(1-2x+x^2-3x^3))` -/
def P9732484615850271696.Spec : Prop :=
  ∀ n, P9732484615850271696.a n = A097116 n

theorem P9732484615850271696.correct : P9732484615850271696.Spec := by
  intro n
  simp only [A097116]

end A097116

/-! ## A097116.P10524181317330716709

`2*a(n-1)-a(n-2)+3*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A097116.P10524181317330716709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * a (n - 1) - a (n - 2) + 3 * a (n - 3)

end

end A097116.P10524181317330716709

namespace A097116

/-- `2*a(n-1)-a(n-2)+3*a(n-3)` -/
def P10524181317330716709.Spec : Prop :=
  ∀ n, P10524181317330716709.a n = A097116 n

/-- Found by the tactic `generating_function`. -/
theorem P10524181317330716709.correct : P10524181317330716709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097116, Nat.add_sub_cancel, A097116.P10524181317330716709.a, A097116.P9732484615850271696.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097116

/-! ## A097116.P8865169442738994809

`∑{#}[floor(n/3), C(n-#, 2*#)*3^#]`
-/

namespace A097116.P8865169442738994809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (k : ℤ)).toNat (2 * k) * 3 ^ k

end

end A097116.P8865169442738994809

namespace A097116

/-- `∑{#}[floor(n/3), C(n-#, 2*#)*3^#]` -/
def P8865169442738994809.Spec : Prop :=
  ∀ n, (P8865169442738994809.a n : ℤ) = A097116 n

end A097116

/-! ## A097116.P7315316525107410299

`A098479(n)+A007150(A098479(n))`
-/

namespace A097116.P7315316525107410299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098479 n + A007150 (A098479 n).toNat

end

end A097116.P7315316525107410299

namespace A097116

/-- `A098479(n)+A007150(A098479(n))` -/
def P7315316525107410299.Spec : Prop :=
  ∀ n, P7315316525107410299.a n = A097116 n

end A097116

/-! ## A097116.P3813510533737870892

`A032766(A098479(n)^A003647(3*n+5))`
-/

namespace A097116.P3813510533737870892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (SequenceMachineLib.roundAway ((A098479 n : ℚ) ^ (A003647 (3 * n + 5) : ℤ))).toNat

end

end A097116.P3813510533737870892

namespace A097116

/-- `A032766(A098479(n)^A003647(3*n+5))` -/
def P3813510533737870892.Spec : Prop :=
  ∀ n, P3813510533737870892.a n = A097116 n

end A097116

/-!
# A097117: Expansion of (1-x)/((1-x)^2 - 4*x^3).

The programs for A097117, the canonical program `A097117.P12115246945167324442` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097117 has offset 0).

The definition of A097117 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x+x^2-4x^3))` (program `A097117.P12115246945167324442`, by `A097117.P12115246945167324442.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097117.P12115246945167324442

`ogf((1-x)/(1-2x+x^2-4x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097117

/-- `ogf((1-x)/(1-2x+x^2-4x^3))` -/
def P12115246945167324442.Spec : Prop :=
  ∀ n, P12115246945167324442.a n = A097117 n

theorem P12115246945167324442.correct : P12115246945167324442.Spec := by
  intro n
  simp only [A097117]

end A097117

/-! ## A097117.P9244701129523021262

`∑{#}[floor(n/2), C(n-#, 2*#)*4^#]`
-/

namespace A097117.P9244701129523021262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (k : ℤ)).toNat (2 * k) * 4 ^ k

end

end A097117.P9244701129523021262

namespace A097117

/-- `∑{#}[floor(n/2), C(n-#, 2*#)*4^#]` -/
def P9244701129523021262.Spec : Prop :=
  ∀ n, (P9244701129523021262.a n : ℤ) = A097117 n

end A097117

/-! ## A097117.P5863677607627767814

`2*a(n-1)-a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A097117.P5863677607627767814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * a (n - 1) - a (n - 2) + 4 * a (n - 3)

end

end A097117.P5863677607627767814

namespace A097117

/-- `2*a(n-1)-a(n-2)+4*a(n-3)` -/
def P5863677607627767814.Spec : Prop :=
  ∀ n, P5863677607627767814.a n = A097117 n

/-- Found by the tactic `generating_function`. -/
theorem P5863677607627767814.correct : P5863677607627767814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097117, Nat.add_sub_cancel, A097117.P5863677607627767814.a, A097117.P12115246945167324442.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097117

/-! ## A097117.P11665835168548830965

`A052947(2*n)`
-/

namespace A097117.P11665835168548830965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052947 (2 * n)

end

end A097117.P11665835168548830965

namespace A097117

/-- `A052947(2*n)` -/
def P11665835168548830965.Spec : Prop :=
  ∀ n, P11665835168548830965.a n = A097117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11665835168548830965.correct : P11665835168548830965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097117] [A097117.P11665835168548830965.a, A097117.P12115246945167324442.a] [A052947, A052947.P463279837859997399.a]

end A097117

/-! ## A097117.P9550850748853125802

`A159287(2*(1+n))`
-/

namespace A097117.P9550850748853125802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159287 (2 * (1 + n))

end

end A097117.P9550850748853125802

namespace A097117

/-- `A159287(2*(1+n))` -/
def P9550850748853125802.Spec : Prop :=
  ∀ n, P9550850748853125802.a n = A097117 n

end A097117

/-! ## A097117.P7015962439570794613

`A132380(2*n)+A107850(2*n+1)`
-/

namespace A097117.P7015962439570794613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132380 (2 * n) + A107850 (2 * n + 1)

end

end A097117.P7015962439570794613

namespace A097117

/-- `A132380(2*n)+A107850(2*n+1)` -/
def P7015962439570794613.Spec : Prop :=
  ∀ n, P7015962439570794613.a n = A097117 n

end A097117

/-! ## A097117.P2428243761836913414

`A107850(2*n+1)-A014017(2*(n+1))`
-/

namespace A097117.P2428243761836913414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107850 (2 * n + 1) - A014017 (2 * (n + 1))

end

end A097117.P2428243761836913414

namespace A097117

/-- `A107850(2*n+1)-A014017(2*(n+1))` -/
def P2428243761836913414.Spec : Prop :=
  ∀ n, P2428243761836913414.a n = A097117 n

end A097117

/-! ## A097117.P11045225336721108399

`A118831(2*n+3)+A107850(2*n+1)`
-/

namespace A097117.P11045225336721108399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118831 (2 * n + 3) + A107850 (2 * n + 1)

end

end A097117.P11045225336721108399

namespace A097117

/-- `A118831(2*n+3)+A107850(2*n+1)` -/
def P11045225336721108399.Spec : Prop :=
  ∀ n, P11045225336721108399.a n = A097117 n

end A097117

/-! ## A097117.P2004817848565792355

`A159284(2*n)-A159286(2*n+1)/2`
-/

namespace A097117.P2004817848565792355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159284 (2 * n) : ℚ) - (A159286 (2 * n + 1) : ℚ) / 2

end

end A097117.P2004817848565792355

namespace A097117

/-- `A159284(2*n)-A159286(2*n+1)/2` -/
def P2004817848565792355.Spec : Prop :=
  ∀ n, P2004817848565792355.a n = (A097117 n : ℚ)

end A097117

/-! ## A097117.P13870139009663777935

`A107853(2*(n+1))/2`
-/

namespace A097117.P13870139009663777935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107853 (2 * (n + 1)) : ℚ) / 2

end

end A097117.P13870139009663777935

namespace A097117

/-- `A107853(2*(n+1))/2` -/
def P13870139009663777935.Spec : Prop :=
  ∀ n, P13870139009663777935.a n = (A097117 n : ℚ)

end A097117

/-! ## A097117.P860827480128682315

`A159288(2*n)-A107854(2*n)`
-/

namespace A097117.P860827480128682315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159288 (2 * n) - A107854 (2 * n)

end

end A097117.P860827480128682315

namespace A097117

/-- `A159288(2*n)-A107854(2*n)` -/
def P860827480128682315.Spec : Prop :=
  ∀ n, P860827480128682315.a n = A097117 n

end A097117

/-! ## A097117.P14843306325273116815

`A159288(2*n)-A159284(2*n)`
-/

namespace A097117.P14843306325273116815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159288 (2 * n) - A159284 (2 * n)

end

end A097117.P14843306325273116815

namespace A097117

/-- `A159288(2*n)-A159284(2*n)` -/
def P14843306325273116815.Spec : Prop :=
  ∀ n, P14843306325273116815.a n = A097117 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14843306325273116815.correct : P14843306325273116815.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097117] [A097117.P14843306325273116815.a, A097117.P12115246945167324442.a] [A159284, A159284.P2807081445144999103.a, A159288, A159288.P10953740065741326280.a]

end A097117

/-! ## A097117.P11883865197075490620

`A077882(2*n+1)-A077882(2*n)`
-/

namespace A097117.P11883865197075490620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077882 (2 * n + 1) - A077882 (2 * n)

end

end A097117.P11883865197075490620

namespace A097117

/-- `A077882(2*n+1)-A077882(2*n)` -/
def P11883865197075490620.Spec : Prop :=
  ∀ n, P11883865197075490620.a n = A097117 n

end A097117

/-! ## A097117.P6277472245927149900

`A159288(2*n+1)-A107852(2*n)`
-/

namespace A097117.P6277472245927149900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159288 (2 * n + 1) - A107852 (2 * n)

end

end A097117.P6277472245927149900

namespace A097117

/-- `A159288(2*n+1)-A107852(2*n)` -/
def P6277472245927149900.Spec : Prop :=
  ∀ n, P6277472245927149900.a n = A097117 n

end A097117

/-! ## A097117.P5271467575299552471

`A159288(2*n)-A107852(2*n)/2`
-/

namespace A097117.P5271467575299552471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159288 (2 * n) : ℚ) - (A107852 (2 * n) : ℚ) / 2

end

end A097117.P5271467575299552471

namespace A097117

/-- `A159288(2*n)-A107852(2*n)/2` -/
def P5271467575299552471.Spec : Prop :=
  ∀ n, P5271467575299552471.a n = (A097117 n : ℚ)

end A097117

/-! ## A097117.P2575819142359753102

`∑[A159284(2*n+1)-A159284(2*n)]`
-/

namespace A097117.P2575819142359753102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159284 (2 * n + 1) - A159284 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097117.P2575819142359753102

namespace A097117

/-- `∑[A159284(2*n+1)-A159284(2*n)]` -/
def P2575819142359753102.Spec : Prop :=
  ∀ n, P2575819142359753102.a n = A097117 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2575819142359753102.correct : P2575819142359753102.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097117] [A097117.P2575819142359753102.f1, A097117.P2575819142359753102.a, A097117.P12115246945167324442.a] [A159284, A159284.P2807081445144999103.a]

end A097117

/-! ## A097117.P8158524924706914205

`A159285(2*n)+A159286(2*n)-A159288(2*n)`
-/

namespace A097117.P8158524924706914205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159285 (2 * n) + (A159286 (2 * n) - A159288 (2 * n))

end

end A097117.P8158524924706914205

namespace A097117

/-- `A159285(2*n)+A159286(2*n)-A159288(2*n)` -/
def P8158524924706914205.Spec : Prop :=
  ∀ n, P8158524924706914205.a n = A097117 n

end A097117

/-! ## A097117.P8324371956102743599

`A107852(2*n+1)+A014017(2*n)-A107849(2*n)`
-/

namespace A097117.P8324371956102743599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107852 (2 * n + 1) + (A014017 (2 * n) - A107849 (2 * n))

end

end A097117.P8324371956102743599

namespace A097117

/-- `A107852(2*n+1)+A014017(2*n)-A107849(2*n)` -/
def P8324371956102743599.Spec : Prop :=
  ∀ n, P8324371956102743599.a n = A097117 n

end A097117

/-! ## A097117.P16840554974963808875

`A014017(2*n)+A107849(2*n)-A107853(2*n+1)`
-/

namespace A097117.P16840554974963808875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014017 (2 * n) + (A107849 (2 * n) - A107853 (2 * n + 1))

end

end A097117.P16840554974963808875

namespace A097117

/-- `A014017(2*n)+A107849(2*n)-A107853(2*n+1)` -/
def P16840554974963808875.Spec : Prop :=
  ∀ n, P16840554974963808875.a n = A097117 n

end A097117

/-! ## A097117.P4686970185125282464

`A159288(2*n)+A159288(2*n)-A159288(2*n+1)`
-/

namespace A097117.P4686970185125282464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159288 (2 * n) + (A159288 (2 * n) - A159288 (2 * n + 1))

end

end A097117.P4686970185125282464

namespace A097117

/-- `A159288(2*n)+A159288(2*n)-A159288(2*n+1)` -/
def P4686970185125282464.Spec : Prop :=
  ∀ n, P4686970185125282464.a n = A097117 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4686970185125282464.correct : P4686970185125282464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097117] [A097117.P4686970185125282464.a, A097117.P12115246945167324442.a] [A159288, A159288.P10953740065741326280.a]

end A097117

/-!
# A097118: Expansion of (1-x)/((1-x)^2 - 5*x^3).

The programs for A097118, the canonical program `A097118.P9225579790182028121` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097118 has offset 0).

The definition of A097118 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x)/(1-2x+x^2-5x^3))` (program `A097118.P9225579790182028121`, by `A097118.P9225579790182028121.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097118.P9225579790182028121

`ogf((1-x)/(1-2x+x^2-5x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097118

/-- `ogf((1-x)/(1-2x+x^2-5x^3))` -/
def P9225579790182028121.Spec : Prop :=
  ∀ n, P9225579790182028121.a n = A097118 n

theorem P9225579790182028121.correct : P9225579790182028121.Spec := by
  intro n
  simp only [A097118]

end A097118

/-! ## A097118.P16323856487227358770

`∑{#}[floor(n/2), C(n-#, 2*#)*5^#]`
-/

namespace A097118.P16323856487227358770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (k : ℤ)).toNat (2 * k) * 5 ^ k

end

end A097118.P16323856487227358770

namespace A097118

/-- `∑{#}[floor(n/2), C(n-#, 2*#)*5^#]` -/
def P16323856487227358770.Spec : Prop :=
  ∀ n, (P16323856487227358770.a n : ℤ) = A097118 n

end A097118

/-! ## A097118.P17462378830606640509

`2*a(n-1)-a(n-2)+5*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A097118.P17462378830606640509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  2 * a (n - 1) - a (n - 2) + 5 * a (n - 3)

end

end A097118.P17462378830606640509

namespace A097118

/-- `2*a(n-1)-a(n-2)+5*a(n-3)` -/
def P17462378830606640509.Spec : Prop :=
  ∀ n, P17462378830606640509.a n = A097118 n

/-- Found by the tactic `generating_function`. -/
theorem P17462378830606640509.correct : P17462378830606640509.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097118, Nat.add_sub_cancel, A097118.P17462378830606640509.a, A097118.P9225579790182028121.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097118

/-!
# A097119: Expansion of (1-x)^2/((1-x)^3-2x^4).

The programs for A097119, the canonical program `A097119.P9416004678953832013` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097119 has offset 0).

The definition of A097119 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-3x+3x^2-x^3-2x^4))` (program `A097119.P9416004678953832013`, by `A097119.P9416004678953832013.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097119.P9416004678953832013

`ogf((1-2x+x^2)/(1-3x+3x^2-x^3-2x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097119

/-- `ogf((1-2x+x^2)/(1-3x+3x^2-x^3-2x^4))` -/
def P9416004678953832013.Spec : Prop :=
  ∀ n, P9416004678953832013.a n = A097119 n

theorem P9416004678953832013.correct : P9416004678953832013.Spec := by
  intro n
  simp only [A097119]

end A097119

/-! ## A097119.P11845995496753693725

`3*a(n-1)-3*a(n-2)+a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A097119.P11845995496753693725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + 2 * a (n - 4)

end

end A097119.P11845995496753693725

namespace A097119

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+2*a(n-4)` -/
def P11845995496753693725.Spec : Prop :=
  ∀ n, P11845995496753693725.a n = A097119 n

/-- Found by the tactic `generating_function`. -/
theorem P11845995496753693725.correct : P11845995496753693725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097119, Nat.add_sub_cancel, A097119.P11845995496753693725.a, A097119.P9416004678953832013.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097119

/-! ## A097119.P2881653191332468103

`2*a(n-1)-A180735(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A097119.P2881653191332468103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * a (n - 1) - A180735 (n - 2)

end

end A097119.P2881653191332468103

namespace A097119

/-- `2*a(n-1)-A180735(n-2)` -/
def P2881653191332468103.Spec : Prop :=
  ∀ n, P2881653191332468103.a n = A097119 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2881653191332468103.correct : P2881653191332468103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097119] [A097119.P2881653191332468103.a, A097119.P9416004678953832013.a] [A180735, A180735.P17258631466494082503.a]

end A097119

/-! ## A097119.P15483748913763345054

`∑{#}[floor(n/4), C(n-#, 3*#)*2^#]`
-/

namespace A097119.P15483748913763345054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((n : ℤ) - (k : ℤ)).toNat (3 * k) * 2 ^ k

end

end A097119.P15483748913763345054

namespace A097119

/-- `∑{#}[floor(n/4), C(n-#, 3*#)*2^#]` -/
def P15483748913763345054.Spec : Prop :=
  ∀ n, (P15483748913763345054.a n : ℤ) = A097119 n

end A097119

/-! ## A097119.P9986640437521447909

`A004273(A144700(n*A246465(n)))`
-/

namespace A097119.P9986640437521447909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A144700 ((n : ℤ) * A246465 n).toNat).toNat

end

end A097119.P9986640437521447909

namespace A097119

/-- `A004273(A144700(n*A246465(n)))` -/
def P9986640437521447909.Spec : Prop :=
  ∀ n, P9986640437521447909.a n = A097119 n

end A097119

/-!
# A097120: Expansion of (1-x)^2/((1-x)^3-3x^4).

The programs for A097120, the canonical program `A097120.P3732106801096068296` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097120 has offset 0).

The definition of A097120 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-3x+3x^2-x^3-3x^4))` (program `A097120.P3732106801096068296`, by `A097120.P3732106801096068296.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097120.P3732106801096068296

`ogf((1-2x+x^2)/(1-3x+3x^2-x^3-3x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097120

/-- `ogf((1-2x+x^2)/(1-3x+3x^2-x^3-3x^4))` -/
def P3732106801096068296.Spec : Prop :=
  ∀ n, P3732106801096068296.a n = A097120 n

theorem P3732106801096068296.correct : P3732106801096068296.Spec := by
  intro n
  simp only [A097120]

end A097120

/-! ## A097120.P6728801814863118999

`3*a(n-1)-3*a(n-2)+a(n-3)+3*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A097120.P6728801814863118999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + 3 * a (n - 4)

end

end A097120.P6728801814863118999

namespace A097120

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+3*a(n-4)` -/
def P6728801814863118999.Spec : Prop :=
  ∀ n, P6728801814863118999.a n = A097120 n

/-- Found by the tactic `generating_function`. -/
theorem P6728801814863118999.correct : P6728801814863118999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097120, Nat.add_sub_cancel, A097120.P6728801814863118999.a, A097120.P3732106801096068296.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097120

/-! ## A097120.P1341262078103807953

`A068949(A326020(n)-n)`
-/

namespace A097120.P1341262078103807953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068949 (A326020 n - (n : ℤ)).toNat

end

end A097120.P1341262078103807953

namespace A097120

/-- `A068949(A326020(n)-n)` -/
def P1341262078103807953.Spec : Prop :=
  ∀ n, P1341262078103807953.a n = A097120 n

end A097120

/-! ## A097120.P14084842449823368595

`∑[A098576(n)-A001221(A000302(n))]`
-/

namespace A097120.P14084842449823368595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098576 n - A001221 (A000302 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097120.P14084842449823368595

namespace A097120

/-- `∑[A098576(n)-A001221(A000302(n))]` -/
def P14084842449823368595.Spec : Prop :=
  ∀ n, P14084842449823368595.a n = A097120 n

end A097120

/-!
# A097121: Expansion of (1-x)^2/((1-x)^3-4x^4).

The programs for A097121, the canonical program `A097121.P14355881202933092813` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097121 has offset 0).

The definition of A097121 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-3x+3x^2-x^3-4x^4))` (program `A097121.P14355881202933092813`, by `A097121.P14355881202933092813.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097121.P14355881202933092813

`ogf((1-2x+x^2)/(1-3x+3x^2-x^3-4x^4))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097121

/-- `ogf((1-2x+x^2)/(1-3x+3x^2-x^3-4x^4))` -/
def P14355881202933092813.Spec : Prop :=
  ∀ n, P14355881202933092813.a n = A097121 n

theorem P14355881202933092813.correct : P14355881202933092813.Spec := by
  intro n
  simp only [A097121]

end A097121

/-! ## A097121.P12767056312114846945

`3*a(n-1)-3*a(n-2)+a(n-3)+4*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`
-/

namespace A097121.P12767056312114846945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + 4 * a (n - 4)

end

end A097121.P12767056312114846945

namespace A097121

/-- `3*a(n-1)-3*a(n-2)+a(n-3)+4*a(n-4)` -/
def P12767056312114846945.Spec : Prop :=
  ∀ n, P12767056312114846945.a n = A097121 n

/-- Found by the tactic `generating_function`. -/
theorem P12767056312114846945.correct : P12767056312114846945.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097121, Nat.add_sub_cancel, A097121.P12767056312114846945.a, A097121.P14355881202933092813.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097121

/-! ## A097121.P2095616109679321304

`A219931(A374585(n))`
-/

namespace A097121.P2095616109679321304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219931 (A374585 n).toNat

end

end A097121.P2095616109679321304

namespace A097121

/-- `A219931(A374585(n))` -/
def P2095616109679321304.Spec : Prop :=
  ∀ n, P2095616109679321304.a n = A097121 n

end A097121

/-! ## A097121.P14935549284412057421

`A004788(3*A287617(n))`
-/

namespace A097121.P14935549284412057421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004788 (3 * A287617 n).toNat

end

end A097121.P14935549284412057421

namespace A097121

/-- `A004788(3*A287617(n))` -/
def P14935549284412057421.Spec : Prop :=
  ∀ n, P14935549284412057421.a n = A097121 n

end A097121

/-! ## A097121.P15330613135285507618

`A326463(3*n+4)+A274346(A326463(3*n+4))`
-/

namespace A097121.P15330613135285507618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326463 (3 * n + 4) + A274346 (A326463 (3 * n + 4)).toNat

end

end A097121.P15330613135285507618

namespace A097121

/-- `A326463(3*n+4)+A274346(A326463(3*n+4))` -/
def P15330613135285507618.Spec : Prop :=
  ∀ n, P15330613135285507618.a n = A097121 n

end A097121

/-!
# A097122: Expansion of (1-x)^2/((1-x)^3 - 3*x^3).

The programs for A097122, the canonical program `A097122.P3090965730276922515` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097122 has offset 0).

The definition of A097122 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-3x+3x^2-4x^3))` (program `A097122.P3090965730276922515`, by `A097122.P3090965730276922515.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097122.P3090965730276922515

`ogf((1-2x+x^2)/(1-3x+3x^2-4x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097122

/-- `ogf((1-2x+x^2)/(1-3x+3x^2-4x^3))` -/
def P3090965730276922515.Spec : Prop :=
  ∀ n, P3090965730276922515.a n = A097122 n

theorem P3090965730276922515.correct : P3090965730276922515.Spec := by
  intro n
  simp only [A097122]

end A097122

/-! ## A097122.P911363991247597793

`3*a(n-1)-3*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A097122.P911363991247597793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3)

end

end A097122.P911363991247597793

namespace A097122

/-- `3*a(n-1)-3*a(n-2)+4*a(n-3)` -/
def P911363991247597793.Spec : Prop :=
  ∀ n, P911363991247597793.a n = A097122 n

/-- Found by the tactic `generating_function`. -/
theorem P911363991247597793.correct : P911363991247597793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097122, Nat.add_sub_cancel, A097122.P911363991247597793.a, A097122.P3090965730276922515.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097122

/-! ## A097122.P5495792205851725727

`Δ[A372076(n)]`
-/

namespace A097122.P5495792205851725727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372076 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097122.P5495792205851725727

namespace A097122

/-- `Δ[A372076(n)]` -/
def P5495792205851725727.Spec : Prop :=
  ∀ n, P5495792205851725727.a n = A097122 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5495792205851725727.correct : P5495792205851725727.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097122, Nat.add_sub_cancel, A097122.P5495792205851725727.f1, A097122.P5495792205851725727.a, A097122.P3090965730276922515.a, A372076, A372076.P1638313793373156882.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097122

/-! ## A097122.P7729481397148289882

`A372076(n+1)-A372076(n)`
-/

namespace A097122.P7729481397148289882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372076 (n + 1) - A372076 n

end

end A097122.P7729481397148289882

namespace A097122

/-- `A372076(n+1)-A372076(n)` -/
def P7729481397148289882.Spec : Prop :=
  ∀ n, P7729481397148289882.a n = A097122 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7729481397148289882.correct : P7729481397148289882.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097122, Nat.add_sub_cancel, A097122.P7729481397148289882.a, A097122.P3090965730276922515.a, A372076, A372076.P1638313793373156882.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, -1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, -1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097122

/-! ## A097122.P5983601859287799506

`Δ[Δ[A372077(n)]]`
-/

namespace A097122.P5983601859287799506
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372077 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097122.P5983601859287799506

namespace A097122

/-- `Δ[Δ[A372077(n)]]` -/
def P5983601859287799506.Spec : Prop :=
  ∀ n, P5983601859287799506.a n = A097122 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5983601859287799506.correct : P5983601859287799506.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097122, Nat.add_sub_cancel, A097122.P5983601859287799506.f2, A097122.P5983601859287799506.f1, A097122.P5983601859287799506.a, A097122.P3090965730276922515.a, A372077, A372077.P1034220919492331611.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 0, 1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 0, 1] [1, -3, 3, -4] [1] [1, -3, 3, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097122

/-!
# A097123: Expansion of (1-x)^2/((1-x)^3 - 4*x^3).

The programs for A097123, the canonical program `A097123.P17174495830903133834` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097123 has offset 0).

The definition of A097123 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-3x+3x^2-5x^3))` (program `A097123.P17174495830903133834`, by `A097123.P17174495830903133834.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097123.P17174495830903133834

`ogf((1-2x+x^2)/(1-3x+3x^2-5x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097123

/-- `ogf((1-2x+x^2)/(1-3x+3x^2-5x^3))` -/
def P17174495830903133834.Spec : Prop :=
  ∀ n, P17174495830903133834.a n = A097123 n

theorem P17174495830903133834.correct : P17174495830903133834.Spec := by
  intro n
  simp only [A097123]

end A097123

/-! ## A097123.P14885759178905675218

`3*a(n-1)-3*a(n-2)+5*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A097123.P14885759178905675218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + 5 * a (n - 3)

end

end A097123.P14885759178905675218

namespace A097123

/-- `3*a(n-1)-3*a(n-2)+5*a(n-3)` -/
def P14885759178905675218.Spec : Prop :=
  ∀ n, P14885759178905675218.a n = A097123 n

/-- Found by the tactic `generating_function`. -/
theorem P14885759178905675218.correct : P14885759178905675218.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097123, Nat.add_sub_cancel, A097123.P14885759178905675218.a, A097123.P17174495830903133834.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097123

/-! ## A097123.P1915718963733340718

`∑{#}[n, C(n, #)*A133851(#)]`
-/

namespace A097123.P1915718963733340718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A133851 k

end

end A097123.P1915718963733340718

namespace A097123

/-- `∑{#}[n, C(n, #)*A133851(#)]` -/
def P1915718963733340718.Spec : Prop :=
  ∀ n, P1915718963733340718.a n = A097123 n

end A097123

/-! ## A097123.P2171246253329194450

`A042968(A378850(n)%A062934(3*n+4))`
-/

namespace A097123.P2171246253329194450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (Int.tmod (A378850 n) (A062934 (3 * n + 4))).toNat

end

end A097123.P2171246253329194450

namespace A097123

/-- `A042968(A378850(n)%A062934(3*n+4))` -/
def P2171246253329194450.Spec : Prop :=
  ∀ n, P2171246253329194450.a n = A097123 n

end A097123

/-!
# A097124: Expansion of (1-x)^2/((1-x)^3-5x^3).

The programs for A097124, the canonical program `A097124.P12498741652666714987` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097124 has offset 0).

The definition of A097124 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-3x+3x^2-6x^3))` (program `A097124.P12498741652666714987`, by `A097124.P12498741652666714987.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097124.P12498741652666714987

`ogf((1-2x+x^2)/(1-3x+3x^2-6x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097124

/-- `ogf((1-2x+x^2)/(1-3x+3x^2-6x^3))` -/
def P12498741652666714987.Spec : Prop :=
  ∀ n, P12498741652666714987.a n = A097124 n

theorem P12498741652666714987.correct : P12498741652666714987.Spec := by
  intro n
  simp only [A097124]

end A097124

/-! ## A097124.P6493682350029920801

`3*a(n-1)-3*a(n-2)+6*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A097124.P6493682350029920801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + 6 * a (n - 3)

end

end A097124.P6493682350029920801

namespace A097124

/-- `3*a(n-1)-3*a(n-2)+6*a(n-3)` -/
def P6493682350029920801.Spec : Prop :=
  ∀ n, P6493682350029920801.a n = A097124 n

/-- Found by the tactic `generating_function`. -/
theorem P6493682350029920801.correct : P6493682350029920801.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097124, Nat.add_sub_cancel, A097124.P6493682350029920801.a, A097124.P12498741652666714987.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097124

/-! ## A097124.P12465353602692443467

`A247913(A379462(n))`
-/

namespace A097124.P12465353602692443467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247913 (A379462 n).toNat

end

end A097124.P12465353602692443467

namespace A097124

/-- `A247913(A379462(n))` -/
def P12465353602692443467.Spec : Prop :=
  ∀ n, P12465353602692443467.a n = A097124 n

end A097124

/-! ## A097124.P13333195884914284680

`A004523(A116411(n))+3*A000196(A000142(n)+1)-2`
-/

namespace A097124.P13333195884914284680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A116411 n).toNat + (3 * A000196 (A000142 n + 1).toNat - 2)

end

end A097124.P13333195884914284680

namespace A097124

/-- `A004523(A116411(n))+3*A000196(A000142(n)+1)-2` -/
def P13333195884914284680.Spec : Prop :=
  ∀ n, P13333195884914284680.a n = A097124 n

end A097124

/-!
# A097125: Number of noncongruent integer-sided tetrahedra with largest side n.

The programs for A097125, there is no canonical definition to state claims against.
-/

/-! ## A097125.P6845746715928521312

`A055342(n+5)-A304331(A000665(n))`
-/

namespace A097125.P6845746715928521312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055342 (n + 5) - A304331 (A000665 n).toNat

end

end A097125.P6845746715928521312

/-! ## A097125.P8084087468739664448

`A143488(A143522(n+1))+2*C(n+4, 5)`
-/

namespace A097125.P8084087468739664448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143488 (A143522 (n + 1)).toNat + (2 * Nat.choose (n + 4) 5 : ℤ)

end

end A097125.P8084087468739664448

/-!
# A097126: Number of noncongruent integer-sided 4-dimensional simplices with largest side n.

The programs for A097126, there is no canonical definition to state claims against.
-/

/-! ## A097126.P7760473653175356586

`2^n*A303297(A016295(n))`
-/

namespace A097126.P7760473653175356586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A303297 (A016295 n).toNat

end

end A097126.P7760473653175356586

/-!
# A097128: Number of noncongruent n-dimensional integer-sided simplices with diameter 3.

The programs for A097128, there is no canonical definition to state claims against.
-/

/-! ## A097128.P836039067352985577

`A071719(n)+A002262(A059477(n))`
-/

namespace A097128.P836039067352985577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071719 n + A002262 (A059477 n).toNat

end

end A097128.P836039067352985577

/-! ## A097128.P8344055276490654085

`A165012(n)+A059995(A064017(n+3))`
-/

namespace A097128.P8344055276490654085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165012 n + A059995 (A064017 (n + 3)).toNat

end

end A097128.P8344055276490654085

/-!
# A097129: Number of noncongruent n-dimensional integer-sided simplices with diameter 4.

The programs for A097129, there is no canonical definition to state claims against.
-/

/-! ## A097129.P1843244338038822837

`A003602(or(A000244(n), A342933(n+1)))`
-/

namespace A097129.P1843244338038822837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (Int.lor (A000244 n) (A342933 (n + 1))).toNat

end

end A097129.P1843244338038822837

/-!
# A097130: Carmichael numbers that are not == 1 mod 24.

The programs for A097130, there is no canonical definition to state claims against.
-/

/-! ## A097130.P4069733965578878676

`A309235(char[1]+∑[char[1]+n]+1)`
-/

namespace A097130.P4069733965578878676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f3 j = n then 1 else 0) + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309235 ((if ∃ j, f1 j = n then 1 else 0) + (∑ j ∈ Finset.range (n + 1), f2 j + 1))

end

end A097130.P4069733965578878676

/-! ## A097130.P16947775457846847832

`A002997(eq[A000700(n), A161906(n+5)])`
-/

namespace A097130.P16947775457846847832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161906 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002997 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A097130.P16947775457846847832

/-!
# A097131: F(n)+(-1)^n*F(n-1).

The programs for A097131, the canonical program `A097131.P1457788520070489340` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097131 has offset 0).

The definition of A097131 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097131.P1457788520070489340

`3*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097131

/-- `3*a(n-2)-a(n-4)` -/
def P1457788520070489340.Spec : Prop :=
  ∀ n, P1457788520070489340.a n = A097131 n

theorem P1457788520070489340.correct : P1457788520070489340.Spec := by
  intro n
  simp only [A097131]

end A097131

/-! ## A097131.P4191161632532629496

`ogf((1+x-x^2-2x^3)/(1-3x^2+x^4))`
-/

namespace A097131.P4191161632532629496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, -2] [1, 0, -3, 0, 1] n

end

end A097131.P4191161632532629496

namespace A097131

/-- `ogf((1+x-x^2-2x^3)/(1-3x^2+x^4))` -/
def P4191161632532629496.Spec : Prop :=
  ∀ n, P4191161632532629496.a n = A097131 n

/-- Found by the tactic `generating_function`. -/
theorem P4191161632532629496.correct : P4191161632532629496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097131, Nat.add_sub_cancel, A097131.P4191161632532629496.a, A097131.P1457788520070489340.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097131

/-! ## A097131.P12876794945492433946

`floor(ϕ²*a(n-2))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1`
-/

namespace A097131.P12876794945492433946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 1] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 2) : ℝ)⌋

end

end A097131.P12876794945492433946

namespace A097131

/-- `floor(ϕ²*a(n-2))` -/
def P12876794945492433946.Spec : Prop :=
  ∀ n, P12876794945492433946.a n = A097131 n

end A097131

/-! ## A097131.P15036644268923528173

`A001519(ceil(xor(1, n)/2))`
-/

namespace A097131.P15036644268923528173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 ⌈(Nat.xor 1 n : ℚ) / 2⌉.toNat

end

end A097131.P15036644268923528173

namespace A097131

/-- `A001519(ceil(xor(1, n)/2))` -/
def P15036644268923528173.Spec : Prop :=
  ∀ n, P15036644268923528173.a n = A097131 n

end A097131

/-! ## A097131.P12052052196365971210

`A087123((n-1)%(n+1))`
-/

namespace A097131.P12052052196365971210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087123 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A097131.P12052052196365971210

namespace A097131

/-- `A087123((n-1)%(n+1))` -/
def P12052052196365971210.Spec : Prop :=
  ∀ n, P12052052196365971210.a n = A097131 n

end A097131

/-! ## A097131.P12934055872651092468

`A000045(abs(or(1, -xor(1, n))))`
-/

namespace A097131.P12934055872651092468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 |Int.lor 1 (-(Nat.xor 1 n : ℤ))|.toNat

end

end A097131.P12934055872651092468

namespace A097131

/-- `A000045(abs(or(1, -xor(1, n))))` -/
def P12934055872651092468.Spec : Prop :=
  ∀ n, P12934055872651092468.a n = A097131 n

end A097131

/-! ## A097131.P16251636624397637568

`A212804(A168232(n+1))`
-/

namespace A097131.P16251636624397637568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (A168232 (n + 1)).toNat

end

end A097131.P16251636624397637568

namespace A097131

/-- `A212804(A168232(n+1))` -/
def P16251636624397637568.Spec : Prop :=
  ∀ n, P16251636624397637568.a n = A097131 n

end A097131

/-! ## A097131.P5592705872820661714

`A119282(n)+A001611(n)`
-/

namespace A097131.P5592705872820661714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119282 n + A001611 n

end

end A097131.P5592705872820661714

namespace A097131

/-- `A119282(n)+A001611(n)` -/
def P5592705872820661714.Spec : Prop :=
  ∀ n, P5592705872820661714.a n = A097131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5592705872820661714.correct : P5592705872820661714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097131] [A097131.P5592705872820661714.a, A097131.P1457788520070489340.a] [A001611, A001611.P16593652898942925329.a, A119282, A119282.P657726413145377931.a, A000045, A000045.P11838749114346432762.a]

end A097131

/-! ## A097131.P7215928544827798128

`A005247(n)-A212804(n)`
-/

namespace A097131.P7215928544827798128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005247 n - A212804 n

end

end A097131.P7215928544827798128

namespace A097131

/-- `A005247(n)-A212804(n)` -/
def P7215928544827798128.Spec : Prop :=
  ∀ n, P7215928544827798128.a n = A097131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7215928544827798128.correct : P7215928544827798128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097131] [A097131.P7215928544827798128.a, A097131.P1457788520070489340.a] [A005247, A005247.P3125104772990869429.a, A212804, A212804.P11720252403142705008.a]

end A097131

/-! ## A097131.P3144983830618367517

`A051792(2*n+1)+A000045(n)`
-/

namespace A097131.P3144983830618367517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051792 (2 * n + 1) + A000045 n

end

end A097131.P3144983830618367517

namespace A097131

/-- `A051792(2*n+1)+A000045(n)` -/
def P3144983830618367517.Spec : Prop :=
  ∀ n, P3144983830618367517.a n = A097131 n

end A097131

/-! ## A097131.P17467467125603087484

`A053602(2*n)+A051792(2*n+1)`
-/

namespace A097131.P17467467125603087484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (2 * n) + A051792 (2 * n + 1)

end

end A097131.P17467467125603087484

namespace A097131

/-- `A053602(2*n)+A051792(2*n+1)` -/
def P17467467125603087484.Spec : Prop :=
  ∀ n, P17467467125603087484.a n = A097131 n

end A097131

/-! ## A097131.P12537412253703735739

`A000045(n+2)-A005013(n)`
-/

namespace A097131.P12537412253703735739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - A005013 n

end

end A097131.P12537412253703735739

namespace A097131

/-- `A000045(n+2)-A005013(n)` -/
def P12537412253703735739.Spec : Prop :=
  ∀ n, P12537412253703735739.a n = A097131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12537412253703735739.correct : P12537412253703735739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097131] [A097131.P12537412253703735739.a, A097131.P1457788520070489340.a] [A000045, A000045.P11838749114346432762.a, A005013, A005013.P6578864195411083068.a]

end A097131

/-! ## A097131.P1163891738436888305

`A000045(n+2)-A210209(2*n)`
-/

namespace A097131.P1163891738436888305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - A210209 (2 * n)

end

end A097131.P1163891738436888305

namespace A097131

/-- `A000045(n+2)-A210209(2*n)` -/
def P1163891738436888305.Spec : Prop :=
  ∀ n, P1163891738436888305.a n = A097131 n

end A097131

/-! ## A097131.P1585872240539523269

`A355021(n)+A355020(n+1)+A000045(n)`
-/

namespace A097131.P1585872240539523269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355021 n + A355020 (n + 1) + A000045 n

end

end A097131.P1585872240539523269

namespace A097131

/-- `A355021(n)+A355020(n+1)+A000045(n)` -/
def P1585872240539523269.Spec : Prop :=
  ∀ n, P1585872240539523269.a n = A097131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1585872240539523269.correct : P1585872240539523269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097131] [A097131.P1585872240539523269.a, A097131.P1457788520070489340.a] [A000045, A000045.P11838749114346432762.a, A355020, A355020.P11655395210472108157.a, A355021, A355021.P16287794224417540827.a, A000032, A000032.P8352177345629330861.a]

end A097131

/-! ## A097131.P8776097368436654799

`A077880(n)+A065220(n)`
-/

namespace A097131.P8776097368436654799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077880 n + A065220 n

end

end A097131.P8776097368436654799

namespace A097131

/-- `A077880(n)+A065220(n)` -/
def P8776097368436654799.Spec : Prop :=
  ∀ n, P8776097368436654799.a n = A097131 n

end A097131

/-! ## A097131.P13201563331497311547

`A000204(n+1)-A140833(n)`
-/

namespace A097131.P13201563331497311547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - A140833 n

end

end A097131.P13201563331497311547

namespace A097131

/-- `A000204(n+1)-A140833(n)` -/
def P13201563331497311547.Spec : Prop :=
  ∀ n, P13201563331497311547.a n = A097131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13201563331497311547.correct : P13201563331497311547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097131] [A097131.P13201563331497311547.a, A097131.P1457788520070489340.a] [A000204, A000204.P16665566879852712575.a, A140833, A140833.P3254759350296627235.a]

end A097131

/-! ## A097131.P11243287842892165805

`A005247(n)+A000045(n)-A000045(n+1)`
-/

namespace A097131.P11243287842892165805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005247 n + A000045 n - A000045 (n + 1)

end

end A097131.P11243287842892165805

namespace A097131

/-- `A005247(n)+A000045(n)-A000045(n+1)` -/
def P11243287842892165805.Spec : Prop :=
  ∀ n, P11243287842892165805.a n = A097131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11243287842892165805.correct : P11243287842892165805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097131] [A097131.P11243287842892165805.a, A097131.P1457788520070489340.a] [A000045, A000045.P11838749114346432762.a, A005247, A005247.P3125104772990869429.a]

end A097131

/-!
# A097132: a(n) = Sum_{k=0..n} Fibonacci(k) + (-1)^k*Fibonacci(k-1).

The programs for A097132, the canonical program `A097132.P2303992533656828860` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097132 has offset 0).

The definition of A097132 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097132.P2828518250005309441

`ogf((1+x-x^2-2x^3)/(1-x-3x^2+3x^3+x^4-x^5))`
-/

namespace A097132.P2828518250005309441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, -2] [1, -1, -3, 3, 1, -1] n

end

end A097132.P2828518250005309441

namespace A097132

/-- `ogf((1+x-x^2-2x^3)/(1-x-3x^2+3x^3+x^4-x^5))` -/
def P2828518250005309441.Spec : Prop :=
  ∀ n, P2828518250005309441.a n = A097132 n

/-- Found by the tactic `generating_function`. -/
theorem P2828518250005309441.correct : P2828518250005309441.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097132, Nat.add_sub_cancel, A097132.P2828518250005309441.a, A097132.P2303992533656828860.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097132

/-! ## A097132.P2303992533656828860

`a(n-1)+3*a(n-2)-3*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=5, a(4)=10`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097132

/-- `a(n-1)+3*a(n-2)-3*a(n-3)-a(n-4)+a(n-5)` -/
def P2303992533656828860.Spec : Prop :=
  ∀ n, P2303992533656828860.a n = A097132 n

theorem P2303992533656828860.correct : P2303992533656828860.Spec := by
  intro n
  simp only [A097132]

end A097132

/-! ## A097132.P3502831511977567855

`∑[ogf((1+x-x^2-2x^3)/(1-3x^2+x^4))]`
-/

namespace A097132.P3502831511977567855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, -2] [1, 0, -3, 0, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P3502831511977567855

namespace A097132

/-- `∑[ogf((1+x-x^2-2x^3)/(1-3x^2+x^4))]` -/
def P3502831511977567855.Spec : Prop :=
  ∀ n, P3502831511977567855.a n = A097132 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3502831511977567855.correct : P3502831511977567855.Spec := by
  sequence_tactic Tactics.keepers_merged [A097132] [A097132.P3502831511977567855.f1, A097132.P3502831511977567855.a, A097132.P2303992533656828860.a] []

end A097132

/-! ## A097132.P6250798453185442463

`∑[floor(ϕ²*a(n-2))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1`
-/

namespace A097132.P6250798453185442463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 1] fun n f1 =>
  ⌊Real.goldenRatio ^ 2 * (f1 (n - 2) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P6250798453185442463

namespace A097132

/-- `∑[floor(ϕ²*a(n-2))]` -/
def P6250798453185442463.Spec : Prop :=
  ∀ n, P6250798453185442463.a n = A097132 n

end A097132

/-! ## A097132.P2926379877658286564

`∑[3*a(n-2)-a(n-4)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1`
-/

namespace A097132.P2926379877658286564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 1] fun n f1 =>
  3 * f1 (n - 2) - f1 (n - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P2926379877658286564

namespace A097132

/-- `∑[3*a(n-2)-a(n-4)]` -/
def P2926379877658286564.Spec : Prop :=
  ∀ n, P2926379877658286564.a n = A097132 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2926379877658286564.correct : P2926379877658286564.Spec := by
  sequence_tactic Tactics.keepers_merged [A097132] [A097132.P2926379877658286564.f1, A097132.P2926379877658286564.a, A097132.P2303992533656828860.a] []

end A097132

/-! ## A097132.P7185749453222295513

`∑[A097131(n)]`
-/

namespace A097132.P7185749453222295513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097131 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P7185749453222295513

namespace A097132

/-- `∑[A097131(n)]` -/
def P7185749453222295513.Spec : Prop :=
  ∀ n, P7185749453222295513.a n = A097132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7185749453222295513.correct : P7185749453222295513.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097132] [A097132.P7185749453222295513.f1, A097132.P7185749453222295513.a, A097132.P2303992533656828860.a] [A097131, A097131.P1457788520070489340.a]

end A097132

/-! ## A097132.P1033338432806065147

`∑[A001519(round(xor(1, n)/2))]`
-/

namespace A097132.P1033338432806065147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (SequenceMachineLib.roundAway ((Nat.xor 1 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P1033338432806065147

namespace A097132

/-- `∑[A001519(round(xor(1, n)/2))]` -/
def P1033338432806065147.Spec : Prop :=
  ∀ n, P1033338432806065147.a n = A097132 n

end A097132

/-! ## A097132.P9022839829618496507

`A087123(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A097132.P9022839829618496507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A087123 (n - 1) + a (n - 1)

end

end A097132.P9022839829618496507

namespace A097132

/-- `A087123(n-1)+a(n-1)` -/
def P9022839829618496507.Spec : Prop :=
  ∀ n, P9022839829618496507.a n = A097132 n

end A097132

/-! ## A097132.P4744613360248456518

`∑[A000045(xor(1, (2-n)%2)+n)]`
-/

namespace A097132.P4744613360248456518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Int.xor 1 (Int.tmod (2 - (n : ℤ)) 2) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P4744613360248456518

namespace A097132

/-- `∑[A000045(xor(1, (2-n)%2)+n)]` -/
def P4744613360248456518.Spec : Prop :=
  ∀ n, P4744613360248456518.a n = A097132 n

end A097132

/-! ## A097132.P5063884467814280821

`∑[A000045(∑[gcd(7, n%2)]%(n+2))]`
-/

namespace A097132.P5063884467814280821
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 7 (n % 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 ((∑ j ∈ Finset.range (n + 1), f2 j) % (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P5063884467814280821

namespace A097132

/-- `∑[A000045(∑[gcd(7, n%2)]%(n+2))]` -/
def P5063884467814280821.Spec : Prop :=
  ∀ n, P5063884467814280821.a n = A097132 n

end A097132

/-! ## A097132.P11594252034212094432

`A355020(n)+A140833(n)`
-/

namespace A097132.P11594252034212094432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355020 n + A140833 n

end

end A097132.P11594252034212094432

namespace A097132

/-- `A355020(n)+A140833(n)` -/
def P11594252034212094432.Spec : Prop :=
  ∀ n, P11594252034212094432.a n = A097132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11594252034212094432.correct : P11594252034212094432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097132] [A097132.P11594252034212094432.a, A097132.P2303992533656828860.a] [A140833, A140833.P3254759350296627235.a, A355020, A355020.P11655395210472108157.a, A000045, A000045.P11838749114346432762.a]

end A097132

/-! ## A097132.P18415728612115796078

`∑[A001519(∑[A280193(n)])]`
-/

namespace A097132.P18415728612115796078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280193 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P18415728612115796078

namespace A097132

/-- `∑[A001519(∑[A280193(n)])]` -/
def P18415728612115796078.Spec : Prop :=
  ∀ n, P18415728612115796078.a n = A097132 n

end A097132

/-! ## A097132.P5096572687793738496

`∑[A212804(2*A028242(n))]`
-/

namespace A097132.P5096572687793738496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 * A028242 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P5096572687793738496

namespace A097132

/-- `∑[A212804(2*A028242(n))]` -/
def P5096572687793738496.Spec : Prop :=
  ∀ n, P5096572687793738496.a n = A097132 n

end A097132

/-! ## A097132.P2235464250806064567

`A112469(n)+∑[A000045(n)]`
-/

namespace A097132.P2235464250806064567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112469 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P2235464250806064567

namespace A097132

/-- `A112469(n)+∑[A000045(n)]` -/
def P2235464250806064567.Spec : Prop :=
  ∀ n, P2235464250806064567.a n = A097132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2235464250806064567.correct : P2235464250806064567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097132] [A097132.P2235464250806064567.f1, A097132.P2235464250806064567.a, A097132.P2303992533656828860.a] [A000045, A000045.P11838749114346432762.a, A112469, A112469.P390399600049466155.a]

end A097132

/-! ## A097132.P16657806377502758240

`A112469(n)+∑[A002062(n)-n]`
-/

namespace A097132.P16657806377502758240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002062 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112469 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097132.P16657806377502758240

namespace A097132

/-- `A112469(n)+∑[A002062(n)-n]` -/
def P16657806377502758240.Spec : Prop :=
  ∀ n, P16657806377502758240.a n = A097132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16657806377502758240.correct : P16657806377502758240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097132] [A097132.P16657806377502758240.f1, A097132.P16657806377502758240.a, A097132.P2303992533656828860.a] [A002062, A002062.P4072436808255348786.a, A112469, A112469.P390399600049466155.a, A000045, A000045.P11838749114346432762.a]

end A097132

/-! ## A097132.P868422170175614953

`A228208(n+1)-A000071(n+1)`
-/

namespace A097132.P868422170175614953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228208 (n + 1) - A000071 (n + 1)

end

end A097132.P868422170175614953

namespace A097132

/-- `A228208(n+1)-A000071(n+1)` -/
def P868422170175614953.Spec : Prop :=
  ∀ n, P868422170175614953.a n = A097132 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P868422170175614953.correct : P868422170175614953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097132] [A097132.P868422170175614953.a, A097132.P2303992533656828860.a] [A000071, A000071.P17543778731970887199.a, A228208, A228208.P2388121338012055781.a, A000045, A000045.P11838749114346432762.a]

end A097132

/-!
# A097133: a(n) = 3*Fibonacci(n) + (-1)^n.

The programs for A097133, the canonical program `A097133.P8765087411326853720` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097133 has offset 0).

The definition of A097133 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*A000045(n)+(-1)^n` (program `A097133.P8765087411326853720`, by `A097133.P8765087411326853720.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097133.P190558605530080737

`ogf((1+2x+2x^2)/(1-2x^2-x^3))`
-/

namespace A097133.P190558605530080737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2] [1, 0, -2, -1] n

end

end A097133.P190558605530080737

namespace A097133

/-- `ogf((1+2x+2x^2)/(1-2x^2-x^3))` -/
def P190558605530080737.Spec : Prop :=
  ∀ n, P190558605530080737.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P190558605530080737.correct : P190558605530080737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P190558605530080737.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a]

end A097133

/-! ## A097133.P11774497539036511650

`2*a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A097133.P11774497539036511650
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  2 * a (n - 2) + a (n - 3)

end

end A097133.P11774497539036511650

namespace A097133

/-- `2*a(n-2)+a(n-3)` -/
def P11774497539036511650.Spec : Prop :=
  ∀ n, (P11774497539036511650.a n : ℤ) = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11774497539036511650.correct : P11774497539036511650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P11774497539036511650.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a]

end A097133

/-! ## A097133.P8765087411326853720

`3*A000045(n)+(-1)^n`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097133

/-- `3*A000045(n)+(-1)^n` -/
def P8765087411326853720.Spec : Prop :=
  ∀ n, P8765087411326853720.a n = A097133 n

theorem P8765087411326853720.correct : P8765087411326853720.Spec := by
  intro n
  simp only [A097133]

end A097133

/-! ## A097133.P2517805819002905627

`a(n-1)+a(n-2)+(-1)^n` with `a(0)=1, a(1)=2`
-/

namespace A097133.P2517805819002905627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 2) + (-1) ^ n)

end

end A097133.P2517805819002905627

namespace A097133

/-- `a(n-1)+a(n-2)+(-1)^n` -/
def P2517805819002905627.Spec : Prop :=
  ∀ n, P2517805819002905627.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2517805819002905627.correct : P2517805819002905627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P2517805819002905627.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a]

end A097133

/-! ## A097133.P7231397204197161957

`a(n-2)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A097133.P7231397204197161957
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 2) + a (n - 2) + a (n - 3)

end

end A097133.P7231397204197161957

namespace A097133

/-- `a(n-2)+a(n-2)+a(n-3)` -/
def P7231397204197161957.Spec : Prop :=
  ∀ n, (P7231397204197161957.a n : ℤ) = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7231397204197161957.correct : P7231397204197161957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P7231397204197161957.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a]

end A097133

/-! ## A097133.P7361908577539739804

`3*a(n-2)-(a(n-2)-a(n-3))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A097133.P7361908577539739804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  3 * a (n - 2) - (a (n - 2) - a (n - 3))

end

end A097133.P7361908577539739804

namespace A097133

/-- `3*a(n-2)-(a(n-2)-a(n-3))` -/
def P7361908577539739804.Spec : Prop :=
  ∀ n, P7361908577539739804.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7361908577539739804.correct : P7361908577539739804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P7361908577539739804.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a]

end A097133

/-! ## A097133.P9733593279407898854

`A187893(n)-2*n%2`
-/

namespace A097133.P9733593279407898854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n - ((2 * (n % 2) : ℕ) : ℤ)

end

end A097133.P9733593279407898854

namespace A097133

/-- `A187893(n)-2*n%2` -/
def P9733593279407898854.Spec : Prop :=
  ∀ n, P9733593279407898854.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9733593279407898854.correct : P9733593279407898854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P9733593279407898854.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A097133

/-! ## A097133.P8985712403621521819

`A033999(n)+A022086(n)`
-/

namespace A097133.P8985712403621521819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n + A022086 n

end

end A097133.P8985712403621521819

namespace A097133

/-- `A033999(n)+A022086(n)` -/
def P8985712403621521819.Spec : Prop :=
  ∀ n, P8985712403621521819.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8985712403621521819.correct : P8985712403621521819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P8985712403621521819.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A033999, A033999.P17703899380244199787.a, A187893, A187893.P11336405958645449488.a]

end A097133

/-! ## A097133.P15769307310548262812

`A097135(n)-A062157(n)`
-/

namespace A097133.P15769307310548262812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 n - A062157 n

end

end A097133.P15769307310548262812

namespace A097133

/-- `A097135(n)-A062157(n)` -/
def P15769307310548262812.Spec : Prop :=
  ∀ n, P15769307310548262812.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15769307310548262812.correct : P15769307310548262812.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P15769307310548262812.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A062157, A062157.P13834877263571195293.a, A097135, A097135.P5878186799918296249.a]

end A097133

/-! ## A097133.P4967700494691305204

`A187893(n)-A010673(n)`
-/

namespace A097133.P4967700494691305204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n - A010673 n

end

end A097133.P4967700494691305204

namespace A097133

/-- `A187893(n)-A010673(n)` -/
def P4967700494691305204.Spec : Prop :=
  ∀ n, P4967700494691305204.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4967700494691305204.correct : P4967700494691305204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P4967700494691305204.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A010673, A010673.P315411129155871031.a, A187893, A187893.P11336405958645449488.a]

end A097133

/-! ## A097133.P13592526516897782031

`A118658(n+1)+A008346(n)`
-/

namespace A097133.P13592526516897782031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 (n + 1) + A008346 n

end

end A097133.P13592526516897782031

namespace A097133

/-- `A118658(n+1)+A008346(n)` -/
def P13592526516897782031.Spec : Prop :=
  ∀ n, P13592526516897782031.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13592526516897782031.correct : P13592526516897782031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P13592526516897782031.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A008346, A008346.P8004040718753913505.a, A118658, A118658.P8652943087803871292.a]

end A097133

/-! ## A097133.P12120330926740395306

`A181716(n)+A000045(n+1)`
-/

namespace A097133.P12120330926740395306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181716 n + A000045 (n + 1)

end

end A097133.P12120330926740395306

namespace A097133

/-- `A181716(n)+A000045(n+1)` -/
def P12120330926740395306.Spec : Prop :=
  ∀ n, P12120330926740395306.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12120330926740395306.correct : P12120330926740395306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P12120330926740395306.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A181716, A181716.P17974223439602299086.a]

end A097133

/-! ## A097133.P17057797498904917671

`A066983(n+2)+A000045(n)`
-/

namespace A097133.P17057797498904917671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066983 (n + 2) + A000045 n

end

end A097133.P17057797498904917671

namespace A097133

/-- `A066983(n+2)+A000045(n)` -/
def P17057797498904917671.Spec : Prop :=
  ∀ n, P17057797498904917671.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17057797498904917671.correct : P17057797498904917671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P17057797498904917671.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A066983, A066983.P9158293881669286122.a]

end A097133

/-! ## A097133.P10826044742041023675

`A078024(n)+A007492(n+2)`
-/

namespace A097133.P10826044742041023675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078024 n + A007492 (n + 2)

end

end A097133.P10826044742041023675

namespace A097133

/-- `A078024(n)+A007492(n+2)` -/
def P10826044742041023675.Spec : Prop :=
  ∀ n, P10826044742041023675.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10826044742041023675.correct : P10826044742041023675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P10826044742041023675.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A007492, A007492.P3468359899504453901.a, A078024, A078024.P4218849441744300319.a]

end A097133

/-! ## A097133.P13619363074076071534

`A020695(n)-A066983(n+1)`
-/

namespace A097133.P13619363074076071534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A066983 (n + 1)

end

end A097133.P13619363074076071534

namespace A097133

/-- `A020695(n)-A066983(n+1)` -/
def P13619363074076071534.Spec : Prop :=
  ∀ n, P13619363074076071534.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13619363074076071534.correct : P13619363074076071534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P13619363074076071534.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A020695, A020695.P5292720263086745780.a, A066983, A066983.P9158293881669286122.a]

end A097133

/-! ## A097133.P3497004613122287764

`A098600(n+1)-A212804(n)`
-/

namespace A097133.P3497004613122287764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098600 (n + 1) - A212804 n

end

end A097133.P3497004613122287764

namespace A097133

/-- `A098600(n+1)-A212804(n)` -/
def P3497004613122287764.Spec : Prop :=
  ∀ n, P3497004613122287764.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3497004613122287764.correct : P3497004613122287764.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P3497004613122287764.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A098600, A098600.P9313807844199052119.a, A212804, A212804.P11720252403142705008.a]

end A097133

/-! ## A097133.P7525143234776886646

`A008346(n)+2*A000045(n)`
-/

namespace A097133.P7525143234776886646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008346 n + 2 * A000045 n

end

end A097133.P7525143234776886646

namespace A097133

/-- `A008346(n)+2*A000045(n)` -/
def P7525143234776886646.Spec : Prop :=
  ∀ n, P7525143234776886646.a n = A097133 n

/-- Found by the tactic `unfold_references`. -/
theorem P7525143234776886646.correct : P7525143234776886646.Spec := by
  intro n
  simp only [A097133, Nat.add_sub_cancel, A097133.P7525143234776886646.a, A097133.P8765087411326853720.a, A000045, A000045.P11838749114346432762.a, A008346, A008346.P8004040718753913505.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097133

/-! ## A097133.P15258191814344421398

`A008346(n)+A022087(n)/2`
-/

namespace A097133.P15258191814344421398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008346 n : ℚ) + (A022087 n : ℚ) / 2

end

end A097133.P15258191814344421398

namespace A097133

/-- `A008346(n)+A022087(n)/2` -/
def P15258191814344421398.Spec : Prop :=
  ∀ n, P15258191814344421398.a n = (A097133 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15258191814344421398.correct : P15258191814344421398.Spec := by
  intro n
  simp only [A097133, Nat.add_sub_cancel, A097133.P15258191814344421398.a, A097133.P8765087411326853720.a, A000045, A000045.P11838749114346432762.a, A008346, A008346.P8004040718753913505.a, A022087, A022087.P15759272974687768527.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A097133

/-! ## A097133.P72624990563527805

`Δ[A014217(n)]+A000045(n+1)`
-/

namespace A097133.P72624990563527805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + A000045 (n + 1)

end

end A097133.P72624990563527805

namespace A097133

/-- `Δ[A014217(n)]+A000045(n+1)` -/
def P72624990563527805.Spec : Prop :=
  ∀ n, P72624990563527805.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P72624990563527805.correct : P72624990563527805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P72624990563527805.f1, A097133.P72624990563527805.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A014217, A014217.P8659512784406286938.a]

end A097133

/-! ## A097133.P11123701612670873665

`A103609(2*n)+A066983(n+2)`
-/

namespace A097133.P11123701612670873665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (2 * n) + A066983 (n + 2)

end

end A097133.P11123701612670873665

namespace A097133

/-- `A103609(2*n)+A066983(n+2)` -/
def P11123701612670873665.Spec : Prop :=
  ∀ n, P11123701612670873665.a n = A097133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11123701612670873665.correct : P11123701612670873665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097133] [A097133.P11123701612670873665.a, A097133.P8765087411326853720.a] [A000045, A000045.P11838749114346432762.a, A066983, A066983.P9158293881669286122.a, A103609, A103609.P15544429394990847361.a]

end A097133

/-!
# A097134: a(n) = 3*Fibonacci(2*n) + 0^n.

The programs for A097134, the canonical program `A097134.P3214108059133272328` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097134 has offset 0).

The definition of A097134 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*A000045(2*n)+0^n` (program `A097134.P3214108059133272328`, by `A097134.P3214108059133272328.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097134.P995891144618415787

`ogf((1+x^2)/(1-3x+x^2))`
-/

namespace A097134.P995891144618415787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1] [1, -3, 1] n

end

end A097134.P995891144618415787

namespace A097134

/-- `ogf((1+x^2)/(1-3x+x^2))` -/
def P995891144618415787.Spec : Prop :=
  ∀ n, P995891144618415787.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P995891144618415787.correct : P995891144618415787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P995891144618415787.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a]

end A097134

/-! ## A097134.P10157896598914529022

`3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A097134.P10157896598914529022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  3 * a (n - 1) - a (n - 2)

end

end A097134.P10157896598914529022

namespace A097134

/-- `3*a(n-1)-a(n-2)` -/
def P10157896598914529022.Spec : Prop :=
  ∀ n, P10157896598914529022.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10157896598914529022.correct : P10157896598914529022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P10157896598914529022.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a]

end A097134

/-! ## A097134.P14610099831817189571

`A097135(2*n)`
-/

namespace A097134.P14610099831817189571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 (2 * n)

end

end A097134.P14610099831817189571

namespace A097134

/-- `A097135(2*n)` -/
def P14610099831817189571.Spec : Prop :=
  ∀ n, P14610099831817189571.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14610099831817189571.correct : P14610099831817189571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P14610099831817189571.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a, A097135, A097135.P5878186799918296249.a]

end A097134

/-! ## A097134.P3214108059133272328

`3*A000045(2*n)+0^n`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097134

/-- `3*A000045(2*n)+0^n` -/
def P3214108059133272328.Spec : Prop :=
  ∀ n, P3214108059133272328.a n = A097134 n

theorem P3214108059133272328.correct : P3214108059133272328.Spec := by
  intro n
  simp only [A097134]

end A097134

/-! ## A097134.P10311040130888717422

`ceil(ϕ²*a(n-1))` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A097134.P10311040130888717422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  ⌈Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌉

end

end A097134.P10311040130888717422

namespace A097134

/-- `ceil(ϕ²*a(n-1))` -/
def P10311040130888717422.Spec : Prop :=
  ∀ n, P10311040130888717422.a n = A097134 n

end A097134

/-! ## A097134.P4500837107306835109

`round(ϕ²*a(n-1))` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A097134.P4500837107306835109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))

end

end A097134.P4500837107306835109

namespace A097134

/-- `round(ϕ²*a(n-1))` -/
def P4500837107306835109.Spec : Prop :=
  ∀ n, P4500837107306835109.a n = A097134 n

end A097134

/-! ## A097134.P11319463487669658935

`ceil(a(n-1)/(2-ϕ))` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A097134.P11319463487669658935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  ⌈(a (n - 1) : ℝ) / (2 - Real.goldenRatio)⌉

end

end A097134.P11319463487669658935

namespace A097134

/-- `ceil(a(n-1)/(2-ϕ))` -/
def P11319463487669658935.Spec : Prop :=
  ∀ n, P11319463487669658935.a n = A097134 n

end A097134

/-! ## A097134.P2385615537068823223

`ceil(ϕ*ϕ*a(n-1))` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A097134.P2385615537068823223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  ⌈Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ))⌉

end

end A097134.P2385615537068823223

namespace A097134

/-- `ceil(ϕ*ϕ*a(n-1))` -/
def P2385615537068823223.Spec : Prop :=
  ∀ n, P2385615537068823223.a n = A097134 n

end A097134

/-! ## A097134.P5216101734270197083

`∑[floor(ϕ²*a(n-1))]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A097134.P5216101734270197083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  ⌊Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097134.P5216101734270197083

namespace A097134

/-- `∑[floor(ϕ²*a(n-1))]` -/
def P5216101734270197083.Spec : Prop :=
  ∀ n, P5216101734270197083.a n = A097134 n

end A097134

/-! ## A097134.P15504613788940256703

`lcm(2, A099857(n))/2`
-/

namespace A097134.P15504613788940256703
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A099857 n) : ℚ) / 2

end

end A097134.P15504613788940256703

namespace A097134

/-- `lcm(2, A099857(n))/2` -/
def P15504613788940256703.Spec : Prop :=
  ∀ n, P15504613788940256703.a n = (A097134 n : ℚ)

end A097134

/-! ## A097134.P3771208667598101723

`∑{#}[n, C(n, #)*A097133(#)]`
-/

namespace A097134.P3771208667598101723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A097133 k

end

end A097134.P3771208667598101723

namespace A097134

/-- `∑{#}[n, C(n, #)*A097133(#)]` -/
def P3771208667598101723.Spec : Prop :=
  ∀ n, P3771208667598101723.a n = A097134 n

end A097134

/-! ## A097134.P54946675185238632

`floor(3/ϕ*A000045(Δ[n²]))`
-/

namespace A097134.P54946675185238632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 / Real.goldenRatio * (A000045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℝ)⌋

end

end A097134.P54946675185238632

namespace A097134

/-- `floor(3/ϕ*A000045(Δ[n²]))` -/
def P54946675185238632.Spec : Prop :=
  ∀ n, P54946675185238632.a n = A097134 n

end A097134

/-! ## A097134.P8094998089661962410

`floor(3*A000045(2*n+1)/ϕ)`
-/

namespace A097134.P8094998089661962410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 * ((A000045 (2 * n + 1) : ℝ) / Real.goldenRatio)⌋

end

end A097134.P8094998089661962410

namespace A097134

/-- `floor(3*A000045(2*n+1)/ϕ)` -/
def P8094998089661962410.Spec : Prop :=
  ∀ n, P8094998089661962410.a n = A097134 n

end A097134

/-! ## A097134.P7608488634782749200

`A131326(A004273(n))`
-/

namespace A097134.P7608488634782749200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131326 (A004273 n).toNat

end

end A097134.P7608488634782749200

namespace A097134

/-- `A131326(A004273(n))` -/
def P7608488634782749200.Spec : Prop :=
  ∀ n, P7608488634782749200.a n = A097134 n

end A097134

/-! ## A097134.P2917475881876564781

`A097132(A004277(n))-1`
-/

namespace A097134.P2917475881876564781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097132 (A004277 n).toNat - 1

end

end A097134.P2917475881876564781

namespace A097134

/-- `A097132(A004277(n))-1` -/
def P2917475881876564781.Spec : Prop :=
  ∀ n, P2917475881876564781.a n = A097134 n

end A097134

/-! ## A097134.P7369868966475920873

`A097136(n)+A057428(n)`
-/

namespace A097134.P7369868966475920873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097136 n + A057428 n

end

end A097134.P7369868966475920873

namespace A097134

/-- `A097136(n)+A057428(n)` -/
def P7369868966475920873.Spec : Prop :=
  ∀ n, P7369868966475920873.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7369868966475920873.correct : P7369868966475920873.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P7369868966475920873.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a, A057428, A057428.P8574537373872850588.a, A097136, A097136.P11289545139189861540.a]

end A097134

/-! ## A097134.P3258654186357077375

`A031506(n)-A027941(n)`
-/

namespace A097134.P3258654186357077375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031506 n - A027941 n

end

end A097134.P3258654186357077375

namespace A097134

/-- `A031506(n)-A027941(n)` -/
def P3258654186357077375.Spec : Prop :=
  ∀ n, P3258654186357077375.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3258654186357077375.correct : P3258654186357077375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P3258654186357077375.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a, A027941, A027941.P8226647174057246379.a, A031506, A031506.P10158666197518081574.a]

end A097134

/-! ## A097134.P186246657971889810

`A048575(n)-A055819(n)`
-/

namespace A097134.P186246657971889810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 n - A055819 n

end

end A097134.P186246657971889810

namespace A097134

/-- `A048575(n)-A055819(n)` -/
def P186246657971889810.Spec : Prop :=
  ∀ n, P186246657971889810.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P186246657971889810.correct : P186246657971889810.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P186246657971889810.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a, A048575, A048575.P12938457523830492032.a, A055819, A055819.P12981652433304694164.a]

end A097134

/-! ## A097134.P16963242618962085030

`A097136(n)-A057427(n)`
-/

namespace A097134.P16963242618962085030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097136 n - A057427 n

end

end A097134.P16963242618962085030

namespace A097134

/-- `A097136(n)-A057427(n)` -/
def P16963242618962085030.Spec : Prop :=
  ∀ n, P16963242618962085030.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16963242618962085030.correct : P16963242618962085030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P16963242618962085030.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a, A057427, A057427.P17645173493419391152.a, A097136, A097136.P11289545139189861540.a]

end A097134

/-! ## A097134.P15140564337616291319

`A069403(n)-A293064(n)`
-/

namespace A097134.P15140564337616291319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069403 n - A293064 n

end

end A097134.P15140564337616291319

namespace A097134

/-- `A069403(n)-A293064(n)` -/
def P15140564337616291319.Spec : Prop :=
  ∀ n, P15140564337616291319.a n = A097134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15140564337616291319.correct : P15140564337616291319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097134] [A097134.P15140564337616291319.a, A097134.P3214108059133272328.a] [A000045, A000045.P11838749114346432762.a, A069403, A069403.P14733193405726380108.a, A293064, A293064.P2457053488063224355.a]

end A097134

/-!
# A097135: a(0) = 1; for n>0, a(n) = 3*Fibonacci(n).

The programs for A097135, the canonical program `A097135.P5878186799918296249` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097135 has offset 0).

The definition of A097135 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097135.P4152423193272701872

`ogf((1+2x-x^2)/(1-x-x^2))`
-/

namespace A097135.P4152423193272701872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, -1, -1] n

end

end A097135.P4152423193272701872

namespace A097135

/-- `ogf((1+2x-x^2)/(1-x-x^2))` -/
def P4152423193272701872.Spec : Prop :=
  ∀ n, P4152423193272701872.a n = A097135 n

/-- Found by the tactic `generating_function`. -/
theorem P4152423193272701872.correct : P4152423193272701872.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097135, Nat.add_sub_cancel, A097135.P4152423193272701872.a, A097135.P5878186799918296249.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097135

/-! ## A097135.P5878186799918296249

`a(n-1)+a(n-2)` with `a(0)=1, a(1)=3, a(2)=3`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097135

/-- `a(n-1)+a(n-2)` -/
def P5878186799918296249.Spec : Prop :=
  ∀ n, (P5878186799918296249.a n : ℤ) = A097135 n

theorem P5878186799918296249.correct : P5878186799918296249.Spec := by
  intro n
  simp only [A097135]

end A097135

/-! ## A097135.P5422399681052575192

`round(ϕ*a(n-1))` with `a(0)=1, a(1)=3, a(2)=3, a(3)=6, a(4)=9`
-/

namespace A097135.P5422399681052575192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3, 6, 9] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ))

end

end A097135.P5422399681052575192

namespace A097135

/-- `round(ϕ*a(n-1))` -/
def P5422399681052575192.Spec : Prop :=
  ∀ n, P5422399681052575192.a n = A097135 n

end A097135

/-! ## A097135.P1837028179958601716

`a(n-1)-floor(-a(n-2))` with `a(0)=1, a(1)=3, a(2)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A097135.P1837028179958601716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A097135.P1837028179958601716

namespace A097135

/-- `a(n-1)-floor(-a(n-2))` -/
def P1837028179958601716.Spec : Prop :=
  ∀ n, P1837028179958601716.a n = A097135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1837028179958601716.correct : P1837028179958601716.Spec := by
  sequence_tactic Tactics.keepers_merged [A097135] [A097135.P1837028179958601716.a, A097135.P5878186799918296249.a] []

end A097135

/-! ## A097135.P545877638194378149

`a(n-1)-ceil(-a(n-2))` with `a(0)=1, a(1)=3, a(2)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A097135.P545877638194378149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A097135.P545877638194378149

namespace A097135

/-- `a(n-1)-ceil(-a(n-2))` -/
def P545877638194378149.Spec : Prop :=
  ∀ n, P545877638194378149.a n = A097135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P545877638194378149.correct : P545877638194378149.Spec := by
  sequence_tactic Tactics.keepers_merged [A097135] [A097135.P545877638194378149.a, A097135.P5878186799918296249.a] []

end A097135

/-! ## A097135.P12407225724574019312

`a(n-1)-round(-a(n-2))` with `a(0)=1, a(1)=3, a(2)=3`

`round` is left out, it is the identity on integers.
-/

namespace A097135.P12407225724574019312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  a (n - 1) - (-a (n - 2))

end

end A097135.P12407225724574019312

namespace A097135

/-- `a(n-1)-round(-a(n-2))` -/
def P12407225724574019312.Spec : Prop :=
  ∀ n, P12407225724574019312.a n = A097135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12407225724574019312.correct : P12407225724574019312.Spec := by
  sequence_tactic Tactics.keepers_merged [A097135] [A097135.P12407225724574019312.a, A097135.P5878186799918296249.a] []

end A097135

/-! ## A097135.P11899794856609136773

`abs(Δ[a(n-2)-a(n-1)])` with `a(0)=2, a(1)=3, a(2)=0`
-/

namespace A097135.P11899794856609136773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 0] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A097135.P11899794856609136773

namespace A097135

/-- `abs(Δ[a(n-2)-a(n-1)])` -/
def P11899794856609136773.Spec : Prop :=
  ∀ n, P11899794856609136773.a n = A097135 n

end A097135

/-! ## A097135.P15652051584760664020

`a(n-1)-(char[2]-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A097135.P15652051584760664020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) - (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 2))

end

end A097135.P15652051584760664020

namespace A097135

/-- `a(n-1)-(char[2]-a(n-2))` -/
def P15652051584760664020.Spec : Prop :=
  ∀ n, P15652051584760664020.a n = A097135 n

end A097135

/-! ## A097135.P1543162234559327125

`2*a(n-1)-a(n-3)` with `a(0)=1, a(1)=3, a(2)=3, a(3)=6`
-/

namespace A097135.P1543162234559327125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3, 6] fun n a =>
  2 * a (n - 1) - a (n - 3)

end

end A097135.P1543162234559327125

namespace A097135

/-- `2*a(n-1)-a(n-3)` -/
def P1543162234559327125.Spec : Prop :=
  ∀ n, P1543162234559327125.a n = A097135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1543162234559327125.correct : P1543162234559327125.Spec := by
  sequence_tactic Tactics.keepers_merged [A097135] [A097135.P1543162234559327125.a, A097135.P5878186799918296249.a] []

end A097135

/-! ## A097135.P9240423000333236858

`a(n-1)-floor(2/n-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A097135.P9240423000333236858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) - ⌊2 / (n : ℚ) - (a (n - 2) : ℚ)⌋

end

end A097135.P9240423000333236858

namespace A097135

/-- `a(n-1)-floor(2/n-a(n-2))` -/
def P9240423000333236858.Spec : Prop :=
  ∀ n, P9240423000333236858.a n = A097135 n

end A097135

/-! ## A097135.P3338314917603105257

`1-floor(1-a(n-1)-a(n-2))` with `a(0)=1, a(1)=3, a(2)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A097135.P3338314917603105257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n a =>
  1 - (1 - a (n - 1) - a (n - 2))

end

end A097135.P3338314917603105257

namespace A097135

/-- `1-floor(1-a(n-1)-a(n-2))` -/
def P3338314917603105257.Spec : Prop :=
  ∀ n, P3338314917603105257.a n = A097135 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3338314917603105257.correct : P3338314917603105257.Spec := by
  sequence_tactic Tactics.keepers_merged [A097135] [A097135.P3338314917603105257.a, A097135.P5878186799918296249.a] []

end A097135

/-! ## A097135.P9709646981553412163

`floor(A022086(n)+Δ[sqrt(n)])`
-/

namespace A097135.P9709646981553412163
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A022086 n : ℝ) + (f1 (n + 1) - f1 n)⌋

end

end A097135.P9709646981553412163

namespace A097135

/-- `floor(A022086(n)+Δ[sqrt(n)])` -/
def P9709646981553412163.Spec : Prop :=
  ∀ n, P9709646981553412163.a n = A097135 n

end A097135

/-! ## A097135.P16020213351188625185

`3*(a(n-1)-A000032(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A097135.P16020213351188625185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 * (a (n - 1) - A000032 (n - 2))

end

end A097135.P16020213351188625185

namespace A097135

/-- `3*(a(n-1)-A000032(n-2))` -/
def P16020213351188625185.Spec : Prop :=
  ∀ n, P16020213351188625185.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16020213351188625185.correct : P16020213351188625185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P16020213351188625185.a, A097135.P5878186799918296249.a] [A000032, A000032.P8352177345629330861.a]

end A097135

/-! ## A097135.P3797654966104069922

`A022086(n)+A000007(n)`
-/

namespace A097135.P3797654966104069922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n + A000007 n

end

end A097135.P3797654966104069922

namespace A097135

/-- `A022086(n)+A000007(n)` -/
def P3797654966104069922.Spec : Prop :=
  ∀ n, P3797654966104069922.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3797654966104069922.correct : P3797654966104069922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P3797654966104069922.a, A097135.P5878186799918296249.a] [A000007, A000007.P6599383543502402472.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A097135

/-! ## A097135.P6350123690703596795

`A055389(n)+A000045(n)`
-/

namespace A097135.P6350123690703596795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 n + A000045 n

end

end A097135.P6350123690703596795

namespace A097135

/-- `A055389(n)+A000045(n)` -/
def P6350123690703596795.Spec : Prop :=
  ∀ n, P6350123690703596795.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6350123690703596795.correct : P6350123690703596795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P6350123690703596795.a, A097135.P5878186799918296249.a] [A000045, A000045.P11838749114346432762.a, A055389, A055389.P6564026117531553464.a]

end A097135

/-! ## A097135.P8868614261974875861

`A097133(n)+A062157(n)`
-/

namespace A097135.P8868614261974875861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097133 n + A062157 n

end

end A097135.P8868614261974875861

namespace A097135

/-- `A097133(n)+A062157(n)` -/
def P8868614261974875861.Spec : Prop :=
  ∀ n, P8868614261974875861.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8868614261974875861.correct : P8868614261974875861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P8868614261974875861.a, A097135.P5878186799918296249.a] [A062157, A062157.P13834877263571195293.a, A097133, A097133.P8765087411326853720.a, A000045, A000045.P11838749114346432762.a]

end A097135

/-! ## A097135.P12066965938824851173

`A187893(n)+A057428(n)`
-/

namespace A097135.P12066965938824851173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n + A057428 n

end

end A097135.P12066965938824851173

namespace A097135

/-- `A187893(n)+A057428(n)` -/
def P12066965938824851173.Spec : Prop :=
  ∀ n, P12066965938824851173.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12066965938824851173.correct : P12066965938824851173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P12066965938824851173.a, A097135.P5878186799918296249.a] [A057428, A057428.P8574537373872850588.a, A187893, A187893.P11336405958645449488.a]

end A097135

/-! ## A097135.P13182376425068890203

`A020695(n)-A006355(n)`
-/

namespace A097135.P13182376425068890203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A006355 n

end

end A097135.P13182376425068890203

namespace A097135

/-- `A020695(n)-A006355(n)` -/
def P13182376425068890203.Spec : Prop :=
  ∀ n, P13182376425068890203.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13182376425068890203.correct : P13182376425068890203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P13182376425068890203.a, A097135.P5878186799918296249.a] [A006355, A006355.P1385237304681338080.a, A020695, A020695.P5292720263086745780.a]

end A097135

/-! ## A097135.P17744706743390711242

`A187893(n)-A057427(n)`
-/

namespace A097135.P17744706743390711242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 n - A057427 n

end

end A097135.P17744706743390711242

namespace A097135

/-- `A187893(n)-A057427(n)` -/
def P17744706743390711242.Spec : Prop :=
  ∀ n, P17744706743390711242.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17744706743390711242.correct : P17744706743390711242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P17744706743390711242.a, A097135.P5878186799918296249.a] [A057427, A057427.P17645173493419391152.a, A187893, A187893.P11336405958645449488.a]

end A097135

/-! ## A097135.P13701788550411854505

`max(A000034(n), A022086(n))`
-/

namespace A097135.P13701788550411854505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A000034 n) (A022086 n)

end

end A097135.P13701788550411854505

namespace A097135

/-- `max(A000034(n), A022086(n))` -/
def P13701788550411854505.Spec : Prop :=
  ∀ n, P13701788550411854505.a n = A097135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13701788550411854505.correct : P13701788550411854505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097135] [A097135.P13701788550411854505.a, A097135.P5878186799918296249.a] [A000034, A000034.P10773112074177680709.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A097135

/-!
# A097136: a(n) = 3*Fibonacci(2*n) + 1.

The programs for A097136, the canonical program `A097136.P11289545139189861540` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097136 has offset 0).

The definition of A097136 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*A000045(2*n)+1` (program `A097136.P11289545139189861540`, by `A097136.P11289545139189861540.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097136.P15437154885526243636

`ogf((1-2x^2)/(1-4x+4x^2-x^3))`
-/

namespace A097136.P15437154885526243636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2] [1, -4, 4, -1] n

end

end A097136.P15437154885526243636

namespace A097136

/-- `ogf((1-2x^2)/(1-4x+4x^2-x^3))` -/
def P15437154885526243636.Spec : Prop :=
  ∀ n, P15437154885526243636.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15437154885526243636.correct : P15437154885526243636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P15437154885526243636.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a]

end A097136

/-! ## A097136.P18031910679519108452

`4*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=1, a(1)=4, a(2)=10`
-/

namespace A097136.P18031910679519108452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 10] fun n a =>
  4 * a (n - 1) - 4 * a (n - 2) + a (n - 3)

end

end A097136.P18031910679519108452

namespace A097136

/-- `4*a(n-1)-4*a(n-2)+a(n-3)` -/
def P18031910679519108452.Spec : Prop :=
  ∀ n, P18031910679519108452.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18031910679519108452.correct : P18031910679519108452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P18031910679519108452.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a]

end A097136

/-! ## A097136.P7949538295134148988

`A097132(2*n)`
-/

namespace A097136.P7949538295134148988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097132 (2 * n)

end

end A097136.P7949538295134148988

namespace A097136

/-- `A097132(2*n)` -/
def P7949538295134148988.Spec : Prop :=
  ∀ n, P7949538295134148988.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7949538295134148988.correct : P7949538295134148988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P7949538295134148988.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A097132, A097132.P2303992533656828860.a]

end A097136

/-! ## A097136.P2952418618042341905

`A097133(2*n)`
-/

namespace A097136.P2952418618042341905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097133 (2 * n)

end

end A097136.P2952418618042341905

namespace A097136

/-- `A097133(2*n)` -/
def P2952418618042341905.Spec : Prop :=
  ∀ n, P2952418618042341905.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2952418618042341905.correct : P2952418618042341905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P2952418618042341905.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A097133, A097133.P8765087411326853720.a]

end A097136

/-! ## A097136.P11289545139189861540

`3*A000045(2*n)+1`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097136

/-- `3*A000045(2*n)+1` -/
def P11289545139189861540.Spec : Prop :=
  ∀ n, P11289545139189861540.a n = A097136 n

theorem P11289545139189861540.correct : P11289545139189861540.Spec := by
  intro n
  simp only [A097136]

end A097136

/-! ## A097136.P16372622851250876790

`∑[ogf((1-2x^2)/(1-3x+x^2))]`
-/

namespace A097136.P16372622851250876790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097136.P16372622851250876790

namespace A097136

/-- `∑[ogf((1-2x^2)/(1-3x+x^2))]` -/
def P16372622851250876790.Spec : Prop :=
  ∀ n, P16372622851250876790.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16372622851250876790.correct : P16372622851250876790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P16372622851250876790.f1, A097136.P16372622851250876790.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a]

end A097136

/-! ## A097136.P8954681149805522559

`∑[floor(ϕ²*a(n-1))]` with `a(0)=1, a(1)=3, a(2)=6`
-/

namespace A097136.P8954681149805522559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 6] fun n f1 =>
  ⌊Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097136.P8954681149805522559

namespace A097136

/-- `∑[floor(ϕ²*a(n-1))]` -/
def P8954681149805522559.Spec : Prop :=
  ∀ n, P8954681149805522559.a n = A097136 n

end A097136

/-! ## A097136.P4793086529116732451

`3*a(n-1)-(a(n-2)+1)` with `a(0)=1, a(1)=4`
-/

namespace A097136.P4793086529116732451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  3 * a (n - 1) - (a (n - 2) + 1)

end

end A097136.P4793086529116732451

namespace A097136

/-- `3*a(n-1)-(a(n-2)+1)` -/
def P4793086529116732451.Spec : Prop :=
  ∀ n, P4793086529116732451.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4793086529116732451.correct : P4793086529116732451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P4793086529116732451.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a]

end A097136

/-! ## A097136.P10140999255782780196

`3*a(n-1)-1-a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A097136.P10140999255782780196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  3 * a (n - 1) - 1 - a (n - 2)

end

end A097136.P10140999255782780196

namespace A097136

/-- `3*a(n-1)-1-a(n-2)` -/
def P10140999255782780196.Spec : Prop :=
  ∀ n, P10140999255782780196.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10140999255782780196.correct : P10140999255782780196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P10140999255782780196.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a]

end A097136

/-! ## A097136.P17392825018508661871

`lcm(3, a(n-1))-1-a(n-2)` with `a(0)=1, a(1)=4`
-/

namespace A097136.P17392825018508661871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - 1 - a (n - 2)

end

end A097136.P17392825018508661871

namespace A097136

/-- `lcm(3, a(n-1))-1-a(n-2)` -/
def P17392825018508661871.Spec : Prop :=
  ∀ n, P17392825018508661871.a n = A097136 n

end A097136

/-! ## A097136.P15383396464313751316

`a(n-1)+a(n-1)+a(n-1)-(a(n-2)+1)` with `a(0)=1, a(1)=4`
-/

namespace A097136.P15383396464313751316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - (a (n - 2) + 1)))

end

end A097136.P15383396464313751316

namespace A097136

/-- `a(n-1)+a(n-1)+a(n-1)-(a(n-2)+1)` -/
def P15383396464313751316.Spec : Prop :=
  ∀ n, P15383396464313751316.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15383396464313751316.correct : P15383396464313751316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P15383396464313751316.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a]

end A097136

/-! ## A097136.P14566104252061640537

`a(n-1)-(1-(a(n-1)-(a(n-2)-a(n-1))))` with `a(0)=1, a(1)=4`
-/

namespace A097136.P14566104252061640537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) - (1 - (a (n - 1) - (a (n - 2) - a (n - 1))))

end

end A097136.P14566104252061640537

namespace A097136

/-- `a(n-1)-(1-(a(n-1)-(a(n-2)-a(n-1))))` -/
def P14566104252061640537.Spec : Prop :=
  ∀ n, P14566104252061640537.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14566104252061640537.correct : P14566104252061640537.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P14566104252061640537.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a]

end A097136

/-! ## A097136.P1716076603526535166

`A187893(2*n)`
-/

namespace A097136.P1716076603526535166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187893 (2 * n)

end

end A097136.P1716076603526535166

namespace A097136

/-- `A187893(2*n)` -/
def P1716076603526535166.Spec : Prop :=
  ∀ n, P1716076603526535166.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1716076603526535166.correct : P1716076603526535166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P1716076603526535166.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A187893, A187893.P11336405958645449488.a]

end A097136

/-! ## A097136.P16064824283061003974

`A022086(2*n)+1`
-/

namespace A097136.P16064824283061003974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 (2 * n) + 1

end

end A097136.P16064824283061003974

namespace A097136

/-- `A022086(2*n)+1` -/
def P16064824283061003974.Spec : Prop :=
  ∀ n, P16064824283061003974.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16064824283061003974.correct : P16064824283061003974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P16064824283061003974.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A097136

/-! ## A097136.P4897332276620190801

`A292290(n+2)-2`
-/

namespace A097136.P4897332276620190801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292290 (n + 2) - 2

end

end A097136.P4897332276620190801

namespace A097136

/-- `A292290(n+2)-2` -/
def P4897332276620190801.Spec : Prop :=
  ∀ n, P4897332276620190801.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4897332276620190801.correct : P4897332276620190801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P4897332276620190801.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A292290, A292290.P2205885987891846142.a]

end A097136

/-! ## A097136.P9277565484201034544

`3*A001906(n)+1`
-/

namespace A097136.P9277565484201034544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001906 n + 1

end

end A097136.P9277565484201034544

namespace A097136

/-- `3*A001906(n)+1` -/
def P9277565484201034544.Spec : Prop :=
  ∀ n, P9277565484201034544.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9277565484201034544.correct : P9277565484201034544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P9277565484201034544.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A001906, A001906.P15149022156944616941.a]

end A097136

/-! ## A097136.P11321307320557805697

`3*A055588(n)-2`
-/

namespace A097136.P11321307320557805697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A055588 n - 2

end

end A097136.P11321307320557805697

namespace A097136

/-- `3*A055588(n)-2` -/
def P11321307320557805697.Spec : Prop :=
  ∀ n, P11321307320557805697.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11321307320557805697.correct : P11321307320557805697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P11321307320557805697.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A055588, A055588.P6976673877998069316.a]

end A097136

/-! ## A097136.P10183416680726030690

`A122012(Δ[n²])+1`
-/

namespace A097136.P10183416680726030690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122012 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A097136.P10183416680726030690

namespace A097136

/-- `A122012(Δ[n²])+1` -/
def P10183416680726030690.Spec : Prop :=
  ∀ n, P10183416680726030690.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10183416680726030690.correct : P10183416680726030690.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P10183416680726030690.f1, A097136.P10183416680726030690.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A122012, A122012.P16950815244662836799.a]

end A097136

/-! ## A097136.P18344040795669813501

`floor(A099857(n)/2)+1`
-/

namespace A097136.P18344040795669813501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A099857 n : ℚ) / 2⌋ + 1

end

end A097136.P18344040795669813501

namespace A097136

/-- `floor(A099857(n)/2)+1` -/
def P18344040795669813501.Spec : Prop :=
  ∀ n, P18344040795669813501.a n = A097136 n

end A097136

/-! ## A097136.P15085299230361757462

`Δ[A292291(n+1)]+1`
-/

namespace A097136.P15085299230361757462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292291 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A097136.P15085299230361757462

namespace A097136

/-- `Δ[A292291(n+1)]+1` -/
def P15085299230361757462.Spec : Prop :=
  ∀ n, P15085299230361757462.a n = A097136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15085299230361757462.correct : P15085299230361757462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097136] [A097136.P15085299230361757462.f1, A097136.P15085299230361757462.a, A097136.P11289545139189861540.a] [A000045, A000045.P11838749114346432762.a, A292291, A292291.P11079438037601052161.a]

end A097136

/-!
# A097137: Convolution of 3^n and floor(n/2).

The programs for A097137, the canonical program `A097137.P8341468863373236092` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097137 has offset 0).

The definition of A097137 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097137.P9758857643524540130

`ogf(x^2/(1-4x+2x^2+4x^3-3x^4))`
-/

namespace A097137.P9758857643524540130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -4, 2, 4, -3] n

end

end A097137.P9758857643524540130

namespace A097137

/-- `ogf(x^2/(1-4x+2x^2+4x^3-3x^4))` -/
def P9758857643524540130.Spec : Prop :=
  ∀ n, P9758857643524540130.a n = A097137 n

/-- Found by the tactic `generating_function`. -/
theorem P9758857643524540130.correct : P9758857643524540130.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097137, Nat.add_sub_cancel, A097137.P9758857643524540130.a, A097137.P8341468863373236092.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097137

/-! ## A097137.P17458653539215611056

`a(n-2)+(3^(n-1)-1)/2` with `a(0)=0, a(1)=0`
-/

namespace A097137.P17458653539215611056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 2) + ((3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1) / 2

end

end A097137.P17458653539215611056

namespace A097137

/-- `a(n-2)+(3^(n-1)-1)/2` -/
def P17458653539215611056.Spec : Prop :=
  ∀ n, P17458653539215611056.a n = (A097137 n : ℚ)

end A097137

/-! ## A097137.P8341468863373236092

`4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=4`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097137

/-- `4*a(n-1)-2*a(n-2)-4*a(n-3)+3*a(n-4)` -/
def P8341468863373236092.Spec : Prop :=
  ∀ n, P8341468863373236092.a n = A097137 n

theorem P8341468863373236092.correct : P8341468863373236092.Spec := by
  intro n
  simp only [A097137]

end A097137

/-! ## A097137.P1488460902640230841

`∑{#}[n, floor((n-#)/2)*3^#]`
-/

namespace A097137.P1488460902640230841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ⌊((n : ℤ) - (k : ℤ) : ℚ) / 2⌋ * (3 ^ k : ℤ)

end

end A097137.P1488460902640230841

namespace A097137

/-- `∑{#}[n, floor((n-#)/2)*3^#]` -/
def P1488460902640230841.Spec : Prop :=
  ∀ n, P1488460902640230841.a n = A097137 n

end A097137

/-! ## A097137.P8915681700916240442

`floor((3*3^n-4*n-3)/16)`
-/

namespace A097137.P8915681700916240442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((3 * 3 ^ n : ℤ) - (4 * n : ℤ) - 3 : ℚ) / 16⌋

end

end A097137.P8915681700916240442

namespace A097137

/-- `floor((3*3^n-4*n-3)/16)` -/
def P8915681700916240442.Spec : Prop :=
  ∀ n, P8915681700916240442.a n = A097137 n

end A097137

/-! ## A097137.P16198273619430574819

`∑[∑[xor(1, 3*a(n-1))]]` with `a(0)=0, a(1)=0`
-/

namespace A097137.P16198273619430574819
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  Nat.xor 1 (3 * f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097137.P16198273619430574819

namespace A097137

/-- `∑[∑[xor(1, 3*a(n-1))]]` -/
def P16198273619430574819.Spec : Prop :=
  ∀ n, (P16198273619430574819.a n : ℤ) = A097137 n

end A097137

/-! ## A097137.P13427954424731111716

`floor(n/2+3*a(n-1))` with `a(0)=0`
-/

namespace A097137.P13427954424731111716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(n : ℚ) / 2 + (3 * a (n - 1) : ℚ)⌋

end

end A097137.P13427954424731111716

namespace A097137

/-- `floor(n/2+3*a(n-1))` -/
def P13427954424731111716.Spec : Prop :=
  ∀ n, P13427954424731111716.a n = A097137 n

end A097137

/-! ## A097137.P9562782155760369196

`∑[a(n-2)+3^(n-2)]` with `a(0)=0, a(1)=0`
-/

namespace A097137.P9562782155760369196
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) + (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097137.P9562782155760369196

namespace A097137

/-- `∑[a(n-2)+3^(n-2)]` -/
def P9562782155760369196.Spec : Prop :=
  ∀ n, P9562782155760369196.a n = (A097137 n : ℚ)

end A097137

/-! ## A097137.P838584838117811836

`3*a(n-1)-floor((1-n)/2)` with `a(0)=0`
-/

namespace A097137.P838584838117811836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 * a (n - 1) - ⌊(1 - (n : ℤ) : ℚ) / 2⌋

end

end A097137.P838584838117811836

namespace A097137

/-- `3*a(n-1)-floor((1-n)/2)` -/
def P838584838117811836.Spec : Prop :=
  ∀ n, P838584838117811836.a n = A097137 n

end A097137

/-! ## A097137.P8760136053350267822

`∑[(n+1)%2+3*a(n-1)]` with `a(0)=0`
-/

namespace A097137.P8760136053350267822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1) % 2 + 3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097137.P8760136053350267822

namespace A097137

/-- `∑[(n+1)%2+3*a(n-1)]` -/
def P8760136053350267822.Spec : Prop :=
  ∀ n, (P8760136053350267822.a n : ℤ) = A097137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8760136053350267822.correct : P8760136053350267822.Spec := by
  sequence_tactic Tactics.keepers_merged [A097137] [A097137.P8760136053350267822.f1, A097137.P8760136053350267822.a, A097137.P8341468863373236092.a] []

end A097137

/-! ## A097137.P16948263672895706697

`and(n, -2)/2+3*a(n-1)` with `a(0)=0, a(1)=0`
-/

namespace A097137.P16948263672895706697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  (Int.land (n : ℤ) (-2) : ℚ) / 2 + 3 * a (n - 1)

end

end A097137.P16948263672895706697

namespace A097137

/-- `and(n, -2)/2+3*a(n-1)` -/
def P16948263672895706697.Spec : Prop :=
  ∀ n, P16948263672895706697.a n = (A097137 n : ℚ)

end A097137

/-! ## A097137.P1204879857276261976

`∑[3*a(n-1)]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A097137.P1204879857276261976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A097137.P1204879857276261976

namespace A097137

/-- `∑[3*a(n-1)]+a(n-2)` -/
def P1204879857276261976.Spec : Prop :=
  ∀ n, (P1204879857276261976.a n : ℤ) = A097137 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1204879857276261976.correct : P1204879857276261976.Spec := by
  sequence_tactic Tactics.keepers_merged [A097137] [A097137.P1204879857276261976.f1, A097137.P1204879857276261976.a, A097137.P8341468863373236092.a] []

end A097137

/-! ## A097137.P16919998673059411154

`round(abs(1-n)/2)+3*a(n-1)` with `a(0)=0`
-/

namespace A097137.P16919998673059411154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.roundAway ((|1 - (n : ℤ)| : ℚ) / 2) + 3 * a (n - 1)

end

end A097137.P16919998673059411154

namespace A097137

/-- `round(abs(1-n)/2)+3*a(n-1)` -/
def P16919998673059411154.Spec : Prop :=
  ∀ n, P16919998673059411154.a n = A097137 n

end A097137

/-! ## A097137.P15624835920518906129

`∑[∑[3*a(n-1)]-a(n-1)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A097137.P15624835920518906129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097137.P15624835920518906129

namespace A097137

/-- `∑[∑[3*a(n-1)]-a(n-1)]` -/
def P15624835920518906129.Spec : Prop :=
  ∀ n, P15624835920518906129.a n = A097137 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15624835920518906129.correct : P15624835920518906129.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097137] [A097137.P15624835920518906129.f2, A097137.P15624835920518906129.f1, A097137.P15624835920518906129.a, A097137.P8341468863373236092.a] []

end A097137

/-! ## A097137.P4507553774111918629

`∑[∑[A015518(A028310(n)-1)]]`
-/

namespace A097137.P4507553774111918629
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015518 (A028310 n - 1).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097137.P4507553774111918629

namespace A097137

/-- `∑[∑[A015518(A028310(n)-1)]]` -/
def P4507553774111918629.Spec : Prop :=
  ∀ n, P4507553774111918629.a n = A097137 n

end A097137

/-! ## A097137.P4356238211866552850

`∑[A133409(n)+A133405(n+1)]`
-/

namespace A097137.P4356238211866552850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133409 n + A133405 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097137.P4356238211866552850

namespace A097137

/-- `∑[A133409(n)+A133405(n+1)]` -/
def P4356238211866552850.Spec : Prop :=
  ∀ n, P4356238211866552850.a n = A097137 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4356238211866552850.correct : P4356238211866552850.Spec := by
  sequence_tactic Tactics.window7_closers_references [A097137] [A097137.P4356238211866552850.f1, A097137.P4356238211866552850.a, A097137.P8341468863373236092.a] [A133405, A133405.P10083720296963352878.a, A133409, A133409.P17899777576355502191.a]

end A097137

/-! ## A097137.P15561343877235984147

`∑[floor(∑[3*a(n-1)]/4)]` with `a(0)=0, a(1)=1`
-/

namespace A097137.P15561343877235984147
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097137.P15561343877235984147

namespace A097137

/-- `∑[floor(∑[3*a(n-1)]/4)]` -/
def P15561343877235984147.Spec : Prop :=
  ∀ n, P15561343877235984147.a n = A097137 n

end A097137

/-! ## A097137.P737485974586211505

`(A183119(n)-n)/2`
-/

namespace A097137.P737485974586211505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183119 n - (n : ℤ) : ℚ) / 2

end

end A097137.P737485974586211505

namespace A097137

/-- `(A183119(n)-n)/2` -/
def P737485974586211505.Spec : Prop :=
  ∀ n, P737485974586211505.a n = (A097137 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P737485974586211505.correct : P737485974586211505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097137] [A097137.P737485974586211505.a, A097137.P8341468863373236092.a] [A183119, A183119.P17204924491404100711.a]

end A097137

/-! ## A097137.P6216764150274285306

`(A006342(n)-A008619(n))/2`
-/

namespace A097137.P6216764150274285306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006342 n - A008619 n : ℚ) / 2

end

end A097137.P6216764150274285306

namespace A097137

/-- `(A006342(n)-A008619(n))/2` -/
def P6216764150274285306.Spec : Prop :=
  ∀ n, P6216764150274285306.a n = (A097137 n : ℚ)

end A097137

/-! ## A097137.P16237471902351525206

`∑[A039300(n)]-(A039300(n)+n)`
-/

namespace A097137.P16237471902351525206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039300 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A039300 n + (n : ℤ))

end

end A097137.P16237471902351525206

namespace A097137

/-- `∑[A039300(n)]-(A039300(n)+n)` -/
def P16237471902351525206.Spec : Prop :=
  ∀ n, P16237471902351525206.a n = A097137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16237471902351525206.correct : P16237471902351525206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097137] [A097137.P16237471902351525206.f1, A097137.P16237471902351525206.a, A097137.P8341468863373236092.a] [A039300, A039300.P12812337894662455855.a]

end A097137

/-!
# A097138: Convolution of 4^n and floor(n/2).

The programs for A097138, the canonical program `A097138.P4207224749158757090` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097138 has offset 0).

The definition of A097138 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097138.P16828356475908352811

`ogf(x^2/(1-5x+3x^2+5x^3-4x^4))`
-/

namespace A097138.P16828356475908352811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -5, 3, 5, -4] n

end

end A097138.P16828356475908352811

namespace A097138

/-- `ogf(x^2/(1-5x+3x^2+5x^3-4x^4))` -/
def P16828356475908352811.Spec : Prop :=
  ∀ n, P16828356475908352811.a n = A097138 n

/-- Found by the tactic `generating_function`. -/
theorem P16828356475908352811.correct : P16828356475908352811.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097138, Nat.add_sub_cancel, A097138.P16828356475908352811.a, A097138.P4207224749158757090.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097138

/-! ## A097138.P4548599225758165523

`a(n-2)+(4^(n-1)-1)/3` with `a(0)=0, a(1)=0`
-/

namespace A097138.P4548599225758165523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 2) + ((4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1) / 3

end

end A097138.P4548599225758165523

namespace A097138

/-- `a(n-2)+(4^(n-1)-1)/3` -/
def P4548599225758165523.Spec : Prop :=
  ∀ n, P4548599225758165523.a n = (A097138 n : ℚ)

end A097138

/-! ## A097138.P4207224749158757090

`5*a(n-1)-3*a(n-2)-5*a(n-3)+4*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=5`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097138

/-- `5*a(n-1)-3*a(n-2)-5*a(n-3)+4*a(n-4)` -/
def P4207224749158757090.Spec : Prop :=
  ∀ n, P4207224749158757090.a n = A097138 n

theorem P4207224749158757090.correct : P4207224749158757090.Spec := by
  intro n
  simp only [A097138]

end A097138

/-! ## A097138.P2848752830778192793

`∑{#}[n, floor((n-#)/2)*4^#]`
-/

namespace A097138.P2848752830778192793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ⌊((n : ℤ) - (k : ℤ) : ℚ) / 2⌋ * (4 ^ k : ℤ)

end

end A097138.P2848752830778192793

namespace A097138

/-- `∑{#}[n, floor((n-#)/2)*4^#]` -/
def P2848752830778192793.Spec : Prop :=
  ∀ n, P2848752830778192793.a n = A097138 n

end A097138

/-! ## A097138.P2888840427481216597

`(floor(4^(n+1)/15)-floor((n+1)/2))/3`
-/

namespace A097138.P2888840427481216597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(4 ^ (n + 1) : ℚ) / 15⌋ - ⌊(n + 1 : ℚ) / 2⌋ : ℚ) / 3

end

end A097138.P2888840427481216597

namespace A097138

/-- `(floor(4^(n+1)/15)-floor((n+1)/2))/3` -/
def P2888840427481216597.Spec : Prop :=
  ∀ n, P2888840427481216597.a n = (A097138 n : ℚ)

end A097138

/-! ## A097138.P9588365267194048528

`floor(n/2+4*a(n-1))` with `a(0)=0`
-/

namespace A097138.P9588365267194048528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(n : ℚ) / 2 + (4 * a (n - 1) : ℚ)⌋

end

end A097138.P9588365267194048528

namespace A097138

/-- `floor(n/2+4*a(n-1))` -/
def P9588365267194048528.Spec : Prop :=
  ∀ n, P9588365267194048528.a n = A097138 n

end A097138

/-! ## A097138.P10694121923992258232

`∑[a(n-2)+4^(n-2)]` with `a(0)=0, a(1)=0`
-/

namespace A097138.P10694121923992258232
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) + (4 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097138.P10694121923992258232

namespace A097138

/-- `∑[a(n-2)+4^(n-2)]` -/
def P10694121923992258232.Spec : Prop :=
  ∀ n, P10694121923992258232.a n = (A097138 n : ℚ)

end A097138

/-! ## A097138.P6402311698824542565

`4*a(n-1)-floor((1-n)/2)` with `a(0)=0`
-/

namespace A097138.P6402311698824542565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  4 * a (n - 1) - ⌊(1 - (n : ℤ) : ℚ) / 2⌋

end

end A097138.P6402311698824542565

namespace A097138

/-- `4*a(n-1)-floor((1-n)/2)` -/
def P6402311698824542565.Spec : Prop :=
  ∀ n, P6402311698824542565.a n = A097138 n

end A097138

/-! ## A097138.P2860285438749898456

`∑[4*a(n-1)]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A097138.P2860285438749898456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A097138.P2860285438749898456

namespace A097138

/-- `∑[4*a(n-1)]+a(n-2)` -/
def P2860285438749898456.Spec : Prop :=
  ∀ n, (P2860285438749898456.a n : ℤ) = A097138 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2860285438749898456.correct : P2860285438749898456.Spec := by
  sequence_tactic Tactics.keepers_merged [A097138] [A097138.P2860285438749898456.f1, A097138.P2860285438749898456.a, A097138.P4207224749158757090.a] []

end A097138

/-! ## A097138.P13828665844088357860

`ceil(abs((1-n)/2))+4*a(n-1)` with `a(0)=0`
-/

namespace A097138.P13828665844088357860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌈|(1 - (n : ℤ) : ℚ) / 2|⌉ + 4 * a (n - 1)

end

end A097138.P13828665844088357860

namespace A097138

/-- `ceil(abs((1-n)/2))+4*a(n-1)` -/
def P13828665844088357860.Spec : Prop :=
  ∀ n, P13828665844088357860.a n = A097138 n

end A097138

/-! ## A097138.P8509947406792522610

`∑[∑[4*a(n-1)]-a(n-1)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A097138.P8509947406792522610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f2 =>
  4 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097138.P8509947406792522610

namespace A097138

/-- `∑[∑[4*a(n-1)]-a(n-1)]` -/
def P8509947406792522610.Spec : Prop :=
  ∀ n, P8509947406792522610.a n = A097138 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8509947406792522610.correct : P8509947406792522610.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097138] [A097138.P8509947406792522610.f2, A097138.P8509947406792522610.f1, A097138.P8509947406792522610.a, A097138.P4207224749158757090.a] []

end A097138

/-! ## A097138.P1501501148022211416

`∑[floor(∑[4*a(n-1)]/5)]` with `a(0)=0, a(1)=1`
-/

namespace A097138.P1501501148022211416
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  4 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097138.P1501501148022211416

namespace A097138

/-- `∑[floor(∑[4*a(n-1)]/5)]` -/
def P1501501148022211416.Spec : Prop :=
  ∀ n, P1501501148022211416.a n = A097138 n

end A097138

/-! ## A097138.P16283999281896632834

`A007910(2*n)-∑[∑[A007909(2*n)]]`
-/

namespace A097138.P16283999281896632834
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007909 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007910 (2 * n) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097138.P16283999281896632834

namespace A097138

/-- `A007910(2*n)-∑[∑[A007909(2*n)]]` -/
def P16283999281896632834.Spec : Prop :=
  ∀ n, P16283999281896632834.a n = A097138 n

end A097138

/-! ## A097138.P12378158061306856253

`A007909(2*n+1)-∑[∑[A007909(2*n)]]`
-/

namespace A097138.P12378158061306856253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007909 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007909 (2 * n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097138.P12378158061306856253

namespace A097138

/-- `A007909(2*n+1)-∑[∑[A007909(2*n)]]` -/
def P12378158061306856253.Spec : Prop :=
  ∀ n, P12378158061306856253.a n = A097138 n

end A097138

/-!
# A097139: Convolution of 5^n and floor(n/2).

The programs for A097139, the canonical program `A097139.P14922326078224993869` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097139 has offset 0).

The definition of A097139 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097139.P8745745189133177519

`ogf(x^2/(1-6x+4x^2+6x^3-5x^4))`
-/

namespace A097139.P8745745189133177519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -6, 4, 6, -5] n

end

end A097139.P8745745189133177519

namespace A097139

/-- `ogf(x^2/(1-6x+4x^2+6x^3-5x^4))` -/
def P8745745189133177519.Spec : Prop :=
  ∀ n, P8745745189133177519.a n = A097139 n

/-- Found by the tactic `generating_function`. -/
theorem P8745745189133177519.correct : P8745745189133177519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097139, Nat.add_sub_cancel, A097139.P8745745189133177519.a, A097139.P14922326078224993869.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097139

/-! ## A097139.P64226357933983094

`a(n-2)+(5^(n-1)-1)/4` with `a(0)=0, a(1)=0`
-/

namespace A097139.P64226357933983094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  a (n - 2) + ((5 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1) / 4

end

end A097139.P64226357933983094

namespace A097139

/-- `a(n-2)+(5^(n-1)-1)/4` -/
def P64226357933983094.Spec : Prop :=
  ∀ n, P64226357933983094.a n = (A097139 n : ℚ)

end A097139

/-! ## A097139.P14922326078224993869

`6*a(n-1)-4*a(n-2)-6*a(n-3)+5*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=6`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097139

/-- `6*a(n-1)-4*a(n-2)-6*a(n-3)+5*a(n-4)` -/
def P14922326078224993869.Spec : Prop :=
  ∀ n, P14922326078224993869.a n = A097139 n

theorem P14922326078224993869.correct : P14922326078224993869.Spec := by
  intro n
  simp only [A097139]

end A097139

/-! ## A097139.P12910305167253228552

`(floor(5^(n+1)/24)-floor((n+1)/2))/4`
-/

namespace A097139.P12910305167253228552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(5 ^ (n + 1) : ℚ) / 24⌋ - ⌊(n + 1 : ℚ) / 2⌋ : ℚ) / 4

end

end A097139.P12910305167253228552

namespace A097139

/-- `(floor(5^(n+1)/24)-floor((n+1)/2))/4` -/
def P12910305167253228552.Spec : Prop :=
  ∀ n, P12910305167253228552.a n = (A097139 n : ℚ)

end A097139

/-! ## A097139.P3468006235236505771

`∑[∑[xor(1, 5*a(n-1))]]` with `a(0)=0, a(1)=0`
-/

namespace A097139.P3468006235236505771
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f2 =>
  Nat.xor 1 (5 * f2 (n - 1))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097139.P3468006235236505771

namespace A097139

/-- `∑[∑[xor(1, 5*a(n-1))]]` -/
def P3468006235236505771.Spec : Prop :=
  ∀ n, (P3468006235236505771.a n : ℤ) = A097139 n

end A097139

/-! ## A097139.P1137759591133849244

`floor(n/2+5*a(n-1))` with `a(0)=0`
-/

namespace A097139.P1137759591133849244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(n : ℚ) / 2 + (5 * a (n - 1) : ℚ)⌋

end

end A097139.P1137759591133849244

namespace A097139

/-- `floor(n/2+5*a(n-1))` -/
def P1137759591133849244.Spec : Prop :=
  ∀ n, P1137759591133849244.a n = A097139 n

end A097139

/-! ## A097139.P1053929816646309910

`∑[a(n-2)+5^(n-2)]` with `a(0)=0, a(1)=0`
-/

namespace A097139.P1053929816646309910
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) + (5 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097139.P1053929816646309910

namespace A097139

/-- `∑[a(n-2)+5^(n-2)]` -/
def P1053929816646309910.Spec : Prop :=
  ∀ n, P1053929816646309910.a n = (A097139 n : ℚ)

end A097139

/-! ## A097139.P8998859804863501558

`∑[(n+1)%2+5*a(n-1)]` with `a(0)=0`
-/

namespace A097139.P8998859804863501558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1) % 2 + 5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097139.P8998859804863501558

namespace A097139

/-- `∑[(n+1)%2+5*a(n-1)]` -/
def P8998859804863501558.Spec : Prop :=
  ∀ n, (P8998859804863501558.a n : ℤ) = A097139 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8998859804863501558.correct : P8998859804863501558.Spec := by
  sequence_tactic Tactics.keepers_merged [A097139] [A097139.P8998859804863501558.f1, A097139.P8998859804863501558.a, A097139.P14922326078224993869.a] []

end A097139

/-! ## A097139.P15578457703641254698

`∑[5*a(n-1)]+a(n-2)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A097139.P15578457703641254698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2)

end

end A097139.P15578457703641254698

namespace A097139

/-- `∑[5*a(n-1)]+a(n-2)` -/
def P15578457703641254698.Spec : Prop :=
  ∀ n, (P15578457703641254698.a n : ℤ) = A097139 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15578457703641254698.correct : P15578457703641254698.Spec := by
  sequence_tactic Tactics.keepers_merged [A097139] [A097139.P15578457703641254698.f1, A097139.P15578457703641254698.a, A097139.P14922326078224993869.a] []

end A097139

/-! ## A097139.P8984707811796569906

`ceil(abs((1-n)/2))+5*a(n-1)` with `a(0)=0`
-/

namespace A097139.P8984707811796569906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌈|(1 - (n : ℤ) : ℚ) / 2|⌉ + 5 * a (n - 1)

end

end A097139.P8984707811796569906

namespace A097139

/-- `ceil(abs((1-n)/2))+5*a(n-1)` -/
def P8984707811796569906.Spec : Prop :=
  ∀ n, P8984707811796569906.a n = A097139 n

end A097139

/-! ## A097139.P8384381723647011249

`∑[∑[5*a(n-1)]-a(n-1)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A097139.P8384381723647011249
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f2 =>
  5 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097139.P8384381723647011249

namespace A097139

/-- `∑[∑[5*a(n-1)]-a(n-1)]` -/
def P8384381723647011249.Spec : Prop :=
  ∀ n, P8384381723647011249.a n = A097139 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P8384381723647011249.correct : P8384381723647011249.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097139] [A097139.P8384381723647011249.f2, A097139.P8384381723647011249.f1, A097139.P8384381723647011249.a, A097139.P14922326078224993869.a] []

end A097139

/-! ## A097139.P6646245167800374332

`∑[∑[A015531(n)]-A015531(n)]`
-/

namespace A097139.P6646245167800374332
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015531 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A015531 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097139.P6646245167800374332

namespace A097139

/-- `∑[∑[A015531(n)]-A015531(n)]` -/
def P6646245167800374332.Spec : Prop :=
  ∀ n, P6646245167800374332.a n = A097139 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6646245167800374332.correct : P6646245167800374332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097139] [A097139.P6646245167800374332.f2, A097139.P6646245167800374332.f1, A097139.P6646245167800374332.a, A097139.P14922326078224993869.a] [A015531, A015531.P2566892976177731208.a]

end A097139

/-!
# A097140: Interleave n and 1-n.

The programs for A097140, the canonical program `A097140.P16329895557312567376` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097140 has offset 0).

The definition of A097140 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097140.P16329895557312567376

`ogf((x+2x^2)/(1+x-x^2-x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097140

/-- `ogf((x+2x^2)/(1+x-x^2-x^3))` -/
def P16329895557312567376.Spec : Prop :=
  ∀ n, P16329895557312567376.a n = A097140 n

theorem P16329895557312567376.correct : P16329895557312567376.Spec := by
  intro n
  simp only [A097140]

end A097140

/-! ## A097140.P5796583017782885829

`3/4+(2*n-3)*(-1)^n/4`
-/

namespace A097140.P5796583017782885829
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 4 + (((2 * n : ℤ) - 3) * (-1) ^ n : ℚ) / 4

end

end A097140.P5796583017782885829

namespace A097140

/-- `3/4+(2*n-3)*(-1)^n/4` -/
def P5796583017782885829.Spec : Prop :=
  ∀ n, P5796583017782885829.a n = (A097140 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5796583017782885829.correct : P5796583017782885829.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097140, Nat.add_sub_cancel, A097140.P5796583017782885829.a, A097140.P16329895557312567376.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097140

/-! ## A097140.P17923230022502716077

`Δ[(n-2)/gcd(2, n)]`
-/

namespace A097140.P17923230022502716077
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097140.P17923230022502716077

namespace A097140

/-- `Δ[(n-2)/gcd(2, n)]` -/
def P17923230022502716077.Spec : Prop :=
  ∀ n, P17923230022502716077.a n = (A097140 n : ℚ)

end A097140

/-! ## A097140.P8448641391241016655

`Δ[lcm(2, xor(n, -2))/2]`
-/

namespace A097140.P8448641391241016655
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (Int.xor (n : ℤ) (-2)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097140.P8448641391241016655

namespace A097140

/-- `Δ[lcm(2, xor(n, -2))/2]` -/
def P8448641391241016655.Spec : Prop :=
  ∀ n, P8448641391241016655.a n = (A097140 n : ℚ)

end A097140

/-! ## A097140.P6463136800692973156

`∑[ogf((x+2x^2)/(1+2x+x^2))]`
-/

namespace A097140.P6463136800692973156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2] [1, 2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097140.P6463136800692973156

namespace A097140

/-- `∑[ogf((x+2x^2)/(1+2x+x^2))]` -/
def P6463136800692973156.Spec : Prop :=
  ∀ n, P6463136800692973156.a n = A097140 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6463136800692973156.correct : P6463136800692973156.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097140, Nat.add_sub_cancel, A097140.P6463136800692973156.f1, A097140.P6463136800692973156.a, A097140.P16329895557312567376.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 2] [1, 1, -1, -1] [1] [1, 1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 2] [1, 2, 1] [1] [1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097140

/-! ## A097140.P4163506293972840619

`∑[-xor(1, a(n-1))]` with `a(0)=0, a(1)=1`
-/

namespace A097140.P4163506293972840619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  -Int.xor 1 (f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097140.P4163506293972840619

namespace A097140

/-- `∑[-xor(1, a(n-1))]` -/
def P4163506293972840619.Spec : Prop :=
  ∀ n, P4163506293972840619.a n = A097140 n

end A097140

/-! ## A097140.P2621237895139194446

`Δ[(n-2)/(2-and(1, n))]`
-/

namespace A097140.P2621237895139194446
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / (2 - (Nat.land 1 n : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097140.P2621237895139194446

namespace A097140

/-- `Δ[(n-2)/(2-and(1, n))]` -/
def P2621237895139194446.Spec : Prop :=
  ∀ n, P2621237895139194446.a n = (A097140 n : ℚ)

end A097140

/-! ## A097140.P11853746466382347986

`Δ[-((n-2)/or(n, -2))]`
-/

namespace A097140.P11853746466382347986
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -(((n : ℤ) - 2 : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097140.P11853746466382347986

namespace A097140

/-- `Δ[-((n-2)/or(n, -2))]` -/
def P11853746466382347986.Spec : Prop :=
  ∀ n, P11853746466382347986.a n = (A097140 n : ℚ)

end A097140

/-! ## A097140.P18379927070080644012

`a(n-2)+(-1)^n` with `a(0)=0, a(1)=1`
-/

namespace A097140.P18379927070080644012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 2) + (-1) ^ n

end

end A097140.P18379927070080644012

namespace A097140

/-- `a(n-2)+(-1)^n` -/
def P18379927070080644012.Spec : Prop :=
  ∀ n, P18379927070080644012.a n = A097140 n

/-- Found by the tactic `generating_function`. -/
theorem P18379927070080644012.correct : P18379927070080644012.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097140, Nat.add_sub_cancel, A097140.P18379927070080644012.a, A097140.P16329895557312567376.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097140

/-! ## A097140.P1235269899943933586

`2-(a(n-1)+n%2)` with `a(0)=0`
-/

namespace A097140.P1235269899943933586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 - (a (n - 1) + ((n % 2 : ℕ) : ℤ))

end

end A097140.P1235269899943933586

namespace A097140

/-- `2-(a(n-1)+n%2)` -/
def P1235269899943933586.Spec : Prop :=
  ∀ n, P1235269899943933586.a n = A097140 n

/-- Found by the tactic `generating_function`. -/
theorem P1235269899943933586.correct : P1235269899943933586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097140, Nat.add_sub_cancel, A097140.P1235269899943933586.a, A097140.P16329895557312567376.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097140

/-! ## A097140.P9806487894641784787

`2-(a(n-1)+and(1, n))` with `a(0)=0`
-/

namespace A097140.P9806487894641784787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 - (a (n - 1) + (Nat.land 1 n : ℤ))

end

end A097140.P9806487894641784787

namespace A097140

/-- `2-(a(n-1)+and(1, n))` -/
def P9806487894641784787.Spec : Prop :=
  ∀ n, P9806487894641784787.a n = A097140 n

end A097140

/-! ## A097140.P15605735620632846280

`-(a(n-1)+or(n, -2))` with `a(0)=0`
-/

namespace A097140.P15605735620632846280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  -(a (n - 1) + Int.lor (n : ℤ) (-2))

end

end A097140.P15605735620632846280

namespace A097140

/-- `-(a(n-1)+or(n, -2))` -/
def P15605735620632846280.Spec : Prop :=
  ∀ n, P15605735620632846280.a n = A097140 n

end A097140

/-! ## A097140.P2648085222179048794

`∑[(-1)^n-a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A097140.P2648085222179048794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  (-1) ^ n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097140.P2648085222179048794

namespace A097140

/-- `∑[(-1)^n-a(n-1)]` -/
def P2648085222179048794.Spec : Prop :=
  ∀ n, P2648085222179048794.a n = A097140 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2648085222179048794.correct : P2648085222179048794.Spec := by
  sequence_tactic Tactics.keepers_merged [A097140] [A097140.P2648085222179048794.f1, A097140.P2648085222179048794.a, A097140.P16329895557312567376.a] []

end A097140

/-! ## A097140.P4062330261819524757

`Δ[(n-2)/(or(1, n)-(n-1))]`
-/

namespace A097140.P4062330261819524757
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 2 : ℚ) / ((Nat.lor 1 n : ℤ) - ((n : ℤ) - 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097140.P4062330261819524757

namespace A097140

/-- `Δ[(n-2)/(or(1, n)-(n-1))]` -/
def P4062330261819524757.Spec : Prop :=
  ∀ n, P4062330261819524757.a n = (A097140 n : ℚ)

end A097140

/-! ## A097140.P16300679610322695441

`2^and(1, n-1)-a(n-1)` with `a(0)=0`
-/

namespace A097140.P16300679610322695441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (2 : ℚ) ^ (Int.land 1 ((n : ℤ) - 1) : ℤ) - a (n - 1)

end

end A097140.P16300679610322695441

namespace A097140

/-- `2^and(1, n-1)-a(n-1)` -/
def P16300679610322695441.Spec : Prop :=
  ∀ n, P16300679610322695441.a n = (A097140 n : ℚ)

end A097140

/-! ## A097140.P3440215899760752656

`C(2, and(1, n-1))-a(n-1)` with `a(0)=0`
-/

namespace A097140.P3440215899760752656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.choose 2 (Int.land 1 ((n : ℤ) - 1)).toNat : ℤ) - a (n - 1)

end

end A097140.P3440215899760752656

namespace A097140

/-- `C(2, and(1, n-1))-a(n-1)` -/
def P3440215899760752656.Spec : Prop :=
  ∀ n, P3440215899760752656.a n = A097140 n

end A097140

/-! ## A097140.P13628491075581735764

`or(1, n)-(a(n-1)+n-1)` with `a(0)=0`
-/

namespace A097140.P13628491075581735764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.lor 1 n : ℤ) - (a (n - 1) + ((n : ℤ) - 1))

end

end A097140.P13628491075581735764

namespace A097140

/-- `or(1, n)-(a(n-1)+n-1)` -/
def P13628491075581735764.Spec : Prop :=
  ∀ n, P13628491075581735764.a n = A097140 n

end A097140

/-! ## A097140.P4836420907708950609

`Δ[lcm(2*n, (n+2)²)%(n+1)]`
-/

namespace A097140.P4836420907708950609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 * n) ((n + 2) ^ 2) % (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A097140.P4836420907708950609

namespace A097140

/-- `Δ[lcm(2*n, (n+2)²)%(n+1)]` -/
def P4836420907708950609.Spec : Prop :=
  ∀ n, P4836420907708950609.a n = A097140 n

end A097140

/-! ## A097140.P548006542863792175

`Δ[gcd(n+1, n+3)*floor(n/2)]`
-/

namespace A097140.P548006542863792175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd (n + 1) (n + 3) : ℤ) * ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097140.P548006542863792175

namespace A097140

/-- `Δ[gcd(n+1, n+3)*floor(n/2)]` -/
def P548006542863792175.Spec : Prop :=
  ∀ n, P548006542863792175.a n = A097140 n

end A097140

/-! ## A097140.P5359805814026050328

`1-floor(a(n-1)-(n-1)%2)` with `a(0)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A097140.P5359805814026050328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  1 - (a (n - 1) - Int.tmod ((n : ℤ) - 1) 2)

end

end A097140.P5359805814026050328

namespace A097140

/-- `1-floor(a(n-1)-(n-1)%2)` -/
def P5359805814026050328.Spec : Prop :=
  ∀ n, P5359805814026050328.a n = A097140 n

end A097140

/-!
# A097141: Expansion of x*(1+2*x)/(1+x)^2.

The programs for A097141, the canonical program `A097141.P10353127114285959957` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097141 has offset 0).

The definition of A097141 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x+2x^2)/(1+2x+x^2))` (program `A097141.P10353127114285959957`, by `A097141.P10353127114285959957.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097141.P10353127114285959957

`ogf((x+2x^2)/(1+2x+x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097141

/-- `ogf((x+2x^2)/(1+2x+x^2))` -/
def P10353127114285959957.Spec : Prop :=
  ∀ n, P10353127114285959957.a n = A097141 n

theorem P10353127114285959957.correct : P10353127114285959957.Spec := by
  intro n
  simp only [A097141]

end A097141

/-! ## A097141.P15365806429452443227

`-xor(1, a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A097141.P15365806429452443227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  -Int.xor 1 (a (n - 1))

end

end A097141.P15365806429452443227

namespace A097141

/-- `-xor(1, a(n-1))` -/
def P15365806429452443227.Spec : Prop :=
  ∀ n, P15365806429452443227.a n = A097141 n

end A097141

/-! ## A097141.P7988895158870120318

`(-1)^n-a(n-1)` with `a(0)=0, a(1)=1`
-/

namespace A097141.P7988895158870120318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (-1) ^ n - a (n - 1)

end

end A097141.P7988895158870120318

namespace A097141

/-- `(-1)^n-a(n-1)` -/
def P7988895158870120318.Spec : Prop :=
  ∀ n, P7988895158870120318.a n = A097141 n

/-- Found by the tactic `generating_function`. -/
theorem P7988895158870120318.correct : P7988895158870120318.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097141, Nat.add_sub_cancel, A097141.P7988895158870120318.a, A097141.P10353127114285959957.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097141

/-! ## A097141.P6996485006045941622

`(abs(1-n)-1)*(-1)^n`
-/

namespace A097141.P6996485006045941622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (|1 - (n : ℤ)| - 1) * (-1) ^ n

end

end A097141.P6996485006045941622

namespace A097141

/-- `(abs(1-n)-1)*(-1)^n` -/
def P6996485006045941622.Spec : Prop :=
  ∀ n, P6996485006045941622.a n = A097141 n

end A097141

/-! ## A097141.P5397886965817954369

`2-xor(1, a(n-1)+2)` with `a(0)=0, a(1)=1`
-/

namespace A097141.P5397886965817954369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 - Int.xor 1 (a (n - 1) + 2)

end

end A097141.P5397886965817954369

namespace A097141

/-- `2-xor(1, a(n-1)+2)` -/
def P5397886965817954369.Spec : Prop :=
  ∀ n, P5397886965817954369.a n = A097141 n

end A097141

/-! ## A097141.P13975369399854137367

`Δ[gcd(2, n+1)-a(n-1)]` with `a(0)=0, a(1)=0`
-/

namespace A097141.P13975369399854137367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  (Nat.gcd 2 (n + 1) : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097141.P13975369399854137367

namespace A097141

/-- `Δ[gcd(2, n+1)-a(n-1)]` -/
def P13975369399854137367.Spec : Prop :=
  ∀ n, P13975369399854137367.a n = A097141 n

end A097141

/-! ## A097141.P10061407115804589262

`or(2, n-a(n-1))-(n+1)` with `a(0)=0`
-/

namespace A097141.P10061407115804589262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor 2 ((n : ℤ) - a (n - 1)) - (n + 1 : ℤ)

end

end A097141.P10061407115804589262

namespace A097141

/-- `or(2, n-a(n-1))-(n+1)` -/
def P10061407115804589262.Spec : Prop :=
  ∀ n, P10061407115804589262.a n = A097141 n

end A097141

/-! ## A097141.P16112432144521013740

`1-(a(n-1)+2*n%2)` with `a(0)=0, a(1)=1`
-/

namespace A097141.P16112432144521013740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 - (a (n - 1) + ((2 * (n % 2) : ℕ) : ℤ))

end

end A097141.P16112432144521013740

namespace A097141

/-- `1-(a(n-1)+2*n%2)` -/
def P16112432144521013740.Spec : Prop :=
  ∀ n, P16112432144521013740.a n = A097141 n

/-- Found by the tactic `generating_function`. -/
theorem P16112432144521013740.correct : P16112432144521013740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097141, Nat.add_sub_cancel, A097141.P16112432144521013740.a, A097141.P10353127114285959957.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097141

/-! ## A097141.P274362851991500328

`1-a(n-1)-(2*n)%4` with `a(0)=0, a(1)=1`
-/

namespace A097141.P274362851991500328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 - a (n - 1) - ((2 * n % 4 : ℕ) : ℤ)

end

end A097141.P274362851991500328

namespace A097141

/-- `1-a(n-1)-(2*n)%4` -/
def P274362851991500328.Spec : Prop :=
  ∀ n, P274362851991500328.a n = A097141 n

/-- Found by the tactic `generating_function`. -/
theorem P274362851991500328.correct : P274362851991500328.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097141, Nat.add_sub_cancel, A097141.P274362851991500328.a, A097141.P10353127114285959957.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097141

/-! ## A097141.P5283869812609665497

`1-(a(n-1)+2*and(1, n))` with `a(0)=0, a(1)=1`
-/

namespace A097141.P5283869812609665497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 - (a (n - 1) + (2 * Nat.land 1 n : ℤ))

end

end A097141.P5283869812609665497

namespace A097141

/-- `1-(a(n-1)+2*and(1, n))` -/
def P5283869812609665497.Spec : Prop :=
  ∀ n, P5283869812609665497.a n = A097141 n

end A097141

/-! ## A097141.P7611905049489224751

`1-a(n-1)-2*and(1, n)` with `a(0)=0, a(1)=1`
-/

namespace A097141.P7611905049489224751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  1 - a (n - 1) - (2 * Nat.land 1 n : ℤ)

end

end A097141.P7611905049489224751

namespace A097141

/-- `1-a(n-1)-2*and(1, n)` -/
def P7611905049489224751.Spec : Prop :=
  ∀ n, P7611905049489224751.a n = A097141 n

end A097141

/-! ## A097141.P6784022860201896538

`(a(n-2)+a(n-1))*(2-n)` with `a(0)=0, a(1)=1`
-/

namespace A097141.P6784022860201896538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  (a (n - 2) + a (n - 1)) * (2 - (n : ℤ))

end

end A097141.P6784022860201896538

namespace A097141

/-- `(a(n-2)+a(n-1))*(2-n)` -/
def P6784022860201896538.Spec : Prop :=
  ∀ n, P6784022860201896538.a n = A097141 n

end A097141

/-! ## A097141.P14852016861078753386

`(2-n)/(a(n-1)+a(n-2))` with `a(0)=0, a(1)=1`
-/

namespace A097141.P14852016861078753386
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  (2 - (n : ℤ) : ℚ) / (a (n - 1) + a (n - 2))

end

end A097141.P14852016861078753386

namespace A097141

/-- `(2-n)/(a(n-1)+a(n-2))` -/
def P14852016861078753386.Spec : Prop :=
  ∀ n, P14852016861078753386.a n = (A097141 n : ℚ)

end A097141

/-! ## A097141.P5224301713097521279

`2-(a(n-1)+(n-a(n-1))%4)` with `a(0)=0`
-/

namespace A097141.P5224301713097521279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 - (a (n - 1) + Int.tmod ((n : ℤ) - a (n - 1)) 4)

end

end A097141.P5224301713097521279

namespace A097141

/-- `2-(a(n-1)+(n-a(n-1))%4)` -/
def P5224301713097521279.Spec : Prop :=
  ∀ n, P5224301713097521279.a n = A097141 n

end A097141

/-! ## A097141.P13524381527374588142

`2-(a(n-1)-(a(n-1)-n)%4)` with `a(0)=0`
-/

namespace A097141.P13524381527374588142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 - (a (n - 1) - Int.tmod (a (n - 1) - (n : ℤ)) 4)

end

end A097141.P13524381527374588142

namespace A097141

/-- `2-(a(n-1)-(a(n-1)-n)%4)` -/
def P13524381527374588142.Spec : Prop :=
  ∀ n, P13524381527374588142.a n = A097141 n

end A097141

/-! ## A097141.P14176559333780965037

`3-a(n-1)-gcd(4, 2*a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A097141.P14176559333780965037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  3 - a (n - 1) - (Int.gcd 4 (2 * a (n - 1)) : ℤ)

end

end A097141.P14176559333780965037

namespace A097141

/-- `3-a(n-1)-gcd(4, 2*a(n-1))` -/
def P14176559333780965037.Spec : Prop :=
  ∀ n, P14176559333780965037.a n = A097141 n

end A097141

/-! ## A097141.P14807725576810979310

`a(n-1)-a(n-2)-3*a(n-1)` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A097141.P14807725576810979310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n a =>
  a (n - 1) - a (n - 2) - 3 * a (n - 1)

end

end A097141.P14807725576810979310

namespace A097141

/-- `a(n-1)-a(n-2)-3*a(n-1)` -/
def P14807725576810979310.Spec : Prop :=
  ∀ n, P14807725576810979310.a n = A097141 n

/-- Found by the tactic `generating_function`. -/
theorem P14807725576810979310.correct : P14807725576810979310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097141, Nat.add_sub_cancel, A097141.P14807725576810979310.a, A097141.P10353127114285959957.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097141

/-! ## A097141.P5119705107527593581

`xor(1-n, A165326(n))`
-/

namespace A097141.P5119705107527593581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (1 - (n : ℤ)) (A165326 n)

end

end A097141.P5119705107527593581

namespace A097141

/-- `xor(1-n, A165326(n))` -/
def P5119705107527593581.Spec : Prop :=
  ∀ n, P5119705107527593581.a n = A097141 n

end A097141

/-! ## A097141.P33708598243486600

`A000007(n)-A105811(n)`
-/

namespace A097141.P33708598243486600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - A105811 n

end

end A097141.P33708598243486600

namespace A097141

/-- `A000007(n)-A105811(n)` -/
def P33708598243486600.Spec : Prop :=
  ∀ n, P33708598243486600.a n = A097141 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P33708598243486600.correct : P33708598243486600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097141] [A097141.P33708598243486600.a, A097141.P10353127114285959957.a] [A000007, A000007.P6599383543502402472.a, A105811, A105811.P15059507839076881346.a]

end A097141

/-! ## A097141.P1020270599434831288

`A033999(n)-A248157(n)`
-/

namespace A097141.P1020270599434831288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n - A248157 n

end

end A097141.P1020270599434831288

namespace A097141

/-- `A033999(n)-A248157(n)` -/
def P1020270599434831288.Spec : Prop :=
  ∀ n, P1020270599434831288.a n = A097141 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1020270599434831288.correct : P1020270599434831288.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097141, Nat.add_sub_cancel, A097141.P1020270599434831288.a, A097141.P10353127114285959957.a, A033999, A033999.P17703899380244199787.a, A248157, A248157.P4450896311238811262.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1, 2] [1, 2, 1] [1] [1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, -2] [1, 2, 1] [1] [1, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097141

/-!
# A097142: Number of primes p < 10^n for which 2 is a cubic residue (mod p).

The programs for A097142, there is no canonical definition to state claims against.
-/

/-! ## A097142.P18017326443626824970

`A367306(A140864(n+1))+A077246(n)`
-/

namespace A097142.P18017326443626824970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367306 (A140864 (n + 1)).toNat + A077246 n

end

end A097142.P18017326443626824970

/-!
# A097143: a(n) is the least prime greater than a(n-1) such that n is a quadratic residue mod p.

The programs for A097143, there is no canonical definition to state claims against.
-/

/-! ## A097143.P12050888076442516327

`p?[A293754(n+1)+A275891(n+2)]`
-/

namespace A097143.P12050888076442516327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293754 (n + 1) + A275891 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097143.P12050888076442516327

/-! ## A097143.P4851275743314894484

`p?[A014963(A285376(n+1))*A065530(n)]`
-/

namespace A097143.P4851275743314894484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A285376 (n + 1)).toNat * A065530 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097143.P4851275743314894484

/-! ## A097143.P17818462434163857829

`record[A014963(A115094(n+6))]`
-/

namespace A097143.P17818462434163857829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A115094 (n + 6)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097143.P17818462434163857829

/-! ## A097143.P5650158323703351869

`record[A020639(A113004(n+6))]`
-/

namespace A097143.P5650158323703351869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A113004 (n + 6)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097143.P5650158323703351869

/-! ## A097143.P8902741215812536972

`record[A014963(A113004(n+7))]`
-/

namespace A097143.P8902741215812536972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A113004 (n + 7)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097143.P8902741215812536972

/-!
# A097145: Total sum of minimum list sizes in all sets of lists of n-set, cf. A000262.

The programs for A097145, there is no canonical definition to state claims against.
-/

/-! ## A097145.P892068169733753144

`A002266(A193236(n))+n`
-/

namespace A097145.P892068169733753144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A193236 n).toNat + (n : ℤ)

end

end A097145.P892068169733753144

/-! ## A097145.P11119459295895183654

`A361853(A321287(n))+A002050(n)`
-/

namespace A097145.P11119459295895183654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361853 (A321287 n).toNat + A002050 n

end

end A097145.P11119459295895183654

/-!
# A097146: Total sum of maximum list sizes in all sets of lists of n-set, cf. A000262.

The programs for A097146, there is no canonical definition to state claims against.
-/

/-! ## A097146.P2555576082220932327

`A087156(A110313(n))-n`
-/

namespace A097146.P2555576082220932327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087156 (A110313 n).toNat - (n : ℤ)

end

end A097146.P2555576082220932327

/-! ## A097146.P293211671380721340

`A004151(A110313(n))-A008754(n)`
-/

namespace A097146.P293211671380721340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A110313 n).toNat - A008754 n

end

end A097146.P293211671380721340

/-!
# A097147: Total sum of minimum block sizes in all partitions of n-set.

The programs for A097147, there is no canonical definition to state claims against.
-/

/-! ## A097147.P6988017415042874602

`A319298(1+∑[n])`
-/

namespace A097147.P6988017415042874602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319298 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097147.P6988017415042874602

/-! ## A097147.P274184612131353905

`record[gcd(col(n), A319298(n+1))]`
-/

namespace A097147.P274184612131353905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.triCol n : ℤ) (A319298 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097147.P274184612131353905

/-! ## A097147.P16191581492601868567

`record[ceil(A319298(n)/a(n-1))]` with `a(0)=1`
-/

namespace A097147.P16191581492601868567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌈(A319298 n : ℚ) / (f1 (n - 1) : ℚ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097147.P16191581492601868567

/-! ## A097147.P1091833863017434443

`record[A010054(n)*A319298(n+1)]`
-/

namespace A097147.P1091833863017434443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A319298 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097147.P1091833863017434443

/-! ## A097147.P2718683957720054544

`record[A319298(1+n)/A007318(n)]`
-/

namespace A097147.P2718683957720054544
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319298 (1 + n) : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097147.P2718683957720054544

/-! ## A097147.P361636258087744978

`record[A319298(n+1)/A059268(n)]`
-/

namespace A097147.P361636258087744978
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319298 (n + 1) : ℚ) / (A059268 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097147.P361636258087744978

/-! ## A097147.P4130265674659955559

`record[A319298(n+1)/A190088(n)]`
-/

namespace A097147.P4130265674659955559
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319298 (n + 1) : ℚ) / (A190088 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097147.P4130265674659955559

/-! ## A097147.P15670760363769218656

`record[A319298(n+1)/A286625(n+1)]`
-/

namespace A097147.P15670760363769218656
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319298 (n + 1) : ℚ) / (A286625 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097147.P15670760363769218656

/-!
# A097148: Total sum of maximum block sizes in all partitions of n-set.

The programs for A097148, there is no canonical definition to state claims against.
-/

/-! ## A097148.P9320395967046414831

`A319375(1+∑[n])`
-/

namespace A097148.P9320395967046414831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319375 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097148.P9320395967046414831

/-! ## A097148.P16478502493311341811

`record[A319375(1+n)]`
-/

namespace A097148.P16478502493311341811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319375 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097148.P16478502493311341811

/-!
# A097149: Numbers n such that Galois group of polynomial x^8+n*x^4+1 is E(8) (the group C_2 X C_2 X C_2).

The programs for A097149, there is no canonical definition to state claims against.
-/

/-! ## A097149.P11785595783614450146

`(comp[A384349(n+1+∏{d}[n+1, #])-1]+3)²-2`
-/

namespace A097149.P11785595783614450146
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384349 (n + 1 + ∏ d ∈ Nat.divisors (f2 n), d) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3) ^ 2 : ℤ) - 2

end

end A097149.P11785595783614450146

/-! ## A097149.P6456879711943142494

`A336867(n+1)²-A020639(4*3^n)`
-/

namespace A097149.P6456879711943142494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336867 (n + 1) ^ 2 - A020639 (4 * 3 ^ n)

end

end A097149.P6456879711943142494

/-! ## A097149.P3164965524932485768

`(lt[and(-(2*n+1), A002183(n+1)), A002024(n+1)]+2)²-2`
-/

namespace A097149.P3164965524932485768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-(2 * n + 1 : ℤ)) (A002183 (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2) ^ 2 : ℤ) - 2

end

end A097149.P3164965524932485768

/-! ## A097149.P7107299884502046919

`eq[A002349(n+1), A209615(A205441(n+1))]`
-/

namespace A097149.P7107299884502046919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002349 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209615 (A205441 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097149.P7107299884502046919

/-! ## A097149.P17186575047930955602

`eq[A010341(n+1), A209615(A205441(n+1))]`
-/

namespace A097149.P17186575047930955602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010341 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209615 (A205441 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097149.P17186575047930955602

/-!
# A097153: Reversal of n minus largest digit of n.

The programs for A097153, there is no canonical definition to state claims against.
-/

/-! ## A097153.P14867202648728581541

`A004086(n+1)-A054055(n+1)`
-/

namespace A097153.P14867202648728581541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (n + 1) - A054055 (n + 1)

end

end A097153.P14867202648728581541

/-! ## A097153.P14289796363206678907

`A056964(1+n)-A095815(n+1)`
-/

namespace A097153.P14289796363206678907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056964 (1 + n) - A095815 (n + 1)

end

end A097153.P14289796363206678907

/-! ## A097153.P14785292870452773730

`A004086(n+1)-A004086(A004186(n+1))%10`
-/

namespace A097153.P14785292870452773730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (n + 1) - Int.tmod (A004086 (A004186 (n + 1)).toNat) 10

end

end A097153.P14785292870452773730

/-! ## A097153.P12834573277510972312

`A135020(2*(n+1))-A054055(n+1)`
-/

namespace A097153.P12834573277510972312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135020 (2 * (n + 1)) - A054055 (n + 1)

end

end A097153.P12834573277510972312

/-! ## A097153.P16551653826016716354

`record[A347689(n)]-A007953(n)`
-/

namespace A097153.P16551653826016716354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347689 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A007953 n

end

end A097153.P16551653826016716354

/-!
# A097156: Least number that requires exactly n iterations of f(x) = reverse(x) - maxdigit(x) to reach zero.

The programs for A097156, there is no canonical definition to state claims against.
-/

/-! ## A097156.P9310998617889837896

`fo[A097154(n+1)-1]+1`
-/

namespace A097156.P9310998617889837896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097154 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A097156.P9310998617889837896

/-!
# A097158: Numbers that set a new record for the number of iterations needed to reach 0 under f(x) = reverse(x) - maxdigit(x).

The programs for A097158, there is no canonical definition to state claims against.
-/

/-! ## A097158.P8619401012325249974

`A097156(record[A097154(n+1)])`
-/

namespace A097158.P8619401012325249974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097154 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097156 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A097158.P8619401012325249974

/-!
# A097159: Smallest prime p such that the maximum run length of consecutive positive quadratic residues modulo p is n.

The programs for A097159, there is no canonical definition to state claims against.
-/

/-! ## A097159.P13588489621028861083

`p?[xor(3, A357861(n+1))]`
-/

namespace A097159.P13588489621028861083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A357861 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A097159.P13588489621028861083

/-!
# A097160: Greatest prime p such that there are n, but not n+1, consecutive quadratic residues mod p, or -1 if no such prime exists.

The programs for A097160, there is no canonical definition to state claims against.
-/

/-! ## A097160.P13929165278613302592

`A088046(A308445(n+1))`
-/

namespace A097160.P13929165278613302592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088046 (A308445 (n + 1)).toNat

end

end A097160.P13929165278613302592

/-!
# A097162: a(n) = Sum_{k=0..n} C(floor((n+1)/2),floor((k+1)/2))*2^k.

The programs for A097162, the canonical program `A097162.P17240198287338726212` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097162 has offset 0).

The definition of A097162 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*2^#]` (program `A097162.P17240198287338726212`, by `A097162.P17240198287338726212.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097162.P17240198287338726212

`∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*2^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097162

/-- `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*2^#]` -/
def P17240198287338726212.Spec : Prop :=
  ∀ n, (P17240198287338726212.a n : ℤ) = A097162 n

theorem P17240198287338726212.correct : P17240198287338726212.Spec := by
  intro n
  simp only [A097162]

end A097162

/-! ## A097162.P2888160560910364800

`ogf((1+2x-5x^2-4x^3)/(1-x-9x^2+9x^3+20x^4-20x^5))`
-/

namespace A097162.P2888160560910364800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -5, -4] [1, -1, -9, 9, 20, -20] n

end

end A097162.P2888160560910364800

namespace A097162

/-- `ogf((1+2x-5x^2-4x^3)/(1-x-9x^2+9x^3+20x^4-20x^5))` -/
def P2888160560910364800.Spec : Prop :=
  ∀ n, P2888160560910364800.a n = A097162 n

end A097162

/-! ## A097162.P4903344426707805483

`∑[Δ[A097111(n)]/2]`
-/

namespace A097162.P4903344426707805483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097111 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097162.P4903344426707805483

namespace A097162

/-- `∑[Δ[A097111(n)]/2]` -/
def P4903344426707805483.Spec : Prop :=
  ∀ n, P4903344426707805483.a n = (A097162 n : ℚ)

end A097162

/-! ## A097162.P5323784844606847333

`floor(A097111(n+1)/2)`
-/

namespace A097162.P5323784844606847333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A097111 (n + 1) : ℚ) / 2⌋

end

end A097162.P5323784844606847333

namespace A097162

/-- `floor(A097111(n+1)/2)` -/
def P5323784844606847333.Spec : Prop :=
  ∀ n, P5323784844606847333.a n = A097162 n

end A097162

/-! ## A097162.P15176266498940146210

`A004524(A097111(n+1))`
-/

namespace A097162.P15176266498940146210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A097111 (n + 1)).toNat

end

end A097162.P15176266498940146210

namespace A097162

/-- `A004524(A097111(n+1))` -/
def P15176266498940146210.Spec : Prop :=
  ∀ n, P15176266498940146210.a n = A097162 n

end A097162

/-!
# A097163: Expansion of (1+x-x^2)/((1-x)*(1-4*x^2)).

The programs for A097163, the canonical program `A097163.P15039010162723198516` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097163 has offset 0).

The definition of A097163 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^2)/(1-x-4x^2+4x^3))` (program `A097163.P15039010162723198516`, by `A097163.P15039010162723198516.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097163.P15039010162723198516

`ogf((1+x-x^2)/(1-x-4x^2+4x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097163

/-- `ogf((1+x-x^2)/(1-x-4x^2+4x^3))` -/
def P15039010162723198516.Spec : Prop :=
  ∀ n, P15039010162723198516.a n = A097163 n

theorem P15039010162723198516.correct : P15039010162723198516.Spec := by
  intro n
  simp only [A097163]

end A097163

/-! ## A097163.P3332303397217748260

`a(n-1)+4*a(n-2)-4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=5`
-/

namespace A097163.P3332303397217748260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5] fun n a =>
  a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3)

end

end A097163.P3332303397217748260

namespace A097163

/-- `a(n-1)+4*a(n-2)-4*a(n-3)` -/
def P3332303397217748260.Spec : Prop :=
  ∀ n, P3332303397217748260.a n = A097163 n

/-- Found by the tactic `generating_function`. -/
theorem P3332303397217748260.correct : P3332303397217748260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P3332303397217748260.a, A097163.P15039010162723198516.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097163

/-! ## A097163.P11335616204220644309

`5*2^n/4+(-2)^n/12-1/3`
-/

namespace A097163.P11335616204220644309
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * 2 ^ n : ℚ) / 4 + ((-2) ^ n : ℚ) / 12 - (1 : ℚ) / 3

end

end A097163.P11335616204220644309

namespace A097163

/-- `5*2^n/4+(-2)^n/12-1/3` -/
def P11335616204220644309.Spec : Prop :=
  ∀ n, P11335616204220644309.a n = (A097163 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11335616204220644309.correct : P11335616204220644309.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P11335616204220644309.a, A097163.P15039010162723198516.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097163

/-! ## A097163.P10955939442843954626

`A097164(n+1)/4`
-/

namespace A097163.P10955939442843954626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097164 (n + 1) : ℚ) / 4

end

end A097163.P10955939442843954626

namespace A097163

/-- `A097164(n+1)/4` -/
def P10955939442843954626.Spec : Prop :=
  ∀ n, P10955939442843954626.a n = (A097163 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10955939442843954626.correct : P10955939442843954626.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P10955939442843954626.a, A097163.P15039010162723198516.a, A097164, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1, -1] [1, -1, -4, 4] [1] [1, -1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 3] [1, -1, -4, 4] [1] [1, -1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097163

/-! ## A097163.P7646762211974011880

`record[1+4*T(n-1,k-1)]` with `a(0)=1, a(1)=2`
-/

namespace A097163.P7646762211974011880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  1 + 4 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097163.P7646762211974011880

namespace A097163

/-- `record[1+4*T(n-1,k-1)]` -/
def P7646762211974011880.Spec : Prop :=
  ∀ n, (P7646762211974011880.a n : ℤ) = A097163 n

end A097163

/-! ## A097163.P12331868032412375644

`record[4*T(n-1,k)+1]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A097163.P12331868032412375644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097163.P12331868032412375644

namespace A097163

/-- `record[4*T(n-1,k)+1]` -/
def P12331868032412375644.Spec : Prop :=
  ∀ n, (P12331868032412375644.a n : ℤ) = A097163 n

end A097163

/-! ## A097163.P5177829989826997092

`∑[ogf((1+x-x^2)/(1-4x^2))]`
-/

namespace A097163.P5177829989826997092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097163.P5177829989826997092

namespace A097163

/-- `∑[ogf((1+x-x^2)/(1-4x^2))]` -/
def P5177829989826997092.Spec : Prop :=
  ∀ n, P5177829989826997092.a n = A097163 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5177829989826997092.correct : P5177829989826997092.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P5177829989826997092.f1, A097163.P5177829989826997092.a, A097163.P15039010162723198516.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1, -1] [1, -1, -4, 4] [1] [1, -1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1, -1] [1, 0, -4] [1] [1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097163

/-! ## A097163.P15667923883297243348

`4*a(n-2)+1` with `a(0)=1, a(1)=2`
-/

namespace A097163.P15667923883297243348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 2) + 1

end

end A097163.P15667923883297243348

namespace A097163

/-- `4*a(n-2)+1` -/
def P15667923883297243348.Spec : Prop :=
  ∀ n, (P15667923883297243348.a n : ℤ) = A097163 n

/-- Found by the tactic `generating_function`. -/
theorem P15667923883297243348.correct : P15667923883297243348.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P15667923883297243348.a, A097163.P15039010162723198516.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097163

/-! ## A097163.P6883622653515924887

`or(1, 4*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A097163.P6883622653515924887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lor 1 (4 * a (n - 2))

end

end A097163.P6883622653515924887

namespace A097163

/-- `or(1, 4*a(n-2))` -/
def P6883622653515924887.Spec : Prop :=
  ∀ n, (P6883622653515924887.a n : ℤ) = A097163 n

end A097163

/-! ## A097163.P8307350826853549621

`xor(1, 4*a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A097163.P8307350826853549621
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.xor 1 (4 * a (n - 2))

end

end A097163.P8307350826853549621

namespace A097163

/-- `xor(1, 4*a(n-2))` -/
def P8307350826853549621.Spec : Prop :=
  ∀ n, (P8307350826853549621.a n : ℤ) = A097163 n

end A097163

/-! ## A097163.P16312243940315612603

`∑[4*a(n-2)]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A097163.P16312243940315612603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  4 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097163.P16312243940315612603

namespace A097163

/-- `∑[4*a(n-2)]` -/
def P16312243940315612603.Spec : Prop :=
  ∀ n, (P16312243940315612603.a n : ℤ) = A097163 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16312243940315612603.correct : P16312243940315612603.Spec := by
  sequence_tactic Tactics.keepers_merged [A097163] [A097163.P16312243940315612603.f1, A097163.P16312243940315612603.a, A097163.P15039010162723198516.a] []

end A097163

/-! ## A097163.P6159889705744797068

`5-4*(1-a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A097163.P6159889705744797068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  5 - 4 * (1 - a (n - 2))

end

end A097163.P6159889705744797068

namespace A097163

/-- `5-4*(1-a(n-2))` -/
def P6159889705744797068.Spec : Prop :=
  ∀ n, P6159889705744797068.a n = A097163 n

/-- Found by the tactic `generating_function`. -/
theorem P6159889705744797068.correct : P6159889705744797068.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P6159889705744797068.a, A097163.P15039010162723198516.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097163

/-! ## A097163.P15162411440724383476

`a(n-2)/(1/2)²+1` with `a(0)=1, a(1)=2`
-/

namespace A097163.P15162411440724383476
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2 + 1

end

end A097163.P15162411440724383476

namespace A097163

/-- `a(n-2)/(1/2)²+1` -/
def P15162411440724383476.Spec : Prop :=
  ∀ n, P15162411440724383476.a n = (A097163 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15162411440724383476.correct : P15162411440724383476.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P15162411440724383476.a, A097163.P15039010162723198516.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097163

/-! ## A097163.P16201111280726185644

`∑[a(n-2)/(1/2)²]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A097163.P16201111280726185644
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  f1 (n - 2) / ((1 : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097163.P16201111280726185644

namespace A097163

/-- `∑[a(n-2)/(1/2)²]` -/
def P16201111280726185644.Spec : Prop :=
  ∀ n, P16201111280726185644.a n = (A097163 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16201111280726185644.correct : P16201111280726185644.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097163] [A097163.P16201111280726185644.f1, A097163.P16201111280726185644.a, A097163.P15039010162723198516.a] []

end A097163

/-! ## A097163.P7650286142085585917

`1-a(n-2)/(3/4-1)` with `a(0)=1, a(1)=2`
-/

namespace A097163.P7650286142085585917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  1 - a (n - 2) / ((3 : ℚ) / 4 - 1)

end

end A097163.P7650286142085585917

namespace A097163

/-- `1-a(n-2)/(3/4-1)` -/
def P7650286142085585917.Spec : Prop :=
  ∀ n, P7650286142085585917.a n = (A097163 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7650286142085585917.correct : P7650286142085585917.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097163, Nat.add_sub_cancel, A097163.P7650286142085585917.a, A097163.P15039010162723198516.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097163

/-! ## A097163.P17227965026012078352

`and(A083329(n), A283323(n))`
-/

namespace A097163.P17227965026012078352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083329 n) (A283323 n)

end

end A097163.P17227965026012078352

namespace A097163

/-- `and(A083329(n), A283323(n))` -/
def P17227965026012078352.Spec : Prop :=
  ∀ n, P17227965026012078352.a n = A097163 n

end A097163

/-! ## A097163.P3006767870002348180

`xor(A000225(n), A277954(n))`
-/

namespace A097163.P3006767870002348180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000225 n) (A277954 n)

end

end A097163.P3006767870002348180

namespace A097163

/-- `xor(A000225(n), A277954(n))` -/
def P3006767870002348180.Spec : Prop :=
  ∀ n, P3006767870002348180.a n = A097163 n

end A097163

/-! ## A097163.P8837390707945108211

`xor(A131577(n), A283323(n))`
-/

namespace A097163.P8837390707945108211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A131577 n) (A283323 n)

end

end A097163.P8837390707945108211

namespace A097163

/-- `xor(A131577(n), A283323(n))` -/
def P8837390707945108211.Spec : Prop :=
  ∀ n, P8837390707945108211.a n = A097163 n

end A097163

/-! ## A097163.P7241002821834977170

`∑[A042950(n)-A134683(n)]`
-/

namespace A097163.P7241002821834977170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n - A134683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097163.P7241002821834977170

namespace A097163

/-- `∑[A042950(n)-A134683(n)]` -/
def P7241002821834977170.Spec : Prop :=
  ∀ n, P7241002821834977170.a n = A097163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7241002821834977170.correct : P7241002821834977170.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097163] [A097163.P7241002821834977170.f1, A097163.P7241002821834977170.a, A097163.P15039010162723198516.a] [A042950, A042950.P4347672096873643109.a, A134683, A134683.P11125802794986698461.a]

end A097163

/-! ## A097163.P10973329797644124064

`∑[gcd(A082505(n), A134683(n))]`
-/

namespace A097163.P10973329797644124064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A082505 n) (A134683 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097163.P10973329797644124064

namespace A097163

/-- `∑[gcd(A082505(n), A134683(n))]` -/
def P10973329797644124064.Spec : Prop :=
  ∀ n, (P10973329797644124064.a n : ℤ) = A097163 n

end A097163

/-!
# A097164: Expansion of (1+3x)/((1-x)(1-4x^2)).

The programs for A097164, the canonical program `A097164.P9867332918464335244` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097164 has offset 0).

The definition of A097164 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x)/(1-x-4x^2+4x^3))` (program `A097164.P9867332918464335244`, by `A097164.P9867332918464335244.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097164.P9867332918464335244

`ogf((1+3x)/(1-x-4x^2+4x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097164

/-- `ogf((1+3x)/(1-x-4x^2+4x^3))` -/
def P9867332918464335244.Spec : Prop :=
  ∀ n, P9867332918464335244.a n = A097164 n

theorem P9867332918464335244.correct : P9867332918464335244.Spec := by
  intro n
  simp only [A097164]

end A097164

/-! ## A097164.P3295044697842976598

`4*a(n-2)+4` with `a(0)=1, a(1)=4`
-/

namespace A097164.P3295044697842976598
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * a (n - 2) + 4

end

end A097164.P3295044697842976598

namespace A097164

/-- `4*a(n-2)+4` -/
def P3295044697842976598.Spec : Prop :=
  ∀ n, (P3295044697842976598.a n : ℤ) = A097164 n

/-- Found by the tactic `generating_function`. -/
theorem P3295044697842976598.correct : P3295044697842976598.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P3295044697842976598.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097164

/-! ## A097164.P6334615735441996731

`5*2^n/2-(-2)^n/6-4/3`
-/

namespace A097164.P6334615735441996731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * 2 ^ n : ℚ) / 2 - ((-2) ^ n : ℚ) / 6 - (4 : ℚ) / 3

end

end A097164.P6334615735441996731

namespace A097164

/-- `5*2^n/2-(-2)^n/6-4/3` -/
def P6334615735441996731.Spec : Prop :=
  ∀ n, P6334615735441996731.a n = (A097164 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6334615735441996731.correct : P6334615735441996731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P6334615735441996731.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097164

/-! ## A097164.P3683410872533871438

`record[4*(1+T(n-1,k-1))]` with `a(0)=1`
-/

namespace A097164.P3683410872533871438
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * (1 + SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097164.P3683410872533871438

namespace A097164

/-- `record[4*(1+T(n-1,k-1))]` -/
def P3683410872533871438.Spec : Prop :=
  ∀ n, (P3683410872533871438.a n : ℤ) = A097164 n

end A097164

/-! ## A097164.P7781885511097032274

`∑[record[4*T(n-1,k-1)]]` with `a(0)=1, a(1)=3`
-/

namespace A097164.P7781885511097032274
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  4 * SequenceMachineLib.triUpLeft f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P7781885511097032274

namespace A097164

/-- `∑[record[4*T(n-1,k-1)]]` -/
def P7781885511097032274.Spec : Prop :=
  ∀ n, (P7781885511097032274.a n : ℤ) = A097164 n

end A097164

/-! ## A097164.P10534302923711473851

`∑[record[4*T(n-1,k)]]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A097164.P10534302923711473851
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f2 =>
  4 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P10534302923711473851

namespace A097164

/-- `∑[record[4*T(n-1,k)]]` -/
def P10534302923711473851.Spec : Prop :=
  ∀ n, (P10534302923711473851.a n : ℤ) = A097164 n

end A097164

/-! ## A097164.P11134733114609297461

`∑[ogf((1+3x)/(1-4x^2))]`
-/

namespace A097164.P11134733114609297461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 0, -4] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P11134733114609297461

namespace A097164

/-- `∑[ogf((1+3x)/(1-4x^2))]` -/
def P11134733114609297461.Spec : Prop :=
  ∀ n, P11134733114609297461.a n = A097164 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11134733114609297461.correct : P11134733114609297461.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P11134733114609297461.f1, A097164.P11134733114609297461.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, -1, -4, 4] [1] [1, -1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, 0, -4] [1] [1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097164

/-! ## A097164.P8768512257816383258

`∑[4*a(n-2)]` with `a(0)=1, a(1)=3`
-/

namespace A097164.P8768512257816383258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  4 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P8768512257816383258

namespace A097164

/-- `∑[4*a(n-2)]` -/
def P8768512257816383258.Spec : Prop :=
  ∀ n, (P8768512257816383258.a n : ℤ) = A097164 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8768512257816383258.correct : P8768512257816383258.Spec := by
  sequence_tactic Tactics.keepers_merged [A097164] [A097164.P8768512257816383258.f1, A097164.P8768512257816383258.a, A097164.P9867332918464335244.a] []

end A097164

/-! ## A097164.P18015281772910299860

`4*(a(n-2)+1)` with `a(0)=1, a(1)=4`
-/

namespace A097164.P18015281772910299860
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 * (a (n - 2) + 1)

end

end A097164.P18015281772910299860

namespace A097164

/-- `4*(a(n-2)+1)` -/
def P18015281772910299860.Spec : Prop :=
  ∀ n, (P18015281772910299860.a n : ℤ) = A097164 n

/-- Found by the tactic `generating_function`. -/
theorem P18015281772910299860.correct : P18015281772910299860.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P18015281772910299860.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097164

/-! ## A097164.P3694636837136538637

`∑[∏[4/a(n-1)]]` with `a(0)=1, a(1)=3`
-/

namespace A097164.P3694636837136538637
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f2 =>
  4 / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P3694636837136538637

namespace A097164

/-- `∑[∏[4/a(n-1)]]` -/
def P3694636837136538637.Spec : Prop :=
  ∀ n, P3694636837136538637.a n = (A097164 n : ℚ)

end A097164

/-! ## A097164.P17511051015937444817

`lcm(4, a(n-2)+1)` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A097164.P17511051015937444817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  Nat.lcm 4 (a (n - 2) + 1)

end

end A097164.P17511051015937444817

namespace A097164

/-- `lcm(4, a(n-2)+1)` -/
def P17511051015937444817.Spec : Prop :=
  ∀ n, (P17511051015937444817.a n : ℤ) = A097164 n

end A097164

/-! ## A097164.P13362563618872309394

`8-4*(1-a(n-2))` with `a(0)=1, a(1)=4`
-/

namespace A097164.P13362563618872309394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  8 - 4 * (1 - a (n - 2))

end

end A097164.P13362563618872309394

namespace A097164

/-- `8-4*(1-a(n-2))` -/
def P13362563618872309394.Spec : Prop :=
  ∀ n, P13362563618872309394.a n = A097164 n

/-- Found by the tactic `generating_function`. -/
theorem P13362563618872309394.correct : P13362563618872309394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P13362563618872309394.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097164

/-! ## A097164.P9393735379595511241

`∑[a(n-2)/(1/2)²]` with `a(0)=1, a(1)=3`
-/

namespace A097164.P9393735379595511241
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  f1 (n - 2) / ((1 : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P9393735379595511241

namespace A097164

/-- `∑[a(n-2)/(1/2)²]` -/
def P9393735379595511241.Spec : Prop :=
  ∀ n, P9393735379595511241.a n = (A097164 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P9393735379595511241.correct : P9393735379595511241.Spec := by
  sequence_tactic Tactics.offset_window_closers [A097164] [A097164.P9393735379595511241.f1, A097164.P9393735379595511241.a, A097164.P9867332918464335244.a] []

end A097164

/-! ## A097164.P306915003337637113

`∑[(and(1, n)+2)*2^(n-1)]`
-/

namespace A097164.P306915003337637113
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P306915003337637113

namespace A097164

/-- `∑[(and(1, n)+2)*2^(n-1)]` -/
def P306915003337637113.Spec : Prop :=
  ∀ n, P306915003337637113.a n = (A097164 n : ℚ)

end A097164

/-! ## A097164.P4054121592838646097

`(a(n-2)+1)/(1/2)²` with `a(0)=1, a(1)=4`
-/

namespace A097164.P4054121592838646097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  (a (n - 2) + 1) / ((1 : ℚ) / 2) ^ 2

end

end A097164.P4054121592838646097

namespace A097164

/-- `(a(n-2)+1)/(1/2)²` -/
def P4054121592838646097.Spec : Prop :=
  ∀ n, P4054121592838646097.a n = (A097164 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4054121592838646097.correct : P4054121592838646097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P4054121592838646097.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097164

/-! ## A097164.P6387157725778592455

`a(n-2)/(1-3/4)+4` with `a(0)=1, a(1)=4`
-/

namespace A097164.P6387157725778592455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 2) / (1 - (3 : ℚ) / 4) + 4

end

end A097164.P6387157725778592455

namespace A097164

/-- `a(n-2)/(1-3/4)+4` -/
def P6387157725778592455.Spec : Prop :=
  ∀ n, P6387157725778592455.a n = (A097164 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6387157725778592455.correct : P6387157725778592455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P6387157725778592455.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097164

/-! ## A097164.P7193526401988715413

`4-a(n-2)/(3/4-1)` with `a(0)=1, a(1)=4`
-/

namespace A097164.P7193526401988715413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  4 - a (n - 2) / ((3 : ℚ) / 4 - 1)

end

end A097164.P7193526401988715413

namespace A097164

/-- `4-a(n-2)/(3/4-1)` -/
def P7193526401988715413.Spec : Prop :=
  ∀ n, P7193526401988715413.a n = (A097164 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7193526401988715413.correct : P7193526401988715413.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P7193526401988715413.a, A097164.P9867332918464335244.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097164

/-! ## A097164.P2696568145807612312

`∑[A084221(n)]`
-/

namespace A097164.P2696568145807612312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084221 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P2696568145807612312

namespace A097164

/-- `∑[A084221(n)]` -/
def P2696568145807612312.Spec : Prop :=
  ∀ n, P2696568145807612312.a n = A097164 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2696568145807612312.correct : P2696568145807612312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097164, Nat.add_sub_cancel, A097164.P2696568145807612312.f1, A097164.P2696568145807612312.a, A097164.P9867332918464335244.a, A084221, A084221.P15507329157837771757.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, -1, -4, 4] [1] [1, -1, -4, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3] [1, 0, -4] [1] [1, 0, -4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097164

/-! ## A097164.P15122713649723006256

`∑[A137344(n)/3]`
-/

namespace A097164.P15122713649723006256
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A137344 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P15122713649723006256

namespace A097164

/-- `∑[A137344(n)/3]` -/
def P15122713649723006256.Spec : Prop :=
  ∀ n, P15122713649723006256.a n = (A097164 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15122713649723006256.correct : P15122713649723006256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097164] [A097164.P15122713649723006256.f1, A097164.P15122713649723006256.a, A097164.P9867332918464335244.a] [A137344, A137344.P13027439129769656836.a]

end A097164

/-! ## A097164.P16924833849095234405

`∑[record[Δ[A137399(n)]]]`
-/

namespace A097164.P16924833849095234405
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137399 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097164.P16924833849095234405

namespace A097164

/-- `∑[record[Δ[A137399(n)]]]` -/
def P16924833849095234405.Spec : Prop :=
  ∀ n, P16924833849095234405.a n = A097164 n

end A097164

/-!
# A097165: Expansion of (1-3x)/((1-x)(1-4x)(1-5x)).

The programs for A097165, the canonical program `A097165.P3634199815882582685` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097165 has offset 0).

The definition of A097165 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x)/(1-10x+29x^2-20x^3))` (program `A097165.P3634199815882582685`, by `A097165.P3634199815882582685.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097165.P3634199815882582685

`ogf((1-3x)/(1-10x+29x^2-20x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097165

/-- `ogf((1-3x)/(1-10x+29x^2-20x^3))` -/
def P3634199815882582685.Spec : Prop :=
  ∀ n, P3634199815882582685.a n = A097165 n

theorem P3634199815882582685.correct : P3634199815882582685.Spec := by
  intro n
  simp only [A097165]

end A097165

/-! ## A097165.P8907098077541721474

`5*5^n/2-4*4^n/3-1/6`
-/

namespace A097165.P8907098077541721474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * 5 ^ n : ℚ) / 2 - (4 * 4 ^ n : ℚ) / 3 - (1 : ℚ) / 6

end

end A097165.P8907098077541721474

namespace A097165

/-- `5*5^n/2-4*4^n/3-1/6` -/
def P8907098077541721474.Spec : Prop :=
  ∀ n, P8907098077541721474.a n = (A097165 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8907098077541721474.correct : P8907098077541721474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097165, Nat.add_sub_cancel, A097165.P8907098077541721474.a, A097165.P3634199815882582685.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097165

/-! ## A097165.P16897015478007029864

`10*a(n-1)-29*a(n-2)+20*a(n-3)` with `a(0)=1, a(1)=7, a(2)=41`
-/

namespace A097165.P16897015478007029864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 41] fun n a =>
  10 * a (n - 1) - 29 * a (n - 2) + 20 * a (n - 3)

end

end A097165.P16897015478007029864

namespace A097165

/-- `10*a(n-1)-29*a(n-2)+20*a(n-3)` -/
def P16897015478007029864.Spec : Prop :=
  ∀ n, P16897015478007029864.a n = A097165 n

/-- Found by the tactic `generating_function`. -/
theorem P16897015478007029864.correct : P16897015478007029864.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097165, Nat.add_sub_cancel, A097165.P16897015478007029864.a, A097165.P3634199815882582685.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097165

/-! ## A097165.P3670960887383416121

`ceil((5^n+8*a(n-1))/2)` with `a(0)=1`
-/

namespace A097165.P3670960887383416121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈((5 ^ n : ℤ) + 8 * a (n - 1) : ℚ) / 2⌉

end

end A097165.P3670960887383416121

namespace A097165

/-- `ceil((5^n+8*a(n-1))/2)` -/
def P3670960887383416121.Spec : Prop :=
  ∀ n, P3670960887383416121.a n = A097165 n

end A097165

/-! ## A097165.P15393906151136485464

`round((5^n+8*a(n-1))/2)` with `a(0)=1`
-/

namespace A097165.P15393906151136485464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (((5 ^ n : ℤ) + 8 * a (n - 1) : ℚ) / 2)

end

end A097165.P15393906151136485464

namespace A097165

/-- `round((5^n+8*a(n-1))/2)` -/
def P15393906151136485464.Spec : Prop :=
  ∀ n, P15393906151136485464.a n = A097165 n

end A097165

/-! ## A097165.P7480041606549629097

`(5^n+8*a(n-1)+1)/2` with `a(0)=1`
-/

namespace A097165.P7480041606549629097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((5 ^ n : ℚ) + 8 * a (n - 1) + 1) / 2

end

end A097165.P7480041606549629097

namespace A097165

/-- `(5^n+8*a(n-1)+1)/2` -/
def P7480041606549629097.Spec : Prop :=
  ∀ n, P7480041606549629097.a n = (A097165 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7480041606549629097.correct : P7480041606549629097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097165, Nat.add_sub_cancel, A097165.P7480041606549629097.a, A097165.P3634199815882582685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097165

/-! ## A097165.P12010012672524615370

`∑[A085351(n)]`
-/

namespace A097165.P12010012672524615370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085351 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097165.P12010012672524615370

namespace A097165

/-- `∑[A085351(n)]` -/
def P12010012672524615370.Spec : Prop :=
  ∀ n, P12010012672524615370.a n = A097165 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12010012672524615370.correct : P12010012672524615370.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097165, Nat.add_sub_cancel, A097165.P12010012672524615370.f1, A097165.P12010012672524615370.a, A097165.P3634199815882582685.a, A085351, A085351.P4554286552412908784.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3] [1, -10, 29, -20] [1] [1, -10, 29, -20] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3] [1, -9, 20] [1] [1, -9, 20] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097165

/-! ## A097165.P14953403821320009522

`A097162(Δ[n²])/3`
-/

namespace A097165.P14953403821320009522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097162 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 3

end

end A097165.P14953403821320009522

namespace A097165

/-- `A097162(Δ[n²])/3` -/
def P14953403821320009522.Spec : Prop :=
  ∀ n, P14953403821320009522.a n = (A097165 n : ℚ)

end A097165

/-!
# A097166: Expansion of g.f. (1+2*x)/((1-x)*(1-10*x)).

The programs for A097166, the canonical program `A097166.P5005728686269694733` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097166 has offset 0).

The definition of A097166 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x)/(1-11x+10x^2))` (program `A097166.P5005728686269694733`, by `A097166.P5005728686269694733.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097166.P5005728686269694733

`ogf((1+2x)/(1-11x+10x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097166

/-- `ogf((1+2x)/(1-11x+10x^2))` -/
def P5005728686269694733.Spec : Prop :=
  ∀ n, P5005728686269694733.a n = A097166 n

theorem P5005728686269694733.correct : P5005728686269694733.Spec := by
  intro n
  simp only [A097166]

end A097166

/-! ## A097166.P8353441732645686143

`(4*10^n-1)/3`
-/

namespace A097166.P8353441732645686143
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * 10 ^ n : ℤ) - 1 : ℚ) / 3

end

end A097166.P8353441732645686143

namespace A097166

/-- `(4*10^n-1)/3` -/
def P8353441732645686143.Spec : Prop :=
  ∀ n, P8353441732645686143.a n = (A097166 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8353441732645686143.correct : P8353441732645686143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P8353441732645686143.a, A097166.P5005728686269694733.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097166

/-! ## A097166.P12807948385939644979

`10*a(n-1)+3` with `a(0)=1`
-/

namespace A097166.P12807948385939644979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + 3

end

end A097166.P12807948385939644979

namespace A097166

/-- `10*a(n-1)+3` -/
def P12807948385939644979.Spec : Prop :=
  ∀ n, (P12807948385939644979.a n : ℤ) = A097166 n

/-- Found by the tactic `generating_function`. -/
theorem P12807948385939644979.correct : P12807948385939644979.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P12807948385939644979.a, A097166.P5005728686269694733.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097166

/-! ## A097166.P748557724875653347

`A097169(2*n)`
-/

namespace A097166.P748557724875653347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097169 (2 * n)

end

end A097166.P748557724875653347

namespace A097166

/-- `A097169(2*n)` -/
def P748557724875653347.Spec : Prop :=
  ∀ n, P748557724875653347.a n = A097166 n

end A097166

/-! ## A097166.P4224886147592395484

`record[3+10*T(n-1,k)]` with `a(0)=1`
-/

namespace A097166.P4224886147592395484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 + 10 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097166.P4224886147592395484

namespace A097166

/-- `record[3+10*T(n-1,k)]` -/
def P4224886147592395484.Spec : Prop :=
  ∀ n, (P4224886147592395484.a n : ℤ) = A097166 n

end A097166

/-! ## A097166.P5108059091280831803

`lcm(10, a(n-1))+3` with `a(0)=1`
-/

namespace A097166.P5108059091280831803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 10 (a (n - 1)) + 3

end

end A097166.P5108059091280831803

namespace A097166

/-- `lcm(10, a(n-1))+3` -/
def P5108059091280831803.Spec : Prop :=
  ∀ n, (P5108059091280831803.a n : ℤ) = A097166 n

end A097166

/-! ## A097166.P15949888097533790072

`xor(7, 10*a(n-1))` with `a(0)=1`
-/

namespace A097166.P15949888097533790072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 7 (10 * a (n - 1))

end

end A097166.P15949888097533790072

namespace A097166

/-- `xor(7, 10*a(n-1))` -/
def P15949888097533790072.Spec : Prop :=
  ∀ n, (P15949888097533790072.a n : ℤ) = A097166 n

end A097166

/-! ## A097166.P3274398839829339935

`∑[10*a(n-1)]` with `a(0)=1, a(1)=12`
-/

namespace A097166.P3274398839829339935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 12] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097166.P3274398839829339935

namespace A097166

/-- `∑[10*a(n-1)]` -/
def P3274398839829339935.Spec : Prop :=
  ∀ n, (P3274398839829339935.a n : ℤ) = A097166 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3274398839829339935.correct : P3274398839829339935.Spec := by
  sequence_tactic Tactics.keepers_merged [A097166] [A097166.P3274398839829339935.f1, A097166.P3274398839829339935.a, A097166.P5005728686269694733.a] []

end A097166

/-! ## A097166.P7462335884477779785

`5-2*(1-5*a(n-1))` with `a(0)=1`
-/

namespace A097166.P7462335884477779785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 - 2 * (1 - 5 * a (n - 1))

end

end A097166.P7462335884477779785

namespace A097166

/-- `5-2*(1-5*a(n-1))` -/
def P7462335884477779785.Spec : Prop :=
  ∀ n, P7462335884477779785.a n = A097166 n

/-- Found by the tactic `generating_function`. -/
theorem P7462335884477779785.correct : P7462335884477779785.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P7462335884477779785.a, A097166.P5005728686269694733.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097166

/-! ## A097166.P9631813160559356164

`A073553(n+1)-1`
-/

namespace A097166.P9631813160559356164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073553 (n + 1) - 1

end

end A097166.P9631813160559356164

namespace A097166

/-- `A073553(n+1)-1` -/
def P9631813160559356164.Spec : Prop :=
  ∀ n, P9631813160559356164.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9631813160559356164.correct : P9631813160559356164.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P9631813160559356164.a, A097166.P5005728686269694733.a, A073553, A073553.P4040748666770731968.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P689773100909518162

`2*A002280(n)+1`
-/

namespace A097166.P689773100909518162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002280 n + 1

end

end A097166.P689773100909518162

namespace A097166

/-- `2*A002280(n)+1` -/
def P689773100909518162.Spec : Prop :=
  ∀ n, P689773100909518162.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P689773100909518162.correct : P689773100909518162.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P689773100909518162.a, A097166.P5005728686269694733.a, A002280, A002280.P16042412326128935504.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P15130361899270951335

`3*A002278(n)+1`
-/

namespace A097166.P15130361899270951335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002278 n + 1

end

end A097166.P15130361899270951335

namespace A097166

/-- `3*A002278(n)+1` -/
def P15130361899270951335.Spec : Prop :=
  ∀ n, P15130361899270951335.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15130361899270951335.correct : P15130361899270951335.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P15130361899270951335.a, A097166.P5005728686269694733.a, A002278, A002278.P8453858393094762641.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P15023929952700329596

`A133201(3*n+1)`
-/

namespace A097166.P15023929952700329596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133201 (3 * n + 1)

end

end A097166.P15023929952700329596

namespace A097166

/-- `A133201(3*n+1)` -/
def P15023929952700329596.Spec : Prop :=
  ∀ n, P15023929952700329596.a n = A097166 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15023929952700329596.correct : P15023929952700329596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097166] [A097166.P15023929952700329596.a, A097166.P5005728686269694733.a] [A133201, A133201.P1823863629005679127.a]

end A097166

/-! ## A097166.P15472025210011328199

`4*A002277(n)+1`
-/

namespace A097166.P15472025210011328199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002277 n + 1

end

end A097166.P15472025210011328199

namespace A097166

/-- `4*A002277(n)+1` -/
def P15472025210011328199.Spec : Prop :=
  ∀ n, P15472025210011328199.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15472025210011328199.correct : P15472025210011328199.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P15472025210011328199.a, A097166.P5005728686269694733.a, A002277, A002277.P12879065700277818312.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P1431653794226953526

`A086575(n)/3+1`
-/

namespace A097166.P1431653794226953526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086575 n : ℚ) / 3 + 1

end

end A097166.P1431653794226953526

namespace A097166

/-- `A086575(n)/3+1` -/
def P1431653794226953526.Spec : Prop :=
  ∀ n, P1431653794226953526.a n = (A097166 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1431653794226953526.correct : P1431653794226953526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P1431653794226953526.a, A097166.P5005728686269694733.a, A086575, A086575.P2017417620639071348.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P2687672179861488089

`3*A093140(n)-2`
-/

namespace A097166.P2687672179861488089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A093140 n - 2

end

end A097166.P2687672179861488089

namespace A097166

/-- `3*A093140(n)-2` -/
def P2687672179861488089.Spec : Prop :=
  ∀ n, P2687672179861488089.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2687672179861488089.correct : P2687672179861488089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P2687672179861488089.a, A097166.P5005728686269694733.a, A093140, A093140.P6519660077975942834.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -6] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P7866285563020141586

`6*A002276(n)+1`
-/

namespace A097166.P7866285563020141586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A002276 n + 1

end

end A097166.P7866285563020141586

namespace A097166

/-- `6*A002276(n)+1` -/
def P7866285563020141586.Spec : Prop :=
  ∀ n, P7866285563020141586.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7866285563020141586.correct : P7866285563020141586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P7866285563020141586.a, A097166.P5005728686269694733.a, A002276, A002276.P5858072646950609456.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P938024916927290727

`4*A093137(n)-3`
-/

namespace A097166.P938024916927290727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A093137 n - 3

end

end A097166.P938024916927290727

namespace A097166

/-- `4*A093137(n)-3` -/
def P938024916927290727.Spec : Prop :=
  ∀ n, P938024916927290727.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P938024916927290727.correct : P938024916927290727.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P938024916927290727.a, A097166.P5005728686269694733.a, A093137, A093137.P11781080347520605932.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -7] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P15529178372621010110

`4*A323639(n)+5`
-/

namespace A097166.P15529178372621010110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A323639 n + 5

end

end A097166.P15529178372621010110

namespace A097166

/-- `4*A323639(n)+5` -/
def P15529178372621010110.Spec : Prop :=
  ∀ n, P15529178372621010110.a n = A097166 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15529178372621010110.correct : P15529178372621010110.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097166, Nat.add_sub_cancel, A097166.P15529178372621010110.a, A097166.P5005728686269694733.a, A323639, A323639.P161917603830792097.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, 2] [1, -11, 10] [1] [1, -11, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097166

/-! ## A097166.P10923747617415192823

`or(1, A073556(n+1))`
-/

namespace A097166.P10923747617415192823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A073556 (n + 1))

end

end A097166.P10923747617415192823

namespace A097166

/-- `or(1, A073556(n+1))` -/
def P10923747617415192823.Spec : Prop :=
  ∀ n, P10923747617415192823.a n = A097166 n

end A097166

/-!
# A097167: a(n) = 3*10^n - 2*9^n.

The programs for A097167, the canonical program `A097167.P350527385376146642` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097167 has offset 0).

The definition of A097167 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*10^n-2*9^n` (program `A097167.P350527385376146642`, by `A097167.P350527385376146642.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097167.P6345993728386669787

`ogf((1-7x)/(1-19x+90x^2))`
-/

namespace A097167.P6345993728386669787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7] [1, -19, 90] n

end

end A097167.P6345993728386669787

namespace A097167

/-- `ogf((1-7x)/(1-19x+90x^2))` -/
def P6345993728386669787.Spec : Prop :=
  ∀ n, P6345993728386669787.a n = A097167 n

/-- Found by the tactic `generating_function`. -/
theorem P6345993728386669787.correct : P6345993728386669787.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097167, Nat.add_sub_cancel, A097167.P6345993728386669787.a, A097167.P350527385376146642.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097167

/-! ## A097167.P350527385376146642

`3*10^n-2*9^n`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097167

/-- `3*10^n-2*9^n` -/
def P350527385376146642.Spec : Prop :=
  ∀ n, P350527385376146642.a n = A097167 n

theorem P350527385376146642.correct : P350527385376146642.Spec := by
  intro n
  simp only [A097167]

end A097167

/-! ## A097167.P7817261079629743717

`19*a(n-1)-90*a(n-2)` with `a(0)=1, a(1)=12`
-/

namespace A097167.P7817261079629743717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2)

end

end A097167.P7817261079629743717

namespace A097167

/-- `19*a(n-1)-90*a(n-2)` -/
def P7817261079629743717.Spec : Prop :=
  ∀ n, P7817261079629743717.a n = A097167 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7817261079629743717.correct : P7817261079629743717.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097167, Nat.add_sub_cancel, A097167.P7817261079629743717.a, A097167.P350527385376146642.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097167, Nat.add_sub_cancel, A097167.P7817261079629743717.a, A097167.P350527385376146642.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A097167

/-! ## A097167.P4105574495098413285

`Δ[A002277(n)-A054879(n)]`
-/

namespace A097167.P4105574495098413285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002277 n - A054879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097167.P4105574495098413285

namespace A097167

/-- `Δ[A002277(n)-A054879(n)]` -/
def P4105574495098413285.Spec : Prop :=
  ∀ n, P4105574495098413285.a n = A097167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4105574495098413285.correct : P4105574495098413285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097167] [A097167.P4105574495098413285.f1, A097167.P4105574495098413285.a, A097167.P350527385376146642.a] [A002277, A002277.P12879065700277818312.a, A054879, A054879.P6425809080768788372.a]

end A097167

/-! ## A097167.P460072198100411682

`Δ[A093137(n)-A054879(n)]`
-/

namespace A097167.P460072198100411682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093137 n - A054879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097167.P460072198100411682

namespace A097167

/-- `Δ[A093137(n)-A054879(n)]` -/
def P460072198100411682.Spec : Prop :=
  ∀ n, P460072198100411682.a n = A097167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P460072198100411682.correct : P460072198100411682.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097167] [A097167.P460072198100411682.f1, A097167.P460072198100411682.a, A097167.P350527385376146642.a] [A054879, A054879.P6425809080768788372.a, A093137, A093137.P11781080347520605932.a]

end A097167

/-! ## A097167.P18404676061210618074

`Δ[A002277(n)-A125857(n+1)]`
-/

namespace A097167.P18404676061210618074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002277 n - A125857 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097167.P18404676061210618074

namespace A097167

/-- `Δ[A002277(n)-A125857(n+1)]` -/
def P18404676061210618074.Spec : Prop :=
  ∀ n, P18404676061210618074.a n = A097167 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18404676061210618074.correct : P18404676061210618074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097167] [A097167.P18404676061210618074.f1, A097167.P18404676061210618074.a, A097167.P350527385376146642.a] [A002277, A002277.P12879065700277818312.a, A125857, A125857.P5662200129780675894.a]

end A097167

/-!
# A097168: Expansion of (1-7x)/((1-x)(1-9x)(1-10x)).

The programs for A097168, the canonical program `A097168.P11286535539658543169` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097168 has offset 0).

The definition of A097168 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-7x)/(1-20x+109x^2-90x^3))` (program `A097168.P11286535539658543169`, by `A097168.P11286535539658543169.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097168.P11286535539658543169

`ogf((1-7x)/(1-20x+109x^2-90x^3))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097168

/-- `ogf((1-7x)/(1-20x+109x^2-90x^3))` -/
def P11286535539658543169.Spec : Prop :=
  ∀ n, P11286535539658543169.a n = A097168 n

theorem P11286535539658543169.correct : P11286535539658543169.Spec := by
  intro n
  simp only [A097168]

end A097168

/-! ## A097168.P17963278707212220089

`10*10^n/3-9*9^n/4-1/12`
-/

namespace A097168.P17963278707212220089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 * 10 ^ n : ℚ) / 3 - (9 * 9 ^ n : ℚ) / 4 - (1 : ℚ) / 12

end

end A097168.P17963278707212220089

namespace A097168

/-- `10*10^n/3-9*9^n/4-1/12` -/
def P17963278707212220089.Spec : Prop :=
  ∀ n, P17963278707212220089.a n = (A097168 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17963278707212220089.correct : P17963278707212220089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097168, Nat.add_sub_cancel, A097168.P17963278707212220089.a, A097168.P11286535539658543169.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097168

/-! ## A097168.P17498721778072588576

`20*a(n-1)-109*a(n-2)+90*a(n-3)` with `a(0)=1, a(1)=13, a(2)=151`
-/

namespace A097168.P17498721778072588576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13, 151] fun n a =>
  20 * a (n - 1) - 109 * a (n - 2) + 90 * a (n - 3)

end

end A097168.P17498721778072588576

namespace A097168

/-- `20*a(n-1)-109*a(n-2)+90*a(n-3)` -/
def P17498721778072588576.Spec : Prop :=
  ∀ n, P17498721778072588576.a n = A097168 n

/-- Found by the tactic `generating_function`. -/
theorem P17498721778072588576.correct : P17498721778072588576.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097168, Nat.add_sub_cancel, A097168.P17498721778072588576.a, A097168.P11286535539658543169.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097168

/-! ## A097168.P15750480609828879574

`A097169(2*n+1)/4`
-/

namespace A097168.P15750480609828879574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097169 (2 * n + 1) : ℚ) / 4

end

end A097168.P15750480609828879574

namespace A097168

/-- `A097169(2*n+1)/4` -/
def P15750480609828879574.Spec : Prop :=
  ∀ n, P15750480609828879574.a n = (A097168 n : ℚ)

end A097168

/-! ## A097168.P1855569875573406853

`∑[A097167(n)]`
-/

namespace A097168.P1855569875573406853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097167 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097168.P1855569875573406853

namespace A097168

/-- `∑[A097167(n)]` -/
def P1855569875573406853.Spec : Prop :=
  ∀ n, P1855569875573406853.a n = A097168 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1855569875573406853.correct : P1855569875573406853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097168, Nat.add_sub_cancel, A097168.P1855569875573406853.f1, A097168.P1855569875573406853.a, A097168.P11286535539658543169.a, A097167, A097167.P350527385376146642.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -7] [1, -20, 109, -90] [1] [1, -20, 109, -90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097168

/-! ## A097168.P11338737361081789996

`∑[A199683(n)-A199559(n)]`
-/

namespace A097168.P11338737361081789996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199683 n - A199559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097168.P11338737361081789996

namespace A097168

/-- `∑[A199683(n)-A199559(n)]` -/
def P11338737361081789996.Spec : Prop :=
  ∀ n, P11338737361081789996.a n = A097168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11338737361081789996.correct : P11338737361081789996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097168] [A097168.P11338737361081789996.f1, A097168.P11338737361081789996.a, A097168.P11286535539658543169.a] [A199559, A199559.P4807592450938911336.a, A199683, A199683.P13133772088393179455.a]

end A097168

/-! ## A097168.P16500816965350323323

`∑[A011557(n)+2*A016189(n)]`
-/

namespace A097168.P16500816965350323323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n + 2 * A016189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097168.P16500816965350323323

namespace A097168

/-- `∑[A011557(n)+2*A016189(n)]` -/
def P16500816965350323323.Spec : Prop :=
  ∀ n, P16500816965350323323.a n = A097168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16500816965350323323.correct : P16500816965350323323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097168] [A097168.P16500816965350323323.f1, A097168.P16500816965350323323.a, A097168.P11286535539658543169.a] [A011557, A011557.P11220211478167790856.a, A016189, A016189.P6022811113108631722.a]

end A097168

/-! ## A097168.P8847833932985930374

`Δ[∑[A002277(n)-A054879(n)]+n]`
-/

namespace A097168.P8847833932985930374
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002277 n - A054879 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097168.P8847833932985930374

namespace A097168

/-- `Δ[∑[A002277(n)-A054879(n)]+n]` -/
def P8847833932985930374.Spec : Prop :=
  ∀ n, P8847833932985930374.a n = A097168 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8847833932985930374.correct : P8847833932985930374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097168] [A097168.P8847833932985930374.f2, A097168.P8847833932985930374.f1, A097168.P8847833932985930374.a, A097168.P11286535539658543169.a] [A002277, A002277.P12879065700277818312.a, A054879, A054879.P6425809080768788372.a]

end A097168

/-!
# A097169: a(n) = Sum_{k=0..n} C(floor((n+1)/2),floor((k+1)/2)) * 3^k.

The programs for A097169, the canonical program `A097169.P14839046022765166639` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097169 has offset 0).

The definition of A097169 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*3^#]` (program `A097169.P14839046022765166639`, by `A097169.P14839046022765166639.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097169.P14839046022765166639

`∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*3^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097169

/-- `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*3^#]` -/
def P14839046022765166639.Spec : Prop :=
  ∀ n, (P14839046022765166639.a n : ℤ) = A097169 n

theorem P14839046022765166639.correct : P14839046022765166639.Spec := by
  intro n
  simp only [A097169]

end A097169

/-! ## A097169.P687782842927647740

`a(n-1)+19*a(n-2)-19*a(n-3)-90*a(n-4)+90*a(n-5)` with `a(0)=1, a(1)=4, a(2)=13, a(3)=52, a(4)=133`
-/

namespace A097169.P687782842927647740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 13, 52, 133] fun n a =>
  a (n - 1) + 19 * a (n - 2) - 19 * a (n - 3) - 90 * a (n - 4) + 90 * a (n - 5)

end

end A097169.P687782842927647740

namespace A097169

/-- `a(n-1)+19*a(n-2)-19*a(n-3)-90*a(n-4)+90*a(n-5)` -/
def P687782842927647740.Spec : Prop :=
  ∀ n, P687782842927647740.a n = A097169 n

end A097169

/-! ## A097169.P4540861707964942606

`ogf((1+3x-10x^2-18x^3)/(1-x-19x^2+19x^3+90x^4-90x^5))`
-/

namespace A097169.P4540861707964942606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -10, -18] [1, -1, -19, 19, 90, -90] n

end

end A097169.P4540861707964942606

namespace A097169

/-- `ogf((1+3x-10x^2-18x^3)/(1-x-19x^2+19x^3+90x^4-90x^5))` -/
def P4540861707964942606.Spec : Prop :=
  ∀ n, P4540861707964942606.a n = A097169 n

end A097169

/-! ## A097169.P13558914881631052769

`∑[Δ[A097112(n)]/3]`
-/

namespace A097169.P13558914881631052769
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097112 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097169.P13558914881631052769

namespace A097169

/-- `∑[Δ[A097112(n)]/3]` -/
def P13558914881631052769.Spec : Prop :=
  ∀ n, P13558914881631052769.a n = (A097169 n : ℚ)

end A097169

/-! ## A097169.P5364489531351379651

`floor(A097112(n+1)/3)`
-/

namespace A097169.P5364489531351379651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A097112 (n + 1) : ℚ) / 3⌋

end

end A097169.P5364489531351379651

namespace A097169

/-- `floor(A097112(n+1)/3)` -/
def P5364489531351379651.Spec : Prop :=
  ∀ n, P5364489531351379651.a n = A097169 n

end A097169

/-!
# A097170: Total number of minimal vertex covers among labeled trees on n nodes.

The programs for A097170, there is no canonical definition to state claims against.
-/

/-! ## A097170.P13260822961701516501

`A065815(a(n-2)+1)` with `a(0)=1, a(1)=2`
-/

namespace A097170.P13260822961701516501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A065815 (a (n - 2) + 1).toNat

end

end A097170.P13260822961701516501

/-!
# A097171: Number of maximal matchings among labeled trees on n nodes.

The programs for A097171, there is no canonical definition to state claims against.
-/

/-! ## A097171.P16540428962372158305

`xor(3, A098376(n!))`
-/

namespace A097171.P16540428962372158305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 3 (A098376 (Nat.factorial n))

end

end A097171.P16540428962372158305

/-!
# A097173: Total number of green nodes among tricolored labeled trees on n nodes.

The programs for A097173, there is no canonical definition to state claims against.
-/

/-! ## A097173.P12318396105316551172

`A355639(A355631(2*n+1))*A355671(n+1)`
-/

namespace A097173.P12318396105316551172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355639 (A355631 (2 * n + 1)).toNat * A355671 (n + 1)

end

end A097173.P12318396105316551172

/-!
# A097174: Total number of red nodes among tricolored labeled trees on n nodes.

The programs for A097174, there is no canonical definition to state claims against.
-/

/-! ## A097174.P2589781423481373903

`(1+n)*A356785(n)`
-/

namespace A097174.P2589781423481373903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A356785 n

end

end A097174.P2589781423481373903

/-! ## A097174.P12833729139257340870

`lcm(A000027(n+1), A356785(n))`
-/

namespace A097174.P12833729139257340870
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000027 (n + 1)) (A356785 n)

end

end A097174.P12833729139257340870

/-! ## A097174.P12225145330328387207

`lcm(A000005(A000079(n)), A356785(n))`
-/

namespace A097174.P12225145330328387207
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000005 (A000079 n).toNat) (A356785 n)

end

end A097174.P12225145330328387207

/-!
# A097175: a(n) = Sum_{k=0..n} binomial(floor((n+1)/2), floor((k+1)/2)) * 4^k.

The programs for A097175, the canonical program `A097175.P13471175344676109475` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097175 has offset 0).

The definition of A097175 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*4^#]` (program `A097175.P13471175344676109475`, by `A097175.P13471175344676109475.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097175.P13471175344676109475

`∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*4^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097175

/-- `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*4^#]` -/
def P13471175344676109475.Spec : Prop :=
  ∀ n, (P13471175344676109475.a n : ℤ) = A097175 n

theorem P13471175344676109475.correct : P13471175344676109475.Spec := by
  intro n
  simp only [A097175]

end A097175

/-! ## A097175.P6789548705021957842

`ogf((1+4x-17x^2-48x^3)/(1-x-33x^2+33x^3+272x^4-272x^5))`
-/

namespace A097175.P6789548705021957842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -17, -48] [1, -1, -33, 33, 272, -272] n

end

end A097175.P6789548705021957842

namespace A097175

/-- `ogf((1+4x-17x^2-48x^3)/(1-x-33x^2+33x^3+272x^4-272x^5))` -/
def P6789548705021957842.Spec : Prop :=
  ∀ n, P6789548705021957842.a n = A097175 n

end A097175

/-! ## A097175.P1414579884447381430

`a(n-1)+33*a(n-2)-33*a(n-3)-272*a(n-4)+272*a(n-5)` with `a(0)=1, a(1)=5, a(2)=21, a(3)=105, a(4)=361`
-/

namespace A097175.P1414579884447381430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 21, 105, 361] fun n a =>
  a (n - 1) + 33 * a (n - 2) - 33 * a (n - 3) - 272 * a (n - 4) + 272 * a (n - 5)

end

end A097175.P1414579884447381430

namespace A097175

/-- `a(n-1)+33*a(n-2)-33*a(n-3)-272*a(n-4)+272*a(n-5)` -/
def P1414579884447381430.Spec : Prop :=
  ∀ n, P1414579884447381430.a n = A097175 n

end A097175

/-! ## A097175.P7164180097665234931

`∑[Δ[A097113(n)]/4]`
-/

namespace A097175.P7164180097665234931
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097113 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097175.P7164180097665234931

namespace A097175

/-- `∑[Δ[A097113(n)]/4]` -/
def P7164180097665234931.Spec : Prop :=
  ∀ n, P7164180097665234931.a n = (A097175 n : ℚ)

end A097175

/-! ## A097175.P9183286750090194721

`floor(A097113(n+1)/4)`
-/

namespace A097175.P9183286750090194721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A097113 (n + 1) : ℚ) / 4⌋

end

end A097175.P9183286750090194721

namespace A097175

/-- `floor(A097113(n+1)/4)` -/
def P9183286750090194721.Spec : Prop :=
  ∀ n, P9183286750090194721.a n = A097175 n

end A097175

/-!
# A097176: a(n) = Sum_{k=0..n} binomial(floor((n+1)/2), floor((k+1)/2)) * 5^k.

The programs for A097176, the canonical program `A097176.P8792144669024840431` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097176 has offset 0).

The definition of A097176 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*5^#]` (program `A097176.P8792144669024840431`, by `A097176.P8792144669024840431.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097176.P8792144669024840431

`∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*5^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097176

/-- `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*5^#]` -/
def P8792144669024840431.Spec : Prop :=
  ∀ n, (P8792144669024840431.a n : ℤ) = A097176 n

theorem P8792144669024840431.correct : P8792144669024840431.Spec := by
  intro n
  simp only [A097176]

end A097176

/-! ## A097176.P10942113172079503250

`a(n-1)+51*a(n-2)-51*a(n-3)-650*a(n-4)+650*a(n-5)` with `a(0)=1, a(1)=6, a(2)=31, a(3)=186, a(4)=811`
-/

namespace A097176.P10942113172079503250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 31, 186, 811] fun n a =>
  a (n - 1) + 51 * a (n - 2) - 51 * a (n - 3) - 650 * a (n - 4) + 650 * a (n - 5)

end

end A097176.P10942113172079503250

namespace A097176

/-- `a(n-1)+51*a(n-2)-51*a(n-3)-650*a(n-4)+650*a(n-5)` -/
def P10942113172079503250.Spec : Prop :=
  ∀ n, P10942113172079503250.a n = A097176 n

end A097176

/-! ## A097176.P11882037475882292182

`ogf((1+5x-26x^2-100x^3)/(1-x-51x^2+51x^3+650x^4-650x^5))`
-/

namespace A097176.P11882037475882292182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, -26, -100] [1, -1, -51, 51, 650, -650] n

end

end A097176.P11882037475882292182

namespace A097176

/-- `ogf((1+5x-26x^2-100x^3)/(1-x-51x^2+51x^3+650x^4-650x^5))` -/
def P11882037475882292182.Spec : Prop :=
  ∀ n, P11882037475882292182.a n = A097176 n

end A097176

/-!
# A097177: a(n) = Sum_{k=0..n} binomial(floor((n+1)/2), floor((k+1)/2)) * 10^k.

The programs for A097177, the canonical program `A097177.P13117403421495229203` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097177 has offset 0).

The definition of A097177 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*10^#]` (program `A097177.P13117403421495229203`, by `A097177.P13117403421495229203.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097177.P13117403421495229203

`∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*10^#]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097177

/-- `∑{#}[n, C(floor((n+1)/2), floor((#+1)/2))*10^#]` -/
def P13117403421495229203.Spec : Prop :=
  ∀ n, (P13117403421495229203.a n : ℤ) = A097177 n

theorem P13117403421495229203.correct : P13117403421495229203.Spec := by
  intro n
  simp only [A097177]

end A097177

/-! ## A097177.P14289312361314565756

`∑[A097178(n)]`
-/

namespace A097177.P14289312361314565756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097177.P14289312361314565756

namespace A097177

/-- `∑[A097178(n)]` -/
def P14289312361314565756.Spec : Prop :=
  ∀ n, P14289312361314565756.a n = A097177 n

end A097177

/-! ## A097177.P5806427613095525663

`∑[Δ[A097115(n)]/10]`
-/

namespace A097177.P5806427613095525663
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097115 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 10

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097177.P5806427613095525663

namespace A097177

/-- `∑[Δ[A097115(n)]/10]` -/
def P5806427613095525663.Spec : Prop :=
  ∀ n, P5806427613095525663.a n = (A097177 n : ℚ)

end A097177

/-! ## A097177.P7179503223142369465

`floor(A097115(n+1)/10)`
-/

namespace A097177.P7179503223142369465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A097115 (n + 1) : ℚ) / 10⌋

end

end A097177.P7179503223142369465

namespace A097177

/-- `floor(A097115(n+1)/10)` -/
def P7179503223142369465.Spec : Prop :=
  ∀ n, P7179503223142369465.a n = A097177 n

end A097177

/-! ## A097177.P9355611129522664185

`a(n-1)+Δ[A097115(n)/10]*A054977(n)` with `a(0)=1`
-/

namespace A097177.P9355611129522664185
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097115 n : ℚ) / 10

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (f1 (n + 1) - f1 n) * (A054977 n : ℚ)

end

end A097177.P9355611129522664185

namespace A097177

/-- `a(n-1)+Δ[A097115(n)/10]*A054977(n)` -/
def P9355611129522664185.Spec : Prop :=
  ∀ n, P9355611129522664185.a n = (A097177 n : ℚ)

end A097177

/-!
# A097178: Expansion of (1+10*x-101*x^2-900*x^3)/((1-100*x^2)*(1-101*x^2)).

The programs for A097178, the canonical program `A097178.P6607177709153915228` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097178 has offset 0).

The definition of A097178 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097178.P6607177709153915228

`55/sqrt(101)*(sqrt(101)^n-(-sqrt(101))^n)+10^n*(11*(-1)^n-9)/2`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097178

/-- `55/sqrt(101)*(sqrt(101)^n-(-sqrt(101))^n)+10^n*(11*(-1)^n-9)/2` -/
def P6607177709153915228.Spec : Prop :=
  ∀ n, P6607177709153915228.a n = (A097178 n : ℝ)

end A097178

/-! ## A097178.P10506034152571881151

`Δ[A097115(n)/10]`
-/

namespace A097178.P10506034152571881151
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097115 n : ℚ) / 10

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097178.P10506034152571881151

namespace A097178

/-- `Δ[A097115(n)/10]` -/
def P10506034152571881151.Spec : Prop :=
  ∀ n, P10506034152571881151.a n = (A097178 n : ℚ)

end A097178

/-! ## A097178.P8626109460399020496

`Δ[A007932(A097112(n))/10]`
-/

namespace A097178.P8626109460399020496
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007932 (A097112 n).toNat : ℚ) / 10

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097178.P8626109460399020496

namespace A097178

/-- `Δ[A007932(A097112(n))/10]` -/
def P8626109460399020496.Spec : Prop :=
  ∀ n, P8626109460399020496.a n = (A097178 n : ℚ)

end A097178

/-!
# A097179: Triangle read by rows in which row n gives coefficients of polynomial R_n(y) that satisfies R_n(1/2) = 4^n, where R_n(y) forms the initial (n+1) terms of g.f. A077860(y)^(n+1).

The programs for A097179, there is no canonical definition to state claims against.
-/

/-! ## A097179.P5698347651083848624

`A112351(A245300(n))%A310398(A000108(n))`
-/

namespace A097179.P5698347651083848624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A112351 (A245300 n).toNat) (A310398 (A000108 n).toNat)

end

end A097179.P5698347651083848624

/-!
# A097180: Row sums of triangle A097179, in which the n-th row polynomial R_n(y) is formed from the initial (n+1) terms of g.f. A077860(y)^(n+1), where R_n(1/2) = 4^n for all n>=0.

The programs for A097180, there is no canonical definition to state claims against.
-/

/-! ## A097180.P11126868505873996653

`A098003(A093388(n))-A060072(n+1)`
-/

namespace A097180.P11126868505873996653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098003 (A093388 n).toNat - A060072 (n + 1)

end

end A097180.P11126868505873996653

/-!
# A097181: Triangle read by rows in which row n gives coefficients of polynomial R_n(y) that satisfies R_n(1/2) = 8^n, where R_n(y) forms the initial (n+1) terms of g.f. A097182(y)^(n+1).

The programs for A097181, there is no canonical definition to state claims against.
-/

/-! ## A097181.P10677802721865176203

`∏{p}[A007820(n)*A360742(2*(n+2)), #]`
-/

namespace A097181.P10677802721865176203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007820 n * A360742 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A097181.P10677802721865176203

/-! ## A097181.P15813324673699624247

`A030229(∑{d}[n+1, #*#%2]^A103324(n+1))`
-/

namespace A097181.P15813324673699624247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030229 (SequenceMachineLib.roundAway (((∑ d ∈ Nat.divisors (f1 n), d * (d % 2) : ℕ) : ℚ) ^ (A103324 (n + 1) : ℤ))).toNat

end

end A097181.P15813324673699624247

/-!
# A097182: G.f. A(x) has the property that the first (n+1) terms of A(x)^(n+1) form the n-th row polynomial R_n(y) of triangle A097181 and satisfy R_n(1/2) = 8^n for all n>=0.

The programs for A097182, the canonical program `A097182.P13073180768107339776` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097182 has offset 0).

The definition of A097182 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097182.P13073180768107339776

`ogf(1/(1-7x+28x^2-70x^3+112x^4-112x^5+64x^6-16x^7))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097182

/-- `ogf(1/(1-7x+28x^2-70x^3+112x^4-112x^5+64x^6-16x^7))` -/
def P13073180768107339776.Spec : Prop :=
  ∀ n, P13073180768107339776.a n = A097182 n

theorem P13073180768107339776.correct : P13073180768107339776.Spec := by
  intro n
  simp only [A097182]

end A097182

/-!
# A097183: Main diagonal of triangle A097181, in which the n-th row polynomial R_n(y) is formed from the initial (n+1) terms of g.f. A097182(y)^(n+1), where R_n(1/2) = 8^n for all n>=0.

The programs for A097183, there is no canonical definition to state claims against.
-/

/-! ## A097183.P11790551617363683215

`(n+1)*A097184(n)`
-/

namespace A097183.P11790551617363683215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A097184 n

end

end A097183.P11790551617363683215

/-! ## A097183.P13060699968042458236

`(16-2/n)*a(n-1)` with `a(0)=1`
-/

namespace A097183.P13060699968042458236
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (16 - 2 / (n : ℚ)) * a (n - 1)

end

end A097183.P13060699968042458236

/-! ## A097183.P7710885747279830337

`(n+1)*abs(A301271(n+1)/2)`
-/

namespace A097183.P7710885747279830337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * |(A301271 (n + 1) : ℚ) / 2|

end

end A097183.P7710885747279830337

/-! ## A097183.P16499899854336536811

`A097184(n)*A266285(2*n)`
-/

namespace A097183.P16499899854336536811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097184 n * A266285 (2 * n)

end

end A097183.P16499899854336536811

/-! ## A097183.P12356621571840551417

`A001489(n+1)/2*A301271(n+1)`
-/

namespace A097183.P12356621571840551417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001489 (n + 1) : ℚ) / 2 * (A301271 (n + 1) : ℚ)

end

end A097183.P12356621571840551417

/-! ## A097183.P7729826096088063916

`A216704(n)/4^n`
-/

namespace A097183.P7729826096088063916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216704 n : ℚ) / (4 ^ n : ℚ)

end

end A097183.P7729826096088063916

/-! ## A097183.P3340817132290389213

`A097181(∑[n]+n)`
-/

namespace A097183.P3340817132290389213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097181 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A097183.P3340817132290389213

/-! ## A097183.P9836554208178116623

`record[A097181(A061579(n))]`
-/

namespace A097183.P9836554208178116623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097181 (A061579 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097183.P9836554208178116623

/-! ## A097183.P11657715517483581637

`record[A097181(n-A025581(n))]`
-/

namespace A097183.P11657715517483581637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097181 ((n : ℤ) - A025581 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097183.P11657715517483581637

/-! ## A097183.P6401974100892023321

`record[A097181(n)/A055249(n)]`
-/

namespace A097183.P6401974100892023321
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097181 n : ℚ) / (A055249 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097183.P6401974100892023321

/-!
# A097184: G.f. A(x) satisfies A097182(x*A(x)) = A(x) and so equals the ratio of the g.f.s of any two adjacent diagonals of triangle A097181.

The programs for A097184, there is no canonical definition to state claims against.
-/

/-! ## A097184.P11782554678326554660

`A097183(n)/(n+1)`
-/

namespace A097184.P11782554678326554660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097183 n : ℚ) / (n + 1 : ℚ)

end

end A097184.P11782554678326554660

/-! ## A097184.P18046073505902085782

`A097181(∑[n]+n)/(n+1)`
-/

namespace A097184.P18046073505902085782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097181 (∑ j ∈ Finset.range (n + 1), f1 j + n) : ℚ) / (n + 1 : ℚ)

end

end A097184.P18046073505902085782

/-! ## A097184.P151626960857805016

`record[A097181(n)/A097179(n+1)]/(n+1)`
-/

namespace A097184.P151626960857805016
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097181 n : ℚ) / (A097179 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) / (n + 1 : ℚ)

end

end A097184.P151626960857805016

/-! ## A097184.P5305663110435607920

`record[A097181(n)/A097181(n+1)]/(n+1)`
-/

namespace A097184.P5305663110435607920
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097181 n : ℚ) / (A097181 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) / (n + 1 : ℚ)

end

end A097184.P5305663110435607920

/-!
# A097186: Triangle read by rows in which row n gives coefficients of polynomial R_n(y) that satisfies R_n(1/3) = 3^n, where R_n(y) forms the initial (n+1) terms of g.f. A057083(y)^(n+1).

The programs for A097186, there is no canonical definition to state claims against.
-/

/-! ## A097186.P1190606825651606055

`C(row(11*A274708(n²)+5), col(n))`
-/

namespace A097186.P1190606825651606055
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow (11 * A274708 (n ^ 2) + 5).toNat) (SequenceMachineLib.triCol n)

end

end A097186.P1190606825651606055

/-! ## A097186.P8253927119392279911

`C(comp[A383826(n)], A002262(n))`
-/

namespace A097186.P8253927119392279911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383826 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) (A002262 n).toNat

end

end A097186.P8253927119392279911

/-! ## A097186.P6510259264163525308

`C(record[A091238(2*n+3)], A180662(n))`
-/

namespace A097186.P6510259264163525308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091238 (2 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat (A180662 n).toNat

end

end A097186.P6510259264163525308

/-! ## A097186.P11848371905476746618

`C(A070939(A058539(2*n+1)), col(n))`
-/

namespace A097186.P11848371905476746618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A070939 (A058539 (2 * n + 1)).toNat).toNat (SequenceMachineLib.triCol n)

end

end A097186.P11848371905476746618

/-! ## A097186.P8728892131377879482

`C(A070939(A393556(2*(n+1))), col(n))`
-/

namespace A097186.P8728892131377879482
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A070939 (A393556 (2 * (n + 1))).toNat).toNat (SequenceMachineLib.triCol n)

end

end A097186.P8728892131377879482

/-!
# A097188: G.f. A(x) satisfies A057083(x*A(x)) = A(x) and so equals the ratio of the g.f.s of any two adjacent diagonals of triangle A097186.

The programs for A097188, the canonical program `A097188.P11448230231202733973` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097188 has offset 0).

The definition of A097188 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A025748, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A097188.P11448230231202733973

`A025748(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097188

/-- `A025748(n+1)` -/
def P11448230231202733973.Spec : Prop :=
  ∀ n, P11448230231202733973.a n = A097188 n

theorem P11448230231202733973.correct : P11448230231202733973.Spec := by
  intro n
  simp only [A097188]

end A097188

/-! ## A097188.P269500540346248549

`A004988(n)/(n+1)`
-/

namespace A097188.P269500540346248549
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004988 n : ℚ) / (n + 1 : ℚ)

end

end A097188.P269500540346248549

namespace A097188

/-- `A004988(n)/(n+1)` -/
def P269500540346248549.Spec : Prop :=
  ∀ n, P269500540346248549.a n = (A097188 n : ℚ)

end A097188

/-! ## A097188.P9676890944576971542

`3*(3-4/(n+1))*a(n-1)` with `a(0)=1`
-/

namespace A097188.P9676890944576971542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  3 * ((3 - 4 / (n + 1 : ℚ)) * a (n - 1))

end

end A097188.P9676890944576971542

namespace A097188

/-- `3*(3-4/(n+1))*a(n-1)` -/
def P9676890944576971542.Spec : Prop :=
  ∀ n, P9676890944576971542.a n = (A097188 n : ℚ)

end A097188

/-! ## A097188.P16508061770671758647

`record[A025748(col(n))]`
-/

namespace A097188.P16508061770671758647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025748 (SequenceMachineLib.triCol n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097188.P16508061770671758647

namespace A097188

/-- `record[A025748(col(n))]` -/
def P16508061770671758647.Spec : Prop :=
  ∀ n, P16508061770671758647.a n = A097188 n

end A097188

/-! ## A097188.P9028951504057589661

`A048966(1+∑[n])`
-/

namespace A097188.P9028951504057589661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048966 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097188.P9028951504057589661

namespace A097188

/-- `A048966(1+∑[n])` -/
def P9028951504057589661.Spec : Prop :=
  ∀ n, P9028951504057589661.a n = A097188 n

end A097188

/-! ## A097188.P7057229989517188406

`record[A048966(1+n)]`
-/

namespace A097188.P7057229989517188406
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048966 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097188.P7057229989517188406

namespace A097188

/-- `record[A048966(1+n)]` -/
def P7057229989517188406.Spec : Prop :=
  ∀ n, P7057229989517188406.a n = A097188 n

end A097188

/-! ## A097188.P6260269445291521567

`∏[A122709(n)/(n+1)]`
-/

namespace A097188.P6260269445291521567
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122709 n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097188.P6260269445291521567

namespace A097188

/-- `∏[A122709(n)/(n+1)]` -/
def P6260269445291521567.Spec : Prop :=
  ∀ n, P6260269445291521567.a n = (A097188 n : ℚ)

end A097188

/-! ## A097188.P17974794161119657113

`record[A025748(A008611(n))]`
-/

namespace A097188.P17974794161119657113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025748 (A008611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097188.P17974794161119657113

namespace A097188

/-- `record[A025748(A008611(n))]` -/
def P17974794161119657113.Spec : Prop :=
  ∀ n, P17974794161119657113.a n = A097188 n

end A097188

/-! ## A097188.P9079086077520015123

`record[A025748(A008624(n))]`
-/

namespace A097188.P9079086077520015123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025748 (A008624 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097188.P9079086077520015123

namespace A097188

/-- `record[A025748(A008624(n))]` -/
def P9079086077520015123.Spec : Prop :=
  ∀ n, P9079086077520015123.a n = A097188 n

end A097188

/-! ## A097188.P8755083460691036862

`record[A025748(A110657(n))]`
-/

namespace A097188.P8755083460691036862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025748 (A110657 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097188.P8755083460691036862

namespace A097188

/-- `record[A025748(A110657(n))]` -/
def P8755083460691036862.Spec : Prop :=
  ∀ n, P8755083460691036862.a n = A097188 n

end A097188

/-! ## A097188.P8642717040893800357

`A056449(n)*A218540(n+1)`
-/

namespace A097188.P8642717040893800357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056449 n * A218540 (n + 1)

end

end A097188.P8642717040893800357

namespace A097188

/-- `A056449(n)*A218540(n+1)` -/
def P8642717040893800357.Spec : Prop :=
  ∀ n, P8642717040893800357.a n = A097188 n

end A097188

/-! ## A097188.P9051042541903455034

`A108411(n+1)*A218540(n+1)`
-/

namespace A097188.P9051042541903455034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (n + 1) * A218540 (n + 1)

end

end A097188.P9051042541903455034

namespace A097188

/-- `A108411(n+1)*A218540(n+1)` -/
def P9051042541903455034.Spec : Prop :=
  ∀ n, P9051042541903455034.a n = A097188 n

end A097188

/-! ## A097188.P13980002363938028945

`A283151(∑[n])/(n+1)`
-/

namespace A097188.P13980002363938028945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283151 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A097188.P13980002363938028945

namespace A097188

/-- `A283151(∑[n])/(n+1)` -/
def P13980002363938028945.Spec : Prop :=
  ∀ n, P13980002363938028945.a n = (A097188 n : ℚ)

end A097188

/-!
# A097189: Row sums of triangle A097186, in which the n-th row polynomial R_n(y) is formed from the initial (n+1) terms of g.f. A057083(y)^(n+1), where R_n(1/3) = 3^n for all n >= 0.

The programs for A097189, there is no canonical definition to state claims against.
-/

/-! ## A097189.P6016679053852968642

`∑[A315791(A347003(n+3))]`
-/

namespace A097189.P6016679053852968642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315791 (A347003 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097189.P6016679053852968642

/-!
# A097190: Triangle read by rows in which row n gives coefficients of polynomial R_n(y) that satisfies R_n(1/3) = 9^n, where R_n(y) forms the initial (n+1) terms of g.f. A097191(y)^(n+1).

The programs for A097190, there is no canonical definition to state claims against.
-/

/-! ## A097190.P14932788586703284189

`A174457(gcd(A018234(n), A349599(n)))`
-/

namespace A097190.P14932788586703284189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174457 (Int.gcd (A018234 n) (A349599 n))

end

end A097190.P14932788586703284189

/-! ## A097190.P6998368701358248060

`gcd(A247612(n), A247704(A198760(n+2)))`
-/

namespace A097190.P6998368701358248060
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A247612 n) (A247704 (A198760 (n + 2)).toNat)

end

end A097190.P6998368701358248060

/-!
# A097192: Main diagonal of triangle A097190, in which the n-th row polynomial R_n(y) is formed from the initial (n+1) terms of g.f. A097191(y)^(n+1), where R_n(1/3) = 9^n for all n>=0.

The programs for A097192, there is no canonical definition to state claims against.
-/

/-! ## A097192.P6630685383795990886

`(n+1)*A097193(n)`
-/

namespace A097192.P6630685383795990886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A097193 n

end

end A097192.P6630685383795990886

/-! ## A097192.P3656524554553544904

`(27-3/n)*a(n-1)` with `a(0)=1`
-/

namespace A097192.P3656524554553544904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (27 - 3 / (n : ℚ)) * a (n - 1)

end

end A097192.P3656524554553544904

/-! ## A097192.P8404824793533199186

`A097193(n)*A178804(A004767(n))`
-/

namespace A097192.P8404824793533199186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097193 n * A178804 (A004767 n).toNat

end

end A097192.P8404824793533199186

/-! ## A097192.P12237331126266532903

`A216705(n)/3^n`
-/

namespace A097192.P12237331126266532903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216705 n : ℚ) / (3 ^ n : ℚ)

end

end A097192.P12237331126266532903

/-! ## A097192.P4335017447608193305

`A097190(∑[n]+n)`
-/

namespace A097192.P4335017447608193305
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097190 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A097192.P4335017447608193305

/-! ## A097192.P4622657863549743019

`record[A097190(n)/A007318(n)]`
-/

namespace A097192.P4622657863549743019
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097190 n : ℚ) / (A007318 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097192.P4622657863549743019

/-! ## A097192.P2819617110933942554

`record[A097190(n)/A053122(n)]`
-/

namespace A097192.P2819617110933942554
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097190 n : ℚ) / (A053122 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097192.P2819617110933942554

/-! ## A097192.P11959902672852002935

`record[A097190(n)/A055249(n)]`
-/

namespace A097192.P11959902672852002935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097190 n : ℚ) / (A055249 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097192.P11959902672852002935

/-! ## A097192.P6528104564771951667

`record[A097190(n)/A074909(n+1)]`
-/

namespace A097192.P6528104564771951667
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097190 n : ℚ) / (A074909 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097192.P6528104564771951667

/-! ## A097192.P8343581693628541377

`record[gcd(A053727(n+1), A097190(n))]`
-/

namespace A097192.P8343581693628541377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A053727 (n + 1)) (A097190 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097192.P8343581693628541377

/-!
# A097193: G.f. A(x) satisfies A097191(x*A(x)) = A(x) and so equals the ratio of the g.f.s of any two adjacent diagonals of triangle A097190.

The programs for A097193, there is no canonical definition to state claims against.
-/

/-! ## A097193.P11675880502783108924

`A097192(n)/(n+1)`
-/

namespace A097193.P11675880502783108924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097192 n : ℚ) / (n + 1 : ℚ)

end

end A097193.P11675880502783108924

/-! ## A097193.P7877877545283381347

`A025754(n+1)/3^n`
-/

namespace A097193.P7877877545283381347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025754 (n + 1) : ℚ) / (3 ^ n : ℚ)

end

end A097193.P7877877545283381347

/-! ## A097193.P9604762389234753036

`record[A097190(n)/A074909(n)]`
-/

namespace A097193.P9604762389234753036
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097190 n : ℚ) / (A074909 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097193.P9604762389234753036

/-! ## A097193.P9391738426324326092

`A399868(∑[n+1]+1)`
-/

namespace A097193.P9391738426324326092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399868 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A097193.P9391738426324326092

/-!
# A097195: Expansion of s(12)^3*s(18)^2/(s(6)^2*s(36)), where s(k) = eta(q^k) and eta(q) is Dedekind's function, cf. A010815. Then replace q^6 with q.

The programs for A097195, the canonical program `A097195.P12342509602906900209` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097195 has offset 0).

The definition of A097195 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097195.P3968438384464554560

`abs(A129451(n))`
-/

namespace A097195.P3968438384464554560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A129451 n|

end

end A097195.P3968438384464554560

namespace A097195

/-- `abs(A129451(n))` -/
def P3968438384464554560.Spec : Prop :=
  ∀ n, P3968438384464554560.a n = A097195 n

end A097195

/-! ## A097195.P14156822943391219323

`A096936(6*n+1)`
-/

namespace A097195.P14156822943391219323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096936 (6 * n + 1)

end

end A097195.P14156822943391219323

namespace A097195

/-- `A096936(6*n+1)` -/
def P14156822943391219323.Spec : Prop :=
  ∀ n, P14156822943391219323.a n = A097195 n

end A097195

/-! ## A097195.P15234452017797408678

`A115979(6*n+1)`
-/

namespace A097195.P15234452017797408678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115979 (6 * n + 1)

end

end A097195.P15234452017797408678

namespace A097195

/-- `A115979(6*n+1)` -/
def P15234452017797408678.Spec : Prop :=
  ∀ n, P15234452017797408678.a n = A097195 n

end A097195

/-! ## A097195.P5529017986047095892

`A033716(A016921(n))/2`
-/

namespace A097195.P5529017986047095892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033716 (A016921 n).toNat : ℚ) / 2

end

end A097195.P5529017986047095892

namespace A097195

/-- `A033716(A016921(n))/2` -/
def P5529017986047095892.Spec : Prop :=
  ∀ n, P5529017986047095892.a n = (A097195 n : ℚ)

end A097195

/-! ## A097195.P17604377872191635084

`A033999(n)*A129451(n)`
-/

namespace A097195.P17604377872191635084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A129451 n

end

end A097195.P17604377872191635084

namespace A097195

/-- `A033999(n)*A129451(n)` -/
def P17604377872191635084.Spec : Prop :=
  ∀ n, P17604377872191635084.a n = A097195 n

end A097195

/-! ## A097195.P17486614331150290673

`gcd(A000038(n), A129451(n))`
-/

namespace A097195.P17486614331150290673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A129451 n)

end

end A097195.P17486614331150290673

namespace A097195

/-- `gcd(A000038(n), A129451(n))` -/
def P17486614331150290673.Spec : Prop :=
  ∀ n, (P17486614331150290673.a n : ℤ) = A097195 n

end A097195

/-! ## A097195.P1702826900547681126

`lcm(A000034(n), A129451(n))`
-/

namespace A097195.P1702826900547681126
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A129451 n)

end

end A097195.P1702826900547681126

namespace A097195

/-- `lcm(A000034(n), A129451(n))` -/
def P1702826900547681126.Spec : Prop :=
  ∀ n, (P1702826900547681126.a n : ℤ) = A097195 n

end A097195

/-! ## A097195.P12342509602906900209

`A359309(n+1)-A359327(n+1)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A097195

/-- `A359309(n+1)-A359327(n+1)` -/
def P12342509602906900209.Spec : Prop :=
  ∀ n, P12342509602906900209.a n = A097195 n

theorem P12342509602906900209.correct : P12342509602906900209.Spec := by
  intro n
  simp only [A097195]

end A097195

/-! ## A097195.P10137007186064345395

`ratio[A057077(n)]*A129451(n)`
-/

namespace A097195.P10137007186064345395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ) * (A129451 n : ℚ)

end

end A097195.P10137007186064345395

namespace A097195

/-- `ratio[A057077(n)]*A129451(n)` -/
def P10137007186064345395.Spec : Prop :=
  ∀ n, P10137007186064345395.a n = (A097195 n : ℚ)

end A097195

/-! ## A097195.P5393935455363164011

`A033687(2*n)`
-/

namespace A097195.P5393935455363164011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033687 (2 * n)

end

end A097195.P5393935455363164011

namespace A097195

/-- `A033687(2*n)` -/
def P5393935455363164011.Spec : Prop :=
  ∀ n, P5393935455363164011.a n = A097195 n

end A097195

/-! ## A097195.P13487920702968460903

`A005882(2*n)/3`
-/

namespace A097195.P13487920702968460903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005882 (2 * n) : ℚ) / 3

end

end A097195.P13487920702968460903

namespace A097195

/-- `A005882(2*n)/3` -/
def P13487920702968460903.Spec : Prop :=
  ∀ n, P13487920702968460903.a n = (A097195 n : ℚ)

end A097195

/-! ## A097195.P2906720493506951484

`A002264(A005882(2*n))`
-/

namespace A097195.P2906720493506951484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A005882 (2 * n)).toNat

end

end A097195.P2906720493506951484

namespace A097195

/-- `A002264(A005882(2*n))` -/
def P2906720493506951484.Spec : Prop :=
  ∀ n, P2906720493506951484.a n = A097195 n

end A097195

/-! ## A097195.P6516711711411137931

`A008611(A005882(2*n)+1)`
-/

namespace A097195.P6516711711411137931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (A005882 (2 * n) + 1).toNat

end

end A097195.P6516711711411137931

namespace A097195

/-- `A008611(A005882(2*n)+1)` -/
def P6516711711411137931.Spec : Prop :=
  ∀ n, P6516711711411137931.a n = A097195 n

end A097195

/-! ## A097195.P9124860738624986414

`A157685(A005882(2*n)+1)`
-/

namespace A097195.P9124860738624986414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157685 (A005882 (2 * n) + 1).toNat

end

end A097195.P9124860738624986414

namespace A097195

/-- `A157685(A005882(2*n)+1)` -/
def P9124860738624986414.Spec : Prop :=
  ∀ n, P9124860738624986414.a n = A097195 n

end A097195

/-! ## A097195.P10773788370220909582

`A122861(2*n)`
-/

namespace A097195.P10773788370220909582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122861 (2 * n)

end

end A097195.P10773788370220909582

namespace A097195

/-- `A122861(2*n)` -/
def P10773788370220909582.Spec : Prop :=
  ∀ n, P10773788370220909582.a n = A097195 n

end A097195

/-! ## A097195.P12171357832720689618

`A129576(2*n)`
-/

namespace A097195.P12171357832720689618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129576 (2 * n)

end

end A097195.P12171357832720689618

namespace A097195

/-- `A129576(2*n)` -/
def P12171357832720689618.Spec : Prop :=
  ∀ n, P12171357832720689618.a n = A097195 n

end A097195

/-! ## A097195.P1033733273304562042

`A227696(2*n)`
-/

namespace A097195.P1033733273304562042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227696 (2 * n)

end

end A097195.P1033733273304562042

namespace A097195

/-- `A227696(2*n)` -/
def P1033733273304562042.Spec : Prop :=
  ∀ n, P1033733273304562042.a n = A097195 n

end A097195

/-! ## A097195.P6732884338209505126

`abs(A246650(2*n))`
-/

namespace A097195.P6732884338209505126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A246650 (2 * n)|

end

end A097195.P6732884338209505126

namespace A097195

/-- `abs(A246650(2*n))` -/
def P6732884338209505126.Spec : Prop :=
  ∀ n, P6732884338209505126.a n = A097195 n

end A097195

/-! ## A097195.P14779865723740258819

`abs(A246752(2*n))`
-/

namespace A097195.P14779865723740258819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A246752 (2 * n)|

end

end A097195.P14779865723740258819

namespace A097195

/-- `abs(A246752(2*n))` -/
def P14779865723740258819.Spec : Prop :=
  ∀ n, P14779865723740258819.a n = A097195 n

end A097195

/-! ## A097195.P11588138719308417982

`A359212(2*n+1)-A359327(n+1)`
-/

namespace A097195.P11588138719308417982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359212 (2 * n + 1) - A359327 (n + 1)

end

end A097195.P11588138719308417982

namespace A097195

/-- `A359212(2*n+1)-A359327(n+1)` -/
def P11588138719308417982.Spec : Prop :=
  ∀ n, P11588138719308417982.a n = A097195 n

end A097195

/-!
# A097196: Expansion of psi(x^3)^2 / f(-x^2) in powers of x where psi(), f() are Ramanujan theta functions.

The programs for A097196, there is no canonical definition to state claims against.
-/

/-! ## A097196.P1763348365735281801

`-A260574(Δ[n²])`
-/

namespace A097196.P1763348365735281801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A260574 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A097196.P1763348365735281801

/-! ## A097196.P11654083473789654958

`abs(A260574(1+2*n))`
-/

namespace A097196.P11654083473789654958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A260574 (1 + 2 * n)|

end

end A097196.P11654083473789654958

/-!
# A097197: Expansion of q^(-1/3) * eta(q^6)^2 / (eta(q) * eta(q^3)) in powers of q.

The programs for A097197, there is no canonical definition to state claims against.
-/

/-! ## A097197.P6814836302349735800

`(-1)^n*A139135(n)`
-/

namespace A097197.P6814836302349735800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A139135 n

end

end A097197.P6814836302349735800

/-! ## A097197.P13921847994310925714

`abs(A139135(n))`
-/

namespace A097197.P13921847994310925714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A139135 n|

end

end A097197.P13921847994310925714

/-! ## A097197.P9660221763590277516

`gcd(A000038(n), A139135(n))`
-/

namespace A097197.P9660221763590277516
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A139135 n)

end

end A097197.P9660221763590277516

/-! ## A097197.P18185651916269047849

`lcm(A006466(n), A139135(n))`
-/

namespace A097197.P18185651916269047849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A006466 n) (A139135 n)

end

end A097197.P18185651916269047849

/-! ## A097197.P18300977404924994294

`A122792(3*n+1)`
-/

namespace A097197.P18300977404924994294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122792 (3 * n + 1)

end

end A097197.P18300977404924994294

/-! ## A097197.P5251314484639656283

`abs(A139139(3*n+1))`
-/

namespace A097197.P5251314484639656283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A139139 (3 * n + 1)|

end

end A097197.P5251314484639656283

/-!
# A097199: Numbers of the form p^4 + 4^p for p prime.

The programs for A097199, there is no canonical definition to state claims against.
-/

/-! ## A097199.P17057652812894614758

`A001589(p?[comp[n²]])`
-/

namespace A097199.P17057652812894614758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001589 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A097199.P17057652812894614758

