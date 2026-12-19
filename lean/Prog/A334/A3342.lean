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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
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
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A334200: Fully additive with a(n) = n-1 for n <= 3, and a(p) = 1 + a(A048673(p)) when p is prime > 3 and a(n*m) = a(n) + a(m) when m,n > 1.

The programs for A334200, there is no canonical definition to state claims against.
-/

/-! ## A334200.P11010722822947768688

`A003313(A079302(n+1)!+n)`
-/

namespace A334200.P11010722822947768688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003313 (Nat.factorial (A079302 (n + 1)).toNat + n)

end

end A334200.P11010722822947768688

/-! ## A334200.P18062527726880135554

`A128998(A079302(n+1)!+n)`
-/

namespace A334200.P18062527726880135554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128998 (Nat.factorial (A079302 (n + 1)).toNat + n)

end

end A334200.P18062527726880135554

/-! ## A334200.P14134885109803962907

`A323077((n+1)*A089124(n+1))`
-/

namespace A334200.P14134885109803962907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323077 ((n + 1 : ℤ) * A089124 (n + 1)).toNat

end

end A334200.P14134885109803962907

/-! ## A334200.P5866806167630265

`A003313(n+1)-A277160(A331548(3*n+1))`
-/

namespace A334200.P5866806167630265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003313 (n + 1) - A277160 (A331548 (3 * n + 1)).toNat

end

end A334200.P5866806167630265

/-! ## A334200.P4901951629898536961

`A384483(A243288(n+1))`
-/

namespace A334200.P4901951629898536961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384483 (A243288 (n + 1)).toNat

end

end A334200.P4901951629898536961

/-!
# A334201: a(n) = A056239(n) - A061395(n).

The programs for A334201, the canonical program `A334201.P4094470148935734367` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334201 has offset 1).

The definition of A334201 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A334201.P2636205174847670428

`A056239(A052126(n+1))`
-/

namespace A334201.P2636205174847670428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A052126 (n + 1)).toNat

end

end A334201.P2636205174847670428

namespace A334201

/-- `A056239(A052126(n+1))` -/
def P2636205174847670428.Spec : Prop :=
  ∀ n, P2636205174847670428.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P18312395146081922354

`A339895(n+1)+A339896(n+1)`
-/

namespace A334201.P18312395146081922354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339895 (n + 1) + A339896 (n + 1)

end

end A334201.P18312395146081922354

namespace A334201

/-- `A339895(n+1)+A339896(n+1)` -/
def P18312395146081922354.Spec : Prop :=
  ∀ n, P18312395146081922354.a n = A334201 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18312395146081922354.correct : P18312395146081922354.Spec := by
  intro n
  simp only [A334201, Nat.add_sub_cancel, A334201.P18312395146081922354.a, A334201.P4094470148935734367.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A339895, A339895.P17584519496757245287.a, A339896, A339896.P16852048549527834821.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A339894, A339894.P9202660857362270704.a, A000523, A000523.P3314682526375882520.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A122111, A122111.P18124015185857335041.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A105560, A105560.P10934841406439867276.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334201

/-! ## A334201.P4094470148935734367

`A056239(n+1)-A061395(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A334201

/-- `A056239(n+1)-A061395(n+1)` -/
def P4094470148935734367.Spec : Prop :=
  ∀ n, P4094470148935734367.a n = A334201 (n + 1)

theorem P4094470148935734367.correct : P4094470148935734367.Spec := by
  intro n
  simp only [A334201, Nat.add_sub_cancel]

end A334201

/-! ## A334201.P12555231367518718614

`A001222(n+1)-1+a(A064989(n+1)-1)` with `a(0)=0`
-/

namespace A334201.P12555231367518718614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A001222 (n + 1) - 1 + a (A064989 (n + 1) - 1).toNat

end

end A334201.P12555231367518718614

namespace A334201

/-- `A001222(n+1)-1+a(A064989(n+1)-1)` -/
def P12555231367518718614.Spec : Prop :=
  ∀ n, P12555231367518718614.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P12267615049309377119

`A318995(A122111(n+1))`
-/

namespace A334201.P12267615049309377119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318995 (A122111 (n + 1)).toNat

end

end A334201.P12267615049309377119

namespace A334201

/-- `A318995(A122111(n+1))` -/
def P12267615049309377119.Spec : Prop :=
  ∀ n, P12267615049309377119.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P15898578902939661624

`A325166(n+1)+A046660(n+1)`
-/

namespace A334201.P15898578902939661624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325166 (n + 1) + A046660 (n + 1)

end

end A334201.P15898578902939661624

namespace A334201

/-- `A325166(n+1)+A046660(n+1)` -/
def P15898578902939661624.Spec : Prop :=
  ∀ n, P15898578902939661624.a n = A334201 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15898578902939661624.correct : P15898578902939661624.Spec := by
  intro n
  simp only [A334201, Nat.add_sub_cancel, A334201.P15898578902939661624.a, A334201.P4094470148935734367.a, A046660, A046660.P3614759855976580945.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A325166, A325166.P2969046862009635167.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A297113, A297113.P441289280190658386.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334201

/-! ## A334201.P2485670080780499367

`A325135(n+1)+A252736(n+1)`
-/

namespace A334201.P2485670080780499367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325135 (n + 1) + A252736 (n + 1)

end

end A334201.P2485670080780499367

namespace A334201

/-- `A325135(n+1)+A252736(n+1)` -/
def P2485670080780499367.Spec : Prop :=
  ∀ n, P2485670080780499367.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P2263844266876073195

`A243291(n+1)-A178503(n+1)`
-/

namespace A334201.P2263844266876073195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243291 (n + 1) - A178503 (n + 1)

end

end A334201.P2263844266876073195

namespace A334201

/-- `A243291(n+1)-A178503(n+1)` -/
def P2263844266876073195.Spec : Prop :=
  ∀ n, P2263844266876073195.a n = A334201 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2263844266876073195.correct : P2263844266876073195.Spec := by
  intro n
  simp only [A334201, Nat.add_sub_cancel, A334201.P2263844266876073195.a, A334201.P4094470148935734367.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A178503, A178503.P4821530667985743072.a, A243291, A243291.P16902629913632114201.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334201

/-! ## A334201.P5621693152509185886

`A056239(n+1)-(n+1-A243291(n+1))`
-/

namespace A334201.P5621693152509185886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - ((n + 1 : ℤ) - A243291 (n + 1))

end

end A334201.P5621693152509185886

namespace A334201

/-- `A056239(n+1)-(n+1-A243291(n+1))` -/
def P5621693152509185886.Spec : Prop :=
  ∀ n, P5621693152509185886.a n = A334201 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5621693152509185886.correct : P5621693152509185886.Spec := by
  intro n
  simp only [A334201, Nat.add_sub_cancel, A334201.P5621693152509185886.a, A334201.P4094470148935734367.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A243291, A243291.P16902629913632114201.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334201

/-! ## A334201.P2361104616274775551

`A325135(n+1)+A001222(A052126(n+1))`
-/

namespace A334201.P2361104616274775551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325135 (n + 1) + A001222 (A052126 (n + 1)).toNat

end

end A334201.P2361104616274775551

namespace A334201

/-- `A325135(n+1)+A001222(A052126(n+1))` -/
def P2361104616274775551.Spec : Prop :=
  ∀ n, P2361104616274775551.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P9080729281652321445

`A056239(n+1)-A000720(A006530(n+1))`
-/

namespace A334201.P9080729281652321445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A000720 (A006530 (n + 1)).toNat

end

end A334201.P9080729281652321445

namespace A334201

/-- `A056239(n+1)-A000720(A006530(n+1))` -/
def P9080729281652321445.Spec : Prop :=
  ∀ n, P9080729281652321445.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P3714981978479522049

`A056239(n+1)-A263297(A007947(n+1))`
-/

namespace A334201.P3714981978479522049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A263297 (A007947 (n + 1)).toNat

end

end A334201.P3714981978479522049

namespace A334201

/-- `A056239(n+1)-A263297(A007947(n+1))` -/
def P3714981978479522049.Spec : Prop :=
  ∀ n, P3714981978479522049.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P13760022749224317423

`A056239(n+1)-A000720(A053585(∏{p}[n+1, #]))`
-/

namespace A334201.P13760022749224317423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A000720 (A053585 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat

end

end A334201.P13760022749224317423

namespace A334201

/-- `A056239(n+1)-A000720(A053585(∏{p}[n+1, #]))` -/
def P13760022749224317423.Spec : Prop :=
  ∀ n, P13760022749224317423.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P1442997636721781558

`A056239(n+1)-A055396(A006530(∏{p}[n+1, #]))`
-/

namespace A334201.P1442997636721781558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A055396 (A006530 (∏ p ∈ Nat.primeFactors (f1 n), p)).toNat

end

end A334201.P1442997636721781558

namespace A334201

/-- `A056239(n+1)-A055396(A006530(∏{p}[n+1, #]))` -/
def P1442997636721781558.Spec : Prop :=
  ∀ n, P1442997636721781558.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P85689594993129627

`A056239(n+1)-A049084(∏{p}[A053585(n+1), #])`
-/

namespace A334201.P85689594993129627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053585 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - A049084 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A334201.P85689594993129627

namespace A334201

/-- `A056239(n+1)-A049084(∏{p}[A053585(n+1), #])` -/
def P85689594993129627.Spec : Prop :=
  ∀ n, P85689594993129627.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P11529598229346765706

`A001222(n+1)+A325166(n+1)-A001221(n+1)`
-/

namespace A334201.P11529598229346765706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + (A325166 (n + 1) - A001221 (n + 1))

end

end A334201.P11529598229346765706

namespace A334201

/-- `A001222(n+1)+A325166(n+1)-A001221(n+1)` -/
def P11529598229346765706.Spec : Prop :=
  ∀ n, P11529598229346765706.a n = A334201 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11529598229346765706.correct : P11529598229346765706.Spec := by
  intro n
  simp only [A334201, Nat.add_sub_cancel, A334201.P11529598229346765706.a, A334201.P4094470148935734367.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A325166, A325166.P2969046862009635167.a, A029837, A029837.P1050578713049589.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A297113, A297113.P441289280190658386.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A046660, A046660.P3614759855976580945.a, A055396, A055396.P17826085050628259744.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334201

/-! ## A334201.P13797257818666654557

`A056239(n+1)-(A243055(n+1)+A055396(n+1))`
-/

namespace A334201.P13797257818666654557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (n + 1) - (A243055 (n + 1) + A055396 (n + 1))

end

end A334201.P13797257818666654557

namespace A334201

/-- `A056239(n+1)-(A243055(n+1)+A055396(n+1))` -/
def P13797257818666654557.Spec : Prop :=
  ∀ n, P13797257818666654557.a n = A334201 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13797257818666654557.correct : P13797257818666654557.Spec := by
  intro n
  simp only [A334201, Nat.add_sub_cancel, A334201.P13797257818666654557.a, A334201.P4094470148935734367.a, A055396, A055396.P17826085050628259744.a, A056239, A056239.P13287054745083951466.a, A061395, A061395.P8431317036300486107.a, A243055, A243055.P16603287015984232085.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A029837, A029837.P1050578713049589.a, A049084, A049084.P10934933317972537770.a, A087207, A087207.P11502774318173954539.a, A108951, A108951.P1294613322156543690.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334201

/-! ## A334201.P6233562927490729622

`A325135(A003961(n+1))`
-/

namespace A334201.P6233562927490729622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325135 (A003961 (n + 1)).toNat

end

end A334201.P6233562927490729622

namespace A334201

/-- `A325135(A003961(n+1))` -/
def P6233562927490729622.Spec : Prop :=
  ∀ n, P6233562927490729622.a n = A334201 (n + 1)

end A334201

/-! ## A334201.P1477061086693242545

`∑{e}[A331188(n+1), #]`
-/

namespace A334201.P1477061086693242545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331188 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A334201.P1477061086693242545

namespace A334201

/-- `∑{e}[A331188(n+1), #]` -/
def P1477061086693242545.Spec : Prop :=
  ∀ n, (P1477061086693242545.a n : ℤ) = A334201 (n + 1)

end A334201

/-! ## A334201.P16203574685944838671

`A001222(A331188(n+1))`
-/

namespace A334201.P16203574685944838671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A331188 (n + 1)).toNat

end

end A334201.P16203574685944838671

namespace A334201

/-- `A001222(A331188(n+1))` -/
def P16203574685944838671.Spec : Prop :=
  ∀ n, P16203574685944838671.a n = A334201 (n + 1)

end A334201

/-!
# A334202: a(n) = A064097(n) - A323077(n).

The programs for A334202, the canonical program `A334202.P7627444287747604241` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334202 has offset 1).

The definition of A334202 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A334202.P13564027935332655872

`A064097(A006530(n+1))`
-/

namespace A334202.P13564027935332655872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (A006530 (n + 1)).toNat

end

end A334202.P13564027935332655872

namespace A334202

/-- `A064097(A006530(n+1))` -/
def P13564027935332655872.Spec : Prop :=
  ∀ n, P13564027935332655872.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P7627444287747604241

`A064097(n+1)-A323077(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A334202

/-- `A064097(n+1)-A323077(n+1)` -/
def P7627444287747604241.Spec : Prop :=
  ∀ n, P7627444287747604241.a n = A334202 (n + 1)

theorem P7627444287747604241.correct : P7627444287747604241.Spec := by
  intro n
  simp only [A334202, Nat.add_sub_cancel]

end A334202

/-! ## A334202.P9497417698965951799

`A307742(A053585(1+n))`
-/

namespace A334202.P9497417698965951799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307742 (A053585 (1 + n)).toNat

end

end A334202.P9497417698965951799

namespace A334202

/-- `A307742(A053585(1+n))` -/
def P9497417698965951799.Spec : Prop :=
  ∀ n, P9497417698965951799.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P8555054769982014008

`A334203(2*A006530(n+1))`
-/

namespace A334202.P8555054769982014008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334203 (2 * A006530 (n + 1)).toNat

end

end A334202.P8555054769982014008

namespace A334202

/-- `A334203(2*A006530(n+1))` -/
def P8555054769982014008.Spec : Prop :=
  ∀ n, P8555054769982014008.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P3790985592053458121

`A334203(2*(n+1))-A323077(n+1)`
-/

namespace A334202.P3790985592053458121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334203 (2 * (n + 1)) - A323077 (n + 1)

end

end A334202.P3790985592053458121

namespace A334202

/-- `A334203(2*(n+1))-A323077(n+1)` -/
def P3790985592053458121.Spec : Prop :=
  ∀ n, P3790985592053458121.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P9327678756436322197

`A064097(n+1)-A064097(A052126(n+1))`
-/

namespace A334202.P9327678756436322197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (n + 1) - A064097 (A052126 (n + 1)).toNat

end

end A334202.P9327678756436322197

namespace A334202

/-- `A064097(n+1)-A064097(A052126(n+1))` -/
def P9327678756436322197.Spec : Prop :=
  ∀ n, P9327678756436322197.a n = A334202 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9327678756436322197.correct : P9327678756436322197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334202] [A334202.P9327678756436322197.a, A334202.P7627444287747604241.a] [A052126, A052126.P1944428405920482243.a, A064097, A064097.P7596357096388061613.a, A323077, A323077.P1062725111045104431.a, A006530, A006530.P7497384957521200611.a, A060681, A060681.P11747361826650309872.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A032742, A032742.P14489579072839730134.a]

end A334202

/-! ## A334202.P11391556359614990176

`A073933(n+1)-A073933(A052126(n+1))`
-/

namespace A334202.P11391556359614990176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073933 (n + 1) - A073933 (A052126 (n + 1)).toNat

end

end A334202.P11391556359614990176

namespace A334202

/-- `A073933(n+1)-A073933(A052126(n+1))` -/
def P11391556359614990176.Spec : Prop :=
  ∀ n, P11391556359614990176.a n = A334202 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11391556359614990176.correct : P11391556359614990176.Spec := by
  intro n
  simp only [A334202, Nat.add_sub_cancel, A334202.P11391556359614990176.a, A334202.P7627444287747604241.a, A052126, A052126.P1944428405920482243.a, A064097, A064097.P7596357096388061613.a, A073933, A073933.P3226346954737411092.a, A323077, A323077.P1062725111045104431.a, A006530, A006530.P7497384957521200611.a, A060681, A060681.P11747361826650309872.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A032742, A032742.P14489579072839730134.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A334202

/-! ## A334202.P4669307551567111545

`A334203(2*(n+1))-A334203(A052126(2*(n+1)))`
-/

namespace A334202.P4669307551567111545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334203 (2 * (n + 1)) - A334203 (A052126 (2 * (n + 1))).toNat

end

end A334202.P4669307551567111545

namespace A334202

/-- `A334203(2*(n+1))-A334203(A052126(2*(n+1)))` -/
def P4669307551567111545.Spec : Prop :=
  ∀ n, P4669307551567111545.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P7256331748064854308

`A334203(A066048(n+1))`
-/

namespace A334202.P7256331748064854308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334203 (A066048 (n + 1)).toNat

end

end A334202.P7256331748064854308

namespace A334202

/-- `A334203(A066048(n+1))` -/
def P7256331748064854308.Spec : Prop :=
  ∀ n, P7256331748064854308.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P9282715593380443510

`A323077(A083717(n+1))`
-/

namespace A334202.P9282715593380443510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323077 (A083717 (n + 1)).toNat

end

end A334202.P9282715593380443510

namespace A334202

/-- `A323077(A083717(n+1))` -/
def P9282715593380443510.Spec : Prop :=
  ∀ n, P9282715593380443510.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P14296363383183428609

`A323077(A129598(n+1))-A323077(n+1)`
-/

namespace A334202.P14296363383183428609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323077 (A129598 (n + 1)).toNat - A323077 (n + 1)

end

end A334202.P14296363383183428609

namespace A334202

/-- `A323077(A129598(n+1))-A323077(n+1)` -/
def P14296363383183428609.Spec : Prop :=
  ∀ n, P14296363383183428609.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P1486012434357424575

`A323077(A253560(n+1))-A323077(n+1)`
-/

namespace A334202.P1486012434357424575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323077 (A253560 (n + 1)).toNat - A323077 (n + 1)

end

end A334202.P1486012434357424575

namespace A334202

/-- `A323077(A253560(n+1))-A323077(n+1)` -/
def P1486012434357424575.Spec : Prop :=
  ∀ n, P1486012434357424575.a n = A334202 (n + 1)

end A334202

/-! ## A334202.P11099990465648263953

`A064097(A253560(n+1))-A064097(n+1)`
-/

namespace A334202.P11099990465648263953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (A253560 (n + 1)).toNat - A064097 (n + 1)

end

end A334202.P11099990465648263953

namespace A334202

/-- `A064097(A253560(n+1))-A064097(n+1)` -/
def P11099990465648263953.Spec : Prop :=
  ∀ n, P11099990465648263953.a n = A334202 (n + 1)

end A334202

/-!
# A334203: a(n) = A064097(A032742(n)).

The programs for A334203, the canonical program `A334203.P16025289003160081664` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334203 has offset 1).

The definition of A334203 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A334203.P16025289003160081664

`A064097(A032742(n+1))`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A334203

/-- `A064097(A032742(n+1))` -/
def P16025289003160081664.Spec : Prop :=
  ∀ n, P16025289003160081664.a n = A334203 (n + 1)

theorem P16025289003160081664.correct : P16025289003160081664.Spec := by
  intro n
  simp only [A334203, Nat.add_sub_cancel]

end A334203

/-! ## A334203.P11128283594237189805

`A064097((n+1)/A020639(n+1))`
-/

namespace A334203.P11128283594237189805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A020639 (n + 1) : ℚ))).toNat

end

end A334203.P11128283594237189805

namespace A334203

/-- `A064097((n+1)/A020639(n+1))` -/
def P11128283594237189805.Spec : Prop :=
  ∀ n, P11128283594237189805.a n = A334203 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11128283594237189805.correct : P11128283594237189805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334203] [A334203.P11128283594237189805.a, A334203.P16025289003160081664.a] [A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A032742, A032742.P14489579072839730134.a, A064097, A064097.P7596357096388061613.a, A060681, A060681.P11747361826650309872.a]

end A334203

/-! ## A334203.P1166053682781530412

`A064097(n+1)-A064097(A020639(n+1))`
-/

namespace A334203.P1166053682781530412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064097 (n + 1) - A064097 (A020639 (n + 1)).toNat

end

end A334203.P1166053682781530412

namespace A334203

/-- `A064097(n+1)-A064097(A020639(n+1))` -/
def P1166053682781530412.Spec : Prop :=
  ∀ n, P1166053682781530412.a n = A334203 (n + 1)

end A334203

/-! ## A334203.P17792795743674485807

`A073933(n+1)-A073933(A020639(n+1))`
-/

namespace A334203.P17792795743674485807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073933 (n + 1) - A073933 (A020639 (n + 1)).toNat

end

end A334203.P17792795743674485807

namespace A334203

/-- `A073933(n+1)-A073933(A020639(n+1))` -/
def P17792795743674485807.Spec : Prop :=
  ∀ n, P17792795743674485807.a n = A334203 (n + 1)

end A334203

/-! ## A334203.P8793559822858030580

`A323077(A130064(n+1))`
-/

namespace A334203.P8793559822858030580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323077 (A130064 (n + 1)).toNat

end

end A334203.P8793559822858030580

namespace A334203

/-- `A323077(A130064(n+1))` -/
def P8793559822858030580.Spec : Prop :=
  ∀ n, P8793559822858030580.a n = A334203 (n + 1)

end A334203

/-! ## A334203.P18090841518226289838

`A323077(A032742(n+1)²)-A323077(A032742(n+1))`
-/

namespace A334203.P18090841518226289838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323077 (A032742 (n + 1) ^ 2).toNat - A323077 (A032742 (n + 1)).toNat

end

end A334203.P18090841518226289838

namespace A334203

/-- `A323077(A032742(n+1)²)-A323077(A032742(n+1))` -/
def P18090841518226289838.Spec : Prop :=
  ∀ n, P18090841518226289838.a n = A334203 (n + 1)

end A334203

/-!
# A334204: a(n) = A329697(A163511(n)).

The programs for A334204, the canonical program `A334204.P5497004873273688433` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334204 has offset 0).

The definition of A334204 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A163511, A329697, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A334204.P5497004873273688433

`A329697(A163511(n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A334204

/-- `A329697(A163511(n))` -/
def P5497004873273688433.Spec : Prop :=
  ∀ n, P5497004873273688433.a n = A334204 n

theorem P5497004873273688433.correct : P5497004873273688433.Spec := by
  intro n
  simp only [A334204]

end A334204

/-! ## A334204.P2359334340153243819

`A334109(A334860(n))`
-/

namespace A334204.P2359334340153243819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334109 (A334860 n).toNat

end

end A334204.P2359334340153243819

namespace A334204

/-- `A334109(A334860(n))` -/
def P2359334340153243819.Spec : Prop :=
  ∀ n, P2359334340153243819.a n = A334204 n

end A334204

/-! ## A334204.P16913900920251376169

`A334107(A253565(n))`
-/

namespace A334204.P16913900920251376169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334107 (A253565 n).toNat

end

end A334204.P16913900920251376169

namespace A334204

/-- `A334107(A253565(n))` -/
def P16913900920251376169.Spec : Prop :=
  ∀ n, P16913900920251376169.a n = A334204 n

end A334204

/-! ## A334204.P9623268290769001552

`A346700(A253565(A151934(n)+n))`
-/

namespace A334204.P9623268290769001552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346700 (A253565 (A151934 n + (n : ℤ)).toNat).toNat

end

end A334204.P9623268290769001552

namespace A334204

/-- `A346700(A253565(A151934(n)+n))` -/
def P9623268290769001552.Spec : Prop :=
  ∀ n, P9623268290769001552.a n = A334204 n

end A334204

/-! ## A334204.P7258773595064170939

`A342651(A335422(n))`
-/

namespace A334204.P7258773595064170939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342651 (A335422 n).toNat

end

end A334204.P7258773595064170939

namespace A334204

/-- `A342651(A335422(n))` -/
def P7258773595064170939.Spec : Prop :=
  ∀ n, P7258773595064170939.a n = A334204 n

end A334204

/-!
# A334205: Under the isomorphism defined in A329329, of polynomials in GF(2)[x,y] to positive integers, a(n) is the image of the polynomial that results when x+1 is substituted for x in the polynomial with image n.

The programs for A334205, there is no canonical definition to state claims against.
-/

/-! ## A334205.P3312864195024773502

`A226532(n+1)/A324910(A333035(n))`
-/

namespace A334205.P3312864195024773502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226532 (n + 1) : ℚ) / (A324910 (A333035 n).toNat : ℚ)

end

end A334205.P3312864195024773502

/-! ## A334205.P15600305895666059347

`A335049(n+1)/A324910(A333035(n))`
-/

namespace A334205.P15600305895666059347
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335049 (n + 1) : ℚ) / (A324910 (A333035 n).toNat : ℚ)

end

end A334205.P15600305895666059347

/-! ## A334205.P17300868701381735668

`A335049(n+1)%A003664(A013131(n))`
-/

namespace A334205.P17300868701381735668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335049 (n + 1)) (A003664 (A013131 n).toNat)

end

end A334205.P17300868701381735668

/-! ## A334205.P4449879544046596807

`gcd(A002620(A152551(n)), A226532(n+1))`
-/

namespace A334205.P4449879544046596807
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002620 (A152551 n).toNat) (A226532 (n + 1))

end

end A334205.P4449879544046596807

/-!
# A334206: Fully additive with a(p) = 1 + a(A014682(p)) when p is prime and a(n*m) = a(n) + a(m) when m,n > 1.

The programs for A334206, there is no canonical definition to state claims against.
-/

/-! ## A334206.P891427098309935685

`∑{e}[A085629(n+1), A006666(#)]`
-/

namespace A334206.P891427098309935685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085629 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A006666 (Nat.factorization (f1 n).natAbs p)

end

end A334206.P891427098309935685

/-! ## A334206.P13719220659188921584

`A006666(or(A035457(n), A077168(n)))`
-/

namespace A334206.P13719220659188921584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (Int.lor (A035457 n) (A077168 n)).toNat

end

end A334206.P13719220659188921584

/-! ## A334206.P691391796471927634

`A006666(n+1)-A086080(A094542(n))`
-/

namespace A334206.P691391796471927634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (n + 1) - A086080 (A094542 n).toNat

end

end A334206.P691391796471927634

/-! ## A334206.P14117990587632710787

`A006666(n+1)-A070201(A036721(n))`
-/

namespace A334206.P14117990587632710787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006666 (n + 1) - A070201 (A036721 n).toNat

end

end A334206.P14117990587632710787

/-!
# A334207: Number of ways to write 2n as the sum of two nonprime positive integers.

The programs for A334207, the canonical program `A334207.P17843764206800091319` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334207 has offset 1).

The definition of A334207 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334207.P10867940216896116473

`A291563(n+1)-A045917(n+1)`
-/

namespace A334207.P10867940216896116473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291563 (n + 1) - A045917 (n + 1)

end

end A334207.P10867940216896116473

namespace A334207

/-- `A291563(n+1)-A045917(n+1)` -/
def P10867940216896116473.Spec : Prop :=
  ∀ n, P10867940216896116473.a n = A334207 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10867940216896116473.correct : P10867940216896116473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334207] [A334207.P10867940216896116473.a, A334207.P17843764206800091319.a] [A045917, A045917.P11130213963118040287.f1, A045917.P11130213963118040287.a, A062610, A062610.P4050296161301265459.f1, A062610.P4050296161301265459.a, A291563, A291563.P606939447704338141.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A005171, A005171.P15860856746370777121.a, A291564, A291564.P17610753510772550926.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A101264, A101264.P9977125953316836564.a, A224713, A224713.P11253153829761104974.a, A224709, A224709.P13005742537943776842.a]

end A334207

/-! ## A334207.P16110192297497804624

`A227065(n+1)-A291564(n+1)`
-/

namespace A334207.P16110192297497804624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227065 (n + 1) - A291564 (n + 1)

end

end A334207.P16110192297497804624

namespace A334207

/-- `A227065(n+1)-A291564(n+1)` -/
def P16110192297497804624.Spec : Prop :=
  ∀ n, P16110192297497804624.a n = A334207 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16110192297497804624.correct : P16110192297497804624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334207] [A334207.P16110192297497804624.a, A334207.P17843764206800091319.a] [A062610, A062610.P4050296161301265459.f1, A062610.P4050296161301265459.a, A227065, A227065.P1126766439769977197.a, A291564, A291564.P17610753510772550926.a, A005171, A005171.P15860856746370777121.a, A045917, A045917.P11130213963118040287.f1, A045917.P11130213963118040287.a, A101264, A101264.P9977125953316836564.a, A224713, A224713.P11253153829761104974.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A224709, A224709.P13005742537943776842.a]

end A334207

/-! ## A334207.P282069137187140973

`n+1-(A291564(n+1)+A045917(n+1))`
-/

namespace A334207.P282069137187140973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (A291564 (n + 1) + A045917 (n + 1))

end

end A334207.P282069137187140973

namespace A334207

/-- `n+1-(A291564(n+1)+A045917(n+1))` -/
def P282069137187140973.Spec : Prop :=
  ∀ n, P282069137187140973.a n = A334207 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P282069137187140973.correct : P282069137187140973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334207] [A334207.P282069137187140973.a, A334207.P17843764206800091319.a] [A045917, A045917.P11130213963118040287.f1, A045917.P11130213963118040287.a, A062610, A062610.P4050296161301265459.f1, A062610.P4050296161301265459.a, A291564, A291564.P17610753510772550926.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A005171, A005171.P15860856746370777121.a, A101264, A101264.P9977125953316836564.a, A224713, A224713.P11253153829761104974.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A224709, A224709.P13005742537943776842.a]

end A334207

/-! ## A334207.P17843764206800091319

`A062610(2*(1+n))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A334207

/-- `A062610(2*(1+n))` -/
def P17843764206800091319.Spec : Prop :=
  ∀ n, P17843764206800091319.a n = A334207 (n + 1)

theorem P17843764206800091319.correct : P17843764206800091319.Spec := by
  intro n
  simp only [A334207, Nat.add_sub_cancel]

end A334207

/-! ## A334207.P4345113333573933745

`ceil(A076608(2*(n+1))/2)`
-/

namespace A334207.P4345113333573933745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A076608 (2 * (n + 1)) : ℚ) / 2⌉

end

end A334207.P4345113333573933745

namespace A334207

/-- `ceil(A076608(2*(n+1))/2)` -/
def P4345113333573933745.Spec : Prop :=
  ∀ n, P4345113333573933745.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P9637054283802267234

`round(A076608(2*n+2)/2)`
-/

namespace A334207.P9637054283802267234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A076608 (2 * n + 2) : ℚ) / 2)

end

end A334207.P9637054283802267234

namespace A334207

/-- `round(A076608(2*n+2)/2)` -/
def P9637054283802267234.Spec : Prop :=
  ∀ n, P9637054283802267234.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P14974122867223773499

`A110654(A076608(2*(n+1)))`
-/

namespace A334207.P14974122867223773499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A076608 (2 * (n + 1))).toNat

end

end A334207.P14974122867223773499

namespace A334207

/-- `A110654(A076608(2*(n+1)))` -/
def P14974122867223773499.Spec : Prop :=
  ∀ n, P14974122867223773499.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P10421606424921791113

`A004526(A076608(2*(n+1))+1)`
-/

namespace A334207.P10421606424921791113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A076608 (2 * (n + 1)) + 1).toNat

end

end A334207.P10421606424921791113

namespace A334207

/-- `A004526(A076608(2*(n+1))+1)` -/
def P10421606424921791113.Spec : Prop :=
  ∀ n, P10421606424921791113.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P17033051047388406661

`A302479(2*(n+1))+A005171(n+1)`
-/

namespace A334207.P17033051047388406661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302479 (2 * (n + 1)) + A005171 (n + 1)

end

end A334207.P17033051047388406661

namespace A334207

/-- `A302479(2*(n+1))+A005171(n+1)` -/
def P17033051047388406661.Spec : Prop :=
  ∀ n, P17033051047388406661.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P14869700919142424077

`A171691(2*(n+1))+A000007(n)-1`
-/

namespace A334207.P14869700919142424077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171691 (2 * (n + 1)) + (A000007 n - 1)

end

end A334207.P14869700919142424077

namespace A334207

/-- `A171691(2*(n+1))+A000007(n)-1` -/
def P14869700919142424077.Spec : Prop :=
  ∀ n, P14869700919142424077.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P14457328221062997629

`A224708(2*(n+1))+A005171(2*n+1)`
-/

namespace A334207.P14457328221062997629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224708 (2 * (n + 1)) + A005171 (2 * n + 1)

end

end A334207.P14457328221062997629

namespace A334207

/-- `A224708(2*(n+1))+A005171(2*n+1)` -/
def P14457328221062997629.Spec : Prop :=
  ∀ n, P14457328221062997629.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P13219230572152443395

`A171691(2*(n+1))-A005171(2*(n+1))`
-/

namespace A334207.P13219230572152443395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171691 (2 * (n + 1)) - A005171 (2 * (n + 1))

end

end A334207.P13219230572152443395

namespace A334207

/-- `A171691(2*(n+1))-A005171(2*(n+1))` -/
def P13219230572152443395.Spec : Prop :=
  ∀ n, P13219230572152443395.a n = A334207 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13219230572152443395.correct : P13219230572152443395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334207] [A334207.P13219230572152443395.a, A334207.P17843764206800091319.a] [A005171, A005171.P15860856746370777121.a, A062610, A062610.P4050296161301265459.f1, A062610.P4050296161301265459.a, A171691, A171691.P5799748701047417459.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A334207

/-! ## A334207.P4400482605904433480

`A171691(2*(n+1))-A066247(2*(n+1))`
-/

namespace A334207.P4400482605904433480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171691 (2 * (n + 1)) - A066247 (2 * (n + 1))

end

end A334207.P4400482605904433480

namespace A334207

/-- `A171691(2*(n+1))-A066247(2*(n+1))` -/
def P4400482605904433480.Spec : Prop :=
  ∀ n, P4400482605904433480.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P138388727839172135

`A062298(2*n+1)-A295630(2*(n+1))`
-/

namespace A334207.P138388727839172135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (2 * n + 1) - A295630 (2 * (n + 1))

end

end A334207.P138388727839172135

namespace A334207

/-- `A062298(2*n+1)-A295630(2*(n+1))` -/
def P138388727839172135.Spec : Prop :=
  ∀ n, P138388727839172135.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P3341192766867953952

`A295629(2*(n+1))-A062602(2*(n+1))`
-/

namespace A334207.P3341192766867953952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295629 (2 * (n + 1)) - A062602 (2 * (n + 1))

end

end A334207.P3341192766867953952

namespace A334207

/-- `A295629(2*(n+1))-A062602(2*(n+1))` -/
def P3341192766867953952.Spec : Prop :=
  ∀ n, P3341192766867953952.a n = A334207 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3341192766867953952.correct : P3341192766867953952.Spec := by
  intro n
  simp only [A334207, Nat.add_sub_cancel, A334207.P3341192766867953952.a, A334207.P17843764206800091319.a, A062602, A062602.P15976741372333884415.a, A062610, A062610.P4050296161301265459.f1, A062610.P4050296161301265459.a, A295629, A295629.P18345784372025408051.a, A004526, A004526.P10084182425416171735.a, A005171, A005171.P15860856746370777121.a, A061358, A061358.P17459104721166670744.f1, A061358.P17459104721166670744.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334207

/-! ## A334207.P3295864309627650929

`A076608(2*(n+1))-A302479(2*(n+1))`
-/

namespace A334207.P3295864309627650929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076608 (2 * (n + 1)) - A302479 (2 * (n + 1))

end

end A334207.P3295864309627650929

namespace A334207

/-- `A076608(2*(n+1))-A302479(2*(n+1))` -/
def P3295864309627650929.Spec : Prop :=
  ∀ n, P3295864309627650929.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P3048642526233023413

`A062298(2*n+1)+A171691(2*(n+1))-A062298(2*(n+1))`
-/

namespace A334207.P3048642526233023413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062298 (2 * n + 1) + (A171691 (2 * (n + 1)) - A062298 (2 * (n + 1)))

end

end A334207.P3048642526233023413

namespace A334207

/-- `A062298(2*n+1)+A171691(2*(n+1))-A062298(2*(n+1))` -/
def P3048642526233023413.Spec : Prop :=
  ∀ n, P3048642526233023413.a n = A334207 (n + 1)

end A334207

/-! ## A334207.P6758971256849056880

`A171691(2*(n+1))-A000720(2*n+1)/A000720(2*(n+1))`
-/

namespace A334207.P6758971256849056880
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A171691 (2 * (n + 1)) : ℚ) - (A000720 (2 * n + 1) : ℚ) / (A000720 (2 * (n + 1)) : ℚ)

end

end A334207.P6758971256849056880

namespace A334207

/-- `A171691(2*(n+1))-A000720(2*n+1)/A000720(2*(n+1))` -/
def P6758971256849056880.Spec : Prop :=
  ∀ n, P6758971256849056880.a n = (A334207 (n + 1) : ℚ)

end A334207

/-! ## A334207.P8266005062493576577

`A345039(2*(n+1))+A185279(2*(n+1))`
-/

namespace A334207.P8266005062493576577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345039 (2 * (n + 1)) + A185279 (2 * (n + 1))

end

end A334207.P8266005062493576577

namespace A334207

/-- `A345039(2*(n+1))+A185279(2*(n+1))` -/
def P8266005062493576577.Spec : Prop :=
  ∀ n, P8266005062493576577.a n = A334207 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8266005062493576577.correct : P8266005062493576577.Spec := by
  intro n
  simp only [A334207, Nat.add_sub_cancel, A334207.P8266005062493576577.a, A334207.P17843764206800091319.a, A062610, A062610.P4050296161301265459.f1, A062610.P4050296161301265459.a, A185279, A185279.P10790172793352354288.a, A345039, A345039.P8520321823126508405.a, A005171, A005171.P15860856746370777121.a, A008619, A008619.P16053834178911111118.a, A016035, A016035.P2093318257914128569.f1, A016035.P2093318257914128569.f2, A016035.P2093318257914128569.a, A057860, A057860.P15781516878484293447.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A051953, A051953.P11179276897610979764.a, A000010, A000010.P4673923239450215316.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A334207

/-! ## A334207.P2299707756964034495

`A141099(n+1)+A140106(n+1)`
-/

namespace A334207.P2299707756964034495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141099 (n + 1) + A140106 (n + 1)

end

end A334207.P2299707756964034495

namespace A334207

/-- `A141099(n+1)+A140106(n+1)` -/
def P2299707756964034495.Spec : Prop :=
  ∀ n, P2299707756964034495.a n = A334207 (n + 1)

end A334207

/-!
# A334208: Number of partitions of 2n into two composite parts, (r,s), such that r and s have the same number of primes less than or equal to them.

The programs for A334208, the canonical program `A334208.P1305164796013725148` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334208 has offset 1).

The definition of A334208 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334208.P14904305867428222996

`A051699(ceil(acot(n)+n))`
-/

namespace A334208.P14904305867428222996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 ⌈SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌉.toNat

end

end A334208.P14904305867428222996

namespace A334208

/-- `A051699(ceil(acot(n)+n))` -/
def P14904305867428222996.Spec : Prop :=
  ∀ n, P14904305867428222996.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P1305164796013725148

`A051699(1+n)%(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A334208

/-- `A051699(1+n)%(n+1)` -/
def P1305164796013725148.Spec : Prop :=
  ∀ n, P1305164796013725148.a n = A334208 (n + 1)

theorem P1305164796013725148.correct : P1305164796013725148.Spec := by
  intro n
  simp only [A334208, Nat.add_sub_cancel]

end A334208

/-! ## A334208.P16344944715095967273

`∑[Δ[A051699(n)]%or(1, n)]`
-/

namespace A334208.P16344944715095967273
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f2 (n + 1) - f2 n) (Nat.lor 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A334208.P16344944715095967273

namespace A334208

/-- `∑[Δ[A051699(n)]%or(1, n)]` -/
def P16344944715095967273.Spec : Prop :=
  ∀ n, P16344944715095967273.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P6018858842364451929

`A051699(n+1)-A000007(n)`
-/

namespace A334208.P6018858842364451929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A000007 n

end

end A334208.P6018858842364451929

namespace A334208

/-- `A051699(n+1)-A000007(n)` -/
def P6018858842364451929.Spec : Prop :=
  ∀ n, P6018858842364451929.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P18197494740097837754

`A051699(n+1)*A057427(n)`
-/

namespace A334208.P18197494740097837754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) * A057427 n

end

end A334208.P18197494740097837754

namespace A334208

/-- `A051699(n+1)*A057427(n)` -/
def P18197494740097837754.Spec : Prop :=
  ∀ n, P18197494740097837754.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P5058056203239340159

`min(A000720(n+1), A051699(n+1))`
-/

namespace A334208.P5058056203239340159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A000720 (n + 1)) (A051699 (n + 1))

end

end A334208.P5058056203239340159

namespace A334208

/-- `min(A000720(n+1), A051699(n+1))` -/
def P5058056203239340159.Spec : Prop :=
  ∀ n, P5058056203239340159.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P8983792904606782523

`A051699(n+1)-A010051(2*(n+1))`
-/

namespace A334208.P8983792904606782523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A010051 (2 * (n + 1))

end

end A334208.P8983792904606782523

namespace A334208

/-- `A051699(n+1)-A010051(2*(n+1))` -/
def P8983792904606782523.Spec : Prop :=
  ∀ n, P8983792904606782523.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P7405174219313379390

`A051699(n+1)-A087049(A005117(n+1))`
-/

namespace A334208.P7405174219313379390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A087049 (A005117 (n + 1)).toNat

end

end A334208.P7405174219313379390

namespace A334208

/-- `A051699(n+1)-A087049(A005117(n+1))` -/
def P7405174219313379390.Spec : Prop :=
  ∀ n, P7405174219313379390.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P3492601845760928828

`A051699(n+1)+A301295(n+1)-A080732(n+1)`
-/

namespace A334208.P3492601845760928828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) + (A301295 (n + 1) - A080732 (n + 1))

end

end A334208.P3492601845760928828

namespace A334208

/-- `A051699(n+1)+A301295(n+1)-A080732(n+1)` -/
def P3492601845760928828.Spec : Prop :=
  ∀ n, P3492601845760928828.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P2933390118279687706

`A051699(n+1)*A060576(n+1)`
-/

namespace A334208.P2933390118279687706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) * A060576 (n + 1)

end

end A334208.P2933390118279687706

namespace A334208

/-- `A051699(n+1)*A060576(n+1)` -/
def P2933390118279687706.Spec : Prop :=
  ∀ n, P2933390118279687706.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P1348908914603878239

`A051699(n+1)-A127802(2*n)`
-/

namespace A334208.P1348908914603878239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A127802 (2 * n)

end

end A334208.P1348908914603878239

namespace A334208

/-- `A051699(n+1)-A127802(2*n)` -/
def P1348908914603878239.Spec : Prop :=
  ∀ n, P1348908914603878239.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P15541878104069562188

`A051699(n+1)-A051699(A006530(2*n+1))`
-/

namespace A334208.P15541878104069562188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A051699 (A006530 (2 * n + 1)).toNat

end

end A334208.P15541878104069562188

namespace A334208

/-- `A051699(n+1)-A051699(A006530(2*n+1))` -/
def P15541878104069562188.Spec : Prop :=
  ∀ n, P15541878104069562188.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P7199524483406760178

`A051699(n+1)-A010060(A004016(2*n))`
-/

namespace A334208.P7199524483406760178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A010060 (A004016 (2 * n)).toNat

end

end A334208.P7199524483406760178

namespace A334208

/-- `A051699(n+1)-A010060(A004016(2*n))` -/
def P7199524483406760178.Spec : Prop :=
  ∀ n, P7199524483406760178.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P10354390173663403480

`A362831(Δ[n²])`
-/

namespace A334208.P10354390173663403480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362831 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A334208.P10354390173663403480

namespace A334208

/-- `A362831(Δ[n²])` -/
def P10354390173663403480.Spec : Prop :=
  ∀ n, P10354390173663403480.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P12575461434918428273

`A051699(n+1)-A099894(2*n)`
-/

namespace A334208.P12575461434918428273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A099894 (2 * n)

end

end A334208.P12575461434918428273

namespace A334208

/-- `A051699(n+1)-A099894(2*n)` -/
def P12575461434918428273.Spec : Prop :=
  ∀ n, P12575461434918428273.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P18042133140422770235

`A051699(n+1)-A108069(2*n+1)`
-/

namespace A334208.P18042133140422770235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A108069 (2 * n + 1)

end

end A334208.P18042133140422770235

namespace A334208

/-- `A051699(n+1)-A108069(2*n+1)` -/
def P18042133140422770235.Spec : Prop :=
  ∀ n, P18042133140422770235.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P4549339866497822578

`A051699(n+1)-A000035(A051699(2*n+1))`
-/

namespace A334208.P4549339866497822578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A000035 (A051699 (2 * n + 1)).toNat

end

end A334208.P4549339866497822578

namespace A334208

/-- `A051699(n+1)-A000035(A051699(2*n+1))` -/
def P4549339866497822578.Spec : Prop :=
  ∀ n, P4549339866497822578.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P6265978805401163397

`A051699(n+1)-A055672(A169805(2*n+1))`
-/

namespace A334208.P6265978805401163397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A055672 (A169805 (2 * n + 1)).toNat

end

end A334208.P6265978805401163397

namespace A334208

/-- `A051699(n+1)-A055672(A169805(2*n+1))` -/
def P6265978805401163397.Spec : Prop :=
  ∀ n, P6265978805401163397.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P5148482119610509700

`A051699(n+1)-A329678(A348553(2*n+1))`
-/

namespace A334208.P5148482119610509700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) - A329678 (A348553 (2 * n + 1)).toNat

end

end A334208.P5148482119610509700

namespace A334208

/-- `A051699(n+1)-A329678(A348553(2*n+1))` -/
def P5148482119610509700.Spec : Prop :=
  ∀ n, P5148482119610509700.a n = A334208 (n + 1)

end A334208

/-! ## A334208.P3811658140716385032

`A051699(n+1)*A051699(A045718(n+1))`
-/

namespace A334208.P3811658140716385032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 (n + 1) * A051699 (A045718 (n + 1)).toNat

end

end A334208.P3811658140716385032

namespace A334208

/-- `A051699(n+1)*A051699(A045718(n+1))` -/
def P3811658140716385032.Spec : Prop :=
  ∀ n, P3811658140716385032.a n = A334208 (n + 1)

end A334208

/-!
# A334209: Number of solutions to n = i+j, 0 <= i,j <= n for which A010060(i)=A010060(j)=0, i != j.

The programs for A334209, the canonical program `A334209.P18414763235902440922` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334209 has offset 1).

The definition of A334209 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334209.P18414763235902440922

`2*A133009(1+n)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A334209

/-- `2*A133009(1+n)` -/
def P18414763235902440922.Spec : Prop :=
  ∀ n, P18414763235902440922.a n = A334209 (n + 1)

theorem P18414763235902440922.correct : P18414763235902440922.Spec := by
  intro n
  simp only [A334209, Nat.add_sub_cancel]

end A334209

/-! ## A334209.P16347106218503945914

`Δ[2*∑[A133009(n)]]`
-/

namespace A334209.P16347106218503945914
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133009 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A334209.P16347106218503945914

namespace A334209

/-- `Δ[2*∑[A133009(n)]]` -/
def P16347106218503945914.Spec : Prop :=
  ∀ n, P16347106218503945914.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P1557996066408786902

`and(-2, A247303(n+1))`
-/

namespace A334209.P1557996066408786902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A247303 (n + 1))

end

end A334209.P1557996066408786902

namespace A334209

/-- `and(-2, A247303(n+1))` -/
def P1557996066408786902.Spec : Prop :=
  ∀ n, P1557996066408786902.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P2732226640573003181

`or(1, A108804(n+1))-1`
-/

namespace A334209.P2732226640573003181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A108804 (n + 1)) - 1

end

end A334209.P2732226640573003181

namespace A334209

/-- `or(1, A108804(n+1))-1` -/
def P2732226640573003181.Spec : Prop :=
  ∀ n, P2732226640573003181.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P10584356105161617069

`A005843(A133009(n+1))`
-/

namespace A334209.P10584356105161617069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A133009 (n + 1)).toNat

end

end A334209.P10584356105161617069

namespace A334209

/-- `A005843(A133009(n+1))` -/
def P10584356105161617069.Spec : Prop :=
  ∀ n, P10584356105161617069.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P8220679349448788129

`A052928(A108804(n+1))`
-/

namespace A334209.P8220679349448788129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (A108804 (n + 1)).toNat

end

end A334209.P8220679349448788129

namespace A334209

/-- `A052928(A108804(n+1))` -/
def P8220679349448788129.Spec : Prop :=
  ∀ n, P8220679349448788129.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P10647009873004947143

`A108804(n+1)-A254379(n+1)`
-/

namespace A334209.P10647009873004947143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108804 (n + 1) - A254379 (n + 1)

end

end A334209.P10647009873004947143

namespace A334209

/-- `A108804(n+1)-A254379(n+1)` -/
def P10647009873004947143.Spec : Prop :=
  ∀ n, P10647009873004947143.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P8239850586660307090

`A247303(n+1)-A228495(n+2)`
-/

namespace A334209.P8239850586660307090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247303 (n + 1) - A228495 (n + 2)

end

end A334209.P8239850586660307090

namespace A334209

/-- `A247303(n+1)-A228495(n+2)` -/
def P8239850586660307090.Spec : Prop :=
  ∀ n, P8239850586660307090.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P12948702512612245148

`A228495(n+1)+A108804(n+1)-A010060(n+1)`
-/

namespace A334209.P12948702512612245148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228495 (n + 1) + A108804 (n + 1) - A010060 (n + 1)

end

end A334209.P12948702512612245148

namespace A334209

/-- `A228495(n+1)+A108804(n+1)-A010060(n+1)` -/
def P12948702512612245148.Spec : Prop :=
  ∀ n, P12948702512612245148.a n = A334209 (n + 1)

end A334209

/-! ## A334209.P10806321679411544692

`A274576(A106407(n+2)+n+2)`
-/

namespace A334209.P10806321679411544692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274576 (A106407 (n + 2) + (n + 2 : ℤ)).toNat

end

end A334209.P10806321679411544692

namespace A334209

/-- `A274576(A106407(n+2)+n+2)` -/
def P10806321679411544692.Spec : Prop :=
  ∀ n, P10806321679411544692.a n = A334209 (n + 1)

end A334209

/-!
# A334210: a(n) = sigma(prime(n) + 1) - sigma(prime(n)).

The programs for A334210, the canonical program `A334210.P14863771200850807590` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334210 has offset 1).

The definition of A334210 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A000040(n+1)+1)-A000203(A000040(n+1))` (program `A334210.P14863771200850807590`, by `A334210.P14863771200850807590.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A334210.P14190534064000335262

`A008333(n+1)-A008864(n+1)`
-/

namespace A334210.P14190534064000335262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008333 (n + 1) - A008864 (n + 1)

end

end A334210.P14190534064000335262

namespace A334210

/-- `A008333(n+1)-A008864(n+1)` -/
def P14190534064000335262.Spec : Prop :=
  ∀ n, P14190534064000335262.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P14863771200850807590

`A000203(A000040(n+1)+1)-A000203(A000040(n+1))`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A334210

/-- `A000203(A000040(n+1)+1)-A000203(A000040(n+1))` -/
def P14863771200850807590.Spec : Prop :=
  ∀ n, P14863771200850807590.a n = A334210 (n + 1)

theorem P14863771200850807590.correct : P14863771200850807590.Spec := by
  intro n
  simp only [A334210, Nat.add_sub_cancel]

end A334210

/-! ## A334210.P6901847958535874692

`A001065(A008864(n+1))`
-/

namespace A334210.P6901847958535874692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A008864 (n + 1)).toNat

end

end A334210.P6901847958535874692

namespace A334210

/-- `A001065(A008864(n+1))` -/
def P6901847958535874692.Spec : Prop :=
  ∀ n, P6901847958535874692.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P11423551221958163862

`A051027(A000040(n+1))-A000203(A000040(n+1))`
-/

namespace A334210.P11423551221958163862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (A000040 (n + 1)).toNat - A000203 (A000040 (n + 1)).toNat

end

end A334210.P11423551221958163862

namespace A334210

/-- `A051027(A000040(n+1))-A000203(A000040(n+1))` -/
def P11423551221958163862.Spec : Prop :=
  ∀ n, P11423551221958163862.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P13856423040670539382

`A008333(n+1)-(A000040(n+1)+1)`
-/

namespace A334210.P13856423040670539382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008333 (n + 1) - (A000040 (n + 1) + 1)

end

end A334210.P13856423040670539382

namespace A334210

/-- `A008333(n+1)-(A000040(n+1)+1)` -/
def P13856423040670539382.Spec : Prop :=
  ∀ n, P13856423040670539382.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P5010010568757455141

`A008333(n+1)-(A006093(n+1)+2)`
-/

namespace A334210.P5010010568757455141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008333 (n + 1) - (A006093 (n + 1) + 2)

end

end A334210.P5010010568757455141

namespace A334210

/-- `A008333(n+1)-(A006093(n+1)+2)` -/
def P5010010568757455141.Spec : Prop :=
  ∀ n, P5010010568757455141.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P8714050330232884270

`A008333(n+1)-(A040976(n+1)+3)`
-/

namespace A334210.P8714050330232884270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008333 (n + 1) - (A040976 (n + 1) + 3)

end

end A334210.P8714050330232884270

namespace A334210

/-- `A008333(n+1)-(A040976(n+1)+3)` -/
def P8714050330232884270.Spec : Prop :=
  ∀ n, P8714050330232884270.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P10138104607311901701

`∑{d}[A000040(n+1)+1, #-A000010(#)]`
-/

namespace A334210.P10138104607311901701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, ((d : ℤ) - A000010 d)

end

end A334210.P10138104607311901701

namespace A334210

/-- `∑{d}[A000040(n+1)+1, #-A000010(#)]` -/
def P10138104607311901701.Spec : Prop :=
  ∀ n, P10138104607311901701.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P1127363503513498653

`∑{d}[record[A000010(n+1)+2], #-A000010(#)]`
-/

namespace A334210.P1127363503513498653
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, ((d : ℤ) - A000010 d)

end

end A334210.P1127363503513498653

namespace A334210

/-- `∑{d}[record[A000010(n+1)+2], #-A000010(#)]` -/
def P1127363503513498653.Spec : Prop :=
  ∀ n, P1127363503513498653.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P4642636041601026776

`A008333(n+1)-A000203(A000040(n+1))`
-/

namespace A334210.P4642636041601026776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008333 (n + 1) - A000203 (A000040 (n + 1)).toNat

end

end A334210.P4642636041601026776

namespace A334210

/-- `A008333(n+1)-A000203(A000040(n+1))` -/
def P4642636041601026776.Spec : Prop :=
  ∀ n, P4642636041601026776.a n = A334210 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4642636041601026776.correct : P4642636041601026776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334210] [A334210.P4642636041601026776.a, A334210.P14863771200850807590.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008333, A008333.P5442699997753752084.a, A008864, A008864.P9177617808325052279.a]

end A334210

/-! ## A334210.P2800138587638942204

`A000203(A028815(n+1))-A028815(n+1)`
-/

namespace A334210.P2800138587638942204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A028815 (n + 1)).toNat - A028815 (n + 1)

end

end A334210.P2800138587638942204

namespace A334210

/-- `A000203(A028815(n+1))-A028815(n+1)` -/
def P2800138587638942204.Spec : Prop :=
  ∀ n, P2800138587638942204.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P181106525750657252

`A000203(A299763(n+2))-A299763(n+2)`
-/

namespace A334210.P181106525750657252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A299763 (n + 2)).toNat - A299763 (n + 2)

end

end A334210.P181106525750657252

namespace A334210

/-- `A000203(A299763(n+2))-A299763(n+2)` -/
def P181106525750657252.Spec : Prop :=
  ∀ n, P181106525750657252.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P12403431963737479612

`A000203(A000040(n+1)+1)-A008864(n+1)`
-/

namespace A334210.P12403431963737479612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000040 (n + 1) + 1).toNat - A008864 (n + 1)

end

end A334210.P12403431963737479612

namespace A334210

/-- `A000203(A000040(n+1)+1)-A008864(n+1)` -/
def P12403431963737479612.Spec : Prop :=
  ∀ n, P12403431963737479612.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P15223698476351478290

`A346878(A111333(n+1))`
-/

namespace A334210.P15223698476351478290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346878 (A111333 (n + 1)).toNat

end

end A334210.P15223698476351478290

namespace A334210

/-- `A346878(A111333(n+1))` -/
def P15223698476351478290.Spec : Prop :=
  ∀ n, P15223698476351478290.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P599807235950909160

`A053222(record[A051698(n)])`
-/

namespace A334210.P599807235950909160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053222 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A334210.P599807235950909160

namespace A334210

/-- `A053222(record[A051698(n)])` -/
def P599807235950909160.Spec : Prop :=
  ∀ n, P599807235950909160.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P8253378448186406275

`A173455(A028815(n+1))`
-/

namespace A334210.P8253378448186406275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173455 (A028815 (n + 1)).toNat

end

end A334210.P8253378448186406275

namespace A334210

/-- `A173455(A028815(n+1))` -/
def P8253378448186406275.Spec : Prop :=
  ∀ n, P8253378448186406275.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P12512405450149491154

`A340793(A000040(n+1)+1)`
-/

namespace A334210.P12512405450149491154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (A000040 (n + 1) + 1).toNat

end

end A334210.P12512405450149491154

namespace A334210

/-- `A340793(A000040(n+1)+1)` -/
def P12512405450149491154.Spec : Prop :=
  ∀ n, P12512405450149491154.a n = A334210 (n + 1)

end A334210

/-! ## A334210.P1951898435495803187

`A319699(A089241(n+1))`
-/

namespace A334210.P1951898435495803187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319699 (A089241 (n + 1)).toNat

end

end A334210.P1951898435495803187

namespace A334210

/-- `A319699(A089241(n+1))` -/
def P1951898435495803187.Spec : Prop :=
  ∀ n, P1951898435495803187.a n = A334210 (n + 1)

end A334210

/-!
# A334211: a(n) = 1 + a(n-1)*(A007018(n-1) + 1), with a(0) = 1.

The programs for A334211, the canonical program `A334211.P5571320847582038728` is in `Seq.B001.C013`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334211 has offset 0).

The definition of A334211 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+a(n-1)*(A007018(n-1)+1)` (program `A334211.P5571320847582038728`, by `A334211.P5571320847582038728.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A334211.P5571320847582038728

`1+a(n-1)*(A007018(n-1)+1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C013`.
-/

namespace A334211

/-- `1+a(n-1)*(A007018(n-1)+1)` -/
def P5571320847582038728.Spec : Prop :=
  ∀ n, P5571320847582038728.a n = A334211 n

theorem P5571320847582038728.correct : P5571320847582038728.Spec := by
  intro n
  simp only [A334211]

end A334211

/-! ## A334211.P12122766463137218241

`1+A129871(n)*a(n-1)` with `a(0)=1`
-/

namespace A334211.P12122766463137218241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + A129871 n * a (n - 1)

end

end A334211.P12122766463137218241

namespace A334211

/-- `1+A129871(n)*a(n-1)` -/
def P12122766463137218241.Spec : Prop :=
  ∀ n, P12122766463137218241.a n = A334211 n

end A334211

/-! ## A334211.P6202569718930188928

`A000058(n-1)*a(n-1)+1` with `a(0)=1`
-/

namespace A334211.P6202569718930188928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000058 (n - 1) * a (n - 1) + 1

end

end A334211.P6202569718930188928

namespace A334211

/-- `A000058(n-1)*a(n-1)+1` -/
def P6202569718930188928.Spec : Prop :=
  ∀ n, P6202569718930188928.a n = A334211 n

end A334211

/-! ## A334211.P8442434607731701112

`∑[1/A007018(n)]*A007018(n)`
-/

namespace A334211.P8442434607731701112
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A007018 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A007018 n : ℚ)

end

end A334211.P8442434607731701112

namespace A334211

/-- `∑[1/A007018(n)]*A007018(n)` -/
def P8442434607731701112.Spec : Prop :=
  ∀ n, P8442434607731701112.a n = (A334211 n : ℚ)

end A334211

/-!
# A334213: Numbers m such that m^k + 1 is squarefree for all 0 <= k <= m.

The programs for A334213, there is no canonical definition to state claims against.
-/

/-! ## A334213.P11863923807867926159

`record[A117248(∑[A109754(n)])]`
-/

namespace A334213.P11863923807867926159
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109754 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117248 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334213.P11863923807867926159

/-! ## A334213.P15891842978752166786

`eq[A074811(n+1), A400301(n)]`
-/

namespace A334213.P15891842978752166786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074811 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334213.P15891842978752166786

/-! ## A334213.P16033908371602994507

`eq[A105608(n+1), A400301(n)]`
-/

namespace A334213.P16033908371602994507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105608 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334213.P16033908371602994507

/-! ## A334213.P9309300198965378148

`eq[A318576(n+1), A400301(n)]`
-/

namespace A334213.P9309300198965378148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318576 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334213.P9309300198965378148

/-! ## A334213.P10424134992671592583

`lt[n, A334212(A233583(n+1))]`
-/

namespace A334213.P10424134992671592583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334212 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A334213.P10424134992671592583

/-!
# A334214: Odd numbers m such that m^k + 1 is squarefree for all 0 <= k <= (m - 1)/2.

The programs for A334214, there is no canonical definition to state claims against.
-/

/-! ## A334214.P12406948180740217837

`∩[A307345(n+1), A314671(n)]`
-/

namespace A334214.P12406948180740217837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307345 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314671 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334214.P12406948180740217837

/-!
# A334215: T(n, k) is the greatest positive integer m such that m^k divides n; square array T(n, k), n, k > 0 read by antidiagonals downwards.

The programs for A334215, there is no canonical definition to state claims against.
-/

/-! ## A334215.P5748274216090514632

`gcd(A000045(A292712(n)), A131817(n))`
-/

namespace A334215.P5748274216090514632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000045 (A292712 n).toNat) (A131817 n)

end

end A334215.P5748274216090514632

/-! ## A334215.P9268380544138219940

`gcd(A010783(1+n), A051903(A320031(n)))`
-/

namespace A334215.P9268380544138219940
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010783 (1 + n)) (A051903 (A320031 n).toNat)

end

end A334215.P9268380544138219940

/-! ## A334215.P8246639943719268341

`A051340(n)+A025469(A008537(n+1))`
-/

namespace A334215.P8246639943719268341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051340 n + A025469 (A008537 (n + 1)).toNat

end

end A334215.P8246639943719268341

/-! ## A334215.P16676333028495961859

`A051340(A368413(2*n+1))*A051340(n)`
-/

namespace A334215.P16676333028495961859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051340 (A368413 (2 * n + 1)).toNat * A051340 n

end

end A334215.P16676333028495961859

/-! ## A334215.P14597324758661440311

`gcd(A028421(n), A333381(A287847(n)))`
-/

namespace A334215.P14597324758661440311
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A028421 n) (A333381 (A287847 n).toNat)

end

end A334215.P14597324758661440311

/-!
# A334216: a(n) is the number of distinct terms in the n-th row of A334215.

The programs for A334216, there is no canonical definition to state claims against.
-/

/-! ## A334216.P9086742171429789207

`ceil(sqrt(A321271(n+1)))+1`
-/

namespace A334216.P9086742171429789207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A321271 (n + 1) : ℝ)⌉ + 1

end

end A334216.P9086742171429789207

/-! ## A334216.P9071746135012679293

`round(log(A016789(∑{e}[n+1, #²])))`
-/

namespace A334216.P9071746135012679293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A016789 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p ^ 2) : ℝ))

end

end A334216.P9071746135012679293

/-! ## A334216.P7210042569510607845

`A083399(∏{e}[n+1, C(#+4, 4)])`
-/

namespace A334216.P7210042569510607845
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083399 (∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 4) 4)

end

end A334216.P7210042569510607845

/-! ## A334216.P681962334171245548

`A001221(∏{e}[n+1, 4^#-1])+1`
-/

namespace A334216.P681962334171245548
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (∏ p ∈ Nat.primeFactors (f1 n), ((4 ^ Nat.factorization (f1 n) p : ℤ) - 1)).toNat + 1

end

end A334216.P681962334171245548

/-! ## A334216.P5920816756601099798

`1+A001221(∏{e}[n+1, C(#+4, 4)])`
-/

namespace A334216.P5920816756601099798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A001221 (∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 4) 4)

end

end A334216.P5920816756601099798

/-! ## A334216.P5368136966583838227

`A095407(∏{e}[n+1, C(#+4, 4)])+1`
-/

namespace A334216.P5368136966583838227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095407 (∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 4) 4) + 1

end

end A334216.P5368136966583838227

/-! ## A334216.P4914138453377188444

`A235224(∏{p}[∏{e}[n+1, C(2*#, #)], #])`
-/

namespace A334216.P4914138453377188444
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.choose (2 * Nat.factorization (f2 n) p) (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235224 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A334216.P4914138453377188444

/-! ## A334216.P1808631340741395782

`A001222(5*∏{p}[∏{e}[n+1, C(#+4, 4)], #])`
-/

namespace A334216.P1808631340741395782
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.choose (Nat.factorization (f2 n) p + 4) 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (5 * (∏ p ∈ Nat.primeFactors (f1 n), p))

end

end A334216.P1808631340741395782

/-! ## A334216.P766913387819919241

`A001221(A293514(n+1))+1`
-/

namespace A334216.P766913387819919241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A293514 (n + 1)).toNat + 1

end

end A334216.P766913387819919241

/-! ## A334216.P6036566735106301702

`A099812(A111220(n+1))`
-/

namespace A334216.P6036566735106301702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099812 (A111220 (n + 1)).toNat

end

end A334216.P6036566735106301702

/-!
# A334217: Irregular table T(n, k) read by rows, n > 0 and k = 1..A334216(n); n-th row corresponds to distinct terms of n-th row of A334215, in ascending order.

The programs for A334217, there is no canonical definition to state claims against.
-/

/-! ## A334217.P2436470858684412474

`A027750(lt[A000351(n), A048356(n+1)])`
-/

namespace A334217.P2436470858684412474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048356 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A334217.P2436470858684412474

/-! ## A334217.P8969690206969737383

`A027750(∑[A052551(A119624(n+1))])`
-/

namespace A334217.P8969690206969737383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 (A119624 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A334217.P8969690206969737383

/-! ## A334217.P11962696694574217550

`A027750(∑[gcd(3, A096928(2*n+5))])`
-/

namespace A334217.P11962696694574217550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A096928 (2 * n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A334217.P11962696694574217550

/-! ## A334217.P2232898401429119819

`A228812(A167620(n+1))`
-/

namespace A334217.P2232898401429119819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228812 (A167620 (n + 1)).toNat

end

end A334217.P2232898401429119819

/-! ## A334217.P6154411743826060573

`A379374(A306361(n+1))`
-/

namespace A334217.P6154411743826060573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379374 (A306361 (n + 1)).toNat

end

end A334217.P6154411743826060573

/-!
# A334218: Triangle read by rows: T(n,k) is the number of permutations of 1..n arranged in a circle with exactly k descents.

The programs for A334218, the canonical program `A334218.P17970550717868276801` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334218 has offset 0).

The definition of A334218 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2586 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334218.P8687847220241094374

`row(n+1)*A123125(A083920(n))`
-/

namespace A334218.P8687847220241094374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (n + 1) : ℤ) * A123125 (A083920 n).toNat

end

end A334218.P8687847220241094374

namespace A334218

/-- `row(n+1)*A123125(A083920(n))` -/
def P8687847220241094374.Spec : Prop :=
  ∀ n, P8687847220241094374.a n = A334218 n

end A334218

/-! ## A334218.P17970550717868276801

`A123125(A083920(n))*A318274(n)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A334218

/-- `A123125(A083920(n))*A318274(n)` -/
def P17970550717868276801.Spec : Prop :=
  ∀ n, P17970550717868276801.a n = A334218 n

theorem P17970550717868276801.correct : P17970550717868276801.Spec := by
  intro n
  simp only [A334218]

end A334218

/-! ## A334218.P14288967031966167568

`A003056(1+n)*A123125(A083920(n))`
-/

namespace A334218.P14288967031966167568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (1 + n) * A123125 (A083920 n).toNat

end

end A334218.P14288967031966167568

namespace A334218

/-- `A003056(1+n)*A123125(A083920(n))` -/
def P14288967031966167568.Spec : Prop :=
  ∀ n, P14288967031966167568.a n = A334218 n

end A334218

/-! ## A334218.P4562638203239406002

`A003056(n+1)*A123125(n-A003056(n))`
-/

namespace A334218.P4562638203239406002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (n + 1) * A123125 ((n : ℤ) - A003056 n).toNat

end

end A334218.P4562638203239406002

namespace A334218

/-- `A003056(n+1)*A123125(n-A003056(n))` -/
def P4562638203239406002.Spec : Prop :=
  ∀ n, P4562638203239406002.a n = A334218 n

end A334218

/-! ## A334218.P17302539728435506151

`A028310(A003056(n))*A123125(A083920(n))`
-/

namespace A334218.P17302539728435506151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A003056 n).toNat * A123125 (A083920 n).toNat

end

end A334218.P17302539728435506151

namespace A334218

/-- `A028310(A003056(n))*A123125(A083920(n))` -/
def P17302539728435506151.Spec : Prop :=
  ∀ n, P17302539728435506151.a n = A334218 n

end A334218

/-! ## A334218.P8979450694044376299

`A123125(A083920(n))*A259361(A005843(n+1))`
-/

namespace A334218.P8979450694044376299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123125 (A083920 n).toNat * A259361 (A005843 (n + 1)).toNat

end

end A334218.P8979450694044376299

namespace A334218

/-- `A123125(A083920(n))*A259361(A005843(n+1))` -/
def P8979450694044376299.Spec : Prop :=
  ∀ n, P8979450694044376299.a n = A334218 n

end A334218

/-!
# A334219: a(n) is the number of terms beyond the starting value n before a repeated number first appears when following the same rules as Recamán's sequence A005132 but starting at n instead of 0.

The programs for A334219, there is no canonical definition to state claims against.
-/

/-! ## A334219.P5769848005578874566

`A308419(1+n)`
-/

namespace A334219.P5769848005578874566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308419 (1 + n)

end

end A334219.P5769848005578874566

/-! ## A334219.P5044827269576937696

`Δ[A000027(∑[A308419(n)])]`
-/

namespace A334219.P5044827269576937696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308419 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A334219.P5044827269576937696

/-! ## A334219.P7220804771425875494

`Δ[A020725(∑[A308419(n)])]`
-/

namespace A334219.P7220804771425875494
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308419 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A334219.P7220804771425875494

/-! ## A334219.P4562548107434430135

`Δ[A023443(∑[A308419(n)])]`
-/

namespace A334219.P4562548107434430135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308419 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A334219.P4562548107434430135

/-! ## A334219.P16167084127900343785

`Δ[A028310(∑[A308419(n)])]`
-/

namespace A334219.P16167084127900343785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308419 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A334219.P16167084127900343785

/-!
# A334222: a(n) is the X-coordinate of the point at n steps backward from the origin along the space filling curve U defined in A334188; sequence A334223 gives Y-coordinates.

The programs for A334222, the canonical program `A334222.P17127640605505612675` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334222 has offset 0).

The definition of A334222 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8318 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334222.P17127640605505612675

`A334235(n+1-A334235(n+1-a(n-1)))` with `a(0)=0`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A334222

/-- `A334235(n+1-A334235(n+1-a(n-1)))` -/
def P17127640605505612675.Spec : Prop :=
  ∀ n, P17127640605505612675.a n = A334222 n

theorem P17127640605505612675.correct : P17127640605505612675.Spec := by
  intro n
  simp only [A334222]

end A334222

/-!
# A334223: a(n) is the Y-coordinate of the point at n steps backward from the origin along the space filling curve U defined in A334188; sequence A334222 gives X-coordinates.

The programs for A334223, there is no canonical definition to state claims against.
-/

/-! ## A334223.P13262055588451586890

`A334221(A334227(n+36))`
-/

namespace A334223.P13262055588451586890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334221 (A334227 (n + 36)).toNat

end

end A334223.P13262055588451586890

/-!
# A334224: Consider a graph as defined in A306302 formed from a row of n adjacent congruent squares with the diagonals of all possible rectangles; a(n) is the minimum edge length of the squares such that the vertices formed by all intersections have integer x and y coordinates.

The programs for A334224, there is no canonical definition to state claims against.
-/

/-! ## A334224.P2780401432802919603

`lcm((4*n+2)*n, a(n-1))` with `a(0)=2`
-/

namespace A334224.P2780401432802919603
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Nat.lcm ((4 * n + 2) * n) (a (n - 1))

end

end A334224.P2780401432802919603

/-! ## A334224.P16461827987930589509

`lcm(-a(n-1), record[or(1, -n)²-n])` with `a(0)=2`
-/

namespace A334224.P16461827987930589509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-(n : ℤ)) ^ 2 - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Int.lcm (-(a (n - 1) : ℤ)) (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A334224.P16461827987930589509

/-! ## A334224.P10072149172988435720

`A003418(record[or(2, n)])`
-/

namespace A334224.P10072149172988435720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A334224.P10072149172988435720

/-! ## A334224.P11087480381755279691

`A139550(record[or(5, n)])`
-/

namespace A334224.P11087480381755279691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 5 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139550 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A334224.P11087480381755279691

/-! ## A334224.P1133087092764248496

`lcm(2, A076100(n+1))`
-/

namespace A334224.P1133087092764248496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A076100 (n + 1))

end

end A334224.P1133087092764248496

/-!
# A334225: The values n where A334148(n) = n.

The programs for A334225, there is no canonical definition to state claims against.
-/

/-! ## A334225.P1016061615309173677

`eq[n, A334148(n)]`
-/

namespace A334225.P1016061615309173677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334148 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A334225.P1016061615309173677

/-!
# A334226: a(n) is the number of times that the number 3*k+1 from the Collatz trajectory of n is greater than n.

The programs for A334226, there is no canonical definition to state claims against.
-/

/-! ## A334226.P6452951101014982152

`A006667(n+1)-A358753(A000628(n))`
-/

namespace A334226.P6452951101014982152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006667 (n + 1) - A358753 (A000628 n).toNat

end

end A334226.P6452951101014982152

/-! ## A334226.P14555133496150043500

`A078719(n+1)-A194673(A023797(n+1))`
-/

namespace A334226.P14555133496150043500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078719 (n + 1) - A194673 (A023797 (n + 1)).toNat

end

end A334226.P14555133496150043500

/-! ## A334226.P10875785436248557159

`A078719(n+1)-A194673(A194673(n)²²)`
-/

namespace A334226.P10875785436248557159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078719 (n + 1) - A194673 ((A194673 n ^ 2) ^ 2).toNat

end

end A334226.P10875785436248557159

/-! ## A334226.P8596516937187145757

`A006667(n+1)/A332278(A251746(n))`
-/

namespace A334226.P8596516937187145757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006667 (n + 1) : ℚ) / (A332278 (A251746 n).toNat : ℚ)

end

end A334226.P8596516937187145757

/-! ## A334226.P17150434994660005574

`A078719(n+1)-A382857(A014580(n+1))`
-/

namespace A334226.P17150434994660005574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078719 (n + 1) - A382857 (A014580 (n + 1)).toNat

end

end A334226.P17150434994660005574

/-!
# A334227: Length of the shortest prefix of the Thue-Morse sequence (A010060) containing, as subwords, all length-n blocks appearing in A010060.

The programs for A334227, there is no canonical definition to state claims against.
-/

/-! ## A334227.P17886444978860468025

`eq[A227277(n), A228348(n+1)]`
-/

namespace A334227.P17886444978860468025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227277 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228348 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334227.P17886444978860468025

/-! ## A334227.P8962905494547485197

`lt[A227277(n), A345272(2*(n+1))]`
-/

namespace A334227.P8962905494547485197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227277 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345272 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A334227.P8962905494547485197

/-! ## A334227.P14730264147586465801

`lt[A113439(n), A343890(A365398(n+1))]`
-/

namespace A334227.P14730264147586465801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113439 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343890 (A365398 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A334227.P14730264147586465801

/-! ## A334227.P14758979301166093892

`record[A276625(n+1)-A057762(n+1)]`
-/

namespace A334227.P14758979301166093892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276625 (n + 1) - A057762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334227.P14758979301166093892

/-! ## A334227.P3778824081727231498

`lt[A345287(n+1), A345272(2*(n+1))!]`
-/

namespace A334227.P3778824081727231498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345287 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A345272 (2 * (n + 1))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A334227.P3778824081727231498

/-!
# A334228: a(n) is the n-th completed odd-numbered level 2k-1 containing k ON-cells in a triangular wedge in the hexagonal grid of A151723 (i.e., after 2^j >= 2k-1 generations of the automaton in A151723 have been computed).

The programs for A334228, there is no canonical definition to state claims against.
-/

/-! ## A334228.P9311065843106532674

`record[or(2, A322463(n))/gcd(2, n)]`
-/

namespace A334228.P9311065843106532674
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 2 (A322463 n) : ℚ) / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P9311065843106532674

/-! ## A334228.P17077338738207122796

`or(3, A080100(a(n-1))+a(n-1))` with `a(0)=1`
-/

namespace A334228.P17077338738207122796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 3 (A080100 (a (n - 1)).toNat + a (n - 1))

end

end A334228.P17077338738207122796

/-! ## A334228.P2687885570421200556

`record[A006257(or(1, A322463(n)))]`
-/

namespace A334228.P2687885570421200556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (Int.lor 1 (A322463 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P2687885570421200556

/-! ## A334228.P18056803239976605689

`record[A000265(or(2, A322463(n)))]`
-/

namespace A334228.P18056803239976605689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (Int.lor 2 (A322463 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P18056803239976605689

/-! ## A334228.P17012722474227934911

`record[A006257(xor(1, A322463(n)))]`
-/

namespace A334228.P17012722474227934911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (Int.xor 1 (A322463 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P17012722474227934911

/-! ## A334228.P5817132303395036395

`record[A276234(or(2, A322463(n)))]`
-/

namespace A334228.P5817132303395036395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276234 (Int.lor 2 (A322463 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P5817132303395036395

/-! ## A334228.P10792917336653353470

`record[A057979(xor(6, A322463(n)))]`
-/

namespace A334228.P10792917336653353470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 (Int.xor 6 (A322463 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P10792917336653353470

/-! ## A334228.P14262342501313879535

`record[xor(A141310(n), A322463(n))]`
-/

namespace A334228.P14262342501313879535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A141310 n) (A322463 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P14262342501313879535

/-! ## A334228.P1931183320549093521

`record[A006257(A322463(2*n)+1)]`
-/

namespace A334228.P1931183320549093521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006257 (A322463 (2 * n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P1931183320549093521

/-! ## A334228.P11706583967476951082

`record[or(2, A322463(n))/A000034(n+1)]`
-/

namespace A334228.P11706583967476951082
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 2 (A322463 n) : ℚ) / (A000034 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334228.P11706583967476951082

/-!
# A334230: Triangle read by rows: T(n,k) gives the meet of n and k in the graded lattice of the positive integers defined by covering relations "n covers (n - n/p)" for all divisors p of n.

The programs for A334230, there is no canonical definition to state claims against.
-/

/-! ## A334230.P9227387000336759061

`A002260(n+1)-A010051(A252219(n+3))`
-/

namespace A334230.P9227387000336759061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) - A010051 (A252219 (n + 3)).toNat

end

end A334230.P9227387000336759061

/-! ## A334230.P6874720603898146105

`A163584(A227578(n))+A002262(n)`
-/

namespace A334230.P6874720603898146105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163584 (A227578 n).toNat + A002262 n

end

end A334230.P6874720603898146105

/-! ## A334230.P11768084156117406988

`A002260(n+1)-A357638(A347615(n))`
-/

namespace A334230.P11768084156117406988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) - A357638 (A347615 n).toNat

end

end A334230.P11768084156117406988

/-! ## A334230.P629493299910539767

`A134868(n+1)-A353859(A326476(n))`
-/

namespace A334230.P629493299910539767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134868 (n + 1) - A353859 (A326476 n).toNat

end

end A334230.P629493299910539767

/-! ## A334230.P13247399312357028826

`A002260(n+1)-A091225(A113370(n))`
-/

namespace A334230.P13247399312357028826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) - A091225 (A113370 n).toNat

end

end A334230.P13247399312357028826

/-!
# A334231: Triangle read by rows: T(n,k) gives the join of n and k in the graded lattice of the positive integers defined by covering relations "n covers (n - n/p)" for all divisors p of n.

The programs for A334231, there is no canonical definition to state claims against.
-/

/-! ## A334231.P11171499590294808407

`A326180(A309492(n+1))+A003056(n)`
-/

namespace A334231.P11171499590294808407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326180 (A309492 (n + 1)).toNat + A003056 n

end

end A334231.P11171499590294808407

/-! ## A334231.P10654598041204263056

`A115716(A239880(A201637(n)))+A003056(n)`
-/

namespace A334231.P10654598041204263056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115716 (A239880 (A201637 n).toNat).toNat + A003056 n

end

end A334231.P10654598041204263056

/-!
# A334233: a(n) is the X-coordinate of the point at n steps forward from the origin along the H-order curve defined in A334232; sequence A334234 gives Y-coordinates.

The programs for A334233, the canonical program `A334233.P6544359111704176220` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334233 has offset 0).

The definition of A334233 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4097 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334233.P6544359111704176220

`A334576(A292600(A053438(n)))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A334233

/-- `A334576(A292600(A053438(n)))` -/
def P6544359111704176220.Spec : Prop :=
  ∀ n, P6544359111704176220.a n = A334233 n

theorem P6544359111704176220.correct : P6544359111704176220.Spec := by
  intro n
  simp only [A334233]

end A334233

/-!
# A334234: a(n) is the Y-coordinate of the point at n steps forward from the origin along the H-order curve defined in A334232; sequence A334233 gives X-coordinates.

The programs for A334234, there is no canonical definition to state claims against.
-/

/-! ## A334234.P1878956278038214335

`A001221(and(A077446(n+1), A128016(n)))`
-/

namespace A334234.P1878956278038214335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.land (A077446 (n + 1)) (A128016 n)).toNat

end

end A334234.P1878956278038214335

/-!
# A334235: a(n) is the X-coordinate of the point at n steps backward from the origin along the H-order curve defined in A334232; sequence A334236 gives Y-coordinates.

The programs for A334235, the canonical program `A334235.P17269033423127776426` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334235 has offset 0).

The definition of A334235 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4096 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334235.P17269033423127776426

`A334577(2*A292600(n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A334235

/-- `A334577(2*A292600(n))` -/
def P17269033423127776426.Spec : Prop :=
  ∀ n, P17269033423127776426.a n = A334235 n

theorem P17269033423127776426.correct : P17269033423127776426.Spec := by
  intro n
  simp only [A334235]

end A334235

/-!
# A334236: a(n) is the Y-coordinate of the point at n steps backward from the origin along the H-order curve defined in A334232; sequence A334235 gives X-coordinates.

The programs for A334236, the canonical program `A334236.P2131599608989732677` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334236 has offset 0).

The definition of A334236 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8193 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334236.P2131599608989732677

`xor(A010059(n), A334233(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A334236

/-- `xor(A010059(n), A334233(n+1))` -/
def P2131599608989732677.Spec : Prop :=
  ∀ n, P2131599608989732677.a n = A334236 n

theorem P2131599608989732677.correct : P2131599608989732677.Spec := by
  intro n
  simp only [A334236]

end A334236

/-! ## A334236.P12870946057012889577

`A001222(5^∑[round(cos(2-n%6))])`
-/

namespace A334236.P12870946057012889577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (2 - ((n % 6 : ℕ) : ℤ) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((5 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ))).toNat

end

end A334236.P12870946057012889577

namespace A334236

/-- `A001222(5^∑[round(cos(2-n%6))])` -/
def P12870946057012889577.Spec : Prop :=
  ∀ n, P12870946057012889577.a n = A334236 n

end A334236

/-! ## A334236.P4729723764681013752

`floor(∑[2-a(n-3)]/3)%A263392(n+5)` with `a(0)=2, a(1)=3, a(2)=3, a(3)=2`
-/

namespace A334236.P4729723764681013752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 3, 2] fun n f1 =>
  2 - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋ (A263392 (n + 5))

end

end A334236.P4729723764681013752

namespace A334236

/-- `floor(∑[2-a(n-3)]/3)%A263392(n+5)` -/
def P4729723764681013752.Spec : Prop :=
  ∀ n, P4729723764681013752.a n = A334236 n

end A334236

/-! ## A334236.P6637706300625591743

`∑[A103368(A016873(n)²)]`
-/

namespace A334236.P6637706300625591743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103368 (A016873 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A334236.P6637706300625591743

namespace A334236

/-- `∑[A103368(A016873(n)²)]` -/
def P6637706300625591743.Spec : Prop :=
  ∀ n, P6637706300625591743.a n = A334236 n

end A334236

/-! ## A334236.P5230888078623822416

`∑[A166446(A016873(n)²)]`
-/

namespace A334236.P5230888078623822416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166446 (A016873 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A334236.P5230888078623822416

namespace A334236

/-- `∑[A166446(A016873(n)²)]` -/
def P5230888078623822416.Spec : Prop :=
  ∀ n, P5230888078623822416.a n = A334236 n

end A334236

/-!
# A334237: a(n) = 2*Sum_{k=0..n-1} binomial(n,k)^2*binomial(n,k+1)^2.

The programs for A334237, the canonical program `A334237.P14241777489394397705` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334237 has offset 1).

The definition of A334237 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*∑{#}[n, C(n+1, #)²*C(n+1, #+1)²]` (program `A334237.P14241777489394397705`, by `A334237.P14241777489394397705.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A334237.P14241777489394397705

`2*∑{#}[n, C(n+1, #)²*C(n+1, #+1)²]`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A334237

/-- `2*∑{#}[n, C(n+1, #)²*C(n+1, #+1)²]` -/
def P14241777489394397705.Spec : Prop :=
  ∀ n, (P14241777489394397705.a n : ℤ) = A334237 (n + 1)

theorem P14241777489394397705.correct : P14241777489394397705.Spec := by
  intro n
  simp only [A334237, Nat.add_sub_cancel]

end A334237

/-! ## A334237.P1342528501978237636

`2*(n+1)²*A319743(n+1)`
-/

namespace A334237.P1342528501978237636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) ^ 2 : ℤ) * A319743 (n + 1)

end

end A334237.P1342528501978237636

namespace A334237

/-- `2*(n+1)²*A319743(n+1)` -/
def P1342528501978237636.Spec : Prop :=
  ∀ n, P1342528501978237636.a n = A334237 (n + 1)

end A334237

/-!
# A334239: Number of r X s rectangles with composite side lengths such that r + s = 2n, r <= s and r | s.

The programs for A334239, the canonical program `A334239.P2316855968006640335` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334239 has offset 1).

The definition of A334239 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334239.P7706316530300387238

`A033273(abs(1-n)+3+n)-2`
-/

namespace A334239.P7706316530300387238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (|1 - (n : ℤ)| + 3 + (n : ℤ)).toNat - 2

end

end A334239.P7706316530300387238

namespace A334239

/-- `A033273(abs(1-n)+3+n)-2` -/
def P7706316530300387238.Spec : Prop :=
  ∀ n, P7706316530300387238.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P11141465306757462074

`(A033273(2*(n+1))-2)%(n+1)`
-/

namespace A334239.P11141465306757462074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033273 (2 * (n + 1)) - 2) (n + 1 : ℤ)

end

end A334239.P11141465306757462074

namespace A334239

/-- `(A033273(2*(n+1))-2)%(n+1)` -/
def P11141465306757462074.Spec : Prop :=
  ∀ n, P11141465306757462074.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P17354230514974827183

`A289207(A033273(2*(n+1)))`
-/

namespace A334239.P17354230514974827183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A033273 (2 * (n + 1))).toNat

end

end A334239.P17354230514974827183

namespace A334239

/-- `A289207(A033273(2*(n+1)))` -/
def P17354230514974827183.Spec : Prop :=
  ∀ n, P17354230514974827183.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P13733186736308278261

`A111775(n+1)+A055212(n+1)`
-/

namespace A334239.P13733186736308278261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111775 (n + 1) + A055212 (n + 1)

end

end A334239.P13733186736308278261

namespace A334239

/-- `A111775(n+1)+A055212(n+1)` -/
def P13733186736308278261.Spec : Prop :=
  ∀ n, P13733186736308278261.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P2316855968006640335

`A337566(n+1)-A005087(n+1)`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A334239

/-- `A337566(n+1)-A005087(n+1)` -/
def P2316855968006640335.Spec : Prop :=
  ∀ n, P2316855968006640335.a n = A334239 (n + 1)

theorem P2316855968006640335.correct : P2316855968006640335.Spec := by
  intro n
  simp only [A334239, Nat.add_sub_cancel]

end A334239

/-! ## A334239.P7844580827984488525

`A321516(2*(n+1))`
-/

namespace A334239.P7844580827984488525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321516 (2 * (n + 1))

end

end A334239.P7844580827984488525

namespace A334239

/-- `A321516(2*(n+1))` -/
def P7844580827984488525.Spec : Prop :=
  ∀ n, P7844580827984488525.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P14798023361316554907

`floor(log(cosh(A055212(2*(n+1)))))`
-/

namespace A334239.P14798023361316554907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (Real.cosh (A055212 (2 * (n + 1)) : ℝ))⌋

end

end A334239.P14798023361316554907

namespace A334239

/-- `floor(log(cosh(A055212(2*(n+1)))))` -/
def P14798023361316554907.Spec : Prop :=
  ∀ n, P14798023361316554907.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P3554686020776250875

`A055212(2*(abs(1-n)+2))-1`
-/

namespace A334239.P3554686020776250875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055212 (2 * (|1 - (n : ℤ)| + 2)).toNat - 1

end

end A334239.P3554686020776250875

namespace A334239

/-- `A055212(2*(abs(1-n)+2))-1` -/
def P3554686020776250875.Spec : Prop :=
  ∀ n, P3554686020776250875.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P5142687743116363617

`A259361(A055212(2*(n+1))²)`
-/

namespace A334239.P5142687743116363617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A055212 (2 * (n + 1)) ^ 2).toNat

end

end A334239.P5142687743116363617

namespace A334239

/-- `A259361(A055212(2*(n+1))²)` -/
def P5142687743116363617.Spec : Prop :=
  ∀ n, P5142687743116363617.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P7355436326542643317

`A070824(2*(n+1))-A087624(2*(n+1))`
-/

namespace A334239.P7355436326542643317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070824 (2 * (n + 1)) - A087624 (2 * (n + 1))

end

end A334239.P7355436326542643317

namespace A334239

/-- `A070824(2*(n+1))-A087624(2*(n+1))` -/
def P7355436326542643317.Spec : Prop :=
  ∀ n, P7355436326542643317.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P11594812362708806576

`A065855(2*n+1)-A279436(2*(n+1))`
-/

namespace A334239.P11594812362708806576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065855 (2 * n + 1) - A279436 (2 * (n + 1))

end

end A334239.P11594812362708806576

namespace A334239

/-- `A065855(2*n+1)-A279436(2*(n+1))` -/
def P11594812362708806576.Spec : Prop :=
  ∀ n, P11594812362708806576.a n = A334239 (n + 1)

end A334239

/-! ## A334239.P5679762737924168228

`A264440(2*(n+1))-A087802(2*(n+1))`
-/

namespace A334239.P5679762737924168228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264440 (2 * (n + 1)) - A087802 (2 * (n + 1))

end

end A334239.P5679762737924168228

namespace A334239

/-- `A264440(2*(n+1))-A087802(2*(n+1))` -/
def P5679762737924168228.Spec : Prop :=
  ∀ n, P5679762737924168228.a n = A334239 (n + 1)

end A334239

/-!
# A334240: a(n) = exp(-n) * Sum_{k>=0} (k + 1)^n * n^k / k!.

The programs for A334240, there is no canonical definition to state claims against.
-/

/-! ## A334240.P5438949554196392714

`A335975(∑[4*n])`
-/

namespace A334240.P5438949554196392714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335975 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A334240.P5438949554196392714

/-! ## A334240.P5501109863731233696

`record[A335975(∑[A071045(n)])]`
-/

namespace A334240.P5501109863731233696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335975 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334240.P5501109863731233696

/-! ## A334240.P9351670912337107551

`record[A003982(n)*A335975(n)]`
-/

namespace A334240.P9351670912337107551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A335975 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334240.P9351670912337107551

/-! ## A334240.P8663152639704334804

`record[gcd(A008482(n), A335975(n))]`
-/

namespace A334240.P8663152639704334804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008482 n) (A335975 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334240.P8663152639704334804

/-! ## A334240.P15723225547219436974

`record[A335975(gcd(n, A114327(n)))]`
-/

namespace A334240.P15723225547219436974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335975 (Int.gcd (n : ℤ) (A114327 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334240.P15723225547219436974

/-!
# A334241: a(n) = exp(n) * Sum_{k>=0} (k + 1)^n * (-n)^k / k!.

The programs for A334241, there is no canonical definition to state claims against.
-/

/-! ## A334241.P4026039433991820803

`A335977(∑[4*n])`
-/

namespace A334241.P4026039433991820803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335977 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A334241.P4026039433991820803

/-!
# A334242: a(n) = exp(-n) * Sum_{k>=0} (k + n)^n * n^k / k!.

The programs for A334242, there is no canonical definition to state claims against.
-/

/-! ## A334242.P2728064458741221863

`A335536(A139250(n)+A060941(n))`
-/

namespace A334242.P2728064458741221863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335536 (A139250 n + A060941 n).toNat

end

end A334242.P2728064458741221863

/-!
# A334243: a(n) = exp(n) * Sum_{k>=0} (k + n)^n * (-n)^k / k!.

The programs for A334243, there is no canonical definition to state claims against.
-/

/-! ## A334243.P15700552371745168336

`A171490(A171450(n))-A171452(2*n)`
-/

namespace A334243.P15700552371745168336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171490 (A171450 n).toNat - A171452 (2 * n)

end

end A334243.P15700552371745168336

/-!
# A334244: Decimal representation of n-th iteration of the one-dimensional cellular automaton defined by Rule 950, based on the 4-celled von Neumann neighborhood starting with a single black cell.

The programs for A334244, the canonical program `A334244.P15057921296452677443` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334244 has offset 1).

The definition of A334244 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A334244.P15057921296452677443

`ogf((1+15x+17x^2-x^3)/(1-64x^2-x^4+64x^6))`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A334244

/-- `ogf((1+15x+17x^2-x^3)/(1-64x^2-x^4+64x^6))` -/
def P15057921296452677443.Spec : Prop :=
  ∀ n, P15057921296452677443.a n = A334244 (n + 1)

theorem P15057921296452677443.correct : P15057921296452677443.Spec := by
  intro n
  simp only [A334244, Nat.add_sub_cancel]

end A334244

/-!
# A334250: Number of set partitions of [3n] into 3-element subsets {i, i+k, i+2k} with 1<=k<=n.

The programs for A334250, there is no canonical definition to state claims against.
-/

/-! ## A334250.P13758864115383577599

`A051889(A149367(n))`
-/

namespace A334250.P13758864115383577599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051889 (A149367 n).toNat

end

end A334250.P13758864115383577599

/-! ## A334250.P1253680036329775033

`A133431(A093637(n))`
-/

namespace A334250.P1253680036329775033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133431 (A093637 n).toNat

end

end A334250.P1253680036329775033

/-! ## A334250.P9765404688146244787

`A258632(A014272(n+1))`
-/

namespace A334250.P9765404688146244787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258632 (A014272 (n + 1)).toNat

end

end A334250.P9765404688146244787

/-!
# A334251: a(n) is the number of binary (0,1) sequences of length n that have at most two zeros in a window of seven consecutive symbols.

The programs for A334251, there is no canonical definition to state claims against.
-/

/-! ## A334251.P5604582012406164171

`∑[A060715(A211118(n+1))]`
-/

namespace A334251.P5604582012406164171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060715 (A211118 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A334251.P5604582012406164171

/-! ## A334251.P7507582785137042583

`A018345(A146433(n+1))+∑[n]`
-/

namespace A334251.P7507582785137042583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018345 (A146433 (n + 1)).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A334251.P7507582785137042583

/-! ## A334251.P837022645063525378

`A306682(A018224(n))+A000217(n)`
-/

namespace A334251.P837022645063525378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306682 (A018224 n).toNat + A000217 n

end

end A334251.P837022645063525378

/-! ## A334251.P17866217195171490362

`A280501(A400883(n+1)%A144554(n+1)+1)+∑[n]`
-/

namespace A334251.P17866217195171490362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280501 (Int.tmod (A400883 (n + 1)) (A144554 (n + 1)) + 1).toNat + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A334251.P17866217195171490362

/-! ## A334251.P11309534417529580841

`A347959(3^n)+1`
-/

namespace A334251.P11309534417529580841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347959 (3 ^ n) + 1

end

end A334251.P11309534417529580841

/-!
# A334252: Number of closure operators on a set of n elements which satisfy the T_0 separation axiom.

The programs for A334252, there is no canonical definition to state claims against.
-/

/-! ## A334252.P11816698797368147045

`A129487(∑[∏[A001764(n)]])`
-/

namespace A334252.P11816698797368147045
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001764 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129487 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A334252.P11816698797368147045

/-!
# A334253: Number of strict closure operators on a set of n elements which satisfy the T_0 separation axiom.

The programs for A334253, there is no canonical definition to state claims against.
-/

/-! ## A334253.P207901428710119810

`A326943(n)/2`
-/

namespace A334253.P207901428710119810
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326943 n : ℚ) / 2

end

end A334253.P207901428710119810

/-! ## A334253.P17276385576277315404

`A334252(n)-n*a(n-1)` with `a(0)=1`
-/

namespace A334253.P17276385576277315404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A334252 n - (n : ℤ) * a (n - 1)

end

end A334253.P17276385576277315404

/-! ## A334253.P4394135774550789061

`(A326944(n)+A309615(n))/2`
-/

namespace A334253.P4394135774550789061
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A326944 n + A309615 n : ℚ) / 2

end

end A334253.P4394135774550789061

/-! ## A334253.P7786431810538970550

`(A309615(n)+A309615(n+1)/(n+1))/2`
-/

namespace A334253.P7786431810538970550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A309615 n : ℚ) + (A309615 (n + 1) : ℚ) / (n + 1 : ℚ)) / 2

end

end A334253.P7786431810538970550

/-!
# A334254: Number of closure operators on a set of n elements which satisfy the T_1 separation axiom.

The programs for A334254, there is no canonical definition to state claims against.
-/

/-! ## A334254.P17947157719808688719

`A334255(n)+char[1]`
-/

namespace A334254.P17947157719808688719
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334255 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A334254.P17947157719808688719

/-! ## A334254.P4028267342781400715

`lcm(A186027(n), A334255(n))`
-/

namespace A334254.P4028267342781400715
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A186027 n) (A334255 n)

end

end A334254.P4028267342781400715

/-! ## A334254.P14347988912973297928

`runs[A256504(n)]*A334255(n)`
-/

namespace A334254.P14347988912973297928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) * A334255 n

end

end A334254.P14347988912973297928

/-!
# A334255: Number of strict closure operators on a set of n elements which satisfy the T_1 separation axiom.

The programs for A334255, there is no canonical definition to state claims against.
-/

/-! ## A334255.P13628244525307515776

`A398926(n)+A398927(n)`
-/

namespace A334255.P13628244525307515776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398926 n + A398927 n

end

end A334255.P13628244525307515776

/-! ## A334255.P2700259464351986112

`A334254(char[1]+n)`
-/

namespace A334255.P2700259464351986112
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334254 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A334255.P2700259464351986112

/-! ## A334255.P2080548917348894841

`A334254(n)-char[1]`
-/

namespace A334255.P2080548917348894841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334254 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A334255.P2080548917348894841

/-!
# A334257: Triangle read by rows: T(n,k) is the number of ordered pairs of n-permutations with exactly k common double descents, n>=0, 0<=k<=max{0,n-2}.

The programs for A334257, there is no canonical definition to state claims against.
-/

/-! ## A334257.P13218943724738729468

`A135287(C(A318393(2*(n+1)), 3))`
-/

namespace A334257.P13218943724738729468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135287 (Nat.choose (A318393 (2 * (n + 1))).toNat 3)

end

end A334257.P13218943724738729468

/-! ## A334257.P6874721048644786562

`A334412(gcd(A089850(n), A365669(n+1)))`
-/

namespace A334257.P6874721048644786562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334412 (Int.gcd (A089850 n) (A365669 (n + 1)))

end

end A334257.P6874721048644786562

/-!
# A334260: Sum of the largest composite parts in the partitions of 2n into two parts.

The programs for A334260, there is no canonical definition to state claims against.
-/

/-! ## A334260.P1860612073171311542

`abs(2*n+1-A073839(n+1))-1`
-/

namespace A334260.P1860612073171311542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n + 1 : ℤ) - A073839 (n + 1)| - 1

end

end A334260.P1860612073171311542

/-! ## A334260.P4622608610728648247

`A073839(n+1)-A163300(n+1)`
-/

namespace A334260.P4622608610728648247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073839 (n + 1) - A163300 (n + 1)

end

end A334260.P4622608610728648247

/-! ## A334260.P6959245821494273525

`A101203(2*n+1)-round(1/acot(A101203(n)))`
-/

namespace A334260.P6959245821494273525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (2 * n + 1) - SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (A101203 n : ℝ))

end

end A334260.P6959245821494273525

/-! ## A334260.P7605972875769945082

`A101203(2*n+1)-A101203(round(acot(n)+n))`
-/

namespace A334260.P7605972875769945082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (2 * n + 1) - A101203 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A334260.P7605972875769945082

/-! ## A334260.P15069972350812065096

`A101203(A130773(n))-A101203(n)`
-/

namespace A334260.P15069972350812065096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (A130773 n).toNat - A101203 n

end

end A334260.P15069972350812065096

/-! ## A334260.P10318027457686441737

`record[A101203(A006257(n))]-A101203(n)`
-/

namespace A334260.P10318027457686441737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (A006257 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A101203 n

end

end A334260.P10318027457686441737

/-! ## A334260.P1189558321555070964

`record[A101203(A026741(n))]-A101203(n)`
-/

namespace A334260.P1189558321555070964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (A026741 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A101203 n

end

end A334260.P1189558321555070964

/-! ## A334260.P424746460566394705

`record[A101203(A063195(n+1))]-A101203(n)`
-/

namespace A334260.P424746460566394705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (A063195 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A101203 n

end

end A334260.P424746460566394705

/-! ## A334260.P2868908622533944105

`A101203(2*n+1)-A101203(A028310(n))`
-/

namespace A334260.P2868908622533944105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (2 * n + 1) - A101203 (A028310 n).toNat

end

end A334260.P2868908622533944105

/-! ## A334260.P3353044982206669464

`A101203(2*n+1)-A101203(A065033(2*n))`
-/

namespace A334260.P3353044982206669464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101203 (2 * n + 1) - A101203 (A065033 (2 * n)).toNat

end

end A334260.P3353044982206669464

/-!
# A334261: Numbers m that are solutions of the arithmetic differential equation 2m" - m' - 4 = 0.

The programs for A334261, the canonical program `A334261.P11026798151985792055` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334261 has offset 1).

The definition of A334261 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2374 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A334261.P414239797027192195

`filter[A305810(n+1), A368701(#)]`
-/

namespace A334261.P414239797027192195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P414239797027192195

namespace A334261

/-- `filter[A305810(n+1), A368701(#)]` -/
def P414239797027192195.Spec : Prop :=
  ∀ n, P414239797027192195.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P16615745994963485523

`filter[A305894(n+1), A368701(#)]`
-/

namespace A334261.P16615745994963485523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305894 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P16615745994963485523

namespace A334261

/-- `filter[A305894(n+1), A368701(#)]` -/
def P16615745994963485523.Spec : Prop :=
  ∀ n, P16615745994963485523.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P1584542930937568819

`filter[A305904(n+1), A368701(#)]`
-/

namespace A334261.P1584542930937568819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305904 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P1584542930937568819

namespace A334261

/-- `filter[A305904(n+1), A368701(#)]` -/
def P1584542930937568819.Spec : Prop :=
  ∀ n, P1584542930937568819.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P17729469459065696071

`filter[A305903(n+1), A368701(#)]`
-/

namespace A334261.P17729469459065696071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P17729469459065696071

namespace A334261

/-- `filter[A305903(n+1), A368701(#)]` -/
def P17729469459065696071.Spec : Prop :=
  ∀ n, P17729469459065696071.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P11026798151985792055

`filter[A305800(n+1), A368701(#)]`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A334261

/-- `filter[A305800(n+1), A368701(#)]` -/
def P11026798151985792055.Spec : Prop :=
  ∀ n, P11026798151985792055.a n = A334261 (n + 1)

theorem P11026798151985792055.correct : P11026798151985792055.Spec := by
  intro n
  simp only [A334261, Nat.add_sub_cancel]

end A334261

/-! ## A334261.P16877547198564907966

`filter[A305801(n+1), A368701(#)]`
-/

namespace A334261.P16877547198564907966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305801 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P16877547198564907966

namespace A334261

/-- `filter[A305801(n+1), A368701(#)]` -/
def P16877547198564907966.Spec : Prop :=
  ∀ n, P16877547198564907966.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P5162622629178540401

`filter[A305900(n+1), A368701(#)]`
-/

namespace A334261.P5162622629178540401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P5162622629178540401

namespace A334261

/-- `filter[A305900(n+1), A368701(#)]` -/
def P5162622629178540401.Spec : Prop :=
  ∀ n, P5162622629178540401.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P4582024507779865356

`filter[A319704(n+1), A368701(#)]`
-/

namespace A334261.P4582024507779865356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319704 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P4582024507779865356

namespace A334261

/-- `filter[A319704(n+1), A368701(#)]` -/
def P4582024507779865356.Spec : Prop :=
  ∀ n, P4582024507779865356.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P6625528496524127214

`filter[A319707(n+1), A368701(#)]`
-/

namespace A334261.P6625528496524127214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P6625528496524127214

namespace A334261

/-- `filter[A319707(n+1), A368701(#)]` -/
def P6625528496524127214.Spec : Prop :=
  ∀ n, P6625528496524127214.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P16435100929949799707

`filter[A305890(n+1), A368701(#)]`
-/

namespace A334261.P16435100929949799707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305890 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P16435100929949799707

namespace A334261

/-- `filter[A305890(n+1), A368701(#)]` -/
def P16435100929949799707.Spec : Prop :=
  ∀ n, P16435100929949799707.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P15995094118473368531

`filter[A305975(n+1), A368701(#)]`
-/

namespace A334261.P15995094118473368531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P15995094118473368531

namespace A334261

/-- `filter[A305975(n+1), A368701(#)]` -/
def P15995094118473368531.Spec : Prop :=
  ∀ n, P15995094118473368531.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P8929592297799907538

`filter[A305979(n+1), A368701(#)]`
-/

namespace A334261.P8929592297799907538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305979 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P8929592297799907538

namespace A334261

/-- `filter[A305979(n+1), A368701(#)]` -/
def P8929592297799907538.Spec : Prop :=
  ∀ n, P8929592297799907538.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P8003013877943824886

`filter[A305976(n+1), A368701(#)]`
-/

namespace A334261.P8003013877943824886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P8003013877943824886

namespace A334261

/-- `filter[A305976(n+1), A368701(#)]` -/
def P8003013877943824886.Spec : Prop :=
  ∀ n, P8003013877943824886.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P17621015473539438544

`filter[A379051(n+1), A368701(#)]`
-/

namespace A334261.P17621015473539438544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379051 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P17621015473539438544

namespace A334261

/-- `filter[A379051(n+1), A368701(#)]` -/
def P17621015473539438544.Spec : Prop :=
  ∀ n, P17621015473539438544.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P4584090479105316808

`filter[A379053(n+1), A368701(#)]`
-/

namespace A334261.P4584090479105316808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P4584090479105316808

namespace A334261

/-- `filter[A379053(n+1), A368701(#)]` -/
def P4584090479105316808.Spec : Prop :=
  ∀ n, P4584090479105316808.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P8576677240442051586

`filter[A325810(n+1), A368701(#)]`
-/

namespace A334261.P8576677240442051586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P8576677240442051586

namespace A334261

/-- `filter[A325810(n+1), A368701(#)]` -/
def P8576677240442051586.Spec : Prop :=
  ∀ n, P8576677240442051586.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P1201806030700767048

`filter[A332900(n+1), A368701(#)]`
-/

namespace A334261.P1201806030700767048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332900 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P1201806030700767048

namespace A334261

/-- `filter[A332900(n+1), A368701(#)]` -/
def P1201806030700767048.Spec : Prop :=
  ∀ n, P1201806030700767048.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P9911726784537392758

`filter[A344180(n), A368701(#)]`
-/

namespace A334261.P9911726784537392758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P9911726784537392758

namespace A334261

/-- `filter[A344180(n), A368701(#)]` -/
def P9911726784537392758.Spec : Prop :=
  ∀ n, P9911726784537392758.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P1996501023512137709

`filter[A293892(n+1), A368701(#)]`
-/

namespace A334261.P1996501023512137709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293892 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P1996501023512137709

namespace A334261

/-- `filter[A293892(n+1), A368701(#)]` -/
def P1996501023512137709.Spec : Prop :=
  ∀ n, P1996501023512137709.a n = A334261 (n + 1)

end A334261

/-! ## A334261.P182518680052950931

`filter[A332805(n+1), A368701(#)]`
-/

namespace A334261.P182518680052950931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332805 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368701 (f1 j).toNat = 1) n)

end

end A334261.P182518680052950931

namespace A334261

/-- `filter[A332805(n+1), A368701(#)]` -/
def P182518680052950931.Spec : Prop :=
  ∀ n, P182518680052950931.a n = A334261 (n + 1)

end A334261

/-!
# A334263: E.g.f. A(x) satisfies: A(x) = x - Sum_{k>=2} prime(k-1) * A(x)^k / k!.

The programs for A334263, there is no canonical definition to state claims against.
-/

/-! ## A334263.P7549203488587354316

`A334315(n+1)+A162781(A007299(n))`
-/

namespace A334263.P7549203488587354316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334315 (n + 1) + A162781 (A007299 n).toNat

end

end A334263.P7549203488587354316

/-! ## A334263.P9884488150365520365

`A334315(n+1)+A025466(A359984(n))`
-/

namespace A334263.P9884488150365520365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334315 (n + 1) + A025466 (A359984 n).toNat

end

end A334263.P9884488150365520365

/-! ## A334263.P4200838310011974091

`A334315(n+1)+A202034(A276175(n))`
-/

namespace A334263.P4200838310011974091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334315 (n + 1) + A202034 (A276175 n).toNat

end

end A334263.P4200838310011974091

/-!
# A334265: Numbers k such that the k-th composition in standard order is a reversed Lyndon word.

The programs for A334265, there is no canonical definition to state claims against.
-/

/-! ## A334265.P18121409671101717258

`lt[A211100(A059894(2*n+1)), 3]`
-/

namespace A334265.P18121409671101717258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (A059894 (2 * n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A334265.P18121409671101717258

/-! ## A334265.P6258404991029818674

`record[round(n/A211100(A059894(1+n)))]`
-/

namespace A334265.P6258404991029818674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (A211100 (A059894 (1 + n)).toNat : ℚ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334265.P6258404991029818674

/-! ## A334265.P978336359814287321

`lt[dr(A211100(A059894(n+1+n))-1), 2]`
-/

namespace A334265.P978336359814287321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A211100 (A059894 (n + 1 + n)).toNat - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A334265.P978336359814287321

/-! ## A334265.P4723917109414733613

`ceil(3*A329357(n+1)/6)-1`
-/

namespace A334265.P4723917109414733613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 * A329357 (n + 1) : ℚ) / 6⌉ - 1

end

end A334265.P4723917109414733613

/-! ## A334265.P5799041517839086824

`A004524(A329357(n+1))`
-/

namespace A334265.P5799041517839086824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A329357 (n + 1)).toNat

end

end A334265.P5799041517839086824

/-! ## A334265.P14269985298019360243

`A004526(A329357(n+1)-1)`
-/

namespace A334265.P14269985298019360243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A329357 (n + 1) - 1).toNat

end

end A334265.P14269985298019360243

/-! ## A334265.P1296777789800427920

`A025480(A329357(n+1)-1)`
-/

namespace A334265.P1296777789800427920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A329357 (n + 1) - 1).toNat

end

end A334265.P1296777789800427920

/-! ## A334265.P15967031927979398133

`A001057(A329357(n+1)-2)`
-/

namespace A334265.P15967031927979398133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 (A329357 (n + 1) - 2).toNat

end

end A334265.P15967031927979398133

/-! ## A334265.P4284554299075949734

`A057428(n)*A168050(A329357(n+1))`
-/

namespace A334265.P4284554299075949734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A168050 (A329357 (n + 1)).toNat

end

end A334265.P4284554299075949734

/-!
# A334266: Numbers k such that the k-th composition in standard order is both a reversed Lyndon word and a co-Lyndon word.

The programs for A334266, there is no canonical definition to state claims against.
-/

/-! ## A334266.P2157825589613214382

`∩[A334265(1+n), A326774(n)]`
-/

namespace A334266.P2157825589613214382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334265 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326774 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334266.P2157825589613214382

/-! ## A334266.P1331541632895149824

`∩[A334273(1+n), A326774(n)]`
-/

namespace A334266.P1331541632895149824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334273 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326774 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334266.P1331541632895149824

/-! ## A334266.P9716981760039907678

`∩[A328594(n+1), A334273(n+1)]`
-/

namespace A334266.P9716981760039907678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328594 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334266.P9716981760039907678

/-! ## A334266.P6227265031070548616

`∩[A334265(1+n), A334273(n+1)]`
-/

namespace A334266.P6227265031070548616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334265 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334266.P6227265031070548616

/-! ## A334266.P17843916533118969462

`∩[lt[A211097(4*n+1)-1, 2], A334273(n+1)]`
-/

namespace A334266.P17843916533118969462
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211097 (4 * n + 1) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334273 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A334266.P17843916533118969462

/-! ## A334266.P14116949598728942015

`∩[A334273(n+1), A004526(A339608(n+1))]`
-/

namespace A334266.P14116949598728942015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334273 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A339608 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334266.P14116949598728942015

/-!
# A334267: Numbers k such that the k-th composition in standard order is both a Lyndon word and a reversed co-Lyndon word.

The programs for A334267, there is no canonical definition to state claims against.
-/

/-! ## A334267.P16211391299447013202

`record[A342242(A334274(n+1))]`
-/

namespace A334267.P16211391299447013202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342242 (A334274 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334267.P16211391299447013202

/-! ## A334267.P3752292094892563009

`∩[A091065(n+1), A334274(n+1)]`
-/

namespace A334267.P3752292094892563009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091065 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334274 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334267.P3752292094892563009

/-! ## A334267.P16475351981960841159

`∩[A275692(n+1), A334274(n+1)]`
-/

namespace A334267.P16475351981960841159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275692 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334274 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334267.P16475351981960841159

/-! ## A334267.P16914119183688865115

`∩[A328594(n+1), A334274(n+1)]`
-/

namespace A334267.P16914119183688865115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328594 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334274 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334267.P16914119183688865115

/-! ## A334267.P771520195891100622

`∩[A053645(A329401(n+1)), A334274(n+1)]`
-/

namespace A334267.P771520195891100622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A329401 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334274 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A334267.P771520195891100622

/-!
# A334269: Number of compositions of n that are both a reversed Lyndon word and a co-Lyndon word.

The programs for A334269, there is no canonical definition to state claims against.
-/

/-! ## A334269.P9064010199389642067

`A059966(n+1)-A329324(n+1)`
-/

namespace A334269.P9064010199389642067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059966 (n + 1) - A329324 (n + 1)

end

end A334269.P9064010199389642067

/-! ## A334269.P11771012128761375998

`A001037(ceil(sqrt(∑[2*n])))-A329324(n+1)`
-/

namespace A334269.P11771012128761375998
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 ⌈Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉.toNat - A329324 (n + 1)

end

end A334269.P11771012128761375998

/-! ## A334269.P17892857399676972572

`A038199(n+1)/(n+1)-A329324(n+1)`
-/

namespace A334269.P17892857399676972572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038199 (n + 1) : ℚ) / (n + 1 : ℚ) - (A329324 (n + 1) : ℚ)

end

end A334269.P17892857399676972572

/-! ## A334269.P5968597881973148776

`and(A060477(n+1), A260196(n))-A329324(n+1)`
-/

namespace A334269.P5968597881973148776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060477 (n + 1)) (A260196 n) - A329324 (n + 1)

end

end A334269.P5968597881973148776

/-! ## A334269.P15331933190727747763

`A001037(n+1)-A036987(2*n)-A329324(n+1)`
-/

namespace A334269.P15331933190727747763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001037 (n + 1) - A036987 (2 * n) - A329324 (n + 1)

end

end A334269.P15331933190727747763

/-!
# A334270: Number of sequences of length n that cover an initial interval of positive integers and are both a reversed Lyndon word and a co-Lyndon word.

The programs for A334270, there is no canonical definition to state claims against.
-/

/-! ## A334270.P11361218735475990945

`A305829(n!+1-n)`
-/

namespace A334270.P11361218735475990945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305829 ((Nat.factorial n : ℤ) + (1 - (n : ℤ))).toNat

end

end A334270.P11361218735475990945

/-! ## A334270.P7038242954539645687

`1+A331156(n)-a(n-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A334270.P7038242954539645687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  1 + A331156 n - a (n - 2)

end

end A334270.P7038242954539645687

/-! ## A334270.P16818827844196533115

`A110266(A324618(n))`
-/

namespace A334270.P16818827844196533115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110266 (A324618 n).toNat

end

end A334270.P16818827844196533115

/-!
# A334271: Number of compositions of n that are both a reversed necklace and a co-necklace.

The programs for A334271, there is no canonical definition to state claims against.
-/

/-! ## A334271.P7556675122045216989

`∑{d}[round(sqrt(n²+1)), A334269(#)]`
-/

namespace A334271.P7556675122045216989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A334269 d

end

end A334271.P7556675122045216989

/-! ## A334271.P16542810897904780878

`A122079(A374634(n))`
-/

namespace A334271.P16542810897904780878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122079 (A374634 n).toNat

end

end A334271.P16542810897904780878

/-! ## A334271.P14250629740909554242

`A000194(A100098(n)+n)`
-/

namespace A334271.P14250629740909554242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A100098 n + (n : ℤ)).toNat

end

end A334271.P14250629740909554242

/-! ## A334271.P18240137098137843684

`A319769(n)+A308933(n)`
-/

namespace A334271.P18240137098137843684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319769 n + A308933 n

end

end A334271.P18240137098137843684

/-!
# A334272: Number of sequences of length n that cover an initial interval of positive integers and are both a reversed necklace and a co-necklace.

The programs for A334272, there is no canonical definition to state claims against.
-/

/-! ## A334272.P15456024593488037234

`∑{d}[round(sqrt(n²+1)), A334270(#)]`
-/

namespace A334272.P15456024593488037234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A334270 d

end

end A334272.P15456024593488037234

/-! ## A334272.P9973207340841440402

`A008619(A307443(n))+A002620(n)`
-/

namespace A334272.P9973207340841440402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A307443 n).toNat + A002620 n

end

end A334272.P9973207340841440402

/-! ## A334272.P15900241762622922536

`A033638(n)+A004526(A307443(n))`
-/

namespace A334272.P15900241762622922536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033638 n + A004526 (A307443 n).toNat

end

end A334272.P15900241762622922536

/-!
# A334273: Numbers k such that the k-th composition in standard order is both a reversed necklace and a co-necklace.

The programs for A334273, there is no canonical definition to state claims against.
-/

/-! ## A334273.P13018483141084956038

`∪[A137706(1+n), A334266(n+1)]`
-/

namespace A334273.P13018483141084956038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137706 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334266 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A334273.P13018483141084956038

/-! ## A334273.P3818459325212565409

`∪[A334266(n+1), A357006(n+1)]`
-/

namespace A334273.P3818459325212565409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334266 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357006 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A334273.P3818459325212565409

/-! ## A334273.P3551502180916174801

`lt[A333382(n), A124766(n)!]`
-/

namespace A334273.P3551502180916174801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333382 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A124766 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A334273.P3551502180916174801

/-! ## A334273.P14485153511885691509

`lt[A374741(n), A374630(n)+1]`
-/

namespace A334273.P14485153511885691509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374630 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A334273.P14485153511885691509

/-! ## A334273.P6139186552387508997

`lt[A374758(n), A374684(n)+1]`
-/

namespace A334273.P6139186552387508997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374758 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374684 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A334273.P6139186552387508997

/-!
# A334274: Numbers k such that the k-th composition in standard order is both a necklace and a reversed co-necklace.

The programs for A334274, there is no canonical definition to state claims against.
-/

/-! ## A334274.P15274868400117607485

`eq[A089867(n), A233569(n)]`
-/

namespace A334274.P15274868400117607485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233569 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334274.P15274868400117607485

/-! ## A334274.P12078102578264833534

`eq[A089867(n), A375126(n)]`
-/

namespace A334274.P12078102578264833534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334274.P12078102578264833534

/-! ## A334274.P2874130143403032123

`eq[n, A375126(A089868(n))]`
-/

namespace A334274.P2874130143403032123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375126 (A089868 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A334274.P2874130143403032123

/-! ## A334274.P12457205887804856351

`eq[A233569(n), A272554(n+1)]`
-/

namespace A334274.P12457205887804856351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233569 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272554 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334274.P12457205887804856351

/-! ## A334274.P8663523187397576049

`eq[A272554(n+1), A375126(n)]`
-/

namespace A334274.P8663523187397576049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272554 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375126 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A334274.P8663523187397576049

/-!
# A334276: a(n) = prime(A003593(n)).

The programs for A334276, there is no canonical definition to state claims against.
-/

/-! ## A334276.P6406029781091724985

`A000040(A003593(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A334276.P6406029781091724985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A003593 (n + 1)).toNat

end

end A334276.P6406029781091724985

/-! ## A334276.P15128897631507294762

`A008578(1+A003593(n+1))`
-/

namespace A334276.P15128897631507294762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A003593 (n + 1)).toNat

end

end A334276.P15128897631507294762

/-! ## A334276.P8960022091893639094

`A182986(A003593(n+1)+1)`
-/

namespace A334276.P8960022091893639094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A003593 (n + 1) + 1).toNat

end

end A334276.P8960022091893639094

/-! ## A334276.P1956905400007053709

`A158611(2+A003593(n+1))`
-/

namespace A334276.P1956905400007053709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (2 + A003593 (n + 1)).toNat

end

end A334276.P1956905400007053709

/-! ## A334276.P1598978613226387046

`A335402(A003593(n+1)+2)`
-/

namespace A334276.P1598978613226387046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (A003593 (n + 1) + 2).toNat

end

end A334276.P1598978613226387046

/-!
# A334277: Perimeters of almost-equilateral Heronian triangles.

The programs for A334277, the canonical program `A334277.P13867393558867401011` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334277 has offset 1).

The definition of A334277 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A334277.P12573736983470215472

`ogf((12-6x)/(1-4x+x^2))`
-/

namespace A334277.P12573736983470215472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -6] [1, -4, 1] n

end

end A334277.P12573736983470215472

namespace A334277

/-- `ogf((12-6x)/(1-4x+x^2))` -/
def P12573736983470215472.Spec : Prop :=
  ∀ n, P12573736983470215472.a n = A334277 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12573736983470215472.correct : P12573736983470215472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A334277, Nat.add_sub_cancel, A334277.P12573736983470215472.a, A334277.P13867393558867401011.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A334277

/-! ## A334277.P6147548074686226284

`3*A003500(n+1)`
-/

namespace A334277.P6147548074686226284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A003500 (n + 1)

end

end A334277.P6147548074686226284

namespace A334277

/-- `3*A003500(n+1)` -/
def P6147548074686226284.Spec : Prop :=
  ∀ n, P6147548074686226284.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6147548074686226284.correct : P6147548074686226284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P6147548074686226284.a, A334277.P13867393558867401011.a] [A003500, A003500.P8204487719202750174.a]

end A334277

/-! ## A334277.P7940482324206855118

`6*A001075(n+1)`
-/

namespace A334277.P7940482324206855118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A001075 (n + 1)

end

end A334277.P7940482324206855118

namespace A334277

/-- `6*A001075(n+1)` -/
def P7940482324206855118.Spec : Prop :=
  ∀ n, P7940482324206855118.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7940482324206855118.correct : P7940482324206855118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P7940482324206855118.a, A334277.P13867393558867401011.a] [A001075, A001075.P11337327749206570882.a]

end A334277

/-! ## A334277.P13867393558867401011

`4*a(n-1)-a(n-2)` with `a(0)=12, a(1)=42`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A334277

/-- `4*a(n-1)-a(n-2)` -/
def P13867393558867401011.Spec : Prop :=
  ∀ n, P13867393558867401011.a n = A334277 (n + 1)

theorem P13867393558867401011.correct : P13867393558867401011.Spec := by
  intro n
  simp only [A334277, Nat.add_sub_cancel]

end A334277

/-! ## A334277.P2047856025489823076

`3*((2-sqrt(3))^(1+n)+(2+sqrt(3))^(1+n))`
-/

namespace A334277.P2047856025489823076
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  3 * ((2 - Real.sqrt (3 : ℝ)) ^ (1 + n) + (2 + Real.sqrt (3 : ℝ)) ^ (1 + n))

end

end A334277.P2047856025489823076

namespace A334277

/-- `3*((2-sqrt(3))^(1+n)+(2+sqrt(3))^(1+n))` -/
def P2047856025489823076.Spec : Prop :=
  ∀ n, P2047856025489823076.a n = (A334277 (n + 1) : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2047856025489823076.correct : P2047856025489823076.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A334277, Nat.add_sub_cancel, A334277.P2047856025489823076.a, A334277.P13867393558867401011.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A334277, Nat.add_sub_cancel, A334277.P2047856025489823076.a, A334277.P13867393558867401011.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A334277

/-! ## A334277.P2351305546052001951

`lcm(3, Δ[A001834(n)])`
-/

namespace A334277.P2351305546052001951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (f1 (n + 1) - f1 n)

end

end A334277.P2351305546052001951

namespace A334277

/-- `lcm(3, Δ[A001834(n)])` -/
def P2351305546052001951.Spec : Prop :=
  ∀ n, (P2351305546052001951.a n : ℤ) = A334277 (n + 1)

end A334277

/-! ## A334277.P16294134724995408040

`lcm(6, Δ[A108412(2*n)])`
-/

namespace A334277.P16294134724995408040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108412 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 6 (f1 (n + 1) - f1 n)

end

end A334277.P16294134724995408040

namespace A334277

/-- `lcm(6, Δ[A108412(2*n)])` -/
def P16294134724995408040.Spec : Prop :=
  ∀ n, (P16294134724995408040.a n : ℤ) = A334277 (n + 1)

end A334277

/-! ## A334277.P13178781407791721774

`abs(Δ[Δ[A108413(2*n+1)]])`
-/

namespace A334277.P13178781407791721774
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108413 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A334277.P13178781407791721774

namespace A334277

/-- `abs(Δ[Δ[A108413(2*n+1)]])` -/
def P13178781407791721774.Spec : Prop :=
  ∀ n, P13178781407791721774.a n = A334277 (n + 1)

end A334277

/-! ## A334277.P17435485572093513688

`A077236(n+1)+A001075(n)`
-/

namespace A334277.P17435485572093513688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 (n + 1) + A001075 n

end

end A334277.P17435485572093513688

namespace A334277

/-- `A077236(n+1)+A001075(n)` -/
def P17435485572093513688.Spec : Prop :=
  ∀ n, P17435485572093513688.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17435485572093513688.correct : P17435485572093513688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P17435485572093513688.a, A334277.P13867393558867401011.a] [A001075, A001075.P11337327749206570882.a, A077236, A077236.P12637168139624556619.a]

end A334277

/-! ## A334277.P1412226016042050755

`A082841(n+1)+A082841(n)`
-/

namespace A334277.P1412226016042050755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082841 (n + 1) + A082841 n

end

end A334277.P1412226016042050755

namespace A334277

/-- `A082841(n+1)+A082841(n)` -/
def P1412226016042050755.Spec : Prop :=
  ∀ n, P1412226016042050755.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1412226016042050755.correct : P1412226016042050755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P1412226016042050755.a, A334277.P13867393558867401011.a] [A082841, A082841.P4312559891400620708.a]

end A334277

/-! ## A334277.P3668110356811375795

`A077235(n)+A001075(n+2)`
-/

namespace A334277.P3668110356811375795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077235 n + A001075 (n + 2)

end

end A334277.P3668110356811375795

namespace A334277

/-- `A077235(n)+A001075(n+2)` -/
def P3668110356811375795.Spec : Prop :=
  ∀ n, P3668110356811375795.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3668110356811375795.correct : P3668110356811375795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P3668110356811375795.a, A334277.P13867393558867401011.a] [A001075, A001075.P11337327749206570882.a, A077235, A077235.P6251290856030080088.a]

end A334277

/-! ## A334277.P5013580104253487695

`A144721(n)+A144720(n+2)`
-/

namespace A334277.P5013580104253487695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144721 n + A144720 (n + 2)

end

end A334277.P5013580104253487695

namespace A334277

/-- `A144721(n)+A144720(n+2)` -/
def P5013580104253487695.Spec : Prop :=
  ∀ n, P5013580104253487695.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5013580104253487695.correct : P5013580104253487695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P5013580104253487695.a, A334277.P13867393558867401011.a] [A144720, A144720.P16312110491340689107.a, A144721, A144721.P461849978553322276.a]

end A334277

/-! ## A334277.P13999700135930886586

`A001835(n+3)+A001835(n)`
-/

namespace A334277.P13999700135930886586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 (n + 3) + A001835 n

end

end A334277.P13999700135930886586

namespace A334277

/-- `A001835(n+3)+A001835(n)` -/
def P13999700135930886586.Spec : Prop :=
  ∀ n, P13999700135930886586.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13999700135930886586.correct : P13999700135930886586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P13999700135930886586.a, A334277.P13867393558867401011.a] [A001835, A001835.P17952656133348368422.a]

end A334277

/-! ## A334277.P8861674920023167616

`A349948(n+1)+A102091(n+1)`
-/

namespace A334277.P8861674920023167616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349948 (n + 1) + A102091 (n + 1)

end

end A334277.P8861674920023167616

namespace A334277

/-- `A349948(n+1)+A102091(n+1)` -/
def P8861674920023167616.Spec : Prop :=
  ∀ n, P8861674920023167616.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8861674920023167616.correct : P8861674920023167616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P8861674920023167616.a, A334277.P13867393558867401011.a] [A102091, A102091.P12971783791869639371.a, A349948, A349948.P2471177492343242296.a]

end A334277

/-! ## A334277.P2639059206822238195

`A151961(n+2)+A151961(n+2)`
-/

namespace A334277.P2639059206822238195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151961 (n + 2) + A151961 (n + 2)

end

end A334277.P2639059206822238195

namespace A334277

/-- `A151961(n+2)+A151961(n+2)` -/
def P2639059206822238195.Spec : Prop :=
  ∀ n, P2639059206822238195.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2639059206822238195.correct : P2639059206822238195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P2639059206822238195.a, A334277.P13867393558867401011.a] [A151961, A151961.P18438859074737648308.a]

end A334277

/-! ## A334277.P12057481620608335059

`A077236(n+1)+A002531(2*n)`
-/

namespace A334277.P12057481620608335059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077236 (n + 1) + A002531 (2 * n)

end

end A334277.P12057481620608335059

namespace A334277

/-- `A077236(n+1)+A002531(2*n)` -/
def P12057481620608335059.Spec : Prop :=
  ∀ n, P12057481620608335059.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12057481620608335059.correct : P12057481620608335059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P12057481620608335059.a, A334277.P13867393558867401011.a] [A002531, A002531.P4762918667796212619.a, A077236, A077236.P12637168139624556619.a]

end A334277

/-! ## A334277.P17258922234565666047

`A079935(n+3)+A005246(2*n)`
-/

namespace A334277.P17258922234565666047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079935 (n + 3) + A005246 (2 * n)

end

end A334277.P17258922234565666047

namespace A334277

/-- `A079935(n+3)+A005246(2*n)` -/
def P17258922234565666047.Spec : Prop :=
  ∀ n, P17258922234565666047.a n = A334277 (n + 1)

end A334277

/-! ## A334277.P593465434974358455

`A083336(2*(n+1))+A083336(2*n)`
-/

namespace A334277.P593465434974358455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083336 (2 * (n + 1)) + A083336 (2 * n)

end

end A334277.P593465434974358455

namespace A334277

/-- `A083336(2*(n+1))+A083336(2*n)` -/
def P593465434974358455.Spec : Prop :=
  ∀ n, P593465434974358455.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P593465434974358455.correct : P593465434974358455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P593465434974358455.a, A334277.P13867393558867401011.a] [A083336, A083336.P17290330661510506022.a]

end A334277

/-! ## A334277.P11751111861438440750

`A237250(2*n+1)+A237250(2*(n+2))`
-/

namespace A334277.P11751111861438440750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237250 (2 * n + 1) + A237250 (2 * (n + 2))

end

end A334277.P11751111861438440750

namespace A334277

/-- `A237250(2*n+1)+A237250(2*(n+2))` -/
def P11751111861438440750.Spec : Prop :=
  ∀ n, P11751111861438440750.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11751111861438440750.correct : P11751111861438440750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P11751111861438440750.a, A334277.P13867393558867401011.a] [A237250, A237250.P5058989911834232645.a]

end A334277

/-! ## A334277.P96733659635803339

`Δ[A077237(2*n+1)]+Δ[A077237(2*n)]`
-/

namespace A334277.P96733659635803339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077237 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077237 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (f2 (n + 1) - f2 n)

end

end A334277.P96733659635803339

namespace A334277

/-- `Δ[A077237(2*n+1)]+Δ[A077237(2*n)]` -/
def P96733659635803339.Spec : Prop :=
  ∀ n, P96733659635803339.a n = A334277 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P96733659635803339.correct : P96733659635803339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334277] [A334277.P96733659635803339.f1, A334277.P96733659635803339.f2, A334277.P96733659635803339.a, A334277.P13867393558867401011.a] [A077237, A077237.P4194021742550917797.a]

end A334277

/-!
# A334281: Number of n-colorings of the vertices of the 4-dimensional cross polytope such that no two adjacent vertices have the same color.

The programs for A334281, the canonical program `A334281.P17600039502356580908` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334281 has offset 0).

The definition of A334281 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A334281.P17600039502356580908

`n*(n-3)*(n-2)*(n-1)*(n*(n*((n-18)*n+125)-392)+465)`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A334281

/-- `n*(n-3)*(n-2)*(n-1)*(n*(n*((n-18)*n+125)-392)+465)` -/
def P17600039502356580908.Spec : Prop :=
  ∀ n, P17600039502356580908.a n = A334281 n

theorem P17600039502356580908.correct : P17600039502356580908.Spec := by
  intro n
  simp only [A334281]

end A334281

/-! ## A334281.P596475200603808257

`A052724(n)+A008585(A052767(n))`
-/

namespace A334281.P596475200603808257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052724 n + A008585 (A052767 n).toNat

end

end A334281.P596475200603808257

namespace A334281

/-- `A052724(n)+A008585(A052767(n))` -/
def P596475200603808257.Spec : Prop :=
  ∀ n, P596475200603808257.a n = A334281 n

end A334281

/-!
# A334282: Number of properly colored labeled graphs on n nodes so that the color function is surjective onto {c_1,c_2,...,c_k} for some k, 1<=k<=n.

The programs for A334282, there is no canonical definition to state claims against.
-/

/-! ## A334282.P1891254851189864442

`A099477(C(2^n-1, n))`
-/

namespace A334282.P1891254851189864442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099477 (Nat.choose ((2 ^ n : ℤ) - 1).toNat n)

end

end A334282.P1891254851189864442

/-!
# A334284: Denominators of power series coefficients of A(x) satisfying A(A(x)) = x + Sum_{k>=2} prime(k-1) * x^k.

The programs for A334284, there is no canonical definition to state claims against.
-/

/-! ## A334284.P841004892489941050

`A060632(A000079(n)-A119608(n+1))`
-/

namespace A334284.P841004892489941050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (A000079 n - A119608 (n + 1)).toNat

end

end A334284.P841004892489941050

/-! ## A334284.P7406452996081252971

`A001316(A131577(n)-A119608(n+1))`
-/

namespace A334284.P7406452996081252971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A131577 n - A119608 (n + 1)).toNat

end

end A334284.P7406452996081252971

/-! ## A334284.P16850011583875141931

`A001316(2^n-1-A119608(n+1))`
-/

namespace A334284.P16850011583875141931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 ((2 ^ n : ℤ) - 1 - A119608 (n + 1)).toNat

end

end A334284.P16850011583875141931

/-! ## A334284.P3749466933020760732

`A060632(A384967(n+2))`
-/

namespace A334284.P3749466933020760732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (A384967 (n + 2)).toNat

end

end A334284.P3749466933020760732

/-! ## A334284.P3857707147761651823

`A272881(A225474(n))`
-/

namespace A334284.P3857707147761651823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272881 (A225474 n).toNat

end

end A334284.P3857707147761651823

/-!
# A334285: a(n) is the common area of the n-tuple of Heronian triangles with minimal equal perimeter and equal area.

The programs for A334285, there is no canonical definition to state claims against.
-/

/-! ## A334285.P3752497873792108993

`A204559(n+1)/4`
-/

namespace A334285.P3752497873792108993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204559 (n + 1) : ℚ) / 4

end

end A334285.P3752497873792108993

/-!
# A334286: Number of factorizations of m^n into n factors, where m is a product of exactly n distinct primes and each factor is a product of n primes (counted with multiplicity).

The programs for A334286, there is no canonical definition to state claims against.
-/

/-! ## A334286.P18285688024462150554

`A257462(C(n+n+1, 2)+n)`
-/

namespace A334286.P18285688024462150554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257462 (Nat.choose (n + n + 1) 2 + n)

end

end A334286.P18285688024462150554

/-! ## A334286.P16897037314202954892

`A257463(C(n+n+1, 2)+n)`
-/

namespace A334286.P16897037314202954892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257463 (Nat.choose (n + n + 1) 2 + n)

end

end A334286.P16897037314202954892

/-! ## A334286.P15732666824101719988

`A257462(∑[4*n])`
-/

namespace A334286.P15732666824101719988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257462 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A334286.P15732666824101719988

/-! ## A334286.P17624627607232590673

`A257463(∑[4*n])`
-/

namespace A334286.P17624627607232590673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257463 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A334286.P17624627607232590673

/-!
# A334288: Number of tieless rugby (union) games with n scoring events.

The programs for A334288, there is no canonical definition to state claims against.
-/

/-! ## A334288.P5525743713418024951

`A160172(A006356(n))-record[xor(n, 2*n)]`
-/

namespace A334288.P5525743713418024951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160172 (A006356 n).toNat - (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ)

end

end A334288.P5525743713418024951

/-!
# A334290: Array read by upward antidiagonals: T(n,k) (n > 0, k > 0) = nim-division of n by k.

The programs for A334290, there is no canonical definition to state claims against.
-/

/-! ## A334290.P5615995533225187371

`A334291(comp[∑[n-1]])`
-/

namespace A334290.P5615995533225187371
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334291 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A334290.P5615995533225187371

/-!
# A334291: Array read by upward antidiagonals: T(n,k) (n >= 0, k > 0) = nim-division of n by k.

The programs for A334291, there is no canonical definition to state claims against.
-/

/-! ## A334291.P11331025792744455878

`A051775(C(row(n)-col(n)+A051917(col(n)+1)+1, 2)+row(n)-col(n))`
-/

namespace A334291.P11331025792744455878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051775 ((Nat.choose ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + A051917 (SequenceMachineLib.triCol n + 1) + 1).toNat 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A334291.P11331025792744455878

/-! ## A334291.P13065441195484569856

`and(A059897(A273873(n+1)), A331251(3*n+4))`
-/

namespace A334291.P13065441195484569856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A059897 (A273873 (n + 1)).toNat) (A331251 (3 * n + 4))

end

end A334291.P13065441195484569856

/-! ## A334291.P1418298686184360242

`A382759(A394442(n+1))`
-/

namespace A334291.P1418298686184360242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382759 (A394442 (n + 1)).toNat

end

end A334291.P1418298686184360242

/-! ## A334291.P16699218260111446556

`A004826(A337408(n+1))%5`
-/

namespace A334291.P16699218260111446556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004826 (A337408 (n + 1)).toNat) 5

end

end A334291.P16699218260111446556

/-! ## A334291.P6042298030165684204

`A269303(A327083(n+1))%6`
-/

namespace A334291.P6042298030165684204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A269303 (A327083 (n + 1)).toNat) 6

end

end A334291.P6042298030165684204

/-!
# A334292: Number of sets of primes less than the n-th prime whose sum is the n-th prime.

The programs for A334292, there is no canonical definition to state claims against.
-/

/-! ## A334292.P1976231183851462955

`A070215(n+1)-1`
-/

namespace A334292.P1976231183851462955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070215 (n + 1) - 1

end

end A334292.P1976231183851462955

/-! ## A334292.P4670840468831368597

`A000586(p?[comp[n²]])-1`
-/

namespace A334292.P4670840468831368597
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) - 1

end

end A334292.P4670840468831368597

/-! ## A334292.P15048176848613644037

`abs(A000586(p?[comp[4*n]])-1)`
-/

namespace A334292.P15048176848613644037
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000586 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) - 1|

end

end A334292.P15048176848613644037

/-! ## A334292.P11413300560160214015

`A347419(A000040(n+1))`
-/

namespace A334292.P11413300560160214015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347419 (A000040 (n + 1)).toNat

end

end A334292.P11413300560160214015

/-! ## A334292.P5574508101483676301

`A000586(record[A051698(n)])-1`
-/

namespace A334292.P5574508101483676301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A334292.P5574508101483676301

/-! ## A334292.P3124634513879201046

`A000586(A008578(n+2))-1`
-/

namespace A334292.P3124634513879201046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (A008578 (n + 2)).toNat - 1

end

end A334292.P3124634513879201046

/-! ## A334292.P4657310228379925133

`A000586(A182986(n+2))-1`
-/

namespace A334292.P4657310228379925133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (A182986 (n + 2)).toNat - 1

end

end A334292.P4657310228379925133

/-! ## A334292.P12270917229666878296

`A000586(eq[1, A003415(n)])-1`
-/

namespace A334292.P12270917229666878296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) - 1

end

end A334292.P12270917229666878296

/-! ## A334292.P15123641378708310641

`A000586(eq[2, A077462(n)])-1`
-/

namespace A334292.P15123641378708310641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) - 1

end

end A334292.P15123641378708310641

/-! ## A334292.P1340756699825948750

`A000586(record[A006530(n+2)])-1`
-/

namespace A334292.P1340756699825948750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A334292.P1340756699825948750

/-! ## A334292.P11088406213168936825

`A000586(record[A014963(n+2)])-1`
-/

namespace A334292.P11088406213168936825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A334292.P11088406213168936825

/-! ## A334292.P7499322919251624117

`A000586(record[A020639(n+2)])-1`
-/

namespace A334292.P7499322919251624117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat - 1

end

end A334292.P7499322919251624117

/-! ## A334292.P3426396110680710766

`A000586(A040976(n+1)+2)-1`
-/

namespace A334292.P3426396110680710766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (A040976 (n + 1) + 2).toNat - 1

end

end A334292.P3426396110680710766

/-! ## A334292.P13392333314198227983

`A000586(A100484(n+1)/2)-1`
-/

namespace A334292.P13392333314198227983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (SequenceMachineLib.roundAway ((A100484 (n + 1) : ℚ) / 2)).toNat - 1

end

end A334292.P13392333314198227983

/-! ## A334292.P2198268514591650226

`A000586(eq[A107393(n), A260196(n)])-1`
-/

namespace A334292.P2198268514591650226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n) - 1

end

end A334292.P2198268514591650226

/-! ## A334292.P8156230512486915462

`A000586(A001748(n+1)-A100484(n+1))-1`
-/

namespace A334292.P8156230512486915462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (A001748 (n + 1) - A100484 (n + 1)).toNat - 1

end

end A334292.P8156230512486915462

/-! ## A334292.P1459933716117850921

`A000586(A030078(n+1)/A001248(n+1))-1`
-/

namespace A334292.P1459933716117850921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000586 (SequenceMachineLib.roundAway ((A030078 (n + 1) : ℚ) / (A001248 (n + 1) : ℚ))).toNat - 1

end

end A334292.P1459933716117850921

/-! ## A334292.P10892238409246516262

`A209402(A000040(n+1))`
-/

namespace A334292.P10892238409246516262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209402 (A000040 (n + 1)).toNat

end

end A334292.P10892238409246516262

/-!
# A334293: First quadrisection of Padovan sequence.

The programs for A334293, the canonical program `A334293.P872667395545975742` is in `Seq.B000.C047`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A334293 has offset 0).

The definition of A334293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A334293.P17805935681624558863

`ogf((1-2x-x^2)/(1-2x-3x^2-x^3))`
-/

namespace A334293.P17805935681624558863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -1] [1, -2, -3, -1] n

end

end A334293.P17805935681624558863

namespace A334293

/-- `ogf((1-2x-x^2)/(1-2x-3x^2-x^3))` -/
def P17805935681624558863.Spec : Prop :=
  ∀ n, P17805935681624558863.a n = A334293 n

/-- Found by the tactic `generating_function`. -/
theorem P17805935681624558863.correct : P17805935681624558863.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A334293, Nat.add_sub_cancel, A334293.P17805935681624558863.a, A334293.P872667395545975742.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A334293

/-! ## A334293.P872667395545975742

`2*a(n-1)+3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=2`

The canonical program, it is in `Seq.B000.C047`.
-/

namespace A334293

/-- `2*a(n-1)+3*a(n-2)+a(n-3)` -/
def P872667395545975742.Spec : Prop :=
  ∀ n, (P872667395545975742.a n : ℤ) = A334293 n

theorem P872667395545975742.correct : P872667395545975742.Spec := by
  intro n
  simp only [A334293]

end A334293

/-! ## A334293.P6504750861703557231

`A000931(4*n)`
-/

namespace A334293.P6504750861703557231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000931 (4 * n)

end

end A334293.P6504750861703557231

namespace A334293

/-- `A000931(4*n)` -/
def P6504750861703557231.Spec : Prop :=
  ∀ n, P6504750861703557231.a n = A334293 n

end A334293

/-! ## A334293.P15767949119181321162

`A099529(2*n)`
-/

namespace A334293.P15767949119181321162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099529 (2 * n)

end

end A334293.P15767949119181321162

namespace A334293

/-- `A099529(2*n)` -/
def P15767949119181321162.Spec : Prop :=
  ∀ n, P15767949119181321162.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15767949119181321162.correct : P15767949119181321162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P15767949119181321162.a, A334293.P872667395545975742.a] [A099529, A099529.P7666111600368036702.a]

end A334293

/-! ## A334293.P6791186594955987462

`A133034(4*(n+1))`
-/

namespace A334293.P6791186594955987462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133034 (4 * (n + 1))

end

end A334293.P6791186594955987462

namespace A334293

/-- `A133034(4*(n+1))` -/
def P6791186594955987462.Spec : Prop :=
  ∀ n, P6791186594955987462.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6791186594955987462.correct : P6791186594955987462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P6791186594955987462.a, A334293.P872667395545975742.a] [A133034, A133034.P17997943347392917736.a]

end A334293

/-! ## A334293.P16359896003527178186

`A078027(4*n+2)`
-/

namespace A334293.P16359896003527178186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078027 (4 * n + 2)

end

end A334293.P16359896003527178186

namespace A334293

/-- `A078027(4*n+2)` -/
def P16359896003527178186.Spec : Prop :=
  ∀ n, P16359896003527178186.a n = A334293 n

end A334293

/-! ## A334293.P10988838946252454246

`A124745(4*n+2)`
-/

namespace A334293.P10988838946252454246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124745 (4 * n + 2)

end

end A334293.P10988838946252454246

namespace A334293

/-- `A124745(4*n+2)` -/
def P10988838946252454246.Spec : Prop :=
  ∀ n, P10988838946252454246.a n = A334293 n

end A334293

/-! ## A334293.P6982983445530050477

`A218836(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A334293.P6982983445530050477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A218836 (n - 1) - a (n - 1)

end

end A334293.P6982983445530050477

namespace A334293

/-- `A218836(n-1)-a(n-1)` -/
def P6982983445530050477.Spec : Prop :=
  ∀ n, P6982983445530050477.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6982983445530050477.correct : P6982983445530050477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P6982983445530050477.a, A334293.P872667395545975742.a] [A218836, A218836.P12532683716476856191.a]

end A334293

/-! ## A334293.P6476630267557351280

`A005251(2*n)-a(n-1)` with `a(0)=1`
-/

namespace A334293.P6476630267557351280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005251 (2 * n) - a (n - 1)

end

end A334293.P6476630267557351280

namespace A334293

/-- `A005251(2*n)-a(n-1)` -/
def P6476630267557351280.Spec : Prop :=
  ∀ n, P6476630267557351280.a n = A334293 n

end A334293

/-! ## A334293.P9567605452232176297

`A182097(A111284(n+1)-1)`
-/

namespace A334293.P9567605452232176297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (A111284 (n + 1) - 1).toNat

end

end A334293.P9567605452232176297

namespace A334293

/-- `A182097(A111284(n+1)-1)` -/
def P9567605452232176297.Spec : Prop :=
  ∀ n, P9567605452232176297.a n = A334293 n

end A334293

/-! ## A334293.P2168081470748962193

`A133037(2*n)+2*A329227(2*n+1)`
-/

namespace A334293.P2168081470748962193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133037 (2 * n) + 2 * A329227 (2 * n + 1)

end

end A334293.P2168081470748962193

namespace A334293

/-- `A133037(2*n)+2*A329227(2*n+1)` -/
def P2168081470748962193.Spec : Prop :=
  ∀ n, P2168081470748962193.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2168081470748962193.correct : P2168081470748962193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P2168081470748962193.a, A334293.P872667395545975742.a] [A133037, A133037.P1237939868318635299.a, A329227, A329227.P5060117533590298669.a, A000931, A000931.P8773435820604439870.a]

end A334293

/-! ## A334293.P1488271314702291365

`A010873(A008574(n))+A000931(A008574(n))`
-/

namespace A334293.P1488271314702291365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010873 (A008574 n).toNat + A000931 (A008574 n).toNat

end

end A334293.P1488271314702291365

namespace A334293

/-- `A010873(A008574(n))+A000931(A008574(n))` -/
def P1488271314702291365.Spec : Prop :=
  ∀ n, P1488271314702291365.a n = A334293 n

end A334293

/-! ## A334293.P14906223433600684881

`A099098(n)-A005251(2*n)`
-/

namespace A334293.P14906223433600684881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099098 n - A005251 (2 * n)

end

end A334293.P14906223433600684881

namespace A334293

/-- `A099098(n)-A005251(2*n)` -/
def P14906223433600684881.Spec : Prop :=
  ∀ n, P14906223433600684881.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14906223433600684881.correct : P14906223433600684881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P14906223433600684881.a, A334293.P872667395545975742.a] [A005251, A005251.P3194289262539865053.a, A099098, A099098.P4713977623303336351.a]

end A334293

/-! ## A334293.P11076427311195428376

`A218836(n)-A005314(2*n)`
-/

namespace A334293.P11076427311195428376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218836 n - A005314 (2 * n)

end

end A334293.P11076427311195428376

namespace A334293

/-- `A218836(n)-A005314(2*n)` -/
def P11076427311195428376.Spec : Prop :=
  ∀ n, P11076427311195428376.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11076427311195428376.correct : P11076427311195428376.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P11076427311195428376.a, A334293.P872667395545975742.a] [A005314, A005314.P13927224431633830111.a, A218836, A218836.P12532683716476856191.a]

end A334293

/-! ## A334293.P17012313966169153685

`A005251(2*n+1)-A005251(2*n)`
-/

namespace A334293.P17012313966169153685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005251 (2 * n + 1) - A005251 (2 * n)

end

end A334293.P17012313966169153685

namespace A334293

/-- `A005251(2*n+1)-A005251(2*n)` -/
def P17012313966169153685.Spec : Prop :=
  ∀ n, P17012313966169153685.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17012313966169153685.correct : P17012313966169153685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P17012313966169153685.a, A334293.P872667395545975742.a] [A005251, A005251.P3194289262539865053.a]

end A334293

/-! ## A334293.P2813430734875423788

`A307677(2*n+1)-A181532(2*n)`
-/

namespace A334293.P2813430734875423788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307677 (2 * n + 1) - A181532 (2 * n)

end

end A334293.P2813430734875423788

namespace A334293

/-- `A307677(2*n+1)-A181532(2*n)` -/
def P2813430734875423788.Spec : Prop :=
  ∀ n, P2813430734875423788.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2813430734875423788.correct : P2813430734875423788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P2813430734875423788.a, A334293.P872667395545975742.a] [A181532, A181532.P8256754799338210500.a, A307677, A307677.P478791265807137639.a]

end A334293

/-! ## A334293.P1887270536628337400

`A049853(2*n)-2*A005251(2*n)`
-/

namespace A334293.P1887270536628337400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049853 (2 * n) - 2 * A005251 (2 * n)

end

end A334293.P1887270536628337400

namespace A334293

/-- `A049853(2*n)-2*A005251(2*n)` -/
def P1887270536628337400.Spec : Prop :=
  ∀ n, P1887270536628337400.a n = A334293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1887270536628337400.correct : P1887270536628337400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A334293] [A334293.P1887270536628337400.a, A334293.P872667395545975742.a] [A005251, A005251.P3194289262539865053.a, A049853, A049853.P1243500716164849431.a]

end A334293

/-! ## A334293.P9324625292675356812

`A307677(2*n+1)+A307677(2*n)-A049853(2*n)`
-/

namespace A334293.P9324625292675356812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307677 (2 * n + 1) + (A307677 (2 * n) - A049853 (2 * n))

end

end A334293.P9324625292675356812

namespace A334293

/-- `A307677(2*n+1)+A307677(2*n)-A049853(2*n)` -/
def P9324625292675356812.Spec : Prop :=
  ∀ n, P9324625292675356812.a n = A334293 n

end A334293

/-! ## A334293.P15280483271666766539

`A347493(2*n+1)+A347493(2*n)-A005314(2*n)`
-/

namespace A334293.P15280483271666766539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347493 (2 * n + 1) + (A347493 (2 * n) - A005314 (2 * n))

end

end A334293.P15280483271666766539

namespace A334293

/-- `A347493(2*n+1)+A347493(2*n)-A005314(2*n)` -/
def P15280483271666766539.Spec : Prop :=
  ∀ n, P15280483271666766539.a n = A334293 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15280483271666766539.correct : P15280483271666766539.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A334293] [A334293.P15280483271666766539.a, A334293.P872667395545975742.a] [A005314, A005314.P13927224431633830111.a, A347493, A347493.P6980433483272239298.a]

end A334293

/-! ## A334293.P14066195552075064189

`A182097(A004278(2*(n+1)))-A182097(A004278(2*n+1))`
-/

namespace A334293.P14066195552075064189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182097 (A004278 (2 * (n + 1))).toNat - A182097 (A004278 (2 * n + 1)).toNat

end

end A334293.P14066195552075064189

namespace A334293

/-- `A182097(A004278(2*(n+1)))-A182097(A004278(2*n+1))` -/
def P14066195552075064189.Spec : Prop :=
  ∀ n, P14066195552075064189.a n = A334293 n

end A334293

/-!
# A334294: Numbers k such that 70*k^2 + 70*k - 1 is prime.

The programs for A334294, there is no canonical definition to state claims against.
-/

/-! ## A334294.P12109351344447129923

`lt[A187187(n+1), A006530(A187200(3*n+2))]`
-/

namespace A334294.P12109351344447129923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187187 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A187200 (3 * n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A334294.P12109351344447129923

/-!
# A334296: Smallest k such that (2k+1)*2^n+1 is prime.

The programs for A334296, there is no canonical definition to state claims against.
-/

/-! ## A334296.P15653655324409173200

`(A057778(n)-1)/2`
-/

namespace A334296.P15653655324409173200
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057778 n - 1 : ℚ) / 2

end

end A334296.P15653655324409173200

/-! ## A334296.P13278333826716620409

`((A057775(n)-1)/2^n-1)/2`
-/

namespace A334296.P13278333826716620409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A057775 n - 1 : ℚ) / (2 ^ n : ℚ) - 1) / 2

end

end A334296.P13278333826716620409

/-! ## A334296.P8914861837785774652

`floor(A057778(n)/2)`
-/

namespace A334296.P8914861837785774652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A057778 n : ℚ) / 2⌋

end

end A334296.P8914861837785774652

/-! ## A334296.P17750704517171367038

`A175126(A057778(n)-1)`
-/

namespace A334296.P17750704517171367038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 (A057778 n - 1).toNat

end

end A334296.P17750704517171367038

/-! ## A334296.P16019119529466195503

`A004524(A057778(n))`
-/

namespace A334296.P16019119529466195503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A057778 n).toNat

end

end A334296.P16019119529466195503

/-! ## A334296.P11691253231120346669

`A001281(A057778(n)-1)`
-/

namespace A334296.P11691253231120346669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A057778 n - 1).toNat

end

end A334296.P11691253231120346669

/-! ## A334296.P13087367771685032172

`A004525(A057778(n)-1)`
-/

namespace A334296.P13087367771685032172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A057778 n - 1).toNat

end

end A334296.P13087367771685032172

/-! ## A334296.P2458327493170389591

`A004526(A057778(n)-1)`
-/

namespace A334296.P2458327493170389591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A057778 n - 1).toNat

end

end A334296.P2458327493170389591

/-! ## A334296.P1609986121045393101

`A026741(A057778(n)-1)`
-/

namespace A334296.P1609986121045393101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A057778 n - 1).toNat

end

end A334296.P1609986121045393101

/-! ## A334296.P5850343521774642117

`A029578(A057778(n)-1)`
-/

namespace A334296.P5850343521774642117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A057778 n - 1).toNat

end

end A334296.P5850343521774642117

/-! ## A334296.P11737176379823500927

`A002265(2*A057778(n))`
-/

namespace A334296.P11737176379823500927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * A057778 n).toNat

end

end A334296.P11737176379823500927

/-! ## A334296.P14024513970760013577

`val(A000079(A057778(n)-1), 4)`
-/

namespace A334296.P14024513970760013577
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A000079 (A057778 n - 1).toNat).toNat 4

end

end A334296.P14024513970760013577

/-!
# A334297: Length of the Lyndon factorization of the reversed n-th composition in standard order.

The programs for A334297, there is no canonical definition to state claims against.
-/

/-! ## A334297.P17967090152224559920

`A211100(A059894(Δ[n²]))-1`
-/

namespace A334297.P17967090152224559920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (A059894 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat - 1

end

end A334297.P17967090152224559920

/-! ## A334297.P13726556584807447394

`abs(1-A211100(A059894(2*n+1)))`
-/

namespace A334297.P13726556584807447394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A211100 (A059894 (2 * n + 1)).toNat|

end

end A334297.P13726556584807447394

/-! ## A334297.P3405433832676248469

`A211100(A059894(2*n+1)-C(2, n+2))-1`
-/

namespace A334297.P3405433832676248469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211100 (A059894 (2 * n + 1) - (Nat.choose 2 (n + 2) : ℤ)).toNat - 1

end

end A334297.P3405433832676248469

/-! ## A334297.P4950604384615184013

`A198277(n)%A211100(A059894(Δ[n²]))`
-/

namespace A334297.P4950604384615184013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198277 n) (A211100 (A059894 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat)

end

end A334297.P4950604384615184013

/-! ## A334297.P8480604054969771787

`A329326(Δ[n²])-1`
-/

namespace A334297.P8480604054969771787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329326 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A334297.P8480604054969771787

/-!
# A334298: Numbers whose prime signature is a reversed Lyndon word.

The programs for A334298, there is no canonical definition to state claims against.
-/

/-! ## A334298.P9240428079985681978

`record[A061228(n+1)-A261969(n+1)]`
-/

namespace A334298.P9240428079985681978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061228 (n + 1) - A261969 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A334298.P9240428079985681978

/-!
# A334299: Number of distinct subsequences (not necessarily contiguous) of compositions in standard order (A066099).

The programs for A334299, there is no canonical definition to state claims against.
-/

/-! ## A334299.P1813473093552931632

`A334300(n)+1`
-/

namespace A334299.P1813473093552931632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334300 n + 1

end

end A334299.P1813473093552931632

/-! ## A334299.P14164915570817298585

`A005496(A334300(n))`
-/

namespace A334299.P14164915570817298585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005496 (A334300 n).toNat

end

end A334299.P14164915570817298585

/-! ## A334299.P9675262410755428810

`A008619(2*A334300(n))`
-/

namespace A334299.P9675262410755428810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A334300 n).toNat

end

end A334299.P9675262410755428810

/-! ## A334299.P496124318855586294

`A028242(2*A334300(n))`
-/

namespace A334299.P496124318855586294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (2 * A334300 n).toNat

end

end A334299.P496124318855586294

/-! ## A334299.P8619972564462337924

`A029579(2*A334300(n))`
-/

namespace A334299.P8619972564462337924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (2 * A334300 n).toNat

end

end A334299.P8619972564462337924

/-! ## A334299.P2244911392955900378

`A080513(2*A334300(n))`
-/

namespace A334299.P2244911392955900378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (2 * A334300 n).toNat

end

end A334299.P2244911392955900378

/-! ## A334299.P2335206796950141290

`A106466(2*A334300(n))`
-/

namespace A334299.P2335206796950141290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 (2 * A334300 n).toNat

end

end A334299.P2335206796950141290

/-! ## A334299.P4401680866433068295

`A008611(3*A334300(n))`
-/

namespace A334299.P4401680866433068295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A334300 n).toNat

end

end A334299.P4401680866433068295

/-! ## A334299.P4438859631409287213

`A000005(2^A334300(n))`
-/

namespace A334299.P4438859631409287213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A334300 n : ℤ))).toNat

end

end A334299.P4438859631409287213

/-! ## A334299.P6141004021658687768

`A001511(2^A334300(n))`
-/

namespace A334299.P6141004021658687768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A334300 n : ℤ))).toNat

end

end A334299.P6141004021658687768

