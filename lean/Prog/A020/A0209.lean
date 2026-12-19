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
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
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
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C010
import Seq.Opaque.C011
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
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A020900: Greatest k such that k-th prime < twice n-th prime.

The programs for A020900, the canonical program `A020900.P12967914466540950521` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020900 has offset 1).

The definition of A020900 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020900.P12967914466540950521

`A000720(A100484(n+1))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A020900

/-- `A000720(A100484(n+1))` -/
def P12967914466540950521.Spec : Prop :=
  ∀ n, P12967914466540950521.a n = A020900 (n + 1)

theorem P12967914466540950521.correct : P12967914466540950521.Spec := by
  intro n
  simp only [A020900, Nat.add_sub_cancel]

end A020900

/-! ## A020900.P8285593118224971329

`A000720(2*A000040(n+1))`
-/

namespace A020900.P8285593118224971329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (2 * A000040 (n + 1)).toNat

end

end A020900.P8285593118224971329

namespace A020900

/-- `A000720(2*A000040(n+1))` -/
def P8285593118224971329.Spec : Prop :=
  ∀ n, P8285593118224971329.a n = A020900 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8285593118224971329.correct : P8285593118224971329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020900] [A020900.P8285593118224971329.a, A020900.P12967914466540950521.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a]

end A020900

/-! ## A020900.P11683740238745589264

`A063124(1+n)+n`
-/

namespace A020900.P11683740238745589264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063124 (1 + n) + (n : ℤ)

end

end A020900.P11683740238745589264

namespace A020900

/-- `A063124(1+n)+n` -/
def P11683740238745589264.Spec : Prop :=
  ∀ n, P11683740238745589264.a n = A020900 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11683740238745589264.correct : P11683740238745589264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020900] [A020900.P11683740238745589264.a, A020900.P12967914466540950521.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A063124, A063124.P9970457058300728251.a, A100484, A100484.P9678625670825099636.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A331677, A331677.P6402599086706022467.a]

end A020900

/-! ## A020900.P18211914775857306916

`1+A070046(n+1)+n`
-/

namespace A020900.P18211914775857306916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A070046 (n + 1) + (n : ℤ)

end

end A020900.P18211914775857306916

namespace A020900

/-- `1+A070046(n+1)+n` -/
def P18211914775857306916.Spec : Prop :=
  ∀ n, P18211914775857306916.a n = A020900 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18211914775857306916.correct : P18211914775857306916.Spec := by
  intro n
  simp only [A020900, Nat.add_sub_cancel, A020900.P18211914775857306916.a, A020900.P12967914466540950521.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A070046, A070046.P5794988103684771228.a, A100484, A100484.P9678625670825099636.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A063124, A063124.P9970457058300728251.a, A331677, A331677.P6402599086706022467.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020900

/-! ## A020900.P6395057008305107794

`A298862(1+n)-(1+n)`
-/

namespace A020900.P6395057008305107794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298862 (1 + n) - (1 + n : ℤ)

end

end A020900.P6395057008305107794

namespace A020900

/-- `A298862(1+n)-(1+n)` -/
def P6395057008305107794.Spec : Prop :=
  ∀ n, P6395057008305107794.a n = A020900 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6395057008305107794.correct : P6395057008305107794.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020900] [A020900.P6395057008305107794.a, A020900.P12967914466540950521.a] [A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A298862, A298862.P14753104302812009481.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A020900

/-! ## A020900.P16788632063347774864

`A102820(n)+a(n-1)` with `a(0)=2`
-/

namespace A020900.P16788632063347774864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A102820 n + a (n - 1)

end

end A020900.P16788632063347774864

namespace A020900

/-- `A102820(n)+a(n-1)` -/
def P16788632063347774864.Spec : Prop :=
  ∀ n, P16788632063347774864.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P3574227057424738210

`Δ[n²]-A331677(n+1)`
-/

namespace A020900.P3574227057424738210
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A331677 (n + 1)

end

end A020900.P3574227057424738210

namespace A020900

/-- `Δ[n²]-A331677(n+1)` -/
def P3574227057424738210.Spec : Prop :=
  ∀ n, P3574227057424738210.a n = A020900 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3574227057424738210.correct : P3574227057424738210.Spec := by
  intro n
  simp only [A020900, Nat.add_sub_cancel, A020900.P3574227057424738210.f1, A020900.P3574227057424738210.a, A020900.P12967914466540950521.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A331677, A331677.P6402599086706022467.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020900

/-! ## A020900.P9719994256329710895

`2*(n+1)-A334051(n+1)`
-/

namespace A020900.P9719994256329710895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) - A334051 (n + 1)

end

end A020900.P9719994256329710895

namespace A020900

/-- `2*(n+1)-A334051(n+1)` -/
def P9719994256329710895.Spec : Prop :=
  ∀ n, P9719994256329710895.a n = A020900 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9719994256329710895.correct : P9719994256329710895.Spec := by
  intro n
  simp only [A020900, Nat.add_sub_cancel, A020900.P9719994256329710895.a, A020900.P12967914466540950521.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A334051, A334051.P2829152517033935229.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A331677, A331677.P6402599086706022467.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020900

/-! ## A020900.P1483046590902948973

`A072055(n+1)%A163468(n+1)`
-/

namespace A020900.P1483046590902948973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072055 (n + 1)) (A163468 (n + 1))

end

end A020900.P1483046590902948973

namespace A020900

/-- `A072055(n+1)%A163468(n+1)` -/
def P1483046590902948973.Spec : Prop :=
  ∀ n, P1483046590902948973.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P2538689765119893925

`A000040(n+1)-A246514(n+1)+n`
-/

namespace A020900.P2538689765119893925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A246514 (n + 1) + (n : ℤ)

end

end A020900.P2538689765119893925

namespace A020900

/-- `A000040(n+1)-A246514(n+1)+n` -/
def P2538689765119893925.Spec : Prop :=
  ∀ n, P2538689765119893925.a n = A020900 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2538689765119893925.correct : P2538689765119893925.Spec := by
  intro n
  simp only [A020900, Nat.add_sub_cancel, A020900.P2538689765119893925.a, A020900.P12967914466540950521.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A100484, A100484.P9678625670825099636.a, A246514, A246514.P626080667968607195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020900

/-! ## A020900.P18326028557499817320

`fp[A039733(n+2)-1]+1`
-/

namespace A020900.P18326028557499817320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039733 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A020900.P18326028557499817320

namespace A020900

/-- `fp[A039733(n+2)-1]+1` -/
def P18326028557499817320.Spec : Prop :=
  ∀ n, (P18326028557499817320.a n : ℤ) = A020900 (n + 1)

end A020900

/-! ## A020900.P10062391759923820040

`A000720(A059788(n+1))`
-/

namespace A020900.P10062391759923820040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A059788 (n + 1)).toNat

end

end A020900.P10062391759923820040

namespace A020900

/-- `A000720(A059788(n+1))` -/
def P10062391759923820040.Spec : Prop :=
  ∀ n, P10062391759923820040.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P4686968871737394755

`A099801(A006093(n+1))`
-/

namespace A020900.P4686968871737394755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 (A006093 (n + 1)).toNat

end

end A020900.P4686968871737394755

namespace A020900

/-- `A099801(A006093(n+1))` -/
def P4686968871737394755.Spec : Prop :=
  ∀ n, P4686968871737394755.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P4970805603753771460

`A099802(A000040(n+1))`
-/

namespace A020900.P4970805603753771460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (A000040 (n + 1)).toNat

end

end A020900.P4970805603753771460

namespace A020900

/-- `A099802(A000040(n+1))` -/
def P4970805603753771460.Spec : Prop :=
  ∀ n, P4970805603753771460.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P10512613888845335622

`A108954(A008578(n+2))+n+1`
-/

namespace A020900.P10512613888845335622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (A008578 (n + 2)).toNat + (n + 1 : ℤ)

end

end A020900.P10512613888845335622

namespace A020900

/-- `A108954(A008578(n+2))+n+1` -/
def P10512613888845335622.Spec : Prop :=
  ∀ n, P10512613888845335622.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P2576569512220447218

`A108954(A067747(2*n+1))+n+1`
-/

namespace A020900.P2576569512220447218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (A067747 (2 * n + 1)).toNat + (n + 1 : ℤ)

end

end A020900.P2576569512220447218

namespace A020900

/-- `A108954(A067747(2*n+1))+n+1` -/
def P2576569512220447218.Spec : Prop :=
  ∀ n, P2576569512220447218.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P17346228681994144917

`A111939(A115392(n+1))`
-/

namespace A020900.P17346228681994144917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111939 (A115392 (n + 1)).toNat

end

end A020900.P17346228681994144917

namespace A020900

/-- `A111939(A115392(n+1))` -/
def P17346228681994144917.Spec : Prop :=
  ∀ n, P17346228681994144917.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P16636610486010546799

`A073425(A065897(n+1))`
-/

namespace A020900.P16636610486010546799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073425 (A065897 (n + 1)).toNat

end

end A020900.P16636610486010546799

namespace A020900

/-- `A073425(A065897(n+1))` -/
def P16636610486010546799.Spec : Prop :=
  ∀ n, P16636610486010546799.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P11887176743716575475

`A173073(A163468(n+1))`
-/

namespace A020900.P11887176743716575475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173073 (A163468 (n + 1)).toNat

end

end A020900.P11887176743716575475

namespace A020900

/-- `A173073(A163468(n+1))` -/
def P11887176743716575475.Spec : Prop :=
  ∀ n, P11887176743716575475.a n = A020900 (n + 1)

end A020900

/-! ## A020900.P10963317985886683179

`A186971(A077017(n+2))`
-/

namespace A020900.P10963317985886683179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186971 (A077017 (n + 2)).toNat

end

end A020900.P10963317985886683179

namespace A020900

/-- `A186971(A077017(n+2))` -/
def P10963317985886683179.Spec : Prop :=
  ∀ n, P10963317985886683179.a n = A020900 (n + 1)

end A020900

/-!
# A020901: Greatest k such that k-th prime < 3 times n-th prime.

The programs for A020901, the canonical program `A020901.P13099463135205159022` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020901 has offset 1).

The definition of A020901 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020901.P13099463135205159022

`A000720(3*A000040(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020901

/-- `A000720(3*A000040(n+1))` -/
def P13099463135205159022.Spec : Prop :=
  ∀ n, P13099463135205159022.a n = A020901 (n + 1)

theorem P13099463135205159022.correct : P13099463135205159022.Spec := by
  intro n
  simp only [A020901, Nat.add_sub_cancel]

end A020901

/-! ## A020901.P15662766471142147317

`A101344(n+1)+1+n`
-/

namespace A020901.P15662766471142147317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101344 (n + 1) + (1 + n : ℤ)

end

end A020901.P15662766471142147317

namespace A020901

/-- `A101344(n+1)+1+n` -/
def P15662766471142147317.Spec : Prop :=
  ∀ n, P15662766471142147317.a n = A020901 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15662766471142147317.correct : P15662766471142147317.Spec := by
  intro n
  simp only [A020901, Nat.add_sub_cancel, A020901.P15662766471142147317.a, A020901.P13099463135205159022.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A101344, A101344.P7650550059139729787.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020901

/-! ## A020901.P9573802560801275256

`A298864(1+n)-(1+n)`
-/

namespace A020901.P9573802560801275256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298864 (1 + n) - (1 + n : ℤ)

end

end A020901.P9573802560801275256

namespace A020901

/-- `A298864(1+n)-(1+n)` -/
def P9573802560801275256.Spec : Prop :=
  ∀ n, P9573802560801275256.a n = A020901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9573802560801275256.correct : P9573802560801275256.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020901] [A020901.P9573802560801275256.a, A020901.P13099463135205159022.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A298864, A298864.P249616327635384555.a]

end A020901

/-! ## A020901.P4467813260095265432

`A000720(A001748(1+n))`
-/

namespace A020901.P4467813260095265432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A001748 (1 + n)).toNat

end

end A020901.P4467813260095265432

namespace A020901

/-- `A000720(A001748(1+n))` -/
def P4467813260095265432.Spec : Prop :=
  ∀ n, P4467813260095265432.a n = A020901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4467813260095265432.correct : P4467813260095265432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020901] [A020901.P4467813260095265432.a, A020901.P13099463135205159022.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001748, A001748.P16019639290970068825.a]

end A020901

/-! ## A020901.P14191968069029018297

`A100637(A006093(n+1))`
-/

namespace A020901.P14191968069029018297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100637 (A006093 (n + 1)).toNat

end

end A020901.P14191968069029018297

namespace A020901

/-- `A100637(A006093(n+1))` -/
def P14191968069029018297.Spec : Prop :=
  ∀ n, P14191968069029018297.a n = A020901 (n + 1)

end A020901

/-! ## A020901.P736411174029155673

`A003963(A370008(n+1))`
-/

namespace A020901.P736411174029155673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A370008 (n + 1)).toNat

end

end A020901.P736411174029155673

namespace A020901

/-- `A003963(A370008(n+1))` -/
def P736411174029155673.Spec : Prop :=
  ∀ n, P736411174029155673.a n = A020901 (n + 1)

end A020901

/-! ## A020901.P7195055481905982876

`A061009(A112773(n+2))`
-/

namespace A020901.P7195055481905982876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061009 (A112773 (n + 2)).toNat

end

end A020901.P7195055481905982876

namespace A020901

/-- `A061009(A112773(n+2))` -/
def P7195055481905982876.Spec : Prop :=
  ∀ n, P7195055481905982876.a n = A020901 (n + 1)

end A020901

/-! ## A020901.P6225416894829315829

`A033270(A370009(n+1))`
-/

namespace A020901.P6225416894829315829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A370009 (n + 1)).toNat

end

end A020901.P6225416894829315829

namespace A020901

/-- `A033270(A370009(n+1))` -/
def P6225416894829315829.Spec : Prop :=
  ∀ n, P6225416894829315829.a n = A020901 (n + 1)

end A020901

/-! ## A020901.P7234792829461057946

`A056172(A330410(n+1))`
-/

namespace A020901.P7234792829461057946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056172 (A330410 (n + 1)).toNat

end

end A020901.P7234792829461057946

namespace A020901

/-- `A056172(A330410(n+1))` -/
def P7234792829461057946.Spec : Prop :=
  ∀ n, P7234792829461057946.a n = A020901 (n + 1)

end A020901

/-! ## A020901.P6895506618899744181

`A284061(A089071(n+1))`
-/

namespace A020901.P6895506618899744181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284061 (A089071 (n + 1)).toNat

end

end A020901.P6895506618899744181

namespace A020901

/-- `A284061(A089071(n+1))` -/
def P6895506618899744181.Spec : Prop :=
  ∀ n, P6895506618899744181.a n = A020901 (n + 1)

end A020901

/-! ## A020901.P12355399643722864039

`A055679(A138636(n+1))`
-/

namespace A020901.P12355399643722864039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (A138636 (n + 1)).toNat

end

end A020901.P12355399643722864039

namespace A020901

/-- `A055679(A138636(n+1))` -/
def P12355399643722864039.Spec : Prop :=
  ∀ n, P12355399643722864039.a n = A020901 (n + 1)

end A020901

/-!
# A020903: Lim f(f(...f(n))) where f is the fractal sequence given by f(n)=A002260(n+1).

The programs for A020903, the canonical program `A020903.P2297164763483796865` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020903 has offset 1).

The definition of A020903 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020903.P2297164763483796865

`a(col(1+n))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020903

/-- `a(col(1+n))` -/
def P2297164763483796865.Spec : Prop :=
  ∀ n, (P2297164763483796865.a n : ℤ) = A020903 (n + 1)

theorem P2297164763483796865.correct : P2297164763483796865.Spec := by
  intro n
  simp only [A020903, Nat.add_sub_cancel]

end A020903

/-! ## A020903.P17859203741139691389

`a(n+1-C(row(n+1)+1, 2))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P17859203741139691389
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n + 1 - Nat.choose (SequenceMachineLib.triRow (n + 1) + 1) 2)

end

end A020903.P17859203741139691389

namespace A020903

/-- `a(n+1-C(row(n+1)+1, 2))` -/
def P17859203741139691389.Spec : Prop :=
  ∀ n, (P17859203741139691389.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P13827196761739607555

`a(A048151(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P13827196761739607555
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A048151 (n + 1)).toNat

end

end A020903.P13827196761739607555

namespace A020903

/-- `a(A048151(n+1))` -/
def P13827196761739607555.Spec : Prop :=
  ∀ n, (P13827196761739607555.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P5839298948792017886

`a(log2(A059268(1+n)))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P5839298948792017886
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.roundAway (Real.logb 2 (A059268 (1 + n) : ℝ))).toNat

end

end A020903.P5839298948792017886

namespace A020903

/-- `a(log2(A059268(1+n)))` -/
def P5839298948792017886.Spec : Prop :=
  ∀ n, (P5839298948792017886.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P7065239848621690623

`a(A002260(2+n)-1)` with `a(0)=1, a(1)=2`
-/

namespace A020903.P7065239848621690623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A002260 (2 + n) - 1).toNat

end

end A020903.P7065239848621690623

namespace A020903

/-- `a(A002260(2+n)-1)` -/
def P7065239848621690623.Spec : Prop :=
  ∀ n, (P7065239848621690623.a n : ℤ) = A020903 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7065239848621690623.correct : P7065239848621690623.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020903] [A020903.P7065239848621690623.a, A020903.P2297164763483796865.a] [A002260, A002260.P9170571874073898642.a]

end A020903

/-! ## A020903.P1960497959525919504

`a(A057554(2*n+3))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P1960497959525919504
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A057554 (2 * n + 3)).toNat

end

end A020903.P1960497959525919504

namespace A020903

/-- `a(A057554(2*n+3))` -/
def P1960497959525919504.Spec : Prop :=
  ∀ n, (P1960497959525919504.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P7917622812671545642

`a(A002260(n+1)%A002260(n+2))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P7917622812671545642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (Int.tmod (A002260 (n + 1)) (A002260 (n + 2))).toNat

end

end A020903.P7917622812671545642

namespace A020903

/-- `a(A002260(n+1)%A002260(n+2))` -/
def P7917622812671545642.Spec : Prop :=
  ∀ n, (P7917622812671545642.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P9965137367539589030

`a(A002262(1+n))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P9965137367539589030
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A002262 (1 + n)).toNat

end

end A020903.P9965137367539589030

namespace A020903

/-- `a(A002262(1+n))` -/
def P9965137367539589030.Spec : Prop :=
  ∀ n, (P9965137367539589030.a n : ℤ) = A020903 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9965137367539589030.correct : P9965137367539589030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020903] [A020903.P9965137367539589030.a, A020903.P2297164763483796865.a] [A002262, A002262.P17823619022233514403.a]

end A020903

/-! ## A020903.P6486298514763666386

`a(A004526(A158405(n+2)))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P6486298514763666386
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A004526 (A158405 (n + 2)).toNat).toNat

end

end A020903.P6486298514763666386

namespace A020903

/-- `a(A004526(A158405(n+2)))` -/
def P6486298514763666386.Spec : Prop :=
  ∀ n, (P6486298514763666386.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P3074101123239915803

`a(A000720(A037126(n+2)-1))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P3074101123239915803
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A000720 (A037126 (n + 2) - 1).toNat).toNat

end

end A020903.P3074101123239915803

namespace A020903

/-- `a(A000720(A037126(n+2)-1))` -/
def P3074101123239915803.Spec : Prop :=
  ∀ n, (P3074101123239915803.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P5957775270324939064

`a(A026100(A026098(n+2))-1)` with `a(0)=1, a(1)=2`
-/

namespace A020903.P5957775270324939064
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A026100 (A026098 (n + 2)).toNat - 1).toNat

end

end A020903.P5957775270324939064

namespace A020903

/-- `a(A026100(A026098(n+2))-1)` -/
def P5957775270324939064.Spec : Prop :=
  ∀ n, (P5957775270324939064.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P13887099936241747894

`a(A057555(2*(n+1)+1)-1)` with `a(0)=1, a(1)=2`
-/

namespace A020903.P13887099936241747894
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A057555 (2 * (n + 1) + 1) - 1).toNat

end

end A020903.P13887099936241747894

namespace A020903

/-- `a(A057555(2*(n+1)+1)-1)` -/
def P13887099936241747894.Spec : Prop :=
  ∀ n, (P13887099936241747894.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P8688663781910380636

`a(A053186(A064801(n+2)))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P8688663781910380636
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A053186 (A064801 (n + 2)).toNat).toNat

end

end A020903.P8688663781910380636

namespace A020903

/-- `a(A053186(A064801(n+2)))` -/
def P8688663781910380636.Spec : Prop :=
  ∀ n, (P8688663781910380636.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P2832095725541774261

`a(A163326(A163328(n+1)))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P2832095725541774261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A163326 (A163328 (n + 1)).toNat).toNat

end

end A020903.P2832095725541774261

namespace A020903

/-- `a(A163326(A163328(n+1)))` -/
def P2832095725541774261.Spec : Prop :=
  ∀ n, (P2832095725541774261.a n : ℤ) = A020903 (n + 1)

end A020903

/-! ## A020903.P6989620079513836923

`a(A079070(A048645(n+2)))` with `a(0)=1, a(1)=2`
-/

namespace A020903.P6989620079513836923
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A079070 (A048645 (n + 2)).toNat).toNat

end

end A020903.P6989620079513836923

namespace A020903

/-- `a(A079070(A048645(n+2)))` -/
def P6989620079513836923.Spec : Prop :=
  ∀ n, (P6989620079513836923.a n : ℤ) = A020903 (n + 1)

end A020903

/-!
# A020904: Positions of 2 in A020903; complement of A191777.

The programs for A020904, the canonical program `A020904.P17561794660568718524` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020904 has offset 1).

The definition of A020904 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020904.P16316520786594488578

`eq[0, a(col(n)+1)/2]` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A020904.P16316520786594488578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 0] fun n f2 =>
  f2 (SequenceMachineLib.triCol n + 1) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A020904.P16316520786594488578

namespace A020904

/-- `eq[0, a(col(n)+1)/2]` -/
def P16316520786594488578.Spec : Prop :=
  ∀ n, (P16316520786594488578.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P17561794660568718524

`eq[1, sqrt(a(col(n)+1))]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020904

/-- `eq[1, sqrt(a(col(n)+1))]` -/
def P17561794660568718524.Spec : Prop :=
  ∀ n, (P17561794660568718524.a n : ℤ) = A020904 (n + 1)

theorem P17561794660568718524.correct : P17561794660568718524.Spec := by
  intro n
  simp only [A020904, Nat.add_sub_cancel]

end A020904

/-! ## A020904.P8247086289877605122

`lt[2, 18*a(col(n)+1)]` with `a(0)=0, a(1)=-1, a(2)=3`
-/

namespace A020904.P8247086289877605122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 3] fun n f2 =>
  18 * f2 (SequenceMachineLib.triCol n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A020904.P8247086289877605122

namespace A020904

/-- `lt[2, 18*a(col(n)+1)]` -/
def P8247086289877605122.Spec : Prop :=
  ∀ n, (P8247086289877605122.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P13059033353602230593

`lt[12/a(col(n)+1), 1]` with `a(0)=24, a(1)=1, a(2)=-7`
-/

namespace A020904.P13059033353602230593
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [24, 1, -7] fun n f1 =>
  12 / f1 (SequenceMachineLib.triCol n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A020904.P13059033353602230593

namespace A020904

/-- `lt[12/a(col(n)+1), 1]` -/
def P13059033353602230593.Spec : Prop :=
  ∀ n, (P13059033353602230593.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P7359499436731449330

`eq[0, 2*a(col(n)+1)]` with `a(0)=1, a(1)=1, a(2)=0, a(3)=-1, a(4)=0`
-/

namespace A020904.P7359499436731449330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, -1, 0] fun n f2 =>
  2 * f2 (SequenceMachineLib.triCol n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020904.P7359499436731449330

namespace A020904

/-- `eq[0, 2*a(col(n)+1)]` -/
def P7359499436731449330.Spec : Prop :=
  ∀ n, (P7359499436731449330.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P10307493443022646052

`eq[1, ((2-a(col(n)+1))%3)²]` with `a(0)=2, a(1)=-1, a(2)=1`
-/

namespace A020904.P10307493443022646052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, -1, 1] fun n f2 =>
  Int.tmod (2 - f2 (SequenceMachineLib.triCol n + 1)) 3 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020904.P10307493443022646052

namespace A020904

/-- `eq[1, ((2-a(col(n)+1))%3)²]` -/
def P10307493443022646052.Spec : Prop :=
  ∀ n, (P10307493443022646052.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P13470662510652450979

`lt[1, A020903(col(n)+1)]`
-/

namespace A020904.P13470662510652450979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (SequenceMachineLib.triCol n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A020904.P13470662510652450979

namespace A020904

/-- `lt[1, A020903(col(n)+1)]` -/
def P13470662510652450979.Spec : Prop :=
  ∀ n, (P13470662510652450979.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P814569243415839782

`∑[runs[A191777(n+1)-n]+1]`
-/

namespace A020904.P814569243415839782
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191777 (n + 1) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020904.P814569243415839782

namespace A020904

/-- `∑[runs[A191777(n+1)-n]+1]` -/
def P814569243415839782.Spec : Prop :=
  ∀ n, (P814569243415839782.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P1504925668642329860

`lt[1, A020903(A002260(n+1))]`
-/

namespace A020904.P1504925668642329860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (A002260 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A020904.P1504925668642329860

namespace A020904

/-- `lt[1, A020903(A002260(n+1))]` -/
def P1504925668642329860.Spec : Prop :=
  ∀ n, (P1504925668642329860.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P2653649324048389541

`lt[1, A020903(n+1)]+1`
-/

namespace A020904.P2653649324048389541
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A020904.P2653649324048389541

namespace A020904

/-- `lt[1, A020903(n+1)]+1` -/
def P2653649324048389541.Spec : Prop :=
  ∀ n, (P2653649324048389541.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P17173955265032800658

`eq[2, A020903(n+2)]+2`
-/

namespace A020904.P17173955265032800658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A020904.P17173955265032800658

namespace A020904

/-- `eq[2, A020903(n+2)]+2` -/
def P17173955265032800658.Spec : Prop :=
  ∀ n, (P17173955265032800658.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P10270325120917510670

`eq[2, A020903(A028310(n))]`
-/

namespace A020904.P10270325120917510670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020904.P10270325120917510670

namespace A020904

/-- `eq[2, A020903(A028310(n))]` -/
def P10270325120917510670.Spec : Prop :=
  ∀ n, (P10270325120917510670.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P3574684062934700260

`A020725(eq[2, A020903(n+1)])`
-/

namespace A020904.P3574684062934700260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A020904.P3574684062934700260

namespace A020904

/-- `A020725(eq[2, A020903(n+1)])` -/
def P3574684062934700260.Spec : Prop :=
  ∀ n, P3574684062934700260.a n = A020904 (n + 1)

end A020904

/-! ## A020904.P15033429123750725127

`eq[2, A020903(A000007(n)+n)]`
-/

namespace A020904.P15033429123750725127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020904.P15033429123750725127

namespace A020904

/-- `eq[2, A020903(A000007(n)+n)]` -/
def P15033429123750725127.Spec : Prop :=
  ∀ n, (P15033429123750725127.a n : ℤ) = A020904 (n + 1)

end A020904

/-! ## A020904.P1641595982513852230

`eq[2, A020903(A007401(n+1))]`
-/

namespace A020904.P1641595982513852230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020903 (A007401 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020904.P1641595982513852230

namespace A020904

/-- `eq[2, A020903(A007401(n+1))]` -/
def P1641595982513852230.Spec : Prop :=
  ∀ n, (P1641595982513852230.a n : ℤ) = A020904 (n + 1)

end A020904

/-!
# A020905: Sum of n plus its prime factors associated with A020700.

The programs for A020905, there is no canonical definition to state claims against.
-/

/-! ## A020905.P5108971703994372206

`A020700(n+1)+A001414(A020700(n+1))`
-/

namespace A020905.P5108971703994372206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020700 (n + 1) + A001414 (A020700 (n + 1)).toNat

end

end A020905.P5108971703994372206

/-! ## A020905.P9595776706237535016

`A075254(A020700(1+n))`
-/

namespace A020905.P9595776706237535016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075254 (A020700 (1 + n)).toNat

end

end A020905.P9595776706237535016

/-!
# A020906: Triangle where n-th row is the first n terms of the sequence in reverse order, starting with a(1) = 1 and a(2) = 2.

The programs for A020906, the canonical program `A020906.P9041250250638292646` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020906 has offset 1).

The definition of A020906 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020906.P8517012436394366426

`a(row(n)-col(n))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P8517012436394366426
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A020906.P8517012436394366426

namespace A020906

/-- `a(row(n)-col(n))` -/
def P8517012436394366426.Spec : Prop :=
  ∀ n, (P8517012436394366426.a n : ℤ) = A020906 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8517012436394366426.correct : P8517012436394366426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020906] [A020906.P8517012436394366426.a, A020906.P9041250250638292646.a] [A025581, A025581.P16112744757063613497.a]

end A020906

/-! ## A020906.P10670666733717495370

`a(C(∑[row(T(n-1,k))], 2)-(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P10670666733717495370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  SequenceMachineLib.triRow (SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 - (n + 1))

end

end A020906.P10670666733717495370

namespace A020906

/-- `a(C(∑[row(T(n-1,k))], 2)-(n+1))` -/
def P10670666733717495370.Spec : Prop :=
  ∀ n, (P10670666733717495370.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P733050419809326849

`a(C(2+row(n), 2)-(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P733050419809326849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (Nat.choose (2 + SequenceMachineLib.triRow n) 2 - (n + 1))

end

end A020906.P733050419809326849

namespace A020906

/-- `a(C(2+row(n), 2)-(n+1))` -/
def P733050419809326849.Spec : Prop :=
  ∀ n, (P733050419809326849.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P14894326577415377336

`a(comp[∑[n]]-n-2-col(n))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P14894326577415377336
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ) - 2 - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A020906.P14894326577415377336

namespace A020906

/-- `a(comp[∑[n]]-n-2-col(n))` -/
def P14894326577415377336.Spec : Prop :=
  ∀ n, (P14894326577415377336.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P2986406436910260075

`a(C(comp[∑[n]]-n, 2)-(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P2986406436910260075
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - (n + 1))

end

end A020906.P2986406436910260075

namespace A020906

/-- `a(C(comp[∑[n]]-n, 2)-(n+1))` -/
def P2986406436910260075.Spec : Prop :=
  ∀ n, (P2986406436910260075.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P1954964464653425756

`a(C(comp[∑[n]]-n, 2)-n-1)` with `a(0)=1, a(1)=2`
-/

namespace A020906.P1954964464653425756
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) - 1).toNat

end

end A020906.P1954964464653425756

namespace A020906

/-- `a(C(comp[∑[n]]-n, 2)-n-1)` -/
def P1954964464653425756.Spec : Prop :=
  ∀ n, (P1954964464653425756.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P698007792204142317

`a((row(n)*(col(n)+1))%(row(n)+1))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P698007792204142317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.triRow n * (SequenceMachineLib.triCol n + 1) % (SequenceMachineLib.triRow n + 1))

end

end A020906.P698007792204142317

namespace A020906

/-- `a((row(n)*(col(n)+1))%(row(n)+1))` -/
def P698007792204142317.Spec : Prop :=
  ∀ n, (P698007792204142317.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P9041250250638292646

`a(A025581(n))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020906

/-- `a(A025581(n))` -/
def P9041250250638292646.Spec : Prop :=
  ∀ n, (P9041250250638292646.a n : ℤ) = A020906 (n + 1)

theorem P9041250250638292646.correct : P9041250250638292646.Spec := by
  intro n
  simp only [A020906, Nat.add_sub_cancel]

end A020906

/-! ## A020906.P16122048378897355210

`A283683(1+n)+1`
-/

namespace A020906.P16122048378897355210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283683 (1 + n) + 1

end

end A020906.P16122048378897355210

namespace A020906

/-- `A283683(1+n)+1` -/
def P16122048378897355210.Spec : Prop :=
  ∀ n, P16122048378897355210.a n = A020906 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16122048378897355210.correct : P16122048378897355210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020906] [A020906.P16122048378897355210.a, A020906.P9041250250638292646.a] [A025581, A025581.P16112744757063613497.a, A283683, A283683.P9744256243260942993.a]

end A020906

/-! ## A020906.P4138346278953887621

`a(log2(A130321(n)))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P4138346278953887621
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.roundAway (Real.logb 2 (A130321 n : ℝ))).toNat

end

end A020906.P4138346278953887621

namespace A020906

/-- `a(log2(A130321(n)))` -/
def P4138346278953887621.Spec : Prop :=
  ∀ n, (P4138346278953887621.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P11200898754051331243

`a(val(A036561(n), 2))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P11200898754051331243
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.valuation (A036561 n).toNat 2)

end

end A020906.P11200898754051331243

namespace A020906

/-- `a(val(A036561(n), 2))` -/
def P11200898754051331243.Spec : Prop :=
  ∀ n, (P11200898754051331243.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P10685975763759415014

`a(val(A054582(n), 2))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P10685975763759415014
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.valuation (A054582 n).toNat 2)

end

end A020906.P10685975763759415014

namespace A020906

/-- `a(val(A054582(n), 2))` -/
def P10685975763759415014.Spec : Prop :=
  ∀ n, (P10685975763759415014.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P8444804317764915011

`a(floor(log2(A130330(n))))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P8444804317764915011
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (Nat.log 2 (A130330 n).toNat)

end

end A020906.P8444804317764915011

namespace A020906

/-- `a(floor(log2(A130330(n))))` -/
def P8444804317764915011.Spec : Prop :=
  ∀ n, (P8444804317764915011.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P16274209782638912268

`a(sqrt(A095831(n+1)))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P16274209782638912268
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.roundAway (Real.sqrt (A095831 (n + 1) : ℝ))).toNat

end

end A020906.P16274209782638912268

namespace A020906

/-- `a(sqrt(A095831(n+1)))` -/
def P16274209782638912268.Spec : Prop :=
  ∀ n, (P16274209782638912268.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P12770157356209538577

`a(A004736(n+1)-1)` with `a(0)=1, a(1)=2`
-/

namespace A020906.P12770157356209538577
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A004736 (n + 1) - 1).toNat

end

end A020906.P12770157356209538577

namespace A020906

/-- `a(A004736(n+1)-1)` -/
def P12770157356209538577.Spec : Prop :=
  ∀ n, (P12770157356209538577.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P793392468704194179

`a(A057554(2*(n+1)))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P793392468704194179
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A057554 (2 * (n + 1))).toNat

end

end A020906.P793392468704194179

namespace A020906

/-- `a(A057554(2*(n+1)))` -/
def P793392468704194179.Spec : Prop :=
  ∀ n, (P793392468704194179.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P6139886045519457584

`char[A020907(n+1)-1]+1`
-/

namespace A020906.P6139886045519457584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020907 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 1

end

end A020906.P6139886045519457584

namespace A020906

/-- `char[A020907(n+1)-1]+1` -/
def P6139886045519457584.Spec : Prop :=
  ∀ n, (P6139886045519457584.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P2257595087076309870

`a(A000217(round(sqrt(2*n+1)))-(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P2257595087076309870
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A000217 (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))).toNat - (n + 1 : ℤ)).toNat

end

end A020906.P2257595087076309870

namespace A020906

/-- `a(A000217(round(sqrt(2*n+1)))-(n+1))` -/
def P2257595087076309870.Spec : Prop :=
  ∀ n, (P2257595087076309870.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P17246218030699789339

`a(round(sqrt(2*n+1))-A002260(n+1))` with `a(0)=1, a(1)=2`
-/

namespace A020906.P17246218030699789339
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - A002260 (n + 1)).toNat

end

end A020906.P17246218030699789339

namespace A020906

/-- `a(round(sqrt(2*n+1))-A002260(n+1))` -/
def P17246218030699789339.Spec : Prop :=
  ∀ n, (P17246218030699789339.a n : ℤ) = A020906 (n + 1)

end A020906

/-! ## A020906.P5037823364049899931

`a(A000096(A003056(n))-n)` with `a(0)=1, a(1)=2`
-/

namespace A020906.P5037823364049899931
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (A000096 (A003056 n).toNat - (n : ℤ)).toNat

end

end A020906.P5037823364049899931

namespace A020906

/-- `a(A000096(A003056(n))-n)` -/
def P5037823364049899931.Spec : Prop :=
  ∀ n, (P5037823364049899931.a n : ℤ) = A020906 (n + 1)

end A020906

/-!
# A020907: Position of n-th 2 in A020906.

The programs for A020907, the canonical program `A020907.P15180140038218201418` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020907 has offset 1).

The definition of A020907 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020907.P15180140038218201418

`lt[1+a(row(n)-col(n)), 3]+1` with `a(0)=3, a(1)=-2`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020907

/-- `lt[1+a(row(n)-col(n)), 3]+1` -/
def P15180140038218201418.Spec : Prop :=
  ∀ n, (P15180140038218201418.a n : ℤ) = A020907 (n + 1)

theorem P15180140038218201418.correct : P15180140038218201418.Spec := by
  intro n
  simp only [A020907, Nat.add_sub_cancel]

end A020907

/-! ## A020907.P12480847434171713379

`∑[A283325(1+n)+1]`
-/

namespace A020907.P12480847434171713379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283325 (1 + n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020907.P12480847434171713379

namespace A020907

/-- `∑[A283325(1+n)+1]` -/
def P12480847434171713379.Spec : Prop :=
  ∀ n, P12480847434171713379.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P5328483034102433607

`eq[1, A283683(n+1)]+1`
-/

namespace A020907.P5328483034102433607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283683 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A020907.P5328483034102433607

namespace A020907

/-- `eq[1, A283683(n+1)]+1` -/
def P5328483034102433607.Spec : Prop :=
  ∀ n, (P5328483034102433607.a n : ℤ) = A020907 (n + 1)

end A020907

/-! ## A020907.P8181476001133049554

`filter[A344180(n), A283683(#)]`
-/

namespace A020907.P8181476001133049554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P8181476001133049554

namespace A020907

/-- `filter[A344180(n), A283683(#)]` -/
def P8181476001133049554.Spec : Prop :=
  ∀ n, P8181476001133049554.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P5749018421922955716

`eq[1, A283683(A066182(n+1))]`
-/

namespace A020907.P5749018421922955716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283683 (A066182 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020907.P5749018421922955716

namespace A020907

/-- `eq[1, A283683(A066182(n+1))]` -/
def P5749018421922955716.Spec : Prop :=
  ∀ n, (P5749018421922955716.a n : ℤ) = A020907 (n + 1)

end A020907

/-! ## A020907.P1182364953507494999

`filter[A066182(n+1), A283683(#)]`
-/

namespace A020907.P1182364953507494999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066182 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P1182364953507494999

namespace A020907

/-- `filter[A066182(n+1), A283683(#)]` -/
def P1182364953507494999.Spec : Prop :=
  ∀ n, P1182364953507494999.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P15034831894648998724

`lt[acot(A038566(n+1)), A283683(n+1)]+1`
-/

namespace A020907.P15034831894648998724
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A038566 (n + 1) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283683 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n + 1

end

end A020907.P15034831894648998724

namespace A020907

/-- `lt[acot(A038566(n+1)), A283683(n+1)]+1` -/
def P15034831894648998724.Spec : Prop :=
  ∀ n, (P15034831894648998724.a n : ℤ) = A020907 (n + 1)

end A020907

/-! ## A020907.P10105496719291646746

`filter[A014132(n+1), A283683(#)]`
-/

namespace A020907.P10105496719291646746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014132 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P10105496719291646746

namespace A020907

/-- `filter[A014132(n+1), A283683(#)]` -/
def P10105496719291646746.Spec : Prop :=
  ∀ n, P10105496719291646746.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P15999983492709877438

`filter[A181133(n+1), A283683(#)]`
-/

namespace A020907.P15999983492709877438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P15999983492709877438

namespace A020907

/-- `filter[A181133(n+1), A283683(#)]` -/
def P15999983492709877438.Spec : Prop :=
  ∀ n, P15999983492709877438.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P17584159723694252085

`filter[A035254(n+2), A283683(#)]`
-/

namespace A020907.P17584159723694252085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035254 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P17584159723694252085

namespace A020907

/-- `filter[A035254(n+2), A283683(#)]` -/
def P17584159723694252085.Spec : Prop :=
  ∀ n, P17584159723694252085.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P10237720834696480498

`filter[A183218(n+1), A283683(#)]`
-/

namespace A020907.P10237720834696480498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183218 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P10237720834696480498

namespace A020907

/-- `filter[A183218(n+1), A283683(#)]` -/
def P10237720834696480498.Spec : Prop :=
  ∀ n, P10237720834696480498.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P12991709846870047608

`filter[A183301(n+1), A283683(#)]`
-/

namespace A020907.P12991709846870047608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183301 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P12991709846870047608

namespace A020907

/-- `filter[A183301(n+1), A283683(#)]` -/
def P12991709846870047608.Spec : Prop :=
  ∀ n, P12991709846870047608.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P15469167781425870312

`filter[A062289(n+1), A283683(#)]`
-/

namespace A020907.P15469167781425870312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062289 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P15469167781425870312

namespace A020907

/-- `filter[A062289(n+1), A283683(#)]` -/
def P15469167781425870312.Spec : Prop :=
  ∀ n, P15469167781425870312.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P1758617440649910218

`filter[A057717(n+1), A283683(#)]`
-/

namespace A020907.P1758617440649910218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057717 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P1758617440649910218

namespace A020907

/-- `filter[A057717(n+1), A283683(#)]` -/
def P1758617440649910218.Spec : Prop :=
  ∀ n, P1758617440649910218.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P17324384256392227847

`filter[A065190(n+1), A283683(#)]`
-/

namespace A020907.P17324384256392227847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P17324384256392227847

namespace A020907

/-- `filter[A065190(n+1), A283683(#)]` -/
def P17324384256392227847.Spec : Prop :=
  ∀ n, P17324384256392227847.a n = A020907 (n + 1)

end A020907

/-! ## A020907.P4828738331991115759

`fp[A339332(n+1)]+1`
-/

namespace A020907.P4828738331991115759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339332 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A020907.P4828738331991115759

namespace A020907

/-- `fp[A339332(n+1)]+1` -/
def P4828738331991115759.Spec : Prop :=
  ∀ n, (P4828738331991115759.a n : ℤ) = A020907 (n + 1)

end A020907

/-! ## A020907.P1140321056818984673

`lt[1, A020906(n+1)]+1`
-/

namespace A020907.P1140321056818984673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020906 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A020907.P1140321056818984673

namespace A020907

/-- `lt[1, A020906(n+1)]+1` -/
def P1140321056818984673.Spec : Prop :=
  ∀ n, (P1140321056818984673.a n : ℤ) = A020907 (n + 1)

end A020907

/-! ## A020907.P16755920166558493703

`lt[-1, 5*a(A025581(n))]+1` with `a(0)=-6, a(1)=4`
-/

namespace A020907.P16755920166558493703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-6, 4] fun n f2 =>
  5 * f2 (A025581 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A020907.P16755920166558493703

namespace A020907

/-- `lt[-1, 5*a(A025581(n))]+1` -/
def P16755920166558493703.Spec : Prop :=
  ∀ n, (P16755920166558493703.a n : ℤ) = A020907 (n + 1)

end A020907

/-! ## A020907.P3708231812456701653

`eq[1, A283683(A080036(n))]`
-/

namespace A020907.P3708231812456701653
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283683 (A080036 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020907.P3708231812456701653

namespace A020907

/-- `eq[1, A283683(A080036(n))]` -/
def P3708231812456701653.Spec : Prop :=
  ∀ n, (P3708231812456701653.a n : ℤ) = A020907 (n + 1)

end A020907

/-! ## A020907.P5972371558395334105

`filter[A116966(n), A283683(#)]`
-/

namespace A020907.P5972371558395334105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116966 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A283683 (f1 j).toNat = 1) n)

end

end A020907.P5972371558395334105

namespace A020907

/-- `filter[A116966(n), A283683(#)]` -/
def P5972371558395334105.Spec : Prop :=
  ∀ n, P5972371558395334105.a n = A020907 (n + 1)

end A020907

/-!
# A020908: Number of terms in Zeckendorf representation of 2^n.

The programs for A020908, there is no canonical definition to state claims against.
-/

/-! ## A020908.P17550216585588262877

`A072649(A304101(2^n))-1`
-/

namespace A020908.P17550216585588262877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072649 (A304101 (2 ^ n)).toNat - 1

end

end A020908.P17550216585588262877

/-! ## A020908.P5038146330659581479

`Δ[A300836(2^n)]`
-/

namespace A020908.P5038146330659581479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300836 (2 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020908.P5038146330659581479

/-! ## A020908.P18158916817839954473

`Δ[record[A300836(A059268(n))]]`
-/

namespace A020908.P18158916817839954473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300836 (A059268 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020908.P18158916817839954473

/-! ## A020908.P617542270677202921

`Δ[record[A300836(A130321(n))]]`
-/

namespace A020908.P617542270677202921
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300836 (A130321 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020908.P617542270677202921

/-! ## A020908.P17605022430013157017

`A324905(2^n)`
-/

namespace A020908.P17605022430013157017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324905 (2 ^ n)

end

end A020908.P17605022430013157017

/-!
# A020909: Number of bits in the base-2 representation of the n-th Fibonacci number.

The programs for A020909, the canonical program `A020909.P9971739814397576493` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020909 has offset 1).

The definition of A020909 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020909.P9971739814397576493

`1+floor(log2(A000045(n+1)))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020909

/-- `1+floor(log2(A000045(n+1)))` -/
def P9971739814397576493.Spec : Prop :=
  ∀ n, (P9971739814397576493.a n : ℤ) = A020909 (n + 1)

theorem P9971739814397576493.correct : P9971739814397576493.Spec := by
  intro n
  simp only [A020909, Nat.add_sub_cancel]

end A020909

/-! ## A020909.P12363492695660075145

`A070939(A000045(n+1))`
-/

namespace A020909.P12363492695660075145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A000045 (n + 1)).toNat

end

end A020909.P12363492695660075145

namespace A020909

/-- `A070939(A000045(n+1))` -/
def P12363492695660075145.Spec : Prop :=
  ∀ n, P12363492695660075145.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P6008567765071857967

`2*A011373(n+1)-A350700(n+1)`
-/

namespace A020909.P6008567765071857967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A011373 (n + 1) - A350700 (n + 1)

end

end A020909.P6008567765071857967

namespace A020909

/-- `2*A011373(n+1)-A350700(n+1)` -/
def P6008567765071857967.Spec : Prop :=
  ∀ n, P6008567765071857967.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P13387591218025706654

`A059016(n+1)+A011373(n+1)`
-/

namespace A020909.P13387591218025706654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059016 (n + 1) + A011373 (n + 1)

end

end A020909.P13387591218025706654

namespace A020909

/-- `A059016(n+1)+A011373(n+1)` -/
def P13387591218025706654.Spec : Prop :=
  ∀ n, P13387591218025706654.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P7212432546007777832

`A350700(n+1)+2*A059016(n+1)`
-/

namespace A020909.P7212432546007777832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350700 (n + 1) + 2 * A059016 (n + 1)

end

end A020909.P7212432546007777832

namespace A020909

/-- `A350700(n+1)+2*A059016(n+1)` -/
def P7212432546007777832.Spec : Prop :=
  ∀ n, P7212432546007777832.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P10388172817871213831

`ceil(log2(A001611(n+1)))`
-/

namespace A020909.P10388172817871213831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A001611 (n + 1) : ℝ)⌉

end

end A020909.P10388172817871213831

namespace A020909

/-- `ceil(log2(A001611(n+1)))` -/
def P10388172817871213831.Spec : Prop :=
  ∀ n, P10388172817871213831.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P372377697898457124

`ceil(log2(A336030(n+2)))`
-/

namespace A020909.P372377697898457124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A336030 (n + 2) : ℝ)⌉

end

end A020909.P372377697898457124

namespace A020909

/-- `ceil(log2(A336030(n+2)))` -/
def P372377697898457124.Spec : Prop :=
  ∀ n, P372377697898457124.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P12415410466842510330

`ceil(log2(A212804(n+2)+1))`
-/

namespace A020909.P12415410466842510330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A212804 (n + 2) + 1 : ℝ)⌉

end

end A020909.P12415410466842510330

namespace A020909

/-- `ceil(log2(A212804(n+2)+1))` -/
def P12415410466842510330.Spec : Prop :=
  ∀ n, P12415410466842510330.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P18411654707625782796

`floor(log2(A000071(n+1)+1))+1`
-/

namespace A020909.P18411654707625782796
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A000071 (n + 1) + 1).toNat + 1

end

end A020909.P18411654707625782796

namespace A020909

/-- `floor(log2(A000071(n+1)+1))+1` -/
def P18411654707625782796.Spec : Prop :=
  ∀ n, (P18411654707625782796.a n : ℤ) = A020909 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18411654707625782796.correct : P18411654707625782796.Spec := by
  intro n
  simp only [A020909, Nat.add_sub_cancel, A020909.P18411654707625782796.a, A020909.P9971739814397576493.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020909

/-! ## A020909.P16989449755533448441

`ceil(log2(A000045(2*n+1-n)+1))`
-/

namespace A020909.P16989449755533448441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A000045 ((2 * n : ℤ) + (1 - (n : ℤ))).toNat + 1 : ℝ)⌉

end

end A020909.P16989449755533448441

namespace A020909

/-- `ceil(log2(A000045(2*n+1-n)+1))` -/
def P16989449755533448441.Spec : Prop :=
  ∀ n, P16989449755533448441.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P17779194984716120140

`ceil(log2(A016068(n)+A000045(n+1)))`
-/

namespace A020909.P17779194984716120140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A016068 n + A000045 (n + 1) : ℝ)⌉

end

end A020909.P17779194984716120140

namespace A020909

/-- `ceil(log2(A016068(n)+A000045(n+1)))` -/
def P17779194984716120140.Spec : Prop :=
  ∀ n, P17779194984716120140.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P16473548722518163134

`ceil(log2(A001222(n+2)+A000045(n+1)))`
-/

namespace A020909.P16473548722518163134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A001222 (n + 2) + A000045 (n + 1) : ℝ)⌉

end

end A020909.P16473548722518163134

namespace A020909

/-- `ceil(log2(A001222(n+2)+A000045(n+1)))` -/
def P16473548722518163134.Spec : Prop :=
  ∀ n, P16473548722518163134.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P9373846136416028405

`round(log2(A293419(n+1)))`
-/

namespace A020909.P9373846136416028405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.logb 2 (A293419 (n + 1) : ℝ))

end

end A020909.P9373846136416028405

namespace A020909

/-- `round(log2(A293419(n+1)))` -/
def P9373846136416028405.Spec : Prop :=
  ∀ n, P9373846136416028405.a n = A020909 (n + 1)

end A020909

/-! ## A020909.P2739381072056188638

`floor(log2(∑[a(n-2)+a(n-1)]))` with `a(0)=2, a(1)=0`
-/

namespace A020909.P2739381072056188638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 0] fun n f1 =>
  f1 (n - 2) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A020909.P2739381072056188638

namespace A020909

/-- `floor(log2(∑[a(n-2)+a(n-1)]))` -/
def P2739381072056188638.Spec : Prop :=
  ∀ n, (P2739381072056188638.a n : ℤ) = A020909 (n + 1)

end A020909

/-! ## A020909.P9769890064405782618

`floor(log2(A001588(n+1)))`
-/

namespace A020909.P9769890064405782618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A001588 (n + 1)).toNat

end

end A020909.P9769890064405782618

namespace A020909

/-- `floor(log2(A001588(n+1)))` -/
def P9769890064405782618.Spec : Prop :=
  ∀ n, (P9769890064405782618.a n : ℤ) = A020909 (n + 1)

end A020909

/-! ## A020909.P12694866928257022829

`floor(log2(A001595(n)+1))`
-/

namespace A020909.P12694866928257022829
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A001595 n + 1).toNat

end

end A020909.P12694866928257022829

namespace A020909

/-- `floor(log2(A001595(n)+1))` -/
def P12694866928257022829.Spec : Prop :=
  ∀ n, (P12694866928257022829.a n : ℤ) = A020909 (n + 1)

end A020909

/-! ## A020909.P17686995121410108801

`floor(log2(A055389(n+1)))`
-/

namespace A020909.P17686995121410108801
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A055389 (n + 1)).toNat

end

end A020909.P17686995121410108801

namespace A020909

/-- `floor(log2(A055389(n+1)))` -/
def P17686995121410108801.Spec : Prop :=
  ∀ n, (P17686995121410108801.a n : ℤ) = A020909 (n + 1)

end A020909

/-! ## A020909.P3962495927306963280

`floor(log2(A166012(n+1)))`
-/

namespace A020909.P3962495927306963280
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A166012 (n + 1)).toNat

end

end A020909.P3962495927306963280

namespace A020909

/-- `floor(log2(A166012(n+1)))` -/
def P3962495927306963280.Spec : Prop :=
  ∀ n, (P3962495927306963280.a n : ℤ) = A020909 (n + 1)

end A020909

/-! ## A020909.P6196009431341810888

`floor(log2(A377368(n+1)))`
-/

namespace A020909.P6196009431341810888
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A377368 (n + 1)).toNat

end

end A020909.P6196009431341810888

namespace A020909

/-- `floor(log2(A377368(n+1)))` -/
def P6196009431341810888.Spec : Prop :=
  ∀ n, (P6196009431341810888.a n : ℤ) = A020909 (n + 1)

end A020909

/-! ## A020909.P5100226658619380810

`floor(log2(A006355(n+2)))`
-/

namespace A020909.P5100226658619380810
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A006355 (n + 2)).toNat

end

end A020909.P5100226658619380810

namespace A020909

/-- `floor(log2(A006355(n+2)))` -/
def P5100226658619380810.Spec : Prop :=
  ∀ n, (P5100226658619380810.a n : ℤ) = A020909 (n + 1)

end A020909

/-!
# A020911: Number of digits in the base 3 representation of n-th Fibonacci number.

The programs for A020911, the canonical program `A020911.P6460865529384626216` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020911 has offset 1).

The definition of A020911 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 480 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020911.P6460865529384626216

`floor(log(A000045(n+1))/log(3))+1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020911

/-- `floor(log(A000045(n+1))/log(3))+1` -/
def P6460865529384626216.Spec : Prop :=
  ∀ n, P6460865529384626216.a n = A020911 (n + 1)

theorem P6460865529384626216.correct : P6460865529384626216.Spec := by
  intro n
  simp only [A020911, Nat.add_sub_cancel]

end A020911

/-! ## A020911.P8869275533827178566

`ceil(log(A000071(n+1)+2)/log(3))`
-/

namespace A020911.P8869275533827178566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.log (A000071 (n + 1) + 2 : ℝ) / Real.log (3 : ℝ)⌉

end

end A020911.P8869275533827178566

namespace A020911

/-- `ceil(log(A000071(n+1)+2)/log(3))` -/
def P8869275533827178566.Spec : Prop :=
  ∀ n, P8869275533827178566.a n = A020911 (n + 1)

end A020911

/-! ## A020911.P5084012853726073651

`floor(log(A103609(2*(n+1)))/log(3))+1`
-/

namespace A020911.P5084012853726073651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A103609 (2 * (n + 1)) : ℝ) / Real.log (3 : ℝ)⌋ + 1

end

end A020911.P5084012853726073651

namespace A020911

/-- `floor(log(A103609(2*(n+1)))/log(3))+1` -/
def P5084012853726073651.Spec : Prop :=
  ∀ n, P5084012853726073651.a n = A020911 (n + 1)

end A020911

/-! ## A020911.P17504547035816924680

`A060384(A261585(A105566(n+2))+2*n)`
-/

namespace A020911.P17504547035816924680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060384 (A261585 (A105566 (n + 2)).toNat + (2 * n : ℤ)).toNat

end

end A020911.P17504547035816924680

namespace A020911

/-- `A060384(A261585(A105566(n+2))+2*n)` -/
def P17504547035816924680.Spec : Prop :=
  ∀ n, P17504547035816924680.a n = A020911 (n + 1)

end A020911

/-! ## A020911.P2591256042460487674

`A008621(A096603(n+1)-A008621(n))`
-/

namespace A020911.P2591256042460487674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A096603 (n + 1) - A008621 n).toNat

end

end A020911.P2591256042460487674

namespace A020911

/-- `A008621(A096603(n+1)-A008621(n))` -/
def P2591256042460487674.Spec : Prop :=
  ∀ n, P2591256042460487674.a n = A020911 (n + 1)

end A020911

/-! ## A020911.P15063842722724898842

`ceil(A008621(A001106(n))/A004277(n))`
-/

namespace A020911.P15063842722724898842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A008621 (A001106 n).toNat : ℚ) / (A004277 n : ℚ)⌉

end

end A020911.P15063842722724898842

namespace A020911

/-- `ceil(A008621(A001106(n))/A004277(n))` -/
def P15063842722724898842.Spec : Prop :=
  ∀ n, P15063842722724898842.a n = A020911 (n + 1)

end A020911

/-!
# A020912: Number of terms in base 4 representation of n-th Fibonacci number.

The programs for A020912, the canonical program `A020912.P8194692202757889230` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020912 has offset 1).

The definition of A020912 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020912.P8194692202757889230

`ceil(A020909(1+n)/2)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A020912

/-- `ceil(A020909(1+n)/2)` -/
def P8194692202757889230.Spec : Prop :=
  ∀ n, P8194692202757889230.a n = A020912 (n + 1)

theorem P8194692202757889230.correct : P8194692202757889230.Spec := by
  intro n
  simp only [A020912, Nat.add_sub_cancel]

end A020912

/-! ## A020912.P720565834537564250

`A065033(A020909(1+n))`
-/

namespace A020912.P720565834537564250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A020909 (1 + n)).toNat

end

end A020912.P720565834537564250

namespace A020912

/-- `A065033(A020909(1+n))` -/
def P720565834537564250.Spec : Prop :=
  ∀ n, P720565834537564250.a n = A020912 (n + 1)

end A020912

/-! ## A020912.P17110446013547695108

`A080513(floor(log2(A005252(n))))`
-/

namespace A020912.P17110446013547695108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (Nat.log 2 (A005252 n).toNat)

end

end A020912.P17110446013547695108

namespace A020912

/-- `A080513(floor(log2(A005252(n))))` -/
def P17110446013547695108.Spec : Prop :=
  ∀ n, P17110446013547695108.a n = A020912 (n + 1)

end A020912

/-! ## A020912.P6305164628093132852

`ceil(log2(sqrt(A001611(n+1))))`
-/

namespace A020912.P6305164628093132852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (Real.sqrt (A001611 (n + 1) : ℝ))⌉

end

end A020912.P6305164628093132852

namespace A020912

/-- `ceil(log2(sqrt(A001611(n+1))))` -/
def P6305164628093132852.Spec : Prop :=
  ∀ n, P6305164628093132852.a n = A020912 (n + 1)

end A020912

/-! ## A020912.P4204579095273472767

`floor(log2(sqrt(A000045(n+1))))+1`
-/

namespace A020912.P4204579095273472767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (Real.sqrt (A000045 (n + 1) : ℝ))⌋ + 1

end

end A020912.P4204579095273472767

namespace A020912

/-- `floor(log2(sqrt(A000045(n+1))))+1` -/
def P4204579095273472767.Spec : Prop :=
  ∀ n, P4204579095273472767.a n = A020912 (n + 1)

end A020912

/-! ## A020912.P6332255138439016993

`A008619(floor(log2(A052959(n))))`
-/

namespace A020912.P6332255138439016993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Nat.log 2 (A052959 n).toNat)

end

end A020912.P6332255138439016993

namespace A020912

/-- `A008619(floor(log2(A052959(n))))` -/
def P6332255138439016993.Spec : Prop :=
  ∀ n, P6332255138439016993.a n = A020912 (n + 1)

end A020912

/-!
# A020913: Number of terms in base 5 representation of Fibonacci(n).

The programs for A020913, the canonical program `A020913.P10594429487795552407` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020913 has offset 1).

The definition of A020913 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020913.P8387130205253341771

`A121902(xor(A000174(n), A167614(n+1)))`
-/

namespace A020913.P8387130205253341771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121902 (Int.xor (A000174 n) (A167614 (n + 1))).toNat

end

end A020913.P8387130205253341771

namespace A020913

/-- `A121902(xor(A000174(n), A167614(n+1)))` -/
def P8387130205253341771.Spec : Prop :=
  ∀ n, P8387130205253341771.a n = A020913 (n + 1)

end A020913

/-! ## A020913.P10594429487795552407

`A121902(A167614(1+n)+A008651(n))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020913

/-- `A121902(A167614(1+n)+A008651(n))` -/
def P10594429487795552407.Spec : Prop :=
  ∀ n, P10594429487795552407.a n = A020913 (n + 1)

theorem P10594429487795552407.correct : P10594429487795552407.Spec := by
  intro n
  simp only [A020913, Nat.add_sub_cancel]

end A020913

/-! ## A020913.P7671277720250215402

`ceil(A017581(n²)/A017305(4*n+3))`
-/

namespace A020913.P7671277720250215402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A017581 (n ^ 2) : ℚ) / (A017305 (4 * n + 3) : ℚ)⌉

end

end A020913.P7671277720250215402

namespace A020913

/-- `ceil(A017581(n²)/A017305(4*n+3))` -/
def P7671277720250215402.Spec : Prop :=
  ∀ n, P7671277720250215402.a n = A020913 (n + 1)

end A020913

/-! ## A020913.P6741338479215497262

`fp[log2(A126981(n))]`
-/

namespace A020913.P6741338479215497262
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A126981 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A020913.P6741338479215497262

namespace A020913

/-- `fp[log2(A126981(n))]` -/
def P6741338479215497262.Spec : Prop :=
  ∀ n, (P6741338479215497262.a n : ℤ) = A020913 (n + 1)

end A020913

/-! ## A020913.P15982444956215019448

`A278044(A094983(n))`
-/

namespace A020913.P15982444956215019448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278044 (A094983 n).toNat

end

end A020913.P15982444956215019448

namespace A020913

/-- `A278044(A094983(n))` -/
def P15982444956215019448.Spec : Prop :=
  ∀ n, P15982444956215019448.a n = A020913 (n + 1)

end A020913

/-!
# A020914: Number of digits in the base-2 representation of 3^n.

The programs for A020914, the canonical program `A020914.P14614132090025046928` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020914 has offset 0).

The definition of A020914 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020914.P14614132090025046928

`1+floor(n*log2(3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020914

/-- `1+floor(n*log2(3))` -/
def P14614132090025046928.Spec : Prop :=
  ∀ n, P14614132090025046928.a n = A020914 n

theorem P14614132090025046928.correct : P14614132090025046928.Spec := by
  intro n
  simp only [A020914]

end A020914

/-! ## A020914.P4801541914147286061

`∑[runs[ceil(n/log2(3))]]`
-/

namespace A020914.P4801541914147286061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.logb 2 (3 : ℝ)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020914.P4801541914147286061

namespace A020914

/-- `∑[runs[ceil(n/log2(3))]]` -/
def P4801541914147286061.Spec : Prop :=
  ∀ n, (P4801541914147286061.a n : ℤ) = A020914 n

end A020914

/-! ## A020914.P15244707611185769943

`abs(xor(floor(n*log2(3)), -1))`
-/

namespace A020914.P15244707611185769943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor ⌊(n : ℝ) * Real.logb 2 (3 : ℝ)⌋ (-1)|

end

end A020914.P15244707611185769943

namespace A020914

/-- `abs(xor(floor(n*log2(3)), -1))` -/
def P15244707611185769943.Spec : Prop :=
  ∀ n, P15244707611185769943.a n = A020914 n

end A020914

/-! ## A020914.P14550984508062743760

`-xor(floor(n*log2(3)), -1)`
-/

namespace A020914.P14550984508062743760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ⌊(n : ℝ) * Real.logb 2 (3 : ℝ)⌋ (-1)

end

end A020914.P14550984508062743760

namespace A020914

/-- `-xor(floor(n*log2(3)), -1)` -/
def P14550984508062743760.Spec : Prop :=
  ∀ n, P14550984508062743760.a n = A020914 n

end A020914

/-! ## A020914.P18190016516888006363

`record[ceil((1+n)*log2(3)/2)^(n%2)]`
-/

namespace A020914.P18190016516888006363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + n : ℝ) * Real.logb 2 (3 : ℝ) / 2⌉ ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020914.P18190016516888006363

namespace A020914

/-- `record[ceil((1+n)*log2(3)/2)^(n%2)]` -/
def P18190016516888006363.Spec : Prop :=
  ∀ n, P18190016516888006363.a n = A020914 n

end A020914

/-! ## A020914.P6257241101374784155

`floor((2*A056576(n)+3)/2)`
-/

namespace A020914.P6257241101374784155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * A056576 n + 3 : ℚ) / 2⌋

end

end A020914.P6257241101374784155

namespace A020914

/-- `floor((2*A056576(n)+3)/2)` -/
def P6257241101374784155.Spec : Prop :=
  ∀ n, P6257241101374784155.a n = A020914 n

end A020914

/-! ## A020914.P7975129860905033449

`xor(A000007(n), A204399(n))`
-/

namespace A020914.P7975129860905033449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 n) (A204399 n)

end

end A020914.P7975129860905033449

namespace A020914

/-- `xor(A000007(n), A204399(n))` -/
def P7975129860905033449.Spec : Prop :=
  ∀ n, P7975129860905033449.a n = A020914 n

end A020914

/-! ## A020914.P15135820928703235568

`∪[A117630(n+1), A237514(n+1)]`
-/

namespace A020914.P15135820928703235568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237514 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A020914.P15135820928703235568

namespace A020914

/-- `∪[A117630(n+1), A237514(n+1)]` -/
def P15135820928703235568.Spec : Prop :=
  ∀ n, (P15135820928703235568.a n : ℤ) = A020914 n

end A020914

/-! ## A020914.P3594701194234590664

`∑[A022921(A056576(n)-A098294(n))]`
-/

namespace A020914.P3594701194234590664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022921 (A056576 n - A098294 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020914.P3594701194234590664

namespace A020914

/-- `∑[A022921(A056576(n)-A098294(n))]` -/
def P3594701194234590664.Spec : Prop :=
  ∀ n, P3594701194234590664.a n = A020914 n

end A020914

/-! ## A020914.P12068288646147161145

`fp[A156301(n)]`
-/

namespace A020914.P12068288646147161145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A020914.P12068288646147161145

namespace A020914

/-- `fp[A156301(n)]` -/
def P12068288646147161145.Spec : Prop :=
  ∀ n, (P12068288646147161145.a n : ℤ) = A020914 n

end A020914

/-! ## A020914.P2688595249240969659

`record[n*A022924(n)+1]`
-/

namespace A020914.P2688595249240969659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A022924 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020914.P2688595249240969659

namespace A020914

/-- `record[n*A022924(n)+1]` -/
def P2688595249240969659.Spec : Prop :=
  ∀ n, P2688595249240969659.a n = A020914 n

end A020914

/-! ## A020914.P6899543510432722701

`A028310(A204399(n))`
-/

namespace A020914.P6899543510432722701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A204399 n).toNat

end

end A020914.P6899543510432722701

namespace A020914

/-- `A028310(A204399(n))` -/
def P6899543510432722701.Spec : Prop :=
  ∀ n, P6899543510432722701.a n = A020914 n

end A020914

/-! ## A020914.P15512140423773441893

`record[(n+1)*(A156301(n+1)-A156301(n))]`
-/

namespace A020914.P15512140423773441893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A156301 (n + 1) - A156301 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020914.P15512140423773441893

namespace A020914

/-- `record[(n+1)*(A156301(n+1)-A156301(n))]` -/
def P15512140423773441893.Spec : Prop :=
  ∀ n, P15512140423773441893.a n = A020914 n

end A020914

/-! ## A020914.P7183753152403989015

`round(A022330(2*n)/(2*n+1))`
-/

namespace A020914.P7183753152403989015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A022330 (2 * n) : ℚ) / (2 * n + 1 : ℚ))

end

end A020914.P7183753152403989015

namespace A020914

/-- `round(A022330(2*n)/(2*n+1))` -/
def P7183753152403989015.Spec : Prop :=
  ∀ n, P7183753152403989015.a n = A020914 n

end A020914

/-! ## A020914.P14486107218194512216

`record[A056576(abs(A060681(n+1)-n))+1]`
-/

namespace A020914.P14486107218194512216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056576 |A060681 (n + 1) - (n : ℤ)|.toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020914.P14486107218194512216

namespace A020914

/-- `record[A056576(abs(A060681(n+1)-n))+1]` -/
def P14486107218194512216.Spec : Prop :=
  ∀ n, P14486107218194512216.a n = A020914 n

end A020914

/-! ## A020914.P14137053241976494031

`A008619(2*A056576(n))`
-/

namespace A020914.P14137053241976494031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A056576 n).toNat

end

end A020914.P14137053241976494031

namespace A020914

/-- `A008619(2*A056576(n))` -/
def P14137053241976494031.Spec : Prop :=
  ∀ n, P14137053241976494031.a n = A020914 n

end A020914

/-! ## A020914.P13244319717994881160

`ceil(log2(A034472(n)))`
-/

namespace A020914.P13244319717994881160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A034472 n : ℝ)⌉

end

end A020914.P13244319717994881160

namespace A020914

/-- `ceil(log2(A034472(n)))` -/
def P13244319717994881160.Spec : Prop :=
  ∀ n, P13244319717994881160.a n = A020914 n

end A020914

/-! ## A020914.P2889007536387220128

`ceil(log2(A052929(n)))`
-/

namespace A020914.P2889007536387220128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A052929 n : ℝ)⌉

end

end A020914.P2889007536387220128

namespace A020914

/-- `ceil(log2(A052929(n)))` -/
def P2889007536387220128.Spec : Prop :=
  ∀ n, P2889007536387220128.a n = A020914 n

end A020914

/-! ## A020914.P15817474567278330576

`ceil(log2(A104081(n)))`
-/

namespace A020914.P15817474567278330576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A104081 n : ℝ)⌉

end

end A020914.P15817474567278330576

namespace A020914

/-- `ceil(log2(A104081(n)))` -/
def P15817474567278330576.Spec : Prop :=
  ∀ n, P15817474567278330576.a n = A020914 n

end A020914

/-! ## A020914.P7137319646710423021

`ceil(log2(A092236(n+1)))`
-/

namespace A020914.P7137319646710423021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A092236 (n + 1) : ℝ)⌉

end

end A020914.P7137319646710423021

namespace A020914

/-- `ceil(log2(A092236(n+1)))` -/
def P7137319646710423021.Spec : Prop :=
  ∀ n, P7137319646710423021.a n = A020914 n

end A020914

/-!
# A020915: Number of digits in base-3 representation of 2^n.

The programs for A020915, the canonical program `A020915.P489464718778045910` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020915 has offset 0).

The definition of A020915 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020915.P489464718778045910

`1+floor(n*log(2)/log(3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020915

/-- `1+floor(n*log(2)/log(3))` -/
def P489464718778045910.Spec : Prop :=
  ∀ n, P489464718778045910.a n = A020915 n

theorem P489464718778045910.correct : P489464718778045910.Spec := by
  intro n
  simp only [A020915]

end A020915

/-! ## A020915.P7436507113541382048

`fp[A204399(n)]`
-/

namespace A020915.P7436507113541382048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204399 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A020915.P7436507113541382048

namespace A020915

/-- `fp[A204399(n)]` -/
def P7436507113541382048.Spec : Prop :=
  ∀ n, (P7436507113541382048.a n : ℤ) = A020915 n

end A020915

/-! ## A020915.P11959875406001385576

`∑[A022924(abs(1-n))]`
-/

namespace A020915.P11959875406001385576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022924 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020915.P11959875406001385576

namespace A020915

/-- `∑[A022924(abs(1-n))]` -/
def P11959875406001385576.Spec : Prop :=
  ∀ n, P11959875406001385576.a n = A020915 n

end A020915

/-! ## A020915.P8007741665282251372

`A028310(ceil(n/log2(3)))`
-/

namespace A020915.P8007741665282251372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 ⌈(n : ℝ) / Real.logb 2 (3 : ℝ)⌉.toNat

end

end A020915.P8007741665282251372

namespace A020915

/-- `A028310(ceil(n/log2(3)))` -/
def P8007741665282251372.Spec : Prop :=
  ∀ n, P8007741665282251372.a n = A020915 n

end A020915

/-! ## A020915.P4766503536779123499

`∑[1-char[A054414(n)]]`
-/

namespace A020915.P4766503536779123499
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054414 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020915.P4766503536779123499

namespace A020915

/-- `∑[1-char[A054414(n)]]` -/
def P4766503536779123499.Spec : Prop :=
  ∀ n, P4766503536779123499.a n = A020915 n

end A020915

/-! ## A020915.P7796046812816353436

`floor(sqrt(A156301(n)²+1))`
-/

namespace A020915.P7796046812816353436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A156301 n ^ 2 + 1)

end

end A020915.P7796046812816353436

namespace A020915

/-- `floor(sqrt(A156301(n)²+1))` -/
def P7796046812816353436.Spec : Prop :=
  ∀ n, P7796046812816353436.a n = A020915 n

end A020915

/-! ## A020915.P1189641108245473031

`n-A098295(a(n-1))` with `a(0)=1`
-/

namespace A020915.P1189641108245473031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - A098295 (a (n - 1)).toNat

end

end A020915.P1189641108245473031

namespace A020915

/-- `n-A098295(a(n-1))` -/
def P1189641108245473031.Spec : Prop :=
  ∀ n, P1189641108245473031.a n = A020915 n

end A020915

/-! ## A020915.P1252891080832156080

`A156301(or(n, and(1, ∏{p}[n, #])))`
-/

namespace A020915.P1252891080832156080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156301 (Nat.lor n (Nat.land 1 (∏ p ∈ Nat.primeFactors (f1 n), p)))

end

end A020915.P1252891080832156080

namespace A020915

/-- `A156301(or(n, and(1, ∏{p}[n, #])))` -/
def P1252891080832156080.Spec : Prop :=
  ∀ n, P1252891080832156080.a n = A020915 n

end A020915

/-! ## A020915.P4283623545167301324

`n+1-A098294(a(n-1))` with `a(0)=1`
-/

namespace A020915.P4283623545167301324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℤ) - A098294 (a (n - 1)).toNat

end

end A020915.P4283623545167301324

namespace A020915

/-- `n+1-A098294(a(n-1))` -/
def P4283623545167301324.Spec : Prop :=
  ∀ n, P4283623545167301324.a n = A020915 n

end A020915

/-! ## A020915.P6747234431053551493

`C(A156301(n), A136409(n))`
-/

namespace A020915.P6747234431053551493
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A156301 n).toNat (A136409 n).toNat

end

end A020915.P6747234431053551493

namespace A020915

/-- `C(A156301(n), A136409(n))` -/
def P6747234431053551493.Spec : Prop :=
  ∀ n, (P6747234431053551493.a n : ℤ) = A020915 n

end A020915

/-! ## A020915.P5461179222877229355

`xor(A000007(n), A156301(n))`
-/

namespace A020915.P5461179222877229355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 n) (A156301 n)

end

end A020915.P5461179222877229355

namespace A020915

/-- `xor(A000007(n), A156301(n))` -/
def P5461179222877229355.Spec : Prop :=
  ∀ n, P5461179222877229355.a n = A020915 n

end A020915

/-! ## A020915.P11783956159683575758

`A136409(n+2-A022924(n))`
-/

namespace A020915.P11783956159683575758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136409 ((n + 2 : ℤ) - A022924 n).toNat

end

end A020915.P11783956159683575758

namespace A020915

/-- `A136409(n+2-A022924(n))` -/
def P11783956159683575758.Spec : Prop :=
  ∀ n, P11783956159683575758.a n = A020915 n

end A020915

/-! ## A020915.P7667942428174773785

`abs(A156301(n)-char[A242619(n)])`
-/

namespace A020915.P7667942428174773785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242619 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A156301 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)|

end

end A020915.P7667942428174773785

namespace A020915

/-- `abs(A156301(n)-char[A242619(n)])` -/
def P7667942428174773785.Spec : Prop :=
  ∀ n, P7667942428174773785.a n = A020915 n

end A020915

/-! ## A020915.P17647564119577113665

`fp[log2(A036215(n))]`
-/

namespace A020915.P17647564119577113665
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A036215 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A020915.P17647564119577113665

namespace A020915

/-- `fp[log2(A036215(n))]` -/
def P17647564119577113665.Spec : Prop :=
  ∀ n, (P17647564119577113665.a n : ℤ) = A020915 n

end A020915

/-! ## A020915.P7416344903050795635

`fp[log2(3^n+n)]`
-/

namespace A020915.P7416344903050795635
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (3 ^ n + n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A020915.P7416344903050795635

namespace A020915

/-- `fp[log2(3^n+n)]` -/
def P7416344903050795635.Spec : Prop :=
  ∀ n, (P7416344903050795635.a n : ℤ) = A020915 n

end A020915

/-! ## A020915.P17851580142909988331

`gcd(A003418(n), A156301(n))`
-/

namespace A020915.P17851580142909988331
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003418 n) (A156301 n)

end

end A020915.P17851580142909988331

namespace A020915

/-- `gcd(A003418(n), A156301(n))` -/
def P17851580142909988331.Spec : Prop :=
  ∀ n, (P17851580142909988331.a n : ℤ) = A020915 n

end A020915

/-!
# A020916: A molecule is a row of atoms joined together by bonds; each atom has a valence (e.g., 1-3=2 is a molecule with 3 atoms); a(n) is the number of molecules with n atoms and different valencies from 1 to n.

The programs for A020916, there is no canonical definition to state claims against.
-/

/-! ## A020916.P18146925428993315599

`A103491(Δ[∏[A003958(n+1)]])`
-/

namespace A020916.P18146925428993315599
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103491 (f1 (n + 1) - f1 n).toNat

end

end A020916.P18146925428993315599

/-! ## A020916.P1149483077661520042

`and(Δ[A204064(n)], A345761(n+1))`
-/

namespace A020916.P1149483077661520042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204064 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n) (A345761 (n + 1))

end

end A020916.P1149483077661520042

/-! ## A020916.P4657494183147368380

`and(A061928(3*(n+1)), A345761(n+1))`
-/

namespace A020916.P4657494183147368380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A061928 (3 * (n + 1))) (A345761 (n + 1))

end

end A020916.P4657494183147368380

/-! ## A020916.P16863801529420611213

`A057354(n)*A321256(A321228(n))`
-/

namespace A020916.P16863801529420611213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 n * A321256 (A321228 n).toNat

end

end A020916.P16863801529420611213

/-! ## A020916.P6501183797628229874

`A035285(A148897(n))%A057545(n)`
-/

namespace A020916.P6501183797628229874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A035285 (A148897 n).toNat) (A057545 n)

end

end A020916.P6501183797628229874

/-!
# A020918: Expansion of 1/(1-4*x)^(7/2).

The programs for A020918, the canonical program `A020918.P2108208579407617575` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020918 has offset 0).

The definition of A020918 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020918.P4613520789140945999

`C(n+3, 3)*A000984(n+3)/A000984(3)`
-/

namespace A020918.P4613520789140945999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 3) 3 : ℤ) * A000984 (n + 3) : ℚ) / (A000984 3 : ℚ)

end

end A020918.P4613520789140945999

namespace A020918

/-- `C(n+3, 3)*A000984(n+3)/A000984(3)` -/
def P4613520789140945999.Spec : Prop :=
  ∀ n, P4613520789140945999.a n = (A020918 n : ℚ)

end A020918

/-! ## A020918.P2108208579407617575

`C(2*n+6, n+3)*C(n+3, 3)/20`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020918

/-- `C(2*n+6, n+3)*C(n+3, 3)/20` -/
def P2108208579407617575.Spec : Prop :=
  ∀ n, P2108208579407617575.a n = (A020918 n : ℚ)

end A020918

/-! ## A020918.P17802123073639240733

`(10/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020918.P17802123073639240733
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (10 / (n : ℚ) + 4) * a (n - 1)

end

end A020918.P17802123073639240733

namespace A020918

/-- `(10/n+4)*a(n-1)` -/
def P17802123073639240733.Spec : Prop :=
  ∀ n, P17802123073639240733.a n = (A020918 n : ℚ)

end A020918

/-! ## A020918.P10037703926254174420

`A002803(n)-a(n-1)` with `a(0)=1`
-/

namespace A020918.P10037703926254174420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002803 n - a (n - 1)

end

end A020918.P10037703926254174420

namespace A020918

/-- `A002803(n)-a(n-1)` -/
def P10037703926254174420.Spec : Prop :=
  ∀ n, P10037703926254174420.a n = A020918 n

end A020918

/-! ## A020918.P31415474228319879

`A002802(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A020918.P31415474228319879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002802 n + 4 * a (n - 1)

end

end A020918.P31415474228319879

namespace A020918

/-- `A002802(n)+4*a(n-1)` -/
def P31415474228319879.Spec : Prop :=
  ∀ n, P31415474228319879.a n = A020918 n

end A020918

/-! ## A020918.P8967565009194330639

`a(n-1)/n*Δ[A268581(n)]` with `a(0)=1`
-/

namespace A020918.P8967565009194330639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268581 n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / (n : ℚ) * (f1 (n + 1) - f1 n : ℚ)

end

end A020918.P8967565009194330639

namespace A020918

/-- `a(n-1)/n*Δ[A268581(n)]` -/
def P8967565009194330639.Spec : Prop :=
  ∀ n, P8967565009194330639.a n = (A020918 n : ℚ)

end A020918

/-! ## A020918.P5084434206906302335

`A060632(2*n)*A161201(n)`
-/

namespace A020918.P5084434206906302335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (2 * n) * A161201 n

end

end A020918.P5084434206906302335

namespace A020918

/-- `A060632(2*n)*A161201(n)` -/
def P5084434206906302335.Spec : Prop :=
  ∀ n, P5084434206906302335.a n = A020918 n

end A020918

/-! ## A020918.P9883685384095705157

`(n+1)*(2*n+1)*(2*n+3)*(2*n+5)*A000108(n)/15`
-/

namespace A020918.P9883685384095705157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) : ℤ) * A000108 n : ℚ) / 15

end

end A020918.P9883685384095705157

namespace A020918

/-- `(n+1)*(2*n+1)*(2*n+3)*(2*n+5)*A000108(n)/15` -/
def P9883685384095705157.Spec : Prop :=
  ∀ n, P9883685384095705157.a n = (A020918 n : ℚ)

end A020918

/-! ## A020918.P17823268854629507027

`A046521(6+∑[n+3])`
-/

namespace A020918.P17823268854629507027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (6 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A020918.P17823268854629507027

namespace A020918

/-- `A046521(6+∑[n+3])` -/
def P17823268854629507027.Spec : Prop :=
  ∀ n, P17823268854629507027.a n = A020918 n

end A020918

/-! ## A020918.P12166626534127173029

`A006858(n+1)/A000108(n)*A005700(n)`
-/

namespace A020918.P12166626534127173029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006858 (n + 1) : ℚ) / (A000108 n : ℚ) * (A005700 n : ℚ)

end

end A020918.P12166626534127173029

namespace A020918

/-- `A006858(n+1)/A000108(n)*A005700(n)` -/
def P12166626534127173029.Spec : Prop :=
  ∀ n, P12166626534127173029.a n = (A020918 n : ℚ)

end A020918

/-!
# A020919: Partition numbers mod 11.

The programs for A020919, there is no canonical definition to state claims against.
-/

/-! ## A020919.P16975463076931770004

`A000041(n)%11`
-/

namespace A020919.P16975463076931770004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 n) 11

end

end A020919.P16975463076931770004

/-! ## A020919.P7735699251319904390

`∑[A002865(n)]%11`
-/

namespace A020919.P7735699251319904390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 11

end

end A020919.P7735699251319904390

/-! ## A020919.P133144910903866223

`(A000065(n)+1)%11`
-/

namespace A020919.P133144910903866223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000065 n + 1) 11

end

end A020919.P133144910903866223

/-! ## A020919.P7459148814483619815

`(A047967(n)+A000009(n))%11`
-/

namespace A020919.P7459148814483619815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047967 n + A000009 n) 11

end

end A020919.P7459148814483619815

/-! ## A020919.P13672821650547884091

`(A295341(n)+A000726(n))%11`
-/

namespace A020919.P13672821650547884091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A295341 n + A000726 n) 11

end

end A020919.P13672821650547884091

/-! ## A020919.P9776531545249210259

`(A139582(n)/2)%11`
-/

namespace A020919.P9776531545249210259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A139582 n : ℚ) / 2)) 11

end

end A020919.P9776531545249210259

/-! ## A020919.P4632984069688233108

`A035363(2*n)%11`
-/

namespace A020919.P4632984069688233108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A035363 (2 * n)) 11

end

end A020919.P4632984069688233108

/-! ## A020919.P14391552484230075893

`sqrt(A001255(n))%11`
-/

namespace A020919.P14391552484230075893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A001255 n : ℝ))) 11

end

end A020919.P14391552484230075893

/-! ## A020919.P6611358378237518893

`(A143229(n)/A000070(n))%11`
-/

namespace A020919.P6611358378237518893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A143229 n : ℚ) / (A000070 n : ℚ))) 11

end

end A020919.P6611358378237518893

/-! ## A020919.P16547665295502688924

`(A332281(n)+A332280(n))%11`
-/

namespace A020919.P16547665295502688924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A332281 n + A332280 n) 11

end

end A020919.P16547665295502688924

/-! ## A020919.P4933082650155933783

`(A325833(n)+A325832(n))%11`
-/

namespace A020919.P4933082650155933783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325833 n + A325832 n) 11

end

end A020919.P4933082650155933783

/-! ## A020919.P13400089438607504844

`(A325834(n)+A325831(n))%11`
-/

namespace A020919.P13400089438607504844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325834 n + A325831 n) 11

end

end A020919.P13400089438607504844

/-! ## A020919.P15918412159811530351

`(A332284(n)+A332283(n))%11`
-/

namespace A020919.P15918412159811530351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A332284 n + A332283 n) 11

end

end A020919.P15918412159811530351

/-! ## A020919.P5699127149006788975

`A054225(∑[n])%11`
-/

namespace A020919.P5699127149006788975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054225 (∑ j ∈ Finset.range (n + 1), f1 j)) 11

end

end A020919.P5699127149006788975

/-! ## A020919.P5136011187235195379

`A103923(∑[n])%11`
-/

namespace A020919.P5136011187235195379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103923 (∑ j ∈ Finset.range (n + 1), f1 j)) 11

end

end A020919.P5136011187235195379

/-! ## A020919.P17613927430248001332

`A183568(∑[n])%11`
-/

namespace A020919.P17613927430248001332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A183568 (∑ j ∈ Finset.range (n + 1), f1 j)) 11

end

end A020919.P17613927430248001332

/-! ## A020919.P9458700732268158229

`A194543(∑[n])%11`
-/

namespace A020919.P9458700732268158229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A194543 (∑ j ∈ Finset.range (n + 1), f1 j)) 11

end

end A020919.P9458700732268158229

/-! ## A020919.P4670833451757832475

`A026794(∑[n]+1)%11`
-/

namespace A020919.P4670833451757832475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A026794 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) 11

end

end A020919.P4670833451757832475

/-! ## A020919.P1348663369716317227

`A194621(A000096(n))%11`
-/

namespace A020919.P1348663369716317227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A194621 (A000096 n).toNat) 11

end

end A020919.P1348663369716317227

/-! ## A020919.P5495463750105199083

`A091438(eq[A002262(n), A010054(n+1)])%11`
-/

namespace A020919.P5495463750105199083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091438 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)) 11

end

end A020919.P5495463750105199083

/-!
# A020920: Expansion of 1/(1-4*x)^(9/2).

The programs for A020920, the canonical program `A020920.P5795876076365594536` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020920 has offset 0).

The definition of A020920 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020920.P5795876076365594536

`A000332(n+4)*A000984(n+4)/70`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020920

/-- `A000332(n+4)*A000984(n+4)/70` -/
def P5795876076365594536.Spec : Prop :=
  ∀ n, P5795876076365594536.a n = (A020920 n : ℚ)

end A020920

/-! ## A020920.P1378888725306346544

`C(n+4, 4)*A000984(n+4)/A000984(4)`
-/

namespace A020920.P1378888725306346544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 4) 4 : ℤ) * A000984 (n + 4) : ℚ) / (A000984 4 : ℚ)

end

end A020920.P1378888725306346544

namespace A020920

/-- `C(n+4, 4)*A000984(n+4)/A000984(4)` -/
def P1378888725306346544.Spec : Prop :=
  ∀ n, P1378888725306346544.a n = (A020920 n : ℚ)

end A020920

/-! ## A020920.P11283369029421761505

`C(n+4, 4)*C(2*(n+4), n+4)/70`
-/

namespace A020920.P11283369029421761505
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 4) 4 * Nat.choose (2 * (n + 4)) (n + 4) : ℚ) / 70

end

end A020920.P11283369029421761505

namespace A020920

/-- `C(n+4, 4)*C(2*(n+4), n+4)/70` -/
def P11283369029421761505.Spec : Prop :=
  ∀ n, P11283369029421761505.a n = (A020920 n : ℚ)

end A020920

/-! ## A020920.P1473219918078935637

`(14/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020920.P1473219918078935637
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (14 / (n : ℚ) + 4) * a (n - 1)

end

end A020920.P1473219918078935637

namespace A020920

/-- `(14/n+4)*a(n-1)` -/
def P1473219918078935637.Spec : Prop :=
  ∀ n, P1473219918078935637.a n = (A020920 n : ℚ)

end A020920

/-! ## A020920.P8034602778240248160

`A046521(∑[n+4]+10)`
-/

namespace A020920.P8034602778240248160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A020920.P8034602778240248160

namespace A020920

/-- `A046521(∑[n+4]+10)` -/
def P8034602778240248160.Spec : Prop :=
  ∀ n, P8034602778240248160.a n = A020920 n

end A020920

/-! ## A020920.P17816051937110153014

`A000079(n)/A000142(n)*A051581(n)`
-/

namespace A020920.P17816051937110153014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / (A000142 n : ℚ) * (A051581 n : ℚ)

end

end A020920.P17816051937110153014

namespace A020920

/-- `A000079(n)/A000142(n)*A051581(n)` -/
def P17816051937110153014.Spec : Prop :=
  ∀ n, P17816051937110153014.a n = (A020920 n : ℚ)

end A020920

/-!
# A020921: Triangle read by rows: T(m,n) = number of solutions to 1 <= a(1) < a(2) < ... < a(m) <= n, where gcd( a(1), a(2), ..., a(m), n) = 1.

The programs for A020921, there is no canonical definition to state claims against.
-/

/-! ## A020921.P5356121532330002705

`A030102(A005246(n))%A133138(n)`
-/

namespace A020921.P5356121532330002705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A030102 (A005246 n).toNat) (A133138 n)

end

end A020921.P5356121532330002705

/-! ## A020921.P14516944977178512635

`A261897(A049084(A038503(n))+n)`
-/

namespace A020921.P14516944977178512635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261897 (A049084 (A038503 n).toNat + (n : ℤ)).toNat

end

end A020921.P14516944977178512635

/-! ## A020921.P515661998262302638

`A261897(n)-A014057(A014073(n))`
-/

namespace A020921.P515661998262302638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261897 n - A014057 (A014073 n).toNat

end

end A020921.P515661998262302638

/-! ## A020921.P10030597791046899102

`A261897(n)-A049084(A038503(n))`
-/

namespace A020921.P10030597791046899102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261897 n - A049084 (A038503 n).toNat

end

end A020921.P10030597791046899102

/-! ## A020921.P6353414833821464045

`gcd(A062849(A132318(n)), A261897(n))`
-/

namespace A020921.P6353414833821464045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062849 (A132318 n).toNat) (A261897 n)

end

end A020921.P6353414833821464045

/-!
# A020922: Expansion of 1/(1-4*x)^(11/2).

The programs for A020922, the canonical program `A020922.P2919906005093826801` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020922 has offset 0).

The definition of A020922 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020922.P17873872767031399785

`C(n+5, 5)*A000984(n+5)/A000984(5)`
-/

namespace A020922.P17873872767031399785
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 5) 5 : ℤ) * A000984 (n + 5) : ℚ) / (A000984 5 : ℚ)

end

end A020922.P17873872767031399785

namespace A020922

/-- `C(n+5, 5)*A000984(n+5)/A000984(5)` -/
def P17873872767031399785.Spec : Prop :=
  ∀ n, P17873872767031399785.a n = (A020922 n : ℚ)

end A020922

/-! ## A020922.P2919906005093826801

`C(n+5, 5)*C(2*n+10, n+5)/252`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020922

/-- `C(n+5, 5)*C(2*n+10, n+5)/252` -/
def P2919906005093826801.Spec : Prop :=
  ∀ n, P2919906005093826801.a n = (A020922 n : ℚ)

end A020922

/-! ## A020922.P6263073024939943272

`(18/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020922.P6263073024939943272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (18 / (n : ℚ) + 4) * a (n - 1)

end

end A020922.P6263073024939943272

namespace A020922

/-- `(18/n+4)*a(n-1)` -/
def P6263073024939943272.Spec : Prop :=
  ∀ n, P6263073024939943272.a n = (A020922 n : ℚ)

end A020922

/-! ## A020922.P13658672459938884608

`A020920(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A020922.P13658672459938884608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020920 n + 4 * a (n - 1)

end

end A020922.P13658672459938884608

namespace A020922

/-- `A020920(n)+4*a(n-1)` -/
def P13658672459938884608.Spec : Prop :=
  ∀ n, P13658672459938884608.a n = A020922 n

end A020922

/-! ## A020922.P15792527032105300797

`(A045530(n)+A045505(n))/2`
-/

namespace A020922.P15792527032105300797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045530 n + A045505 n : ℚ) / 2

end

end A020922.P15792527032105300797

namespace A020922

/-- `(A045530(n)+A045505(n))/2` -/
def P15792527032105300797.Spec : Prop :=
  ∀ n, P15792527032105300797.a n = (A020922 n : ℚ)

end A020922

/-! ## A020922.P632303088939019595

`A046521(A167499(n+4))`
-/

namespace A020922.P632303088939019595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (A167499 (n + 4)).toNat

end

end A020922.P632303088939019595

namespace A020922

/-- `A046521(A167499(n+4))` -/
def P632303088939019595.Spec : Prop :=
  ∀ n, P632303088939019595.a n = A020922 n

end A020922

/-! ## A020922.P15169606925075837713

`A054335(A167499(n+9)+5)`
-/

namespace A020922.P15169606925075837713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054335 (A167499 (n + 9) + 5).toNat

end

end A020922.P15169606925075837713

namespace A020922

/-- `A054335(A167499(n+9)+5)` -/
def P15169606925075837713.Spec : Prop :=
  ∀ n, P15169606925075837713.a n = A020922 n

end A020922

/-! ## A020922.P13959550344389997374

`A000079(n)/A000142(n)*A051583(n)`
-/

namespace A020922.P13959550344389997374
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / (A000142 n : ℚ) * (A051583 n : ℚ)

end

end A020922.P13959550344389997374

namespace A020922

/-- `A000079(n)/A000142(n)*A051583(n)` -/
def P13959550344389997374.Spec : Prop :=
  ∀ n, P13959550344389997374.a n = (A020922 n : ℚ)

end A020922

/-!
# A020923: Expansion of (1-4*x)^(11/2).

The programs for A020923, the canonical program `A020923.P12376248417018319819` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020923 has offset 0).

The definition of A020923 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 188 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020923.P12376248417018319819

`(4-26/n)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020923

/-- `(4-26/n)*a(n-1)` -/
def P12376248417018319819.Spec : Prop :=
  ∀ n, P12376248417018319819.a n = (A020923 n : ℚ)

end A020923

/-!
# A020924: Expansion of 1/(1-4*x)^(13/2).

The programs for A020924, the canonical program `A020924.P14750914322817755946` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020924 has offset 0).

The definition of A020924 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020924.P7153526191587935636

`C(n+6, 6)*A000984(n+6)/A000984(6)`
-/

namespace A020924.P7153526191587935636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (n + 6) 6 : ℤ) * A000984 (n + 6) : ℚ) / (A000984 6 : ℚ)

end

end A020924.P7153526191587935636

namespace A020924

/-- `C(n+6, 6)*A000984(n+6)/A000984(6)` -/
def P7153526191587935636.Spec : Prop :=
  ∀ n, P7153526191587935636.a n = (A020924 n : ℚ)

end A020924

/-! ## A020924.P14750914322817755946

`C(n+6, n)*C(2*n+12, n+6)/924`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020924

/-- `C(n+6, n)*C(2*n+12, n+6)/924` -/
def P14750914322817755946.Spec : Prop :=
  ∀ n, P14750914322817755946.a n = (A020924 n : ℚ)

end A020924

/-! ## A020924.P3712549476851290868

`(22/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020924.P3712549476851290868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (22 / (n : ℚ) + 4) * a (n - 1)

end

end A020924.P3712549476851290868

namespace A020924

/-- `(22/n+4)*a(n-1)` -/
def P3712549476851290868.Spec : Prop :=
  ∀ n, P3712549476851290868.a n = (A020924 n : ℚ)

end A020924

/-! ## A020924.P4304702597586589457

`A046521(A000124(n+6)+5)`
-/

namespace A020924.P4304702597586589457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (A000124 (n + 6) + 5).toNat

end

end A020924.P4304702597586589457

namespace A020924

/-- `A046521(A000124(n+6)+5)` -/
def P4304702597586589457.Spec : Prop :=
  ∀ n, P4304702597586589457.a n = A020924 n

end A020924

/-! ## A020924.P5912959431787888071

`A054335(A055999(n+9)+18)`
-/

namespace A020924.P5912959431787888071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054335 (A055999 (n + 9) + 18).toNat

end

end A020924.P5912959431787888071

namespace A020924

/-- `A054335(A055999(n+9)+18)` -/
def P5912959431787888071.Spec : Prop :=
  ∀ n, P5912959431787888071.a n = A020924 n

end A020924

/-!
# A020925: Expansion of (1-4*x)^(13/2).

The programs for A020925, the canonical program `A020925.P8413535355589779` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020925 has offset 0).

The definition of A020925 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 190 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020925.P8413535355589779

`(4-30/n)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020925

/-- `(4-30/n)*a(n-1)` -/
def P8413535355589779.Spec : Prop :=
  ∀ n, P8413535355589779.a n = (A020925 n : ℚ)

end A020925

/-!
# A020926: Expansion of 1/(1-4*x)^(15/2).

The programs for A020926, the canonical program `A020926.P16005087680805449572` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020926 has offset 0).

The definition of A020926 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020926.P16005087680805449572

`C(n+7, 7)*A000984(n+7)/A000984(7)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020926

/-- `C(n+7, 7)*A000984(n+7)/A000984(7)` -/
def P16005087680805449572.Spec : Prop :=
  ∀ n, P16005087680805449572.a n = (A020926 n : ℚ)

end A020926

/-! ## A020926.P16269317380990740630

`(26/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020926.P16269317380990740630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (26 / (n : ℚ) + 4) * a (n - 1)

end

end A020926.P16269317380990740630

namespace A020926

/-- `(26/n+4)*a(n-1)` -/
def P16269317380990740630.Spec : Prop :=
  ∀ n, P16269317380990740630.a n = (A020926 n : ℚ)

end A020926

/-! ## A020926.P7866141135956667358

`A046521(A000096(n+6)+8)`
-/

namespace A020926.P7866141135956667358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (A000096 (n + 6) + 8).toNat

end

end A020926.P7866141135956667358

namespace A020926

/-- `A046521(A000096(n+6)+8)` -/
def P7866141135956667358.Spec : Prop :=
  ∀ n, P7866141135956667358.a n = A020926 n

end A020926

/-!
# A020927: Expansion of (1-4*x)^(15/2).

The programs for A020927, the canonical program `A020927.P6604622262232855987` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020927 has offset 0).

The definition of A020927 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 193 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020927.P6604622262232855987

`(4-34/n)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020927

/-- `(4-34/n)*a(n-1)` -/
def P6604622262232855987.Spec : Prop :=
  ∀ n, P6604622262232855987.a n = (A020927 n : ℚ)

end A020927

/-!
# A020928: Expansion of 1/(1-4*x)^(17/2).

The programs for A020928, the canonical program `A020928.P16020203455149092935` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020928 has offset 0).

The definition of A020928 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020928.P16020203455149092935

`C(n+8, 8)*A000984(n+8)/A000984(8)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020928

/-- `C(n+8, 8)*A000984(n+8)/A000984(8)` -/
def P16020203455149092935.Spec : Prop :=
  ∀ n, P16020203455149092935.a n = (A020928 n : ℚ)

end A020928

/-! ## A020928.P11215664309314958996

`(30/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020928.P11215664309314958996
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (30 / (n : ℚ) + 4) * a (n - 1)

end

end A020928.P11215664309314958996

namespace A020928

/-- `(30/n+4)*a(n-1)` -/
def P11215664309314958996.Spec : Prop :=
  ∀ n, P11215664309314958996.a n = (A020928 n : ℚ)

end A020928

/-! ## A020928.P1015097074304450692

`A046521(A145018(n+9)+4)`
-/

namespace A020928.P1015097074304450692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (A145018 (n + 9) + 4).toNat

end

end A020928.P1015097074304450692

namespace A020928

/-- `A046521(A145018(n+9)+4)` -/
def P1015097074304450692.Spec : Prop :=
  ∀ n, P1015097074304450692.a n = A020928 n

end A020928

/-!
# A020929: Expansion of (1-4*x)^(17/2).

The programs for A020929, the canonical program `A020929.P2526001245165409966` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020929 has offset 0).

The definition of A020929 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020929.P2526001245165409966

`(4-38/n)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020929

/-- `(4-38/n)*a(n-1)` -/
def P2526001245165409966.Spec : Prop :=
  ∀ n, P2526001245165409966.a n = (A020929 n : ℚ)

end A020929

/-!
# A020930: Expansion of 1/(1-4*x)^(19/2).

The programs for A020930, the canonical program `A020930.P8774923335155378196` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020930 has offset 0).

The definition of A020930 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020930.P8774923335155378196

`C(n+9, 9)*A000984(n+9)/A000984(9)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020930

/-- `C(n+9, 9)*A000984(n+9)/A000984(9)` -/
def P8774923335155378196.Spec : Prop :=
  ∀ n, P8774923335155378196.a n = (A020930 n : ℚ)

end A020930

/-! ## A020930.P13865184887462671172

`(34/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020930.P13865184887462671172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (34 / (n : ℚ) + 4) * a (n - 1)

end

end A020930.P13865184887462671172

namespace A020930

/-- `(34/n+4)*a(n-1)` -/
def P13865184887462671172.Spec : Prop :=
  ∀ n, P13865184887462671172.a n = (A020930 n : ℚ)

end A020930

/-! ## A020930.P9253304797807387245

`A046521(A000096(n+8)+10)`
-/

namespace A020930.P9253304797807387245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (A000096 (n + 8) + 10).toNat

end

end A020930.P9253304797807387245

namespace A020930

/-- `A046521(A000096(n+8)+10)` -/
def P9253304797807387245.Spec : Prop :=
  ∀ n, P9253304797807387245.a n = A020930 n

end A020930

/-!
# A020931: Expansion of (1-4*x)^(19/2).

The programs for A020931, the canonical program `A020931.P5574804769209732476` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020931 has offset 0).

The definition of A020931 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020931.P5574804769209732476

`(4-42/n)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020931

/-- `(4-42/n)*a(n-1)` -/
def P5574804769209732476.Spec : Prop :=
  ∀ n, P5574804769209732476.a n = (A020931 n : ℚ)

end A020931

/-!
# A020932: Expansion of 1/(1-4*x)^(21/2).

The programs for A020932, the canonical program `A020932.P3863132308444761480` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020932 has offset 0).

The definition of A020932 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020932.P3863132308444761480

`C(n+10, 10)*A000984(n+10)/A000984(10)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020932

/-- `C(n+10, 10)*A000984(n+10)/A000984(10)` -/
def P3863132308444761480.Spec : Prop :=
  ∀ n, P3863132308444761480.a n = (A020932 n : ℚ)

end A020932

/-! ## A020932.P5554162202545265773

`(38/n+4)*a(n-1)` with `a(0)=1`
-/

namespace A020932.P5554162202545265773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (38 / (n : ℚ) + 4) * a (n - 1)

end

end A020932.P5554162202545265773

namespace A020932

/-- `(38/n+4)*a(n-1)` -/
def P5554162202545265773.Spec : Prop :=
  ∀ n, P5554162202545265773.a n = (A020932 n : ℚ)

end A020932

/-! ## A020932.P11441438259688782862

`A046521(A167499(n+9)+5)`
-/

namespace A020932.P11441438259688782862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046521 (A167499 (n + 9) + 5).toNat

end

end A020932.P11441438259688782862

namespace A020932

/-- `A046521(A167499(n+9)+5)` -/
def P11441438259688782862.Spec : Prop :=
  ∀ n, P11441438259688782862.a n = A020932 n

end A020932

/-!
# A020933: Expansion of (1-4*x)^(21/2).

The programs for A020933, the canonical program `A020933.P15604795091470624970` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020933 has offset 0).

The definition of A020933 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 192 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020933.P15604795091470624970

`(4-46/n)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020933

/-- `(4-46/n)*a(n-1)` -/
def P15604795091470624970.Spec : Prop :=
  ∀ n, P15604795091470624970.a n = (A020933 n : ℚ)

end A020933

/-!
# A020934: Greatest k such that (k-th prime) < (4 times n-th prime).

The programs for A020934, the canonical program `A020934.P9339839976458675404` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020934 has offset 1).

The definition of A020934 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2762 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020934.P9339839976458675404

`A000720(A001749(1+n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A020934

/-- `A000720(A001749(1+n))` -/
def P9339839976458675404.Spec : Prop :=
  ∀ n, P9339839976458675404.a n = A020934 (n + 1)

theorem P9339839976458675404.correct : P9339839976458675404.Spec := by
  intro n
  simp only [A020934, Nat.add_sub_cancel]

end A020934

/-! ## A020934.P14363452895667898479

`A099801(A076274(2+n))`
-/

namespace A020934.P14363452895667898479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 (A076274 (2 + n)).toNat

end

end A020934.P14363452895667898479

namespace A020934

/-- `A099801(A076274(2+n))` -/
def P14363452895667898479.Spec : Prop :=
  ∀ n, P14363452895667898479.a n = A020934 (n + 1)

end A020934

/-! ## A020934.P10146419732571665781

`A298867(n+1)-(n+1)`
-/

namespace A020934.P10146419732571665781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298867 (n + 1) - (n + 1 : ℤ)

end

end A020934.P10146419732571665781

namespace A020934

/-- `A298867(n+1)-(n+1)` -/
def P10146419732571665781.Spec : Prop :=
  ∀ n, P10146419732571665781.a n = A020934 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10146419732571665781.correct : P10146419732571665781.Spec := by
  intro n
  simp only [A020934, Nat.add_sub_cancel, A020934.P10146419732571665781.a, A020934.P9339839976458675404.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001749, A001749.P16106244962881767471.a, A298867, A298867.P17024447523074979134.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020934

/-! ## A020934.P883750401593399708

`A099802(A100484(n+1))`
-/

namespace A020934.P883750401593399708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (A100484 (n + 1)).toNat

end

end A020934.P883750401593399708

namespace A020934

/-- `A099802(A100484(n+1))` -/
def P883750401593399708.Spec : Prop :=
  ∀ n, P883750401593399708.a n = A020934 (n + 1)

end A020934

/-! ## A020934.P12477625845610985822

`A003963(A370010(n+1))`
-/

namespace A020934.P12477625845610985822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A370010 (n + 1)).toNat

end

end A020934.P12477625845610985822

namespace A020934

/-- `A003963(A370010(n+1))` -/
def P12477625845610985822.Spec : Prop :=
  ∀ n, P12477625845610985822.a n = A020934 (n + 1)

end A020934

/-! ## A020934.P15934514231511624013

`A033270(A370011(n+1))`
-/

namespace A020934.P15934514231511624013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A370011 (n + 1)).toNat

end

end A020934.P15934514231511624013

namespace A020934

/-- `A033270(A370011(n+1))` -/
def P15934514231511624013.Spec : Prop :=
  ∀ n, P15934514231511624013.a n = A020934 (n + 1)

end A020934

/-!
# A020935: Greatest k such that (k-th prime) < (5 times n-th prime).

The programs for A020935, the canonical program `A020935.P6573045777744063489` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020935 has offset 1).

The definition of A020935 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020935.P6573045777744063489

`A000720(5*A000040(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020935

/-- `A000720(5*A000040(n+1))` -/
def P6573045777744063489.Spec : Prop :=
  ∀ n, P6573045777744063489.a n = A020935 (n + 1)

theorem P6573045777744063489.correct : P6573045777744063489.Spec := by
  intro n
  simp only [A020935, Nat.add_sub_cancel]

end A020935

/-! ## A020935.P15795962960169895325

`A000720(A001750(1+n))`
-/

namespace A020935.P15795962960169895325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A001750 (1 + n)).toNat

end

end A020935.P15795962960169895325

namespace A020935

/-- `A000720(A001750(1+n))` -/
def P15795962960169895325.Spec : Prop :=
  ∀ n, P15795962960169895325.a n = A020935 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15795962960169895325.correct : P15795962960169895325.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020935] [A020935.P15795962960169895325.a, A020935.P6573045777744063489.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001750, A001750.P4133817528224649628.f1, A001750.P4133817528224649628.a]

end A020935

/-! ## A020935.P14405730724920001838

`A055679(A142342(n+1))`
-/

namespace A020935.P14405730724920001838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (A142342 (n + 1)).toNat

end

end A020935.P14405730724920001838

namespace A020935

/-- `A055679(A142342(n+1))` -/
def P14405730724920001838.Spec : Prop :=
  ∀ n, P14405730724920001838.a n = A020935 (n + 1)

end A020935

/-!
# A020936: Greatest k such that (k-th prime) < (6 times n-th prime).

The programs for A020936, the canonical program `A020936.P15313159851543403046` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020936 has offset 1).

The definition of A020936 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1928 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020936.P15313159851543403046

`A000720(A138636(1+n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A020936

/-- `A000720(A138636(1+n))` -/
def P15313159851543403046.Spec : Prop :=
  ∀ n, P15313159851543403046.a n = A020936 (n + 1)

theorem P15313159851543403046.correct : P15313159851543403046.Spec := by
  intro n
  simp only [A020936, Nat.add_sub_cancel]

end A020936

/-! ## A020936.P1611583455449065750

`A100637(A076274(2+n))`
-/

namespace A020936.P1611583455449065750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100637 (A076274 (2 + n)).toNat

end

end A020936.P1611583455449065750

namespace A020936

/-- `A100637(A076274(2+n))` -/
def P1611583455449065750.Spec : Prop :=
  ∀ n, P1611583455449065750.a n = A020936 (n + 1)

end A020936

/-! ## A020936.P17091327600305105496

`A099801(A006093(n+1)+2*A000040(n+1))`
-/

namespace A020936.P17091327600305105496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 (A006093 (n + 1) + 2 * A000040 (n + 1)).toNat

end

end A020936.P17091327600305105496

namespace A020936

/-- `A099801(A006093(n+1)+2*A000040(n+1))` -/
def P17091327600305105496.Spec : Prop :=
  ∀ n, P17091327600305105496.a n = A020936 (n + 1)

end A020936

/-! ## A020936.P15211615309006083907

`A099802(A001748(n+1))`
-/

namespace A020936.P15211615309006083907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (A001748 (n + 1)).toNat

end

end A020936.P15211615309006083907

namespace A020936

/-- `A099802(A001748(n+1))` -/
def P15211615309006083907.Spec : Prop :=
  ∀ n, P15211615309006083907.a n = A020936 (n + 1)

end A020936

/-! ## A020936.P3997639029568878302

`A061009(A330410(n+1))`
-/

namespace A020936.P3997639029568878302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061009 (A330410 (n + 1)).toNat

end

end A020936.P3997639029568878302

namespace A020936

/-- `A061009(A330410(n+1))` -/
def P3997639029568878302.Spec : Prop :=
  ∀ n, P3997639029568878302.a n = A020936 (n + 1)

end A020936

/-!
# A020937: Greatest k such that (k-th prime) < (7 times n-th prime).

The programs for A020937, the canonical program `A020937.P6390950352906221461` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020937 has offset 1).

The definition of A020937 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1676 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020937.P6390950352906221461

`A000720(A272470(1+n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A020937

/-- `A000720(A272470(1+n))` -/
def P6390950352906221461.Spec : Prop :=
  ∀ n, P6390950352906221461.a n = A020937 (n + 1)

theorem P6390950352906221461.correct : P6390950352906221461.Spec := by
  intro n
  simp only [A020937, Nat.add_sub_cancel]

end A020937

/-! ## A020937.P2323449706749761856

`A230980(7*A000040(n+1))`
-/

namespace A020937.P2323449706749761856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (7 * A000040 (n + 1)).toNat

end

end A020937.P2323449706749761856

namespace A020937

/-- `A230980(7*A000040(n+1))` -/
def P2323449706749761856.Spec : Prop :=
  ∀ n, P2323449706749761856.a n = A020937 (n + 1)

end A020937

/-!
# A020938: Greatest k such that (k-th prime) < (8 times n-th prime).

The programs for A020938, the canonical program `A020938.P7358569268824993959` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020938 has offset 1).

The definition of A020938 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1492 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020938.P7358569268824993959

`A000720(Δ[8*A007504(n)])`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A020938

/-- `A000720(Δ[8*A007504(n)])` -/
def P7358569268824993959.Spec : Prop :=
  ∀ n, P7358569268824993959.a n = A020938 (n + 1)

theorem P7358569268824993959.correct : P7358569268824993959.Spec := by
  intro n
  simp only [A020938, Nat.add_sub_cancel]

end A020938

/-! ## A020938.P6300318222145748366

`A099802(A001749(n+1))`
-/

namespace A020938.P6300318222145748366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (A001749 (n + 1)).toNat

end

end A020938.P6300318222145748366

namespace A020938

/-- `A099802(A001749(n+1))` -/
def P6300318222145748366.Spec : Prop :=
  ∀ n, P6300318222145748366.a n = A020938 (n + 1)

end A020938

/-!
# A020939: Greatest k such that (k-th prime) < (9 times n-th prime).

The programs for A020939, the canonical program `A020939.P15965853669222690897` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020939 has offset 1).

The definition of A020939 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1345 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020939.P15965853669222690897

`A000720(Δ[9*A007504(n)])`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A020939

/-- `A000720(Δ[9*A007504(n)])` -/
def P15965853669222690897.Spec : Prop :=
  ∀ n, P15965853669222690897.a n = A020939 (n + 1)

theorem P15965853669222690897.correct : P15965853669222690897.Spec := by
  intro n
  simp only [A020939, Nat.add_sub_cancel]

end A020939

/-!
# A020940: Greatest k such that (k-th prime) < (10 times n-th prime).

The programs for A020940, the canonical program `A020940.P5276591918932101259` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020940 has offset 1).

The definition of A020940 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1229 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020940.P5276591918932101259

`A038801(Δ[A007504(n)])`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A020940

/-- `A038801(Δ[A007504(n)])` -/
def P5276591918932101259.Spec : Prop :=
  ∀ n, P5276591918932101259.a n = A020940 (n + 1)

theorem P5276591918932101259.correct : P5276591918932101259.Spec := by
  intro n
  simp only [A020940, Nat.add_sub_cancel]

end A020940

/-! ## A020940.P11399850337278186499

`A000720(A142342(1+n))`
-/

namespace A020940.P11399850337278186499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A142342 (1 + n)).toNat

end

end A020940.P11399850337278186499

namespace A020940

/-- `A000720(A142342(1+n))` -/
def P11399850337278186499.Spec : Prop :=
  ∀ n, P11399850337278186499.a n = A020940 (n + 1)

end A020940

/-! ## A020940.P17353229360215719311

`A099802(A001750(n+1))`
-/

namespace A020940.P17353229360215719311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099802 (A001750 (n + 1)).toNat

end

end A020940.P17353229360215719311

namespace A020940

/-- `A099802(A001750(n+1))` -/
def P17353229360215719311.Spec : Prop :=
  ∀ n, P17353229360215719311.a n = A020940 (n + 1)

end A020940

/-! ## A020940.P3175501206699611112

`A143143(A030670(n+1))`
-/

namespace A020940.P3175501206699611112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143143 (A030670 (n + 1)).toNat

end

end A020940.P3175501206699611112

namespace A020940

/-- `A143143(A030670(n+1))` -/
def P3175501206699611112.Spec : Prop :=
  ∀ n, P3175501206699611112.a n = A020940 (n + 1)

end A020940

/-!
# A020941: Main diagonal of Wythoff array: w(n,n)=[ n*tau ]F(n+1)+(n-1)F(n), where tau=(1+sqrt(5))/2, F(n) = Fibonacci numbers.

The programs for A020941, the canonical program `A020941.P5396589530761591526` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020941 has offset 1).

The definition of A020941 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020941.P5396589530761591526

`floor((n+1)*ϕ)*A000045(n+2)+n*A000045(n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020941

/-- `floor((n+1)*ϕ)*A000045(n+2)+n*A000045(n+1)` -/
def P5396589530761591526.Spec : Prop :=
  ∀ n, P5396589530761591526.a n = A020941 (n + 1)

theorem P5396589530761591526.correct : P5396589530761591526.Spec := by
  intro n
  simp only [A020941, Nat.add_sub_cancel]

end A020941

/-! ## A020941.P2024196466032943678

`A083412(∑[4*n])`
-/

namespace A020941.P2024196466032943678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083412 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A020941.P2024196466032943678

namespace A020941

/-- `A083412(∑[4*n])` -/
def P2024196466032943678.Spec : Prop :=
  ∀ n, P2024196466032943678.a n = A020941 (n + 1)

end A020941

/-! ## A020941.P16725410148926073458

`A035513(∑[4*n]+1)`
-/

namespace A020941.P16725410148926073458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035513 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A020941.P16725410148926073458

namespace A020941

/-- `A035513(∑[4*n]+1)` -/
def P16725410148926073458.Spec : Prop :=
  ∀ n, P16725410148926073458.a n = A020941 (n + 1)

end A020941

/-! ## A020941.P1972780217617822825

`record[A003982(n)*A035513(n+1)]`
-/

namespace A020941.P1972780217617822825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A035513 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020941.P1972780217617822825

namespace A020941

/-- `record[A003982(n)*A035513(n+1)]` -/
def P1972780217617822825.Spec : Prop :=
  ∀ n, P1972780217617822825.a n = A020941 (n + 1)

end A020941

/-! ## A020941.P16653535178090879776

`record[gcd(A035513(n+1), A114327(n))]`
-/

namespace A020941.P16653535178090879776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A035513 (n + 1)) (A114327 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020941.P16653535178090879776

namespace A020941

/-- `record[gcd(A035513(n+1), A114327(n))]` -/
def P16653535178090879776.Spec : Prop :=
  ∀ n, (P16653535178090879776.a n : ℤ) = A020941 (n + 1)

end A020941

/-!
# A020942: First column of 3rd-order Zeckendorf array A136189.

The programs for A020942, the canonical program `A020942.P5836413996573018086` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020942 has offset 1).

The definition of A020942 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020942.P5836413996573018086

`A136496(n+1)-1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A020942

/-- `A136496(n+1)-1` -/
def P5836413996573018086.Spec : Prop :=
  ∀ n, P5836413996573018086.a n = A020942 (n + 1)

theorem P5836413996573018086.correct : P5836413996573018086.Spec := by
  intro n
  simp only [A020942, Nat.add_sub_cancel]

end A020942

/-! ## A020942.P1404808336850212408

`A202342(n+1)+n`
-/

namespace A020942.P1404808336850212408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (n + 1) + (n : ℤ)

end

end A020942.P1404808336850212408

namespace A020942

/-- `A202342(n+1)+n` -/
def P1404808336850212408.Spec : Prop :=
  ∀ n, P1404808336850212408.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P7113918625684009777

`A005374(n)+∑[A202340(n)]+n`
-/

namespace A020942.P7113918625684009777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005374 n + (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ))

end

end A020942.P7113918625684009777

namespace A020942

/-- `A005374(n)+∑[A202340(n)]+n` -/
def P7113918625684009777.Spec : Prop :=
  ∀ n, P7113918625684009777.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P16895489755036729199

`A064105(n+1)-A136495(n+1)`
-/

namespace A020942.P16895489755036729199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064105 (n + 1) - A136495 (n + 1)

end

end A020942.P16895489755036729199

namespace A020942

/-- `A064105(n+1)-A136495(n+1)` -/
def P16895489755036729199.Spec : Prop :=
  ∀ n, P16895489755036729199.a n = A020942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16895489755036729199.correct : P16895489755036729199.Spec := by
  intro n
  simp only [A020942, Nat.add_sub_cancel, A020942.P16895489755036729199.a, A020942.P5836413996573018086.a, A064105, A064105.P10505817968738943948.a, A136495, A136495.P596664169401550958.a, A136496, A136496.P805941965056846939.a, A005374, A005374.P13862197180797613727.a, A381841, A381841.P11592063328882471830.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020942

/-! ## A020942.P18135412693920483269

`A372749(n+1)-A064106(n+1)`
-/

namespace A020942.P18135412693920483269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372749 (n + 1) - A064106 (n + 1)

end

end A020942.P18135412693920483269

namespace A020942

/-- `A372749(n+1)-A064106(n+1)` -/
def P18135412693920483269.Spec : Prop :=
  ∀ n, P18135412693920483269.a n = A020942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18135412693920483269.correct : P18135412693920483269.Spec := by
  intro n
  simp only [A020942, Nat.add_sub_cancel, A020942.P18135412693920483269.a, A020942.P5836413996573018086.a, A064106, A064106.P240912047226861259.a, A136496, A136496.P805941965056846939.a, A372749, A372749.P13035462491583893748.a, A005374, A005374.P13862197180797613727.a, A064105, A064105.P10505817968738943948.a, A136495, A136495.P596664169401550958.a, A202342, A202342.P5796561117243952660.a, A381841, A381841.P11592063328882471830.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020942

/-! ## A020942.P15764305804973358129

`A372757(n+1)%A372752(n+1)`
-/

namespace A020942.P15764305804973358129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A372757 (n + 1)) (A372752 (n + 1))

end

end A020942.P15764305804973358129

namespace A020942

/-- `A372757(n+1)%A372752(n+1)` -/
def P15764305804973358129.Spec : Prop :=
  ∀ n, P15764305804973358129.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P6015173818277309285

`A136495(n+1)+A005374(n)+n`
-/

namespace A020942.P6015173818277309285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136495 (n + 1) + (A005374 n + (n : ℤ))

end

end A020942.P6015173818277309285

namespace A020942

/-- `A136495(n+1)+A005374(n)+n` -/
def P6015173818277309285.Spec : Prop :=
  ∀ n, P6015173818277309285.a n = A020942 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6015173818277309285.correct : P6015173818277309285.Spec := by
  intro n
  simp only [A020942, Nat.add_sub_cancel, A020942.P6015173818277309285.a, A020942.P5836413996573018086.a, A005374, A005374.P13862197180797613727.a, A136495, A136495.P596664169401550958.a, A136496, A136496.P805941965056846939.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020942

/-! ## A020942.P15621631008176084799

`A064106(n+1)-A064105(n+1)+n`
-/

namespace A020942.P15621631008176084799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064106 (n + 1) - A064105 (n + 1) + (n : ℤ)

end

end A020942.P15621631008176084799

namespace A020942

/-- `A064106(n+1)-A064105(n+1)+n` -/
def P15621631008176084799.Spec : Prop :=
  ∀ n, P15621631008176084799.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P16811769701458418170

`A202342(∑[A202340(n)])`
-/

namespace A020942.P16811769701458418170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202342 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A020942.P16811769701458418170

namespace A020942

/-- `A202342(∑[A202340(n)])` -/
def P16811769701458418170.Spec : Prop :=
  ∀ n, P16811769701458418170.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P16140219108069910566

`A136495(∑[A202340(n)])+n`
-/

namespace A020942.P16140219108069910566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136495 (∑ j ∈ Finset.range (n + 1), f1 j).toNat + (n : ℤ)

end

end A020942.P16140219108069910566

namespace A020942

/-- `A136495(∑[A202340(n)])+n` -/
def P16140219108069910566.Spec : Prop :=
  ∀ n, P16140219108069910566.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P6603550965505851410

`A136495(A136495(n+1))+n`
-/

namespace A020942.P6603550965505851410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136495 (A136495 (n + 1)).toNat + (n : ℤ)

end

end A020942.P6603550965505851410

namespace A020942

/-- `A136495(A136495(n+1))+n` -/
def P6603550965505851410.Spec : Prop :=
  ∀ n, P6603550965505851410.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P11747279722375103976

`A288696(Δ[n²])-(n+1)`
-/

namespace A020942.P11747279722375103976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288696 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n + 1 : ℤ)

end

end A020942.P11747279722375103976

namespace A020942

/-- `A288696(Δ[n²])-(n+1)` -/
def P11747279722375103976.Spec : Prop :=
  ∀ n, P11747279722375103976.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P14084632732176644458

`lt[1, A202340(n)]+n`
-/

namespace A020942.P14084632732176644458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202340 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + n

end

end A020942.P14084632732176644458

namespace A020942

/-- `lt[1, A202340(n)]+n` -/
def P14084632732176644458.Spec : Prop :=
  ∀ n, (P14084632732176644458.a n : ℤ) = A020942 (n + 1)

end A020942

/-! ## A020942.P13719872801215005252

`∑[runs[A372758(n+1)]]+n`
-/

namespace A020942.P13719872801215005252
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372758 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A020942.P13719872801215005252

namespace A020942

/-- `∑[runs[A372758(n+1)]]+n` -/
def P13719872801215005252.Spec : Prop :=
  ∀ n, (P13719872801215005252.a n : ℤ) = A020942 (n + 1)

end A020942

/-! ## A020942.P288436384960924536

`A136495(eq[2, A202340(n)])`
-/

namespace A020942.P288436384960924536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136495 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A020942.P288436384960924536

namespace A020942

/-- `A136495(eq[2, A202340(n)])` -/
def P288436384960924536.Spec : Prop :=
  ∀ n, P288436384960924536.a n = A020942 (n + 1)

end A020942

/-! ## A020942.P16826868827570725806

`eq[A202340(n), A236213(n+1)]+n`
-/

namespace A020942.P16826868827570725806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202340 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236213 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + n

end

end A020942.P16826868827570725806

namespace A020942

/-- `eq[A202340(n), A236213(n+1)]+n` -/
def P16826868827570725806.Spec : Prop :=
  ∀ n, (P16826868827570725806.a n : ℤ) = A020942 (n + 1)

end A020942

/-! ## A020942.P1674350100746619906

`eq[2, A105083(n)]`
-/

namespace A020942.P1674350100746619906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105083 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020942.P1674350100746619906

namespace A020942

/-- `eq[2, A105083(n)]` -/
def P1674350100746619906.Spec : Prop :=
  ∀ n, (P1674350100746619906.a n : ℤ) = A020942 (n + 1)

end A020942

/-! ## A020942.P14814791637982208786

`fp[A372759(n+2)]`
-/

namespace A020942.P14814791637982208786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372759 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A020942.P14814791637982208786

namespace A020942

/-- `fp[A372759(n+2)]` -/
def P14814791637982208786.Spec : Prop :=
  ∀ n, (P14814791637982208786.a n : ℤ) = A020942 (n + 1)

end A020942

/-! ## A020942.P2088472196307830301

`A023443(A136496(n+1))`
-/

namespace A020942.P2088472196307830301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A136496 (n + 1)).toNat

end

end A020942.P2088472196307830301

namespace A020942

/-- `A023443(A136496(n+1))` -/
def P2088472196307830301.Spec : Prop :=
  ∀ n, P2088472196307830301.a n = A020942 (n + 1)

end A020942

/-!
# A020943: a(2n+1) = |a(2n) - a(2n-1)|, a(2n) = a(n) + a(n-1).

The programs for A020943, there is no canonical definition to state claims against.
-/

/-! ## A020943.P13009908822786170537

`A370637(A000010(2*n+5))%A286622(n)`
-/

namespace A020943.P13009908822786170537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A370637 (A000010 (2 * n + 5)).toNat) (A286622 n)

end

end A020943.P13009908822786170537

/-! ## A020943.P12812815878787118693

`and(p?[A051652(n)], A025422(n))`
-/

namespace A020943.P12812815878787118693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051652 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A025422 n)

end

end A020943.P12812815878787118693

/-! ## A020943.P12064564923249868552

`and(A027907(n), A172474(A004320(n)))`
-/

namespace A020943.P12064564923249868552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A027907 n) (A172474 (A004320 n).toNat)

end

end A020943.P12064564923249868552

/-! ## A020943.P12800758300674539947

`A333880(n+2)+A055641(A011782(n))`
-/

namespace A020943.P12800758300674539947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333880 (n + 2) + A055641 (A011782 n).toNat

end

end A020943.P12800758300674539947

/-! ## A020943.P5975853539928690555

`A342845(A007283(A001316(n))-A269978(n+1))`
-/

namespace A020943.P5975853539928690555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342845 (A007283 (A001316 n).toNat - A269978 (n + 1)).toNat

end

end A020943.P5975853539928690555

/-!
# A020944: a(2n+1) = |a(2n) - a(2n-1)|, a(2n) = a(n) + a(n-1), a(0) = -1.

The programs for A020944, the canonical program `A020944.P8623549795546838227` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020944 has offset 0).

The definition of A020944 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020944.P8623549795546838227

`A020952(n)-3*A020951(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A020944

/-- `A020952(n)-3*A020951(n)` -/
def P8623549795546838227.Spec : Prop :=
  ∀ n, P8623549795546838227.a n = A020944 n

theorem P8623549795546838227.correct : P8623549795546838227.Spec := by
  intro n
  simp only [A020944]

end A020944

/-! ## A020944.P8255599673685102979

`A002487(n+1)-A005843(A020951(n))`
-/

namespace A020944.P8255599673685102979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (n + 1) - A005843 (A020951 n).toNat

end

end A020944.P8255599673685102979

namespace A020944

/-- `A002487(n+1)-A005843(A020951(n))` -/
def P8255599673685102979.Spec : Prop :=
  ∀ n, P8255599673685102979.a n = A020944 n

end A020944

/-! ## A020944.P5659493675357167277

`A324338(A003188(n))-2*A020951(n)`
-/

namespace A020944.P5659493675357167277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324338 (A003188 n).toNat - 2 * A020951 n

end

end A020944.P5659493675357167277

namespace A020944

/-- `A324338(A003188(n))-2*A020951(n)` -/
def P5659493675357167277.Spec : Prop :=
  ∀ n, P5659493675357167277.a n = A020944 n

end A020944

/-! ## A020944.P10249919973973213078

`A007306(A003602(n+1))-2*A020951(n)`
-/

namespace A020944.P10249919973973213078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (A003602 (n + 1)).toNat - 2 * A020951 n

end

end A020944.P10249919973973213078

namespace A020944

/-- `A007306(A003602(n+1))-2*A020951(n)` -/
def P10249919973973213078.Spec : Prop :=
  ∀ n, P10249919973973213078.a n = A020944 n

end A020944

/-! ## A020944.P9034196321957729871

`A007306(A003602(n+1))-A005843(A020951(n))`
-/

namespace A020944.P9034196321957729871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (A003602 (n + 1)).toNat - A005843 (A020951 n).toNat

end

end A020944.P9034196321957729871

namespace A020944

/-- `A007306(A003602(n+1))-A005843(A020951(n))` -/
def P9034196321957729871.Spec : Prop :=
  ∀ n, P9034196321957729871.a n = A020944 n

end A020944

/-! ## A020944.P12068379063678111627

`A020951(A117120(n+1))-A000007(n)`
-/

namespace A020944.P12068379063678111627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 (A117120 (n + 1)).toNat - A000007 n

end

end A020944.P12068379063678111627

namespace A020944

/-- `A020951(A117120(n+1))-A000007(n)` -/
def P12068379063678111627.Spec : Prop :=
  ∀ n, P12068379063678111627.a n = A020944 n

end A020944

/-! ## A020944.P6879276187414548948

`A288003(A005408(n))-2*A020951(n)`
-/

namespace A020944.P6879276187414548948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A005408 n).toNat - 2 * A020951 n

end

end A020944.P6879276187414548948

namespace A020944

/-- `A288003(A005408(n))-2*A020951(n)` -/
def P6879276187414548948.Spec : Prop :=
  ∀ n, P6879276187414548948.a n = A020944 n

end A020944

/-! ## A020944.P368288940053836696

`A288003(A267872(n))-2*A020951(n)`
-/

namespace A020944.P368288940053836696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A267872 n).toNat - 2 * A020951 n

end

end A020944.P368288940053836696

namespace A020944

/-- `A288003(A267872(n))-2*A020951(n)` -/
def P368288940053836696.Spec : Prop :=
  ∀ n, P368288940053836696.a n = A020944 n

end A020944

/-! ## A020944.P13656148365698875228

`A288003(2*n+1)-A005843(A020951(n))`
-/

namespace A020944.P13656148365698875228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (2 * n + 1) - A005843 (A020951 n).toNat

end

end A020944.P13656148365698875228

namespace A020944

/-- `A288003(2*n+1)-A005843(A020951(n))` -/
def P13656148365698875228.Spec : Prop :=
  ∀ n, P13656148365698875228.a n = A020944 n

end A020944

/-! ## A020944.P8424760874665146403

`A288003(A004767(n))-2*A020951(n)`
-/

namespace A020944.P8424760874665146403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A004767 n).toNat - 2 * A020951 n

end

end A020944.P8424760874665146403

namespace A020944

/-- `A288003(A004767(n))-2*A020951(n)` -/
def P8424760874665146403.Spec : Prop :=
  ∀ n, P8424760874665146403.a n = A020944 n

end A020944

/-! ## A020944.P16586824939466965922

`A288003(A017113(n))-2*A020951(n)`
-/

namespace A020944.P16586824939466965922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A017113 n).toNat - 2 * A020951 n

end

end A020944.P16586824939466965922

namespace A020944

/-- `A288003(A017113(n))-2*A020951(n)` -/
def P16586824939466965922.Spec : Prop :=
  ∀ n, P16586824939466965922.a n = A020944 n

end A020944

/-! ## A020944.P4259298727986203547

`A295515(A004768(n))-2*A020951(n)`
-/

namespace A020944.P4259298727986203547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295515 (A004768 n).toNat - 2 * A020951 n

end

end A020944.P4259298727986203547

namespace A020944

/-- `A295515(A004768(n))-2*A020951(n)` -/
def P4259298727986203547.Spec : Prop :=
  ∀ n, P4259298727986203547.a n = A020944 n

end A020944

/-! ## A020944.P7265547793018280551

`A287730(A116882(n+1))-A000007(n)`
-/

namespace A020944.P7265547793018280551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287730 (A116882 (n + 1)).toNat - A000007 n

end

end A020944.P7265547793018280551

namespace A020944

/-- `A287730(A116882(n+1))-A000007(n)` -/
def P7265547793018280551.Spec : Prop :=
  ∀ n, P7265547793018280551.a n = A020944 n

end A020944

/-! ## A020944.P13940139576052930751

`A295515(A116882(n+1))-A020951(n)`
-/

namespace A020944.P13940139576052930751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295515 (A116882 (n + 1)).toNat - A020951 n

end

end A020944.P13940139576052930751

namespace A020944

/-- `A295515(A116882(n+1))-A020951(n)` -/
def P13940139576052930751.Spec : Prop :=
  ∀ n, P13940139576052930751.a n = A020944 n

end A020944

/-!
# A020946: a(n) is the smallest number k such that A002487(k) = n.

The programs for A020946, there is no canonical definition to state claims against.
-/

/-! ## A020946.P11022941608452147719

`A020950(A028310(n))+n²%(n+1)`
-/

namespace A020946.P11022941608452147719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020950 (A028310 n).toNat + ((n ^ 2 % (n + 1) : ℕ) : ℤ)

end

end A020946.P11022941608452147719

/-! ## A020946.P2144520920149822279

`A057427(n)+A020950(A028310(n))`
-/

namespace A020946.P2144520920149822279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A020950 (A028310 n).toNat

end

end A020946.P2144520920149822279

/-! ## A020946.P18075969505051387497

`A020950(A028310(n))-A057428(n)`
-/

namespace A020946.P18075969505051387497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020950 (A028310 n).toNat - A057428 n

end

end A020946.P18075969505051387497

/-! ## A020946.P10081349146956067375

`A020950(A028310(n))+1-A000007(n)`
-/

namespace A020946.P10081349146956067375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020950 (A028310 n).toNat + 1 - A000007 n

end

end A020946.P10081349146956067375

/-! ## A020946.P8815698909492237309

`A294619(A130234(n))+A020950(A028310(n))`
-/

namespace A020946.P8815698909492237309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 (A130234 n).toNat + A020950 (A028310 n).toNat

end

end A020946.P8815698909492237309

/-! ## A020946.P5472669978863232001

`A294619(A322582(n+1))+A020950(A028310(n))`
-/

namespace A020946.P5472669978863232001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 (A322582 (n + 1)).toNat + A020950 (A028310 n).toNat

end

end A020946.P5472669978863232001

/-! ## A020946.P3629789399663383524

`A020950(A028310(n))+A001222(A008578(n+1))`
-/

namespace A020946.P3629789399663383524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020950 (A028310 n).toNat + A001222 (A008578 (n + 1)).toNat

end

end A020946.P3629789399663383524

/-! ## A020946.P12761447566319901302

`A020950(A028310(n))+A000035(comp[2*(n+1)])`
-/

namespace A020946.P12761447566319901302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020950 (A028310 n).toNat + A000035 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A020946.P12761447566319901302

/-! ## A020946.P4884030538495894338

`A020950(A028310(n))+abs(A057428(2*n))`
-/

namespace A020946.P4884030538495894338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020950 (A028310 n).toNat + |A057428 (2 * n)|

end

end A020946.P4884030538495894338

/-! ## A020946.P17379230848793561012

`A020950(A028310(n))+A057428(3*n)²`
-/

namespace A020946.P17379230848793561012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020950 (A028310 n).toNat + A057428 (3 * n) ^ 2

end

end A020946.P17379230848793561012

/-! ## A020946.P944557324411369083

`A294619(A079258(n))+A020950(A028310(n))`
-/

namespace A020946.P944557324411369083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 (A079258 n).toNat + A020950 (A028310 n).toNat

end

end A020946.P944557324411369083

/-! ## A020946.P16354794905286980379

`fo[A002487(n)]`
-/

namespace A020946.P16354794905286980379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020946.P16354794905286980379

/-! ## A020946.P3048872133951145300

`A294619(A380873(n))+A020950(A028310(n))`
-/

namespace A020946.P3048872133951145300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 (A380873 n).toNat + A020950 (A028310 n).toNat

end

end A020946.P3048872133951145300

/-! ## A020946.P91833035190718170

`A294619(A020950(2*n+1))+A020950(A028310(n))`
-/

namespace A020946.P91833035190718170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 (A020950 (2 * n + 1)).toNat + A020950 (A028310 n).toNat

end

end A020946.P91833035190718170

/-! ## A020946.P15476410888362483431

`fo[A283976(2*n)]`
-/

namespace A020946.P15476410888362483431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283976 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020946.P15476410888362483431

/-! ## A020946.P5374294550168630782

`fo[A283977(2*n)]`
-/

namespace A020946.P5374294550168630782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283977 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020946.P5374294550168630782

/-! ## A020946.P9192699233690741259

`fo[A288002(2*n+1)]`
-/

namespace A020946.P9192699233690741259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288002 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020946.P9192699233690741259

/-! ## A020946.P8393729026739030200

`fo[A295515(2*n+1)]`
-/

namespace A020946.P8393729026739030200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295515 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020946.P8393729026739030200

/-! ## A020946.P14348169183870396135

`A266789(A118555(3*(n+1)))+A020950(A028310(n))`
-/

namespace A020946.P14348169183870396135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266789 (A118555 (3 * (n + 1))).toNat + A020950 (A028310 n).toNat

end

end A020946.P14348169183870396135

/-! ## A020946.P16349735637161743536

`A294619(n²)+A020950(A028310(n))`
-/

namespace A020946.P16349735637161743536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294619 (n ^ 2) + A020950 (A028310 n).toNat

end

end A020946.P16349735637161743536

/-!
# A020947: Least k such that A(k) = n, where A( ) is sequence A020943.

The programs for A020947, there is no canonical definition to state claims against.
-/

/-! ## A020947.P3062629883737058742

`fo[A020943(n+1)-1]+1`
-/

namespace A020947.P3062629883737058742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020943 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A020947.P3062629883737058742

/-!
# A020948: Least k such that b(k) = n, where b( ) is sequence A020944.

The programs for A020948, there is no canonical definition to state claims against.
-/

/-! ## A020948.P10032014581875274154

`xor(A020953(n+1), A053644(A020946(n+1)))`
-/

namespace A020948.P10032014581875274154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A020953 (n + 1)) (A053644 (A020946 (n + 1)).toNat)

end

end A020948.P10032014581875274154

/-! ## A020948.P9135435538684333398

`fo[A020944(n)-1]`
-/

namespace A020948.P9135435538684333398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020944 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020948.P9135435538684333398

/-!
# A020949: Least k such that A(k) = n, where A( ) is sequence A020945.

The programs for A020949, there is no canonical definition to state claims against.
-/

/-! ## A020949.P6899365637866552294

`fo[A020945(n+1)-1]+1`
-/

namespace A020949.P6899365637866552294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020945 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A020949.P6899365637866552294

/-!
# A020950: a(n) = k-1, where k is smallest number such that A002487(k) = n.

The programs for A020950, there is no canonical definition to state claims against.
-/

/-! ## A020950.P3266101561550522337

`A020946(1+n)-1`
-/

namespace A020950.P3266101561550522337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020946 (1 + n) - 1

end

end A020950.P3266101561550522337

/-! ## A020950.P3426342382140772109

`xor(1, A020946(n+1))`
-/

namespace A020950.P3426342382140772109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A020946 (n + 1))

end

end A020950.P3426342382140772109

/-! ## A020950.P13429598993568222456

`Δ[∑[A020946(n)]-n]`
-/

namespace A020950.P13429598993568222456
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020946 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020950.P13429598993568222456

/-! ## A020950.P17844885873988488663

`A001489(n+1)+A020946(n+1)+n`
-/

namespace A020950.P17844885873988488663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (n + 1) + (A020946 (n + 1) + (n : ℤ))

end

end A020950.P17844885873988488663

/-! ## A020950.P12121045675783588206

`2*A359050(n+1)`
-/

namespace A020950.P12121045675783588206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A359050 (n + 1)

end

end A020950.P12121045675783588206

/-! ## A020950.P8397704045396789207

`A005843(A359050(n+1))`
-/

namespace A020950.P8397704045396789207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A359050 (n + 1)).toNat

end

end A020950.P8397704045396789207

/-! ## A020950.P10447951233886862270

`fo[A114214(n)-1]`
-/

namespace A020950.P10447951233886862270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114214 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020950.P10447951233886862270

/-! ## A020950.P4853067419132887864

`fo[A002487(n)-1]-1`
-/

namespace A020950.P4853067419132887864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 : ℤ) - 1

end

end A020950.P4853067419132887864

/-! ## A020950.P15230138989404030610

`A004442(A020946(n+1))`
-/

namespace A020950.P15230138989404030610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A020946 (n + 1)).toNat

end

end A020950.P15230138989404030610

/-! ## A020950.P18001084300346426795

`A029578(or(1, A020946(n+1)))`
-/

namespace A020950.P18001084300346426795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (Int.lor 1 (A020946 (n + 1))).toNat

end

end A020950.P18001084300346426795

/-! ## A020950.P2922955716876989325

`A004275(A020946(n+1)+1)%(A020946(n+1)+1)`
-/

namespace A020950.P2922955716876989325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004275 (A020946 (n + 1) + 1).toNat) (A020946 (n + 1) + 1)

end

end A020950.P2922955716876989325

/-! ## A020950.P18226883453395327089

`2*A087734(A020953(n+1)/2)`
-/

namespace A020950.P18226883453395327089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087734 (SequenceMachineLib.roundAway ((A020953 (n + 1) : ℚ) / 2)).toNat

end

end A020950.P18226883453395327089

/-! ## A020950.P9205482800481213736

`A087734(A020953(n+1))`
-/

namespace A020950.P9205482800481213736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087734 (A020953 (n + 1)).toNat

end

end A020950.P9205482800481213736

/-! ## A020950.P10826534728983502767

`A004524(2*A020946(n+1))`
-/

namespace A020950.P10826534728983502767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (2 * A020946 (n + 1)).toNat

end

end A020950.P10826534728983502767

/-! ## A020950.P13376323149143873823

`2*A359051(A005728(n))`
-/

namespace A020950.P13376323149143873823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A359051 (A005728 n).toNat

end

end A020950.P13376323149143873823

/-!
# A020951: a(2n+1)=a(n), a(2n)=a(n)+a(n-1).

The programs for A020951, the canonical program `A020951.P11641910036486641149` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020951 has offset 0).

The definition of A020951 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020951.P17128966562854603819

`A020944(A117120(1+n))`
-/

namespace A020951.P17128966562854603819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020944 (A117120 (1 + n)).toNat

end

end A020951.P17128966562854603819

namespace A020951

/-- `A020944(A117120(1+n))` -/
def P17128966562854603819.Spec : Prop :=
  ∀ n, P17128966562854603819.a n = A020951 n

end A020951

/-! ## A020951.P11641910036486641149

`A002487(ceil(A036044(n)/4))`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A020951

/-- `A002487(ceil(A036044(n)/4))` -/
def P11641910036486641149.Spec : Prop :=
  ∀ n, P11641910036486641149.a n = A020951 n

theorem P11641910036486641149.correct : P11641910036486641149.Spec := by
  intro n
  simp only [A020951]

end A020951

/-! ## A020951.P8228884239882195101

`(A002487(n+1)-A020944(n))/2`
-/

namespace A020951.P8228884239882195101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002487 (n + 1) - A020944 n : ℚ) / 2

end

end A020951.P8228884239882195101

namespace A020951

/-- `(A002487(n+1)-A020944(n))/2` -/
def P8228884239882195101.Spec : Prop :=
  ∀ n, P8228884239882195101.a n = (A020951 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8228884239882195101.correct : P8228884239882195101.Spec := by
  intro n
  simp only [A020951, Nat.add_sub_cancel, A020951.P8228884239882195101.a, A020951.P11641910036486641149.a, A002487, A002487.P14011177000981426228.a, A020944, A020944.P8623549795546838227.a, A036044, A036044.P16648927426293672306.a, A020952, A020952.P6062698508245563205.a, A035327, A035327.P258997810375859489.a, A055945, A055945.P5963763732554067333.a, A038572, A038572.P6039021529582153667.a, A053644, A053644.P1707366427427647095.a, A000035, A000035.P2023072528413494694.a, A004526, A004526.P10084182425416171735.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A020951

/-! ## A020951.P2116060747271199606

`A287729(A116882(n+1))`
-/

namespace A020951.P2116060747271199606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287729 (A116882 (n + 1)).toNat

end

end A020951.P2116060747271199606

namespace A020951

/-- `A287729(A116882(n+1))` -/
def P2116060747271199606.Spec : Prop :=
  ∀ n, P2116060747271199606.a n = A020951 n

end A020951

/-! ## A020951.P6036918830152831857

`A287730(2*A116882(n+1))`
-/

namespace A020951.P6036918830152831857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287730 (2 * A116882 (n + 1)).toNat

end

end A020951.P6036918830152831857

namespace A020951

/-- `A287730(2*A116882(n+1))` -/
def P6036918830152831857.Spec : Prop :=
  ∀ n, P6036918830152831857.a n = A020951 n

end A020951

/-!
# A020952: a(2n+1)=a(n), a(2n)=a(n)+a(n-1).

The programs for A020952, the canonical program `A020952.P6062698508245563205` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020952 has offset 0).

The definition of A020952 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020952.P6062698508245563205

`A020951(n)+A002487(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A020952

/-- `A020951(n)+A002487(n+1)` -/
def P6062698508245563205.Spec : Prop :=
  ∀ n, P6062698508245563205.a n = A020952 n

theorem P6062698508245563205.correct : P6062698508245563205.Spec := by
  intro n
  simp only [A020952]

end A020952

/-! ## A020952.P11221086458101334161

`A020944(n)+A008585(A020951(n))`
-/

namespace A020952.P11221086458101334161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020944 n + A008585 (A020951 n).toNat

end

end A020952.P11221086458101334161

namespace A020952

/-- `A020944(n)+A008585(A020951(n))` -/
def P11221086458101334161.Spec : Prop :=
  ∀ n, P11221086458101334161.a n = A020952 n

end A020952

/-! ## A020952.P2486243201776028788

`A324338(A003188(n))+A020951(n)`
-/

namespace A020952.P2486243201776028788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324338 (A003188 n).toNat + A020951 n

end

end A020952.P2486243201776028788

namespace A020952

/-- `A324338(A003188(n))+A020951(n)` -/
def P2486243201776028788.Spec : Prop :=
  ∀ n, P2486243201776028788.a n = A020952 n

end A020952

/-! ## A020952.P8542527871471293971

`A020951(n)+A007306(A003602(n+1))`
-/

namespace A020952.P8542527871471293971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 n + A007306 (A003602 (n + 1)).toNat

end

end A020952.P8542527871471293971

namespace A020952

/-- `A020951(n)+A007306(A003602(n+1))` -/
def P8542527871471293971.Spec : Prop :=
  ∀ n, P8542527871471293971.a n = A020952 n

end A020952

/-! ## A020952.P7391495411828593914

`A288003(2*n+1)+A020951(n)`
-/

namespace A020952.P7391495411828593914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (2 * n + 1) + A020951 n

end

end A020952.P7391495411828593914

namespace A020952

/-- `A288003(2*n+1)+A020951(n)` -/
def P7391495411828593914.Spec : Prop :=
  ∀ n, P7391495411828593914.a n = A020952 n

end A020952

/-! ## A020952.P3942139171255376282

`A295515(2*(n+1))+A020951(n)`
-/

namespace A020952.P3942139171255376282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295515 (2 * (n + 1)) + A020951 n

end

end A020952.P3942139171255376282

namespace A020952

/-- `A295515(2*(n+1))+A020951(n)` -/
def P3942139171255376282.Spec : Prop :=
  ∀ n, P3942139171255376282.a n = A020952 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3942139171255376282.correct : P3942139171255376282.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020952] [A020952.P3942139171255376282.a, A020952.P6062698508245563205.a] [A002487, A002487.P14011177000981426228.a, A020951, A020951.P11641910036486641149.a, A295515, A295515.P11785583445350184235.a, A036044, A036044.P16648927426293672306.a, A035327, A035327.P258997810375859489.a, A055945, A055945.P5963763732554067333.a, A038572, A038572.P6039021529582153667.a, A053644, A053644.P1707366427427647095.a]

end A020952

/-! ## A020952.P404391567819949671

`A020951(A004758(n+1)-1)+A020951(n)`
-/

namespace A020952.P404391567819949671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 (A004758 (n + 1) - 1).toNat + A020951 n

end

end A020952.P404391567819949671

namespace A020952

/-- `A020951(A004758(n+1)-1)+A020951(n)` -/
def P404391567819949671.Spec : Prop :=
  ∀ n, P404391567819949671.a n = A020952 n

end A020952

/-! ## A020952.P16964094087391073201

`A174980(A171763(2*n+1))+A020951(n)`
-/

namespace A020952.P16964094087391073201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174980 (A171763 (2 * n + 1)).toNat + A020951 n

end

end A020952.P16964094087391073201

namespace A020952

/-- `A174980(A171763(2*n+1))+A020951(n)` -/
def P16964094087391073201.Spec : Prop :=
  ∀ n, P16964094087391073201.a n = A020952 n

end A020952

/-! ## A020952.P5139041918551335751

`A020951(A004758(2*n+1))+A020951(n)`
-/

namespace A020952.P5139041918551335751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 (A004758 (2 * n + 1)).toNat + A020951 n

end

end A020952.P5139041918551335751

namespace A020952

/-- `A020951(A004758(2*n+1))+A020951(n)` -/
def P5139041918551335751.Spec : Prop :=
  ∀ n, P5139041918551335751.a n = A020952 n

end A020952

/-! ## A020952.P8546270748389603279

`A020951(n)+A295515(A116882(n+1))+A020951(n)`
-/

namespace A020952.P8546270748389603279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 n + (A295515 (A116882 (n + 1)).toNat + A020951 n)

end

end A020952.P8546270748389603279

namespace A020952

/-- `A020951(n)+A295515(A116882(n+1))+A020951(n)` -/
def P8546270748389603279.Spec : Prop :=
  ∀ n, P8546270748389603279.a n = A020952 n

end A020952

/-!
# A020953: Least k such that A020951(k) = n.

The programs for A020953, there is no canonical definition to state claims against.
-/

/-! ## A020953.P9988973981227955753

`or(A020948(n+1), A020950(n+1))-A000007(n)`
-/

namespace A020953.P9988973981227955753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A020948 (n + 1)) (A020950 (n + 1)) - A000007 n

end

end A020953.P9988973981227955753

/-! ## A020953.P14755319388092404574

`or(A020948(n+1), A020950(n+1))%A016862(n)`
-/

namespace A020953.P14755319388092404574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.lor (A020948 (n + 1)) (A020950 (n + 1))) (A016862 n)

end

end A020953.P14755319388092404574

/-! ## A020953.P14837295975232929629

`xor(A020948(n+1), A053644(A020946(n+1)))`
-/

namespace A020953.P14837295975232929629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A020948 (n + 1)) (A053644 (A020946 (n + 1)).toNat)

end

end A020953.P14837295975232929629

/-! ## A020953.P11155118580662121318

`or(A020948(n+1)%A182979(3*n+2), A020950(n+1))`
-/

namespace A020953.P11155118580662121318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A020948 (n + 1)) (A182979 (3 * n + 2))) (A020950 (n + 1))

end

end A020953.P11155118580662121318

/-! ## A020953.P4320269260661951280

`fo[A020951(n)-1]`
-/

namespace A020953.P4320269260661951280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020951 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A020953.P4320269260661951280

/-! ## A020953.P16740150848864244252

`or(A020948(n+1)%A038547(3*n+1), A020950(n+1))`
-/

namespace A020953.P16740150848864244252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.tmod (A020948 (n + 1)) (A038547 (3 * n + 1))) (A020950 (n + 1))

end

end A020953.P16740150848864244252

/-!
# A020955: a(n) = n^(2^n - n - 1).

The programs for A020955, the canonical program `A020955.P9159869727305971171` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020955 has offset 0).

The definition of A020955 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A020955.anchor (n : ℕ) : (A020955 n : ℚ) = (n : ℚ) ^ ((2 ^ n : ℤ) - (n : ℤ) - 1 : ℤ)` in `Proof.A020.A020955`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020955.P9159869727305971171

`n^(2^n-n-1)`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020955

/-- `n^(2^n-n-1)` -/
def P9159869727305971171.Spec : Prop :=
  ∀ n, P9159869727305971171.a n = (A020955 n : ℚ)

end A020955

/-! ## A020955.P5871771692929738142

`sqrt(n²^A000295(n))`
-/

namespace A020955.P5871771692929738142
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((n ^ 2 : ℚ) ^ (A000295 n : ℤ) : ℝ)

end

end A020955.P5871771692929738142

namespace A020955

/-- `sqrt(n²^A000295(n))` -/
def P5871771692929738142.Spec : Prop :=
  ∀ n, P5871771692929738142.a n = (A020955 n : ℝ)

end A020955

/-! ## A020955.P9441096038005259321

`A003992(A005418(2*n+1)-(n+1))`
-/

namespace A020955.P9441096038005259321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003992 (A005418 (2 * n + 1) - (n + 1 : ℤ)).toNat

end

end A020955.P9441096038005259321

namespace A020955

/-- `A003992(A005418(2*n+1)-(n+1))` -/
def P9441096038005259321.Spec : Prop :=
  ∀ n, P9441096038005259321.a n = A020955 n

end A020955

/-!
# A020956: a(n) = Sum_{k>=1} floor(tau^(n-k)) where tau is A001622.

The programs for A020956, the canonical program `A020956.P4854933553144711134` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020956 has offset 1).

The definition of A020956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020956.P4854933553144711134

`ogf((1-x^2+x^3)/(1-2x-x^2+3x^3-x^5))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020956

/-- `ogf((1-x^2+x^3)/(1-2x-x^2+3x^3-x^5))` -/
def P4854933553144711134.Spec : Prop :=
  ∀ n, P4854933553144711134.a n = A020956 (n + 1)

theorem P4854933553144711134.correct : P4854933553144711134.Spec := by
  intro n
  simp only [A020956, Nat.add_sub_cancel]

end A020956

/-! ## A020956.P12479678883010095635

`A000032(n+2)-ceil((n+1)/2)-1`
-/

namespace A020956.P12479678883010095635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 2) - ⌈(n + 1 : ℚ) / 2⌉ - 1

end

end A020956.P12479678883010095635

namespace A020956

/-- `A000032(n+2)-ceil((n+1)/2)-1` -/
def P12479678883010095635.Spec : Prop :=
  ∀ n, P12479678883010095635.a n = A020956 (n + 1)

end A020956

/-! ## A020956.P12357519615707689926

`A000032(n+2)-(2*(n+1)+5-(-1)^(n+1))/4`
-/

namespace A020956.P12357519615707689926
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (n + 2) : ℚ) - ((2 * (n + 1) + 5 : ℤ) - (-1) ^ (n + 1) : ℚ) / 4

end

end A020956.P12357519615707689926

namespace A020956

/-- `A000032(n+2)-(2*(n+1)+5-(-1)^(n+1))/4` -/
def P12357519615707689926.Spec : Prop :=
  ∀ n, P12357519615707689926.a n = (A020956 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12357519615707689926.correct : P12357519615707689926.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020956] [A020956.P12357519615707689926.a, A020956.P4854933553144711134.a] [A000032, A000032.P8352177345629330861.a]

end A020956

/-! ## A020956.P14161817231880737049

`∑[ogf((1-x^2+x^3)/(1-x-2x^2+x^3+x^4))]`
-/

namespace A020956.P14161817231880737049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 1] [1, -1, -2, 1, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P14161817231880737049

namespace A020956

/-- `∑[ogf((1-x^2+x^3)/(1-x-2x^2+x^3+x^4))]` -/
def P14161817231880737049.Spec : Prop :=
  ∀ n, P14161817231880737049.a n = A020956 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14161817231880737049.correct : P14161817231880737049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020956, Nat.add_sub_cancel, A020956.P14161817231880737049.f1, A020956.P14161817231880737049.a, A020956.P4854933553144711134.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -1, 1] [1, -2, -1, 3, 0, -1] [1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -1, 1] [1, -1, -2, 1, 1] [1] [1, -1, -2, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020956

/-! ## A020956.P15142036618506747671

`2*a(n-2)+a(n-3)+n` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A020956.P15142036618506747671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  2 * a (n - 2) + (a (n - 3) + n)

end

end A020956.P15142036618506747671

namespace A020956

/-- `2*a(n-2)+a(n-3)+n` -/
def P15142036618506747671.Spec : Prop :=
  ∀ n, (P15142036618506747671.a n : ℤ) = A020956 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15142036618506747671.correct : P15142036618506747671.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020956, Nat.add_sub_cancel, A020956.P15142036618506747671.a, A020956.P4854933553144711134.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020956

/-! ## A020956.P10094792498463633325

`∑[a(n-1)+a(n-2)+n%2]` with `a(0)=1, a(1)=1`
-/

namespace A020956.P10094792498463633325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + (f1 (n - 2) + n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P10094792498463633325

namespace A020956

/-- `∑[a(n-1)+a(n-2)+n%2]` -/
def P10094792498463633325.Spec : Prop :=
  ∀ n, (P10094792498463633325.a n : ℤ) = A020956 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10094792498463633325.correct : P10094792498463633325.Spec := by
  sequence_tactic Tactics.keepers_merged [A020956] [A020956.P10094792498463633325.f1, A020956.P10094792498463633325.a, A020956.P4854933553144711134.a] []

end A020956

/-! ## A020956.P868059485693707520

`floor((n+1)/2+a(n-1)+a(n-2))` with `a(0)=1, a(1)=2`
-/

namespace A020956.P868059485693707520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊(n + 1 : ℚ) / 2 + (a (n - 1) + a (n - 2) : ℚ)⌋

end

end A020956.P868059485693707520

namespace A020956

/-- `floor((n+1)/2+a(n-1)+a(n-2))` -/
def P868059485693707520.Spec : Prop :=
  ∀ n, P868059485693707520.a n = A020956 (n + 1)

end A020956

/-! ## A020956.P13499912179835262436

`a(n-2)+a(n-2)+a(n-3)+n` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A020956.P13499912179835262436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 2) + (a (n - 2) + (a (n - 3) + n))

end

end A020956.P13499912179835262436

namespace A020956

/-- `a(n-2)+a(n-2)+a(n-3)+n` -/
def P13499912179835262436.Spec : Prop :=
  ∀ n, (P13499912179835262436.a n : ℤ) = A020956 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13499912179835262436.correct : P13499912179835262436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020956, Nat.add_sub_cancel, A020956.P13499912179835262436.a, A020956.P4854933553144711134.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020956

/-! ## A020956.P17846325960355831095

`∑[A014217(n)]`
-/

namespace A020956.P17846325960355831095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P17846325960355831095

namespace A020956

/-- `∑[A014217(n)]` -/
def P17846325960355831095.Spec : Prop :=
  ∀ n, P17846325960355831095.a n = A020956 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17846325960355831095.correct : P17846325960355831095.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020956, Nat.add_sub_cancel, A020956.P17846325960355831095.f1, A020956.P17846325960355831095.a, A020956.P4854933553144711134.a, A014217, A014217.P8659512784406286938.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -1, 1] [1, -2, -1, 3, 0, -1] [1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020956

/-! ## A020956.P16159587709626953317

`A279100(n)-n`
-/

namespace A020956.P16159587709626953317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279100 n - (n : ℤ)

end

end A020956.P16159587709626953317

namespace A020956

/-- `A279100(n)-n` -/
def P16159587709626953317.Spec : Prop :=
  ∀ n, P16159587709626953317.a n = A020956 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16159587709626953317.correct : P16159587709626953317.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020956, Nat.add_sub_cancel, A020956.P16159587709626953317.a, A020956.P4854933553144711134.a, A279100, A279100.P13661771045905931989.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -1, 1] [1, -2, -1, 3, 0, -1] [1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020956

/-! ## A020956.P4126816319352346027

`∑[A062724(n)-1]`
-/

namespace A020956.P4126816319352346027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062724 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P4126816319352346027

namespace A020956

/-- `∑[A062724(n)-1]` -/
def P4126816319352346027.Spec : Prop :=
  ∀ n, P4126816319352346027.a n = A020956 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P4126816319352346027.correct : P4126816319352346027.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020956, Nat.add_sub_cancel, A020956.P4126816319352346027.f1, A020956.P4126816319352346027.a, A020956.P4854933553144711134.a, A062724, A062724.P205450988125455193.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, -1, 1] [1, -2, -1, 3, 0, -1] [1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, 0, -3] [1, -1, -2, 1, 1] [1] [1, -1, -2, 1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020956

/-! ## A020956.P3520347907166215059

`∑[A192660(2*n)]`
-/

namespace A020956.P3520347907166215059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192660 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P3520347907166215059

namespace A020956

/-- `∑[A192660(2*n)]` -/
def P3520347907166215059.Spec : Prop :=
  ∀ n, P3520347907166215059.a n = A020956 (n + 1)

end A020956

/-! ## A020956.P6024101991771984568

`∑[A169986(n)]-n`
-/

namespace A020956.P6024101991771984568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169986 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A020956.P6024101991771984568

namespace A020956

/-- `∑[A169986(n)]-n` -/
def P6024101991771984568.Spec : Prop :=
  ∀ n, P6024101991771984568.a n = A020956 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6024101991771984568.correct : P6024101991771984568.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020956] [A020956.P6024101991771984568.f1, A020956.P6024101991771984568.a, A020956.P4854933553144711134.a] [A169986, A169986.P10622536737824008834.a]

end A020956

/-! ## A020956.P12780136737935298988

`round(A014739(n)-n/2)`
-/

namespace A020956.P12780136737935298988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A014739 n : ℚ) - (n : ℚ) / 2)

end

end A020956.P12780136737935298988

namespace A020956

/-- `round(A014739(n)-n/2)` -/
def P12780136737935298988.Spec : Prop :=
  ∀ n, P12780136737935298988.a n = A020956 (n + 1)

end A020956

/-! ## A020956.P17144252091503418571

`∑[A001612(n)-gcd(2, n)]`
-/

namespace A020956.P17144252091503418571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n - (Nat.gcd 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P17144252091503418571

namespace A020956

/-- `∑[A001612(n)-gcd(2, n)]` -/
def P17144252091503418571.Spec : Prop :=
  ∀ n, P17144252091503418571.a n = A020956 (n + 1)

end A020956

/-! ## A020956.P1476170398443350255

`floor(∑[A000032(n)-1/2])`
-/

namespace A020956.P1476170398443350255
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 n : ℚ) - (1 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A020956.P1476170398443350255

namespace A020956

/-- `floor(∑[A000032(n)-1/2])` -/
def P1476170398443350255.Spec : Prop :=
  ∀ n, P1476170398443350255.a n = A020956 (n + 1)

end A020956

/-! ## A020956.P939368898473812984

`∑[A000032(n-1)+a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A020956.P939368898473812984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A000032 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P939368898473812984

namespace A020956

/-- `∑[A000032(n-1)+a(n-2)]` -/
def P939368898473812984.Spec : Prop :=
  ∀ n, P939368898473812984.a n = A020956 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P939368898473812984.correct : P939368898473812984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020956] [A020956.P939368898473812984.f1, A020956.P939368898473812984.a, A020956.P4854933553144711134.a] [A000032, A000032.P8352177345629330861.a]

end A020956

/-! ## A020956.P10184585612354871001

`a(n-2)+A000032(n+1)-1` with `a(0)=1, a(1)=2`
-/

namespace A020956.P10184585612354871001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + (A000032 (n + 1) - 1)

end

end A020956.P10184585612354871001

namespace A020956

/-- `a(n-2)+A000032(n+1)-1` -/
def P10184585612354871001.Spec : Prop :=
  ∀ n, P10184585612354871001.a n = A020956 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10184585612354871001.correct : P10184585612354871001.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020956] [A020956.P10184585612354871001.a, A020956.P4854933553144711134.a] [A000032, A000032.P8352177345629330861.a]

end A020956

/-! ## A020956.P16836239097456128498

`∑[A000032(2*n-n)-and(1, n+1)]`
-/

namespace A020956.P16836239097456128498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * n - n) - (Nat.land 1 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020956.P16836239097456128498

namespace A020956

/-- `∑[A000032(2*n-n)-and(1, n+1)]` -/
def P16836239097456128498.Spec : Prop :=
  ∀ n, P16836239097456128498.a n = A020956 (n + 1)

end A020956

/-! ## A020956.P12579383935177513153

`A215004(n)+A074331(n)`
-/

namespace A020956.P12579383935177513153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215004 n + A074331 n

end

end A020956.P12579383935177513153

namespace A020956

/-- `A215004(n)+A074331(n)` -/
def P12579383935177513153.Spec : Prop :=
  ∀ n, P12579383935177513153.a n = A020956 (n + 1)

end A020956

/-!
# A020957: a(n) = Sum_{k >= 1} floor(2*tau^(n-k)).

The programs for A020957, the canonical program `A020957.P13769882648699878543` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020957 has offset 1).

The definition of A020957 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020957.P13769882648699878543

`ogf((3-4x^2+x^4+x^5)/(1-2x-x^2+3x^3-x^5))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020957

/-- `ogf((3-4x^2+x^4+x^5)/(1-2x-x^2+3x^3-x^5))` -/
def P13769882648699878543.Spec : Prop :=
  ∀ n, P13769882648699878543.a n = A020957 (n + 1)

theorem P13769882648699878543.correct : P13769882648699878543.Spec := by
  intro n
  simp only [A020957, Nat.add_sub_cancel]

end A020957

/-! ## A020957.P17765589519931786434

`A192954(n)+A049636(n)`
-/

namespace A020957.P17765589519931786434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n + A049636 n

end

end A020957.P17765589519931786434

namespace A020957

/-- `A192954(n)+A049636(n)` -/
def P17765589519931786434.Spec : Prop :=
  ∀ n, P17765589519931786434.a n = A020957 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P17765589519931786434.correct : P17765589519931786434.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020957, Nat.add_sub_cancel, A020957.P17765589519931786434.a, A020957.P13769882648699878543.a, A049636, A049636.P10800616476966767104.a, A192954, A192954.P6151483265708356681.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [3, 0, -4, 0, 1, 1] [1, -2, -1, 3, 0, -1] [1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, 3, -1, -1] [1, -1, -1, 1] [1, -1, -1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020957

/-! ## A020957.P6769035182663688705

`A288219(n)+∑[A014217(n)]`
-/

namespace A020957.P6769035182663688705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288219 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020957.P6769035182663688705

namespace A020957

/-- `A288219(n)+∑[A014217(n)]` -/
def P6769035182663688705.Spec : Prop :=
  ∀ n, P6769035182663688705.a n = A020957 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6769035182663688705.correct : P6769035182663688705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020957] [A020957.P6769035182663688705.f1, A020957.P6769035182663688705.a, A020957.P13769882648699878543.a] [A014217, A014217.P8659512784406286938.a, A288219, A288219.P15521803199415828258.a]

end A020957

/-! ## A020957.P4598595972957200120

`A288219(n)+A020956(n+1)`
-/

namespace A020957.P4598595972957200120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288219 n + A020956 (n + 1)

end

end A020957.P4598595972957200120

namespace A020957

/-- `A288219(n)+A020956(n+1)` -/
def P4598595972957200120.Spec : Prop :=
  ∀ n, P4598595972957200120.a n = A020957 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4598595972957200120.correct : P4598595972957200120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020957] [A020957.P4598595972957200120.a, A020957.P13769882648699878543.a] [A020956, A020956.P4854933553144711134.a, A288219, A288219.P15521803199415828258.a]

end A020957

/-! ## A020957.P7723141077747297911

`A169986(n)+A020956(n+2)`
-/

namespace A020957.P7723141077747297911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169986 n + A020956 (n + 2)

end

end A020957.P7723141077747297911

namespace A020957

/-- `A169986(n)+A020956(n+2)` -/
def P7723141077747297911.Spec : Prop :=
  ∀ n, P7723141077747297911.a n = A020957 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7723141077747297911.correct : P7723141077747297911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020957, Nat.add_sub_cancel, A020957.P7723141077747297911.a, A020957.P13769882648699878543.a, A020956, A020956.P4854933553144711134.a, A169986, A169986.P10622536737824008834.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [3, 0, -4, 0, 1, 1] [1, -2, -1, 3, 0, -1] [1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -1, 1] [1, -2, -1, 3, 0, -1] [1] [1, -2, -1, 3, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020957

/-! ## A020957.P18363923875648365757

`2*A288219(n)-A266977(n)`
-/

namespace A020957.P18363923875648365757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A288219 n - A266977 n

end

end A020957.P18363923875648365757

namespace A020957

/-- `2*A288219(n)-A266977(n)` -/
def P18363923875648365757.Spec : Prop :=
  ∀ n, P18363923875648365757.a n = A020957 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18363923875648365757.correct : P18363923875648365757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020957] [A020957.P18363923875648365757.a, A020957.P13769882648699878543.a] [A266977, A266977.P6846625566273109342.a, A288219, A288219.P15521803199415828258.a]

end A020957

/-! ## A020957.P3817932353803002130

`∑[A026625(n)+A001611(n+1)]`
-/

namespace A020957.P3817932353803002130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026625 n + A001611 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020957.P3817932353803002130

namespace A020957

/-- `∑[A026625(n)+A001611(n+1)]` -/
def P3817932353803002130.Spec : Prop :=
  ∀ n, P3817932353803002130.a n = A020957 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3817932353803002130.correct : P3817932353803002130.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020957] [A020957.P3817932353803002130.f1, A020957.P3817932353803002130.a, A020957.P13769882648699878543.a] [A001611, A001611.P16593652898942925329.a, A026625, A026625.P3296011365867024073.a, A000045, A000045.P11838749114346432762.a]

end A020957

/-! ## A020957.P353541943418446364

`∑[A169985(n)+A014217(n)]+1`
-/

namespace A020957.P353541943418446364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169985 n + A014217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A020957.P353541943418446364

namespace A020957

/-- `∑[A169985(n)+A014217(n)]+1` -/
def P353541943418446364.Spec : Prop :=
  ∀ n, P353541943418446364.a n = A020957 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P353541943418446364.correct : P353541943418446364.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020957] [A020957.P353541943418446364.f1, A020957.P353541943418446364.a, A020957.P13769882648699878543.a] [A014217, A014217.P8659512784406286938.a, A169985, A169985.P6149354836751180711.a]

end A020957

/-! ## A020957.P8126282755909411569

`∑[A014217(n)]+A169986(n)+A014217(n+1)`
-/

namespace A020957.P8126282755909411569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (A169986 n + A014217 (n + 1))

end

end A020957.P8126282755909411569

namespace A020957

/-- `∑[A014217(n)]+A169986(n)+A014217(n+1)` -/
def P8126282755909411569.Spec : Prop :=
  ∀ n, P8126282755909411569.a n = A020957 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8126282755909411569.correct : P8126282755909411569.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020957] [A020957.P8126282755909411569.f1, A020957.P8126282755909411569.a, A020957.P13769882648699878543.a] [A014217, A014217.P8659512784406286938.a, A169986, A169986.P10622536737824008834.a]

end A020957

/-! ## A020957.P5095283261492717732

`A090991(n+1)-(A055389(n)+A008619(n)+1)`
-/

namespace A020957.P5095283261492717732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090991 (n + 1) - (A055389 n + (A008619 n + 1))

end

end A020957.P5095283261492717732

namespace A020957

/-- `A090991(n+1)-(A055389(n)+A008619(n)+1)` -/
def P5095283261492717732.Spec : Prop :=
  ∀ n, P5095283261492717732.a n = A020957 (n + 1)

end A020957

/-! ## A020957.P6590502811139002010

`Δ[A192954(n+1)]-A123108(n)`
-/

namespace A020957.P6590502811139002010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A123108 n

end

end A020957.P6590502811139002010

namespace A020957

/-- `Δ[A192954(n+1)]-A123108(n)` -/
def P6590502811139002010.Spec : Prop :=
  ∀ n, P6590502811139002010.a n = A020957 (n + 1)

end A020957

/-!
# A020958: a(n) = Sum_{k >= 1} floor(3*tau^(n-k)).

The programs for A020958, there is no canonical definition to state claims against.
-/

/-! ## A020958.P3345835277191608036

`A022429(A001610(n+1))-floor(n/2)`
-/

namespace A020958.P3345835277191608036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022429 (A001610 (n + 1)).toNat - ⌊(n : ℚ) / 2⌋

end

end A020958.P3345835277191608036

/-! ## A020958.P14932602426287292898

`A182801(∑[n+3]+1)`
-/

namespace A020958.P14932602426287292898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182801 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A020958.P14932602426287292898

/-! ## A020958.P5594271502799762021

`A081315(A333187(n+2))`
-/

namespace A020958.P5594271502799762021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081315 (A333187 (n + 2)).toNat

end

end A020958.P5594271502799762021

/-! ## A020958.P13951511949457660448

`A119661(A258109(n+4))`
-/

namespace A020958.P13951511949457660448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119661 (A258109 (n + 4)).toNat

end

end A020958.P13951511949457660448

/-!
# A020959: a(n) = Sum_{k>=1} floor(n*phi^(1-k)).

The programs for A020959, there is no canonical definition to state claims against.
-/

/-! ## A020959.P8157137993860618793

`∑[A252229(n)]`
-/

namespace A020959.P8157137993860618793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020959.P8157137993860618793

/-! ## A020959.P807754299897526664

`eq[0, A395000(n+1)]+1`
-/

namespace A020959.P807754299897526664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395000 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A020959.P807754299897526664

/-! ## A020959.P15390350731237653884

`A020960(n+1)+ceil(ϕ*xor(n, -1))`
-/

namespace A020959.P15390350731237653884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + ⌈Real.goldenRatio * (Int.xor (n : ℤ) (-1) : ℝ)⌉

end

end A020959.P15390350731237653884

/-! ## A020959.P820110321754116629

`A020960(n+1)-∑[A001468(n)]`
-/

namespace A020959.P820110321754116629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020959.P820110321754116629

/-! ## A020959.P12933758404473110776

`A020960(n+1)-Δ[A054347(n)]`
-/

namespace A020959.P12933758404473110776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - (f1 (n + 1) - f1 n)

end

end A020959.P12933758404473110776

/-! ## A020959.P7298081679225335589

`A020960(n+1)-A000201(n+1)`
-/

namespace A020959.P7298081679225335589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - A000201 (n + 1)

end

end A020959.P7298081679225335589

/-! ## A020959.P10470482945483140669

`A020960(n+1)+∑[1-A282162(n)]`
-/

namespace A020959.P10470482945483140669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A282162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020959.P10470482945483140669

/-! ## A020959.P7081896734966326376

`A020960(n+1)-A003622(n+1)+n`
-/

namespace A020959.P7081896734966326376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - A003622 (n + 1) + (n : ℤ)

end

end A020959.P7081896734966326376

/-! ## A020959.P6762827175165607173

`A020960(n+1)-record[A348853(n+1)]+n`
-/

namespace A020959.P6762827175165607173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348853 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n : ℤ)

end

end A020959.P6762827175165607173

/-! ## A020959.P9461621420470013577

`A020960(n+1)-A002251(∑[A282162(n)])`
-/

namespace A020959.P9461621420470013577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - A002251 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A020959.P9461621420470013577

/-! ## A020959.P8220818133648688189

`A020960(n+1)-A002251(A001950(n+1))`
-/

namespace A020959.P8220818133648688189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - A002251 (A001950 (n + 1)).toNat

end

end A020959.P8220818133648688189

/-! ## A020959.P13923893954315611144

`A020960(n+1)-A005206(A003622(n+1))`
-/

namespace A020959.P13923893954315611144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - A005206 (A003622 (n + 1)).toNat

end

end A020959.P13923893954315611144

/-! ## A020959.P15967151377083900261

`A020960(n+1)-A005206(A007064(n+1))`
-/

namespace A020959.P15967151377083900261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) - A005206 (A007064 (n + 1)).toNat

end

end A020959.P15967151377083900261

/-! ## A020959.P14914436711075066246

`A020961(n+1)-A003623(n+1)`
-/

namespace A020959.P14914436711075066246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020961 (n + 1) - A003623 (n + 1)

end

end A020959.P14914436711075066246

/-! ## A020959.P1982026432088686201

`A001950(n+1)+A020961(n+1)-A001950(A001950(n+1))`
-/

namespace A020959.P1982026432088686201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1) + (A020961 (n + 1) - A001950 (A001950 (n + 1)).toNat)

end

end A020959.P1982026432088686201

/-!
# A020960: a(n) = Sum_{k >= 1} floor(n*phi^(2-k)).

The programs for A020960, there is no canonical definition to state claims against.
-/

/-! ## A020960.P6694653939623663130

`floor(∑[A252229(n)+ϕ])`
-/

namespace A020960.P6694653939623663130
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A252229 n : ℝ) + Real.goldenRatio

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A020960.P6694653939623663130

/-! ## A020960.P7460550366169081520

`eq[1, A395000(1+n)]+1`
-/

namespace A020960.P7460550366169081520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395000 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A020960.P7460550366169081520

/-! ## A020960.P9130759573377611161

`eq[1, A395000(A028310(n))]`
-/

namespace A020960.P9130759573377611161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395000 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020960.P9130759573377611161

/-! ## A020960.P15432171375587630546

`∑[A252229(n)+A001468(n)]`
-/

namespace A020960.P15432171375587630546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252229 n + A001468 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020960.P15432171375587630546

/-! ## A020960.P2631194803782235738

`Δ[A054347(n)]+∑[A252229(n)]`
-/

namespace A020960.P2631194803782235738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054347 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A020960.P2631194803782235738

/-! ## A020960.P12714095657865250394

`A020959(n+1)+∑[A001468(n)]`
-/

namespace A020960.P12714095657865250394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020959 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020960.P12714095657865250394

/-! ## A020960.P9892795477398750776

`A000201(n+1)+∑[A252229(n)]`
-/

namespace A020960.P9892795477398750776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020960.P9892795477398750776

/-! ## A020960.P9140941194055170385

`A020959(n+1)+Δ[A054347(n)]`
-/

namespace A020960.P9140941194055170385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020959 (n + 1) + (f1 (n + 1) - f1 n)

end

end A020960.P9140941194055170385

/-! ## A020960.P9056792700931693715

`A020959(n+1)+A000201(n+1)`
-/

namespace A020960.P9056792700931693715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020959 (n + 1) + A000201 (n + 1)

end

end A020960.P9056792700931693715

/-! ## A020960.P8165726082693710689

`A001950(n+1)+∑[A252229(n)-1]`
-/

namespace A020960.P8165726082693710689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252229 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020960.P8165726082693710689

/-! ## A020960.P13435011340977712313

`n+1+A020959(n+1)+A005206(n)`
-/

namespace A020960.P13435011340977712313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A020959 (n + 1) + A005206 n)

end

end A020960.P13435011340977712313

/-! ## A020960.P17665883378527751767

`A003622(n+1)+A020959(n+1)-n`
-/

namespace A020960.P17665883378527751767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (n + 1) + (A020959 (n + 1) - (n : ℤ))

end

end A020960.P17665883378527751767

/-! ## A020960.P8651442878513785811

`A001950(n+1)+A020959(n+1)-(n+1)`
-/

namespace A020960.P8651442878513785811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1) + (A020959 (n + 1) - (n + 1 : ℤ))

end

end A020960.P8651442878513785811

/-! ## A020960.P9657931291706995554

`A020959(n+1)+A002251(A001950(n+1))`
-/

namespace A020960.P9657931291706995554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020959 (n + 1) + A002251 (A001950 (n + 1)).toNat

end

end A020960.P9657931291706995554

/-! ## A020960.P14699341270774195679

`A020961(n+1)-A001950(n+1)`
-/

namespace A020960.P14699341270774195679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020961 (n + 1) - A001950 (n + 1)

end

end A020960.P14699341270774195679

/-!
# A020961: a(n) = Sum_{k >= 1} floor(n*phi^(3-k)).

The programs for A020961, there is no canonical definition to state claims against.
-/

/-! ## A020961.P18334009193853863394

`A003623(1+n)+∑[A252229(n)]`
-/

namespace A020961.P18334009193853863394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003623 (1 + n) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020961.P18334009193853863394

/-! ## A020961.P5661343715673928124

`A020960(n+1)+∑[A282162(n)]`
-/

namespace A020961.P5661343715673928124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282162 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020961.P5661343715673928124

/-! ## A020961.P17193183745014860491

`A020960(n+1)+A001950(n+1)`
-/

namespace A020961.P17193183745014860491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + A001950 (n + 1)

end

end A020961.P17193183745014860491

/-! ## A020961.P13091300610750505624

`A020959(n+1)+A003623(n+1)`
-/

namespace A020961.P13091300610750505624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020959 (n + 1) + A003623 (n + 1)

end

end A020961.P13091300610750505624

/-! ## A020961.P18044500305360313533

`A020960(n+1)+∑[A001468(n)+1]`
-/

namespace A020961.P18044500305360313533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020961.P18044500305360313533

/-! ## A020961.P5820557813452797034

`A020960(n+1)+record[A002251(n+1)]`
-/

namespace A020961.P5820557813452797034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020961.P5820557813452797034

/-! ## A020961.P13983634961042671217

`A003622(n+1)+A020960(n+1)+1`
-/

namespace A020961.P13983634961042671217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003622 (n + 1) + (A020960 (n + 1) + 1)

end

end A020961.P13983634961042671217

/-! ## A020961.P11511080488987766101

`A020960(n+1)+record[A348853(n+1)+1]`
-/

namespace A020961.P11511080488987766101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348853 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020961.P11511080488987766101

/-! ## A020961.P9571626846509872574

`A020960(n+1)+A002251(∑[A001468(n)])`
-/

namespace A020961.P9571626846509872574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020960 (n + 1) + A002251 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A020961.P9571626846509872574

/-! ## A020961.P15948320381522439858

`A000201(A001950(n+1))+∑[A252229(n)]`
-/

namespace A020961.P15948320381522439858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252229 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A001950 (n + 1)).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020961.P15948320381522439858

/-! ## A020961.P3037520280570219632

`A020959(n+1)+A000201(A001950(n+1))`
-/

namespace A020961.P3037520280570219632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020959 (n + 1) + A000201 (A001950 (n + 1)).toNat

end

end A020961.P3037520280570219632

/-! ## A020961.P6105599185013334715

`A000201(A000201(n+1))+A020960(n+1)+1`
-/

namespace A020961.P6105599185013334715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A000201 (n + 1)).toNat + (A020960 (n + 1) + 1)

end

end A020961.P6105599185013334715

/-!
# A020962: a(n) = Sum_{k >= 1} floor((1+sqrt(2))^(n-k)).

The programs for A020962, the canonical program `A020962.P14053905570023298632` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020962 has offset 1).

The definition of A020962 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 261 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020962.P15680543119259986769

`∑[ogf((1-x^2+2x^3)/(1-2x-2x^2+2x^3+x^4))]`
-/

namespace A020962.P15680543119259986769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 2] [1, -2, -2, 2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020962.P15680543119259986769

namespace A020962

/-- `∑[ogf((1-x^2+2x^3)/(1-2x-2x^2+2x^3+x^4))]` -/
def P15680543119259986769.Spec : Prop :=
  ∀ n, P15680543119259986769.a n = A020962 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15680543119259986769.correct : P15680543119259986769.Spec := by
  sequence_tactic Tactics.keepers_merged [A020962] [A020962.P15680543119259986769.f1, A020962.P15680543119259986769.a, A020962.P14053905570023298632.f1, A020962.P14053905570023298632.a] []

end A020962

/-! ## A020962.P14053905570023298632

`∑[a(n-2)+2*(a(n-1)+n%2)]` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020962

/-- `∑[a(n-2)+2*(a(n-1)+n%2)]` -/
def P14053905570023298632.Spec : Prop :=
  ∀ n, (P14053905570023298632.a n : ℤ) = A020962 (n + 1)

theorem P14053905570023298632.correct : P14053905570023298632.Spec := by
  intro n
  simp only [A020962, Nat.add_sub_cancel]

end A020962

/-! ## A020962.P3557121615255574643

`or(1, n-1)+a(n-2)+2*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A020962.P3557121615255574643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.lor 1 ((n : ℤ) - 1) + (a (n - 2) + 2 * a (n - 1))

end

end A020962.P3557121615255574643

namespace A020962

/-- `or(1, n-1)+a(n-2)+2*a(n-1)` -/
def P3557121615255574643.Spec : Prop :=
  ∀ n, P3557121615255574643.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P5898074429550164452

`3*a(n-1)-(or(1, a(n-1)-a(n-2))-n)` with `a(0)=1, a(1)=3`
-/

namespace A020962.P5898074429550164452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 * a (n - 1) - (Int.lor 1 (a (n - 1) - a (n - 2)) - (n : ℤ))

end

end A020962.P5898074429550164452

namespace A020962

/-- `3*a(n-1)-(or(1, a(n-1)-a(n-2))-n)` -/
def P5898074429550164452.Spec : Prop :=
  ∀ n, P5898074429550164452.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P2695187484012405057

`∑[A080039(n)]`
-/

namespace A020962.P2695187484012405057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080039 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020962.P2695187484012405057

namespace A020962

/-- `∑[A080039(n)]` -/
def P2695187484012405057.Spec : Prop :=
  ∀ n, P2695187484012405057.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P1329746336886209962

`A279101(n)-n`
-/

namespace A020962.P1329746336886209962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279101 n - (n : ℤ)

end

end A020962.P1329746336886209962

namespace A020962

/-- `A279101(n)-n` -/
def P1329746336886209962.Spec : Prop :=
  ∀ n, P1329746336886209962.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P8295084121817010585

`∑[A002203(n)-char[2*n]]`
-/

namespace A020962.P8295084121817010585
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020962.P8295084121817010585

namespace A020962

/-- `∑[A002203(n)-char[2*n]]` -/
def P8295084121817010585.Spec : Prop :=
  ∀ n, P8295084121817010585.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P10699938812300772590

`Δ[A078057(n)]-∑[char[2*n]]`
-/

namespace A020962.P10699938812300772590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A020962.P10699938812300772590

namespace A020962

/-- `Δ[A078057(n)]-∑[char[2*n]]` -/
def P10699938812300772590.Spec : Prop :=
  ∀ n, P10699938812300772590.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P9618943844629074166

`A052542(n+1)-ceil((n+1)/2)`
-/

namespace A020962.P9618943844629074166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (n + 1) - ⌈(n + 1 : ℚ) / 2⌉

end

end A020962.P9618943844629074166

namespace A020962

/-- `A052542(n+1)-ceil((n+1)/2)` -/
def P9618943844629074166.Spec : Prop :=
  ∀ n, P9618943844629074166.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P18211972103859001586

`2*A000129(n+1)-(floor(n/2)+1)`
-/

namespace A020962.P18211972103859001586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000129 (n + 1) - (⌊(n : ℚ) / 2⌋ + 1)

end

end A020962.P18211972103859001586

namespace A020962

/-- `2*A000129(n+1)-(floor(n/2)+1)` -/
def P18211972103859001586.Spec : Prop :=
  ∀ n, P18211972103859001586.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P10940704691152602266

`∑[A002203(n)]-A008619(n)`
-/

namespace A020962.P10940704691152602266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A008619 n

end

end A020962.P10940704691152602266

namespace A020962

/-- `∑[A002203(n)]-A008619(n)` -/
def P10940704691152602266.Spec : Prop :=
  ∀ n, P10940704691152602266.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P17768260688984063672

`A173009(n+1)+A156664(n)`
-/

namespace A020962.P17768260688984063672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173009 (n + 1) + A156664 n

end

end A020962.P17768260688984063672

namespace A020962

/-- `A173009(n+1)+A156664(n)` -/
def P17768260688984063672.Spec : Prop :=
  ∀ n, P17768260688984063672.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P17941208965927682649

`A133654(n+1)-A004526(n)`
-/

namespace A020962.P17941208965927682649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133654 (n + 1) - A004526 n

end

end A020962.P17941208965927682649

namespace A020962

/-- `A133654(n+1)-A004526(n)` -/
def P17941208965927682649.Spec : Prop :=
  ∀ n, P17941208965927682649.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P12694338908224067831

`A133654(n+1)+A110654(n)-n`
-/

namespace A020962.P12694338908224067831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133654 (n + 1) + (A110654 n - (n : ℤ))

end

end A020962.P12694338908224067831

namespace A020962

/-- `A133654(n+1)+A110654(n)-n` -/
def P12694338908224067831.Spec : Prop :=
  ∀ n, P12694338908224067831.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P5651619501323237665

`A002265(2*(n+1))+∑[A100227(n)]`
-/

namespace A020962.P5651619501323237665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * (n + 1)) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020962.P5651619501323237665

namespace A020962

/-- `A002265(2*(n+1))+∑[A100227(n)]` -/
def P5651619501323237665.Spec : Prop :=
  ∀ n, P5651619501323237665.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P2943909451309259400

`∑[A002203(n)]-A001651(n+1)+n`
-/

namespace A020962.P2943909451309259400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001651 (n + 1) + (n : ℤ)

end

end A020962.P2943909451309259400

namespace A020962

/-- `∑[A002203(n)]-A001651(n+1)+n` -/
def P2943909451309259400.Spec : Prop :=
  ∀ n, P2943909451309259400.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P9065350151134453772

`2*A215928(n+1)-A065033(n+1)`
-/

namespace A020962.P9065350151134453772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A215928 (n + 1) - A065033 (n + 1)

end

end A020962.P9065350151134453772

namespace A020962

/-- `2*A215928(n+1)-A065033(n+1)` -/
def P9065350151134453772.Spec : Prop :=
  ∀ n, P9065350151134453772.a n = A020962 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9065350151134453772.correct : P9065350151134453772.Spec := by
  sequence_tactic Tactics.window7_closers_references [A020962] [A020962.P9065350151134453772.a, A020962.P14053905570023298632.f1, A020962.P14053905570023298632.a] [A065033, A065033.P13150710762287634520.a, A215928, A215928.P9292469542158918024.a]

end A020962

/-! ## A020962.P306952472240350960

`A052542(n+1)-A030065(2*n+1)+n`
-/

namespace A020962.P306952472240350960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 (n + 1) - A030065 (2 * n + 1) + (n : ℤ)

end

end A020962.P306952472240350960

namespace A020962

/-- `A052542(n+1)-A030065(2*n+1)+n` -/
def P306952472240350960.Spec : Prop :=
  ∀ n, P306952472240350960.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P107596217414411280

`A001333(n+1)+A001333(n)-A008619(n)`
-/

namespace A020962.P107596217414411280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 1) + (A001333 n - A008619 n)

end

end A020962.P107596217414411280

namespace A020962

/-- `A001333(n+1)+A001333(n)-A008619(n)` -/
def P107596217414411280.Spec : Prop :=
  ∀ n, P107596217414411280.a n = A020962 (n + 1)

end A020962

/-! ## A020962.P1103067395458678716

`A000129(n+1)+A000129(n+1)-A008619(n)`
-/

namespace A020962.P1103067395458678716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) + (A000129 (n + 1) - A008619 n)

end

end A020962.P1103067395458678716

namespace A020962

/-- `A000129(n+1)+A000129(n+1)-A008619(n)` -/
def P1103067395458678716.Spec : Prop :=
  ∀ n, P1103067395458678716.a n = A020962 (n + 1)

end A020962

/-!
# A020963: a(n) = Sum_{k>=1} floor( 2*(1+sqrt(2))^(n-k) ).

The programs for A020963, the canonical program `A020963.P3142967862053503800` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020963 has offset 1).

The definition of A020963 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 260 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020963.P17841520699756554126

`ogf((2-x^2+2x^3-x^4)/(1-3x+4x^3-x^4-x^5))`
-/

namespace A020963.P17841520699756554126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1, 2, -1] [1, -3, 0, 4, -1, -1] n

end

end A020963.P17841520699756554126

namespace A020963

/-- `ogf((2-x^2+2x^3-x^4)/(1-3x+4x^3-x^4-x^5))` -/
def P17841520699756554126.Spec : Prop :=
  ∀ n, P17841520699756554126.a n = A020963 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17841520699756554126.correct : P17841520699756554126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020963, Nat.add_sub_cancel, A020963.P17841520699756554126.a, A020963.P3142967862053503800.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020963

/-! ## A020963.P3142967862053503800

`3*a(n-1)-4*a(n-3)+a(n-4)+a(n-5)` with `a(0)=2, a(1)=6, a(2)=17, a(3)=45, a(4)=112`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020963

/-- `3*a(n-1)-4*a(n-3)+a(n-4)+a(n-5)` -/
def P3142967862053503800.Spec : Prop :=
  ∀ n, P3142967862053503800.a n = A020963 (n + 1)

theorem P3142967862053503800.correct : P3142967862053503800.Spec := by
  intro n
  simp only [A020963, Nat.add_sub_cancel]

end A020963

/-! ## A020963.P11478536543816110262

`4*A000129(n+1)-2-floor(n/2)`
-/

namespace A020963.P11478536543816110262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000129 (n + 1) - 2 - ⌊(n : ℚ) / 2⌋

end

end A020963.P11478536543816110262

namespace A020963

/-- `4*A000129(n+1)-2-floor(n/2)` -/
def P11478536543816110262.Spec : Prop :=
  ∀ n, P11478536543816110262.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P9731642522476076398

`∑[A099425(n)+A080039(n)]`
-/

namespace A020963.P9731642522476076398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099425 n + A080039 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020963.P9731642522476076398

namespace A020963

/-- `∑[A099425(n)+A080039(n)]` -/
def P9731642522476076398.Spec : Prop :=
  ∀ n, P9731642522476076398.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P7621242710755996638

`∑[A080039(n)+A002203(n)]-1`
-/

namespace A020963.P7621242710755996638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080039 n + A002203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A020963.P7621242710755996638

namespace A020963

/-- `∑[A080039(n)+A002203(n)]-1` -/
def P7621242710755996638.Spec : Prop :=
  ∀ n, P7621242710755996638.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P2917012966445347091

`A133654(n+1)+A020962(n+1)`
-/

namespace A020963.P2917012966445347091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133654 (n + 1) + A020962 (n + 1)

end

end A020963.P2917012966445347091

namespace A020963

/-- `A133654(n+1)+A020962(n+1)` -/
def P2917012966445347091.Spec : Prop :=
  ∀ n, P2917012966445347091.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P16149755173209883654

`2*A133654(n+1)-A004526(n)`
-/

namespace A020963.P16149755173209883654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A133654 (n + 1) - A004526 n

end

end A020963.P16149755173209883654

namespace A020963

/-- `2*A133654(n+1)-A004526(n)` -/
def P16149755173209883654.Spec : Prop :=
  ∀ n, P16149755173209883654.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P9269242629363966181

`Δ[A002203(n+1)]-(A004526(n)+2)`
-/

namespace A020963.P9269242629363966181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A004526 n + 2)

end

end A020963.P9269242629363966181

namespace A020963

/-- `Δ[A002203(n+1)]-(A004526(n)+2)` -/
def P9269242629363966181.Spec : Prop :=
  ∀ n, P9269242629363966181.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P3649496848563839459

`Δ[A002203(n+1)-(A002620(n+3)-2)]`
-/

namespace A020963.P3649496848563839459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (n + 1) - (A002620 (n + 3) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020963.P3649496848563839459

namespace A020963

/-- `Δ[A002203(n+1)-(A002620(n+3)-2)]` -/
def P3649496848563839459.Spec : Prop :=
  ∀ n, P3649496848563839459.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P8933645199309602625

`A080039(n+1)-(A008619(n)-A080039(n))`
-/

namespace A020963.P8933645199309602625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080039 (n + 1) - (A008619 n - A080039 n)

end

end A020963.P8933645199309602625

namespace A020963

/-- `A080039(n+1)-(A008619(n)-A080039(n))` -/
def P8933645199309602625.Spec : Prop :=
  ∀ n, P8933645199309602625.a n = A020963 (n + 1)

end A020963

/-! ## A020963.P13326559478550809670

`∑[floor(2*sqrt(A003499(n)))]`
-/

namespace A020963.P13326559478550809670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * Real.sqrt (A003499 n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020963.P13326559478550809670

namespace A020963

/-- `∑[floor(2*sqrt(A003499(n)))]` -/
def P13326559478550809670.Spec : Prop :=
  ∀ n, P13326559478550809670.a n = A020963 (n + 1)

end A020963

/-!
# A020964: a(n) = Sum_{k>=1} floor( 3*(1+sqrt(2))^(n-k) ).

The programs for A020964, the canonical program `A020964.P17267791713902895914` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020964 has offset 0).

The definition of A020964 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 261 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020964.P17267791713902895914

`ogf((1+x-x^2-x^3+x^4+x^6)/(1-3x+4x^3-x^4-x^5))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020964

/-- `ogf((1+x-x^2-x^3+x^4+x^6)/(1-3x+4x^3-x^4-x^5))` -/
def P17267791713902895914.Spec : Prop :=
  ∀ n, P17267791713902895914.a n = A020964 n

theorem P17267791713902895914.correct : P17267791713902895914.Spec := by
  intro n
  simp only [A020964]

end A020964

/-! ## A020964.P9165040333080030412

`3*a(n-1)-4*a(n-3)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=4, a(2)=11, a(3)=28, a(4)=70, a(5)=171, a(6)=417`
-/

namespace A020964.P9165040333080030412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 11, 28, 70, 171, 417] fun n a =>
  3 * a (n - 1) - 4 * a (n - 3) + a (n - 4) + a (n - 5)

end

end A020964.P9165040333080030412

namespace A020964

/-- `3*a(n-1)-4*a(n-3)+a(n-4)+a(n-5)` -/
def P9165040333080030412.Spec : Prop :=
  ∀ n, P9165040333080030412.a n = A020964 n

/-- Found by the tactic `generating_function`. -/
theorem P9165040333080030412.correct : P9165040333080030412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020964, Nat.add_sub_cancel, A020964.P9165040333080030412.a, A020964.P17267791713902895914.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020964

/-! ## A020964.P3844205134515287516

`A182831(∑[n+1]+n)`
-/

namespace A020964.P3844205134515287516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182831 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A020964.P3844205134515287516

namespace A020964

/-- `A182831(∑[n+1]+n)` -/
def P3844205134515287516.Spec : Prop :=
  ∀ n, P3844205134515287516.a n = A020964 n

end A020964

/-!
# A020965: a(n) = Sum_{k >= 1} floor(n*sqrt(2)^(1-k)).

The programs for A020965, the canonical program `A020965.P8785795445900425784` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020965 has offset 1).

The definition of A020965 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020965.P10614295276811328139

`A155689(n+1)+A005187(n+1)`
-/

namespace A020965.P10614295276811328139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155689 (n + 1) + A005187 (n + 1)

end

end A020965.P10614295276811328139

namespace A020965

/-- `A155689(n+1)+A005187(n+1)` -/
def P10614295276811328139.Spec : Prop :=
  ∀ n, P10614295276811328139.a n = A020965 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10614295276811328139.correct : P10614295276811328139.Spec := by
  intro n
  simp only [A020965, Nat.add_sub_cancel, A020965.P10614295276811328139.a, A020965.P8785795445900425784.a, A005187, A005187.P3874015513960485494.a, A049472, A049472.P13396613520496134978.a, A155689, A155689.P2139899322435435333.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A020965

/-! ## A020965.P2430338719592011025

`A020967(1+n)-A184922(n+1)`
-/

namespace A020965.P2430338719592011025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020967 (1 + n) - A184922 (n + 1)

end

end A020965.P2430338719592011025

namespace A020965

/-- `A020967(1+n)-A184922(n+1)` -/
def P2430338719592011025.Spec : Prop :=
  ∀ n, P2430338719592011025.a n = A020965 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2430338719592011025.correct : P2430338719592011025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020965] [A020965.P2430338719592011025.a, A020965.P8785795445900425784.a] [A005187, A005187.P3874015513960485494.a, A020967, A020967.P16043501372584787749.a, A049472, A049472.P13396613520496134978.a, A184922, A184922.P3022455773076834712.a]

end A020965

/-! ## A020965.P8769834791644486833

`A020967(n+1)%A184922(n+1)`
-/

namespace A020965.P8769834791644486833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020967 (n + 1)) (A184922 (n + 1))

end

end A020965.P8769834791644486833

namespace A020965

/-- `A020967(n+1)%A184922(n+1)` -/
def P8769834791644486833.Spec : Prop :=
  ∀ n, P8769834791644486833.a n = A020965 (n + 1)

end A020965

/-! ## A020965.P14867865540472216445

`n+1+A155689(n+1)+A011371(n+1)`
-/

namespace A020965.P14867865540472216445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A155689 (n + 1) + A011371 (n + 1))

end

end A020965.P14867865540472216445

namespace A020965

/-- `n+1+A155689(n+1)+A011371(n+1)` -/
def P14867865540472216445.Spec : Prop :=
  ∀ n, P14867865540472216445.a n = A020965 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14867865540472216445.correct : P14867865540472216445.Spec := by
  intro n
  simp only [A020965, Nat.add_sub_cancel, A020965.P14867865540472216445.a, A020965.P8785795445900425784.a, A005187, A005187.P3874015513960485494.a, A011371, A011371.P12398255777927387864.a, A049472, A049472.P13396613520496134978.a, A155689, A155689.P2139899322435435333.a, A000120, A000120.P2816527436160941581.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A020965

/-! ## A020965.P8785795445900425784

`A005187(n+1)+A005187(A049472(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A020965

/-- `A005187(n+1)+A005187(A049472(n+1))` -/
def P8785795445900425784.Spec : Prop :=
  ∀ n, P8785795445900425784.a n = A020965 (n + 1)

theorem P8785795445900425784.correct : P8785795445900425784.Spec := by
  intro n
  simp only [A020965, Nat.add_sub_cancel]

end A020965

/-! ## A020965.P860516051586464511

`A122247(n+1)+A155689(n+1)-A122247(n)`
-/

namespace A020965.P860516051586464511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122247 (n + 1) + (A155689 (n + 1) - A122247 n)

end

end A020965.P860516051586464511

namespace A020965

/-- `A122247(n+1)+A155689(n+1)-A122247(n)` -/
def P860516051586464511.Spec : Prop :=
  ∀ n, P860516051586464511.a n = A020965 (n + 1)

end A020965

/-! ## A020965.P17830912538969745204

`A005187(A003152(n+1)-(n+1))+A005187(n+1)`
-/

namespace A020965.P17830912538969745204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A003152 (n + 1) - (n + 1 : ℤ)).toNat + A005187 (n + 1)

end

end A020965.P17830912538969745204

namespace A020965

/-- `A005187(A003152(n+1)-(n+1))+A005187(n+1)` -/
def P17830912538969745204.Spec : Prop :=
  ∀ n, P17830912538969745204.a n = A020965 (n + 1)

end A020965

/-! ## A020965.P18089900401267067994

`A101925(A049472(n+1))+A101925(n+1)-2`
-/

namespace A020965.P18089900401267067994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101925 (A049472 (n + 1)).toNat + (A101925 (n + 1) - 2)

end

end A020965.P18089900401267067994

namespace A020965

/-- `A101925(A049472(n+1))+A101925(n+1)-2` -/
def P18089900401267067994.Spec : Prop :=
  ∀ n, P18089900401267067994.a n = A020965 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18089900401267067994.correct : P18089900401267067994.Spec := by
  intro n
  simp only [A020965, Nat.add_sub_cancel, A020965.P18089900401267067994.a, A020965.P8785795445900425784.a, A005187, A005187.P3874015513960485494.a, A049472, A049472.P13396613520496134978.a, A101925, A101925.P9724492527127448858.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A020965

/-! ## A020965.P751947114819301326

`n+1+A011371(A001951(n+1))+A011371(n+1)`
-/

namespace A020965.P751947114819301326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A011371 (A001951 (n + 1)).toNat + A011371 (n + 1))

end

end A020965.P751947114819301326

namespace A020965

/-- `n+1+A011371(A001951(n+1))+A011371(n+1)` -/
def P751947114819301326.Spec : Prop :=
  ∀ n, P751947114819301326.a n = A020965 (n + 1)

end A020965

/-!
# A020966: a(n) = Sum_{k>=1} floor(n*sqrt(2)^(2-k)).

The programs for A020966, the canonical program `A020966.P2146780201554231546` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020966 has offset 1).

The definition of A020966 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020966.P2146780201554231546

`A020967(1+n)-Δ[n²]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A020966

/-- `A020967(1+n)-Δ[n²]` -/
def P2146780201554231546.Spec : Prop :=
  ∀ n, P2146780201554231546.a n = A020966 (n + 1)

theorem P2146780201554231546.correct : P2146780201554231546.Spec := by
  intro n
  simp only [A020966, Nat.add_sub_cancel]

end A020966

/-! ## A020966.P17588874735218056444

`floor(A020965(n+1)+(n+1)*sqrt(2))`
-/

namespace A020966.P17588874735218056444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A020965 (n + 1) : ℝ) + (n + 1 : ℝ) * Real.sqrt (2 : ℝ)⌋

end

end A020966.P17588874735218056444

namespace A020966

/-- `floor(A020965(n+1)+(n+1)*sqrt(2))` -/
def P17588874735218056444.Spec : Prop :=
  ∀ n, P17588874735218056444.a n = A020966 (n + 1)

end A020966

/-! ## A020966.P9593465835171590722

`A020965(2*(n+1))-2*(n+1)`
-/

namespace A020966.P9593465835171590722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020965 (2 * (n + 1)) - (2 * (n + 1) : ℤ)

end

end A020966.P9593465835171590722

namespace A020966

/-- `A020965(2*(n+1))-2*(n+1)` -/
def P9593465835171590722.Spec : Prop :=
  ∀ n, P9593465835171590722.a n = A020966 (n + 1)

end A020966

/-! ## A020966.P13615958029982966458

`A155689(2*(n+1))+A005187(n+1)`
-/

namespace A020966.P13615958029982966458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155689 (2 * (n + 1)) + A005187 (n + 1)

end

end A020966.P13615958029982966458

namespace A020966

/-- `A155689(2*(n+1))+A005187(n+1)` -/
def P13615958029982966458.Spec : Prop :=
  ∀ n, P13615958029982966458.a n = A020966 (n + 1)

end A020966

/-! ## A020966.P16223303086100747563

`A155689(2*(n+1))+A155689(A258833(n+1))`
-/

namespace A020966.P16223303086100747563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155689 (2 * (n + 1)) + A155689 (A258833 (n + 1)).toNat

end

end A020966.P16223303086100747563

namespace A020966

/-- `A155689(2*(n+1))+A155689(A258833(n+1))` -/
def P16223303086100747563.Spec : Prop :=
  ∀ n, P16223303086100747563.a n = A020966 (n + 1)

end A020966

/-! ## A020966.P12894233808165755660

`A023444(A020967(n+1)+1)-2*n`
-/

namespace A020966.P12894233808165755660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A020967 (n + 1) + 1).toNat - (2 * n : ℤ)

end

end A020966.P12894233808165755660

namespace A020966

/-- `A023444(A020967(n+1)+1)-2*n` -/
def P12894233808165755660.Spec : Prop :=
  ∀ n, P12894233808165755660.a n = A020966 (n + 1)

end A020966

/-! ## A020966.P3428324742689479800

`A005187(A172471((n+1)²))+A005187(n+1)`
-/

namespace A020966.P3428324742689479800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A172471 ((n + 1) ^ 2)).toNat + A005187 (n + 1)

end

end A020966.P3428324742689479800

namespace A020966

/-- `A005187(A172471((n+1)²))+A005187(n+1)` -/
def P3428324742689479800.Spec : Prop :=
  ∀ n, P3428324742689479800.a n = A020966 (n + 1)

end A020966

/-!
# A020967: a(n) = Sum_{k >=1} floor(n*sqrt(2)^(3-k)).

The programs for A020967, the canonical program `A020967.P16043501372584787749` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020967 has offset 1).

The definition of A020967 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020967.P17528604607929692985

`A020966(1+n)+Δ[n²]`
-/

namespace A020967.P17528604607929692985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020966 (1 + n) + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A020967.P17528604607929692985

namespace A020967

/-- `A020966(1+n)+Δ[n²]` -/
def P17528604607929692985.Spec : Prop :=
  ∀ n, P17528604607929692985.a n = A020967 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17528604607929692985.correct : P17528604607929692985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020967] [A020967.P17528604607929692985.f1, A020967.P17528604607929692985.a, A020967.P16043501372584787749.a] [A020965, A020965.P8785795445900425784.a, A020966, A020966.P2146780201554231546.f1, A020966.P2146780201554231546.a, A184922, A184922.P3022455773076834712.a, A005187, A005187.P3874015513960485494.a, A049472, A049472.P13396613520496134978.a]

end A020967

/-! ## A020967.P16043501372584787749

`A184922(1+n)+A020965(n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A020967

/-- `A184922(1+n)+A020965(n+1)` -/
def P16043501372584787749.Spec : Prop :=
  ∀ n, P16043501372584787749.a n = A020967 (n + 1)

theorem P16043501372584787749.correct : P16043501372584787749.Spec := by
  intro n
  simp only [A020967, Nat.add_sub_cancel]

end A020967

/-! ## A020967.P6830136771365864905

`A317439(n+1)+A020966(n+1)`
-/

namespace A020967.P6830136771365864905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (n + 1) + A020966 (n + 1)

end

end A020967.P6830136771365864905

namespace A020967

/-- `A317439(n+1)+A020966(n+1)` -/
def P6830136771365864905.Spec : Prop :=
  ∀ n, P6830136771365864905.a n = A020967 (n + 1)

end A020967

/-! ## A020967.P12693333214941846395

`n+1+A020966(n+1)+n%A000203(n+1)`
-/

namespace A020967.P12693333214941846395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + (A020966 (n + 1) + Int.tmod (n : ℤ) (A000203 (n + 1)))

end

end A020967.P12693333214941846395

namespace A020967

/-- `n+1+A020966(n+1)+n%A000203(n+1)` -/
def P12693333214941846395.Spec : Prop :=
  ∀ n, P12693333214941846395.a n = A020967 (n + 1)

end A020967

/-! ## A020967.P14967774538479215929

`A020965(2*(n+1))-1`
-/

namespace A020967.P14967774538479215929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020965 (2 * (n + 1)) - 1

end

end A020967.P14967774538479215929

namespace A020967

/-- `A020965(2*(n+1))-1` -/
def P14967774538479215929.Spec : Prop :=
  ∀ n, P14967774538479215929.a n = A020967 (n + 1)

end A020967

/-!
# A020968: Expansion of 1/((1-7*x)*(1-8*x)*(1-11*x)).

The programs for A020968, the canonical program `A020968.P1486898332880330173` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020968 has offset 0).

The definition of A020968 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+221x^2-616x^3))` (program `A020968.P1486898332880330173`, by `A020968.P1486898332880330173.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020968.P1486898332880330173

`ogf(1/(1-26x+221x^2-616x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020968

/-- `ogf(1/(1-26x+221x^2-616x^3))` -/
def P1486898332880330173.Spec : Prop :=
  ∀ n, P1486898332880330173.a n = A020968 n

theorem P1486898332880330173.correct : P1486898332880330173.Spec := by
  intro n
  simp only [A020968]

end A020968

/-! ## A020968.P17331879652675560125

`19*a(n-1)-88*a(n-2)+7^n` with `a(0)=1, a(1)=26`
-/

namespace A020968.P17331879652675560125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  19 * a (n - 1) - 88 * a (n - 2) + (7 ^ n : ℤ)

end

end A020968.P17331879652675560125

namespace A020968

/-- `19*a(n-1)-88*a(n-2)+7^n` -/
def P17331879652675560125.Spec : Prop :=
  ∀ n, P17331879652675560125.a n = A020968 n

/-- Found by the tactic `generating_function`. -/
theorem P17331879652675560125.correct : P17331879652675560125.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020968, Nat.add_sub_cancel, A020968.P17331879652675560125.a, A020968.P1486898332880330173.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020968

/-! ## A020968.P4122309539091329232

`(3*7^(n+2)-4*8^(n+2)+11^(n+2))/12`
-/

namespace A020968.P4122309539091329232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 7 ^ (n + 2) : ℤ) - (4 * 8 ^ (n + 2) : ℤ) + (11 ^ (n + 2) : ℤ) : ℚ) / 12

end

end A020968.P4122309539091329232

namespace A020968

/-- `(3*7^(n+2)-4*8^(n+2)+11^(n+2))/12` -/
def P4122309539091329232.Spec : Prop :=
  ∀ n, P4122309539091329232.a n = (A020968 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4122309539091329232.correct : P4122309539091329232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020968, Nat.add_sub_cancel, A020968.P4122309539091329232.a, A020968.P1486898332880330173.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020968

/-! ## A020968.P11312746283498619770

`A016187(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A020968.P11312746283498619770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016187 n + 7 * a (n - 1)

end

end A020968.P11312746283498619770

namespace A020968

/-- `A016187(n)+7*a(n-1)` -/
def P11312746283498619770.Spec : Prop :=
  ∀ n, P11312746283498619770.a n = A020968 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11312746283498619770.correct : P11312746283498619770.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020968] [A020968.P11312746283498619770.a, A020968.P1486898332880330173.a] [A016187, A016187.P14001934905028497990.a]

end A020968

/-! ## A020968.P8439698022647946948

`A020593(n)+A020593(n)-A020573(n)`
-/

namespace A020968.P8439698022647946948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020593 n + (A020593 n - A020573 n)

end

end A020968.P8439698022647946948

namespace A020968

/-- `A020593(n)+A020593(n)-A020573(n)` -/
def P8439698022647946948.Spec : Prop :=
  ∀ n, P8439698022647946948.a n = A020968 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8439698022647946948.correct : P8439698022647946948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020968, Nat.add_sub_cancel, A020968.P8439698022647946948.a, A020968.P1486898332880330173.a, A020573, A020573.P15908875469293147504.a, A020593, A020593.P1088088373368363657.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 221, -616] [1, -24, 185, -462] [1, -50, 1030, -11192, 67681, -216062, 284592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 202, -528] [1, -25, 203, -539] [1, -50, 1030, -11192, 67681, -216062, 284592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 185, -462] [1, -26, 221, -616] [1, -50, 1030, -11192, 67681, -216062, 284592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020968

/-! ## A020968.P16710777742684352932

`Δ[A016259(n)-A016254(n)]`
-/

namespace A020968.P16710777742684352932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016259 n - A016254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020968.P16710777742684352932

namespace A020968

/-- `Δ[A016259(n)-A016254(n)]` -/
def P16710777742684352932.Spec : Prop :=
  ∀ n, P16710777742684352932.a n = A020968 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16710777742684352932.correct : P16710777742684352932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020968, Nat.add_sub_cancel, A020968.P16710777742684352932.f1, A020968.P16710777742684352932.a, A020968.P1486898332880330173.a, A016254, A016254.P17398425856311350245.a, A016259, A016259.P4145220330907529218.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 221, -616] [1, -19, 95, -77] [1, -45, 810, -7362, 34701, -75537, 47432] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 107, -88] [1, -25, 203, -539] [1, -45, 810, -7362, 34701, -75537, 47432] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 95, -77] [1, -26, 221, -616] [1, -45, 810, -7362, 34701, -75537, 47432] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 107, -88] [1, -25, 203, -539] [1, -45, 810, -7362, 34701, -75537, 47432] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 95, -77] [1, -26, 221, -616] [1, -45, 810, -7362, 34701, -75537, 47432] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020968

/-! ## A020968.P7369378192656040261

`2*A020593(n)-A020573(n)`
-/

namespace A020968.P7369378192656040261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020593 n - A020573 n

end

end A020968.P7369378192656040261

namespace A020968

/-- `2*A020593(n)-A020573(n)` -/
def P7369378192656040261.Spec : Prop :=
  ∀ n, P7369378192656040261.a n = A020968 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7369378192656040261.correct : P7369378192656040261.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020968, Nat.add_sub_cancel, A020968.P7369378192656040261.a, A020968.P1486898332880330173.a, A020573, A020573.P15908875469293147504.a, A020593, A020593.P1088088373368363657.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 221, -616] [1, -24, 185, -462] [1, -50, 1030, -11192, 67681, -216062, 284592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 202, -528] [1, -25, 203, -539] [1, -50, 1030, -11192, 67681, -216062, 284592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 185, -462] [1, -26, 221, -616] [1, -50, 1030, -11192, 67681, -216062, 284592] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020968

/-! ## A020968.P1801352955272062787

`2*A020971(n)-A020977(n)`
-/

namespace A020968.P1801352955272062787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020971 n - A020977 n

end

end A020968.P1801352955272062787

namespace A020968

/-- `2*A020971(n)-A020977(n)` -/
def P1801352955272062787.Spec : Prop :=
  ∀ n, P1801352955272062787.a n = A020968 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1801352955272062787.correct : P1801352955272062787.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020968, Nat.add_sub_cancel, A020968.P1801352955272062787.a, A020968.P1486898332880330173.a, A020971, A020971.P12935026841981738138.a, A020977, A020977.P8877902374104096923.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 221, -616] [1, -27, 239, -693] [1, -53, 1162, -13490, 87469, -300377, 426888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 259, -792] [1, -25, 203, -539] [1, -53, 1162, -13490, 87469, -300377, 426888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 239, -693] [1, -26, 221, -616] [1, -53, 1162, -13490, 87469, -300377, 426888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020968

/-! ## A020968.P8533896966939724926

`A020970(n)+A020973(n)-A020977(n)`
-/

namespace A020968.P8533896966939724926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020970 n + (A020973 n - A020977 n)

end

end A020968.P8533896966939724926

namespace A020968

/-- `A020970(n)+A020973(n)-A020977(n)` -/
def P8533896966939724926.Spec : Prop :=
  ∀ n, P8533896966939724926.a n = A020968 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8533896966939724926.correct : P8533896966939724926.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020968, Nat.add_sub_cancel, A020968.P8533896966939724926.a, A020968.P1486898332880330173.a, A020970, A020970.P2584163790548123392.a, A020973, A020973.P4529278794005261862.a, A020977, A020977.P8877902374104096923.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 221, -616] [1, -26, 223, -630] [1, -52, 1120, -12790, 81679, -276598, 388080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 259, -792] [1, -24, 189, -490] [1, -52, 1120, -12790, 81679, -276598, 388080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 257, -770] [1, -24, 191, -504] [1, -52, 1120, -12790, 81679, -276598, 388080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 223, -630] [1, -26, 221, -616] [1, -52, 1120, -12790, 81679, -276598, 388080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020968

/-!
# A020969: Expansion of 1/((1-7*x)*(1-8*x)*(1-12*x)).

The programs for A020969, the canonical program `A020969.P3928846175210674921` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020969 has offset 0).

The definition of A020969 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-27x+236x^2-672x^3))` (program `A020969.P3928846175210674921`, by `A020969.P3928846175210674921.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020969.P3928846175210674921

`ogf(1/(1-27x+236x^2-672x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020969

/-- `ogf(1/(1-27x+236x^2-672x^3))` -/
def P3928846175210674921.Spec : Prop :=
  ∀ n, P3928846175210674921.a n = A020969 n

theorem P3928846175210674921.correct : P3928846175210674921.Spec := by
  intro n
  simp only [A020969]

end A020969

/-! ## A020969.P6867530979372783503

`20*a(n-1)-96*a(n-2)+7^n` with `a(0)=1, a(1)=27`
-/

namespace A020969.P6867530979372783503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 27] fun n a =>
  20 * a (n - 1) - 96 * a (n - 2) + (7 ^ n : ℤ)

end

end A020969.P6867530979372783503

namespace A020969

/-- `20*a(n-1)-96*a(n-2)+7^n` -/
def P6867530979372783503.Spec : Prop :=
  ∀ n, P6867530979372783503.a n = A020969 n

/-- Found by the tactic `generating_function`. -/
theorem P6867530979372783503.correct : P6867530979372783503.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020969, Nat.add_sub_cancel, A020969.P6867530979372783503.a, A020969.P3928846175210674921.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020969

/-! ## A020969.P8172260533407161643

`(7^(n+2)-10*8^(n+1)+3*12^(n+1))/5`
-/

namespace A020969.P8172260533407161643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 2) : ℤ) - (10 * 8 ^ (n + 1) : ℤ) + (3 * 12 ^ (n + 1) : ℤ) : ℚ) / 5

end

end A020969.P8172260533407161643

namespace A020969

/-- `(7^(n+2)-10*8^(n+1)+3*12^(n+1))/5` -/
def P8172260533407161643.Spec : Prop :=
  ∀ n, P8172260533407161643.a n = (A020969 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8172260533407161643.correct : P8172260533407161643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020969, Nat.add_sub_cancel, A020969.P8172260533407161643.a, A020969.P3928846175210674921.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020969

/-! ## A020969.P14044124116891087424

`A016184(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A020969.P14044124116891087424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016184 n + 8 * a (n - 1)

end

end A020969.P14044124116891087424

namespace A020969

/-- `A016184(n)+8*a(n-1)` -/
def P14044124116891087424.Spec : Prop :=
  ∀ n, P14044124116891087424.a n = A020969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14044124116891087424.correct : P14044124116891087424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020969] [A020969.P14044124116891087424.a, A020969.P3928846175210674921.a] [A016184, A016184.P7537934679533340713.a]

end A020969

/-! ## A020969.P9168463957748234852

`A016177(n+1)+12*a(n-1)` with `a(0)=1`
-/

namespace A020969.P9168463957748234852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016177 (n + 1) + 12 * a (n - 1)

end

end A020969.P9168463957748234852

namespace A020969

/-- `A016177(n+1)+12*a(n-1)` -/
def P9168463957748234852.Spec : Prop :=
  ∀ n, P9168463957748234852.a n = A020969 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9168463957748234852.correct : P9168463957748234852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020969] [A020969.P9168463957748234852.a, A020969.P3928846175210674921.a] [A016177, A016177.P16704984265590064916.a]

end A020969

/-! ## A020969.P8378829619281795768

`Δ[A016260(n)-A016255(n)]`
-/

namespace A020969.P8378829619281795768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016260 n - A016255 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020969.P8378829619281795768

namespace A020969

/-- `Δ[A016260(n)-A016255(n)]` -/
def P8378829619281795768.Spec : Prop :=
  ∀ n, P8378829619281795768.a n = A020969 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8378829619281795768.correct : P8378829619281795768.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020969, Nat.add_sub_cancel, A020969.P8378829619281795768.f1, A020969.P8378829619281795768.a, A020969.P3928846175210674921.a, A016255, A016255.P12891042787300831421.a, A016260, A016260.P5805040481887721675.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 236, -672] [1, -20, 103, -84] [1, -47, 879, -8257, 40016, -89040, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 116, -96] [1, -26, 217, -588] [1, -47, 879, -8257, 40016, -89040, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 103, -84] [1, -27, 236, -672] [1, -47, 879, -8257, 40016, -89040, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 116, -96] [1, -26, 217, -588] [1, -47, 879, -8257, 40016, -89040, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 103, -84] [1, -27, 236, -672] [1, -47, 879, -8257, 40016, -89040, 56448] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020969

/-! ## A020969.P18072350334657711354

`2*A020594(n)-A020577(n)`
-/

namespace A020969.P18072350334657711354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020594 n - A020577 n

end

end A020969.P18072350334657711354

namespace A020969

/-- `2*A020594(n)-A020577(n)` -/
def P18072350334657711354.Spec : Prop :=
  ∀ n, P18072350334657711354.a n = A020969 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18072350334657711354.correct : P18072350334657711354.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020969, Nat.add_sub_cancel, A020969.P18072350334657711354.a, A020969.P3928846175210674921.a, A020577, A020577.P16133017287053410303.a, A020594, A020594.P12427430759810463463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 236, -672] [1, -25, 198, -504] [1, -52, 1109, -12422, 77136, -252000, 338688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 216, -576] [1, -26, 217, -588] [1, -52, 1109, -12422, 77136, -252000, 338688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 198, -504] [1, -27, 236, -672] [1, -52, 1109, -12422, 77136, -252000, 338688] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020969

/-! ## A020969.P13121155553278839959

`2*A020972(n)-A020978(n)`
-/

namespace A020969.P13121155553278839959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020972 n - A020978 n

end

end A020969.P13121155553278839959

namespace A020969

/-- `2*A020972(n)-A020978(n)` -/
def P13121155553278839959.Spec : Prop :=
  ∀ n, P13121155553278839959.a n = A020969 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13121155553278839959.correct : P13121155553278839959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020969, Nat.add_sub_cancel, A020969.P13121155553278839959.a, A020969.P3928846175210674921.a, A020972, A020972.P13879290360524555929.a, A020978, A020978.P7583788856405194188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 236, -672] [1, -28, 255, -756] [1, -55, 1247, -14921, 99408, -349776, 508032] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 276, -864] [1, -26, 217, -588] [1, -55, 1247, -14921, 99408, -349776, 508032] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 255, -756] [1, -27, 236, -672] [1, -55, 1247, -14921, 99408, -349776, 508032] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020969

/-!
# A020970: Expansion of 1/((1-7*x)*(1-9*x)*(1-10*x)).

The programs for A020970, the canonical program `A020970.P2584163790548123392` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020970 has offset 0).

The definition of A020970 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-26x+223x^2-630x^3))` (program `A020970.P2584163790548123392`, by `A020970.P2584163790548123392.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020970.P4796079477506276464

`19*a(n-1)-90*a(n-2)+7^n` with `a(0)=1, a(1)=26`
-/

namespace A020970.P4796079477506276464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 26] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2) + (7 ^ n : ℤ)

end

end A020970.P4796079477506276464

namespace A020970

/-- `19*a(n-1)-90*a(n-2)+7^n` -/
def P4796079477506276464.Spec : Prop :=
  ∀ n, P4796079477506276464.a n = A020970 n

/-- Found by the tactic `generating_function`. -/
theorem P4796079477506276464.correct : P4796079477506276464.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020970, Nat.add_sub_cancel, A020970.P4796079477506276464.a, A020970.P2584163790548123392.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020970

/-! ## A020970.P2584163790548123392

`ogf(1/(1-26x+223x^2-630x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020970

/-- `ogf(1/(1-26x+223x^2-630x^3))` -/
def P2584163790548123392.Spec : Prop :=
  ∀ n, P2584163790548123392.a n = A020970 n

theorem P2584163790548123392.correct : P2584163790548123392.Spec := by
  intro n
  simp only [A020970]

end A020970

/-! ## A020970.P6937660923506398355

`(7^(n+2)-3*9^(n+2)+2*10^(n+2))/6`
-/

namespace A020970.P6937660923506398355
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 2) : ℤ) - (3 * 9 ^ (n + 2) : ℤ) + (2 * 10 ^ (n + 2) : ℤ) : ℚ) / 6

end

end A020970.P6937660923506398355

namespace A020970

/-- `(7^(n+2)-3*9^(n+2)+2*10^(n+2))/6` -/
def P6937660923506398355.Spec : Prop :=
  ∀ n, P6937660923506398355.a n = (A020970 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6937660923506398355.correct : P6937660923506398355.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020970, Nat.add_sub_cancel, A020970.P6937660923506398355.a, A020970.P2584163790548123392.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020970

/-! ## A020970.P15455294094905630436

`Δ[A016252(n)-A016250(n)]`
-/

namespace A020970.P15455294094905630436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016252 n - A016250 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020970.P15455294094905630436

namespace A020970

/-- `Δ[A016252(n)-A016250(n)]` -/
def P15455294094905630436.Spec : Prop :=
  ∀ n, P15455294094905630436.a n = A020970 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15455294094905630436.correct : P15455294094905630436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020970, Nat.add_sub_cancel, A020970.P15455294094905630436.f1, A020970.P15455294094905630436.a, A020970.P2584163790548123392.a, A016250, A016250.P9572321877339215834.a, A016252, A016252.P12329399153663432711.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 223, -630] [1, -17, 79, -63] [1, -43, 744, -6538, 29965, -63819, 39690] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 87, -70] [1, -25, 207, -567] [1, -43, 744, -6538, 29965, -63819, 39690] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 79, -63] [1, -26, 223, -630] [1, -43, 744, -6538, 29965, -63819, 39690] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 87, -70] [1, -25, 207, -567] [1, -43, 744, -6538, 29965, -63819, 39690] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 79, -63] [1, -26, 223, -630] [1, -43, 744, -6538, 29965, -63819, 39690] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020970

/-! ## A020970.P10297625716938752936

`2*A019682(n)-A019613(n)`
-/

namespace A020970.P10297625716938752936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019682 n - A019613 n

end

end A020970.P10297625716938752936

namespace A020970

/-- `2*A019682(n)-A019613(n)` -/
def P10297625716938752936.Spec : Prop :=
  ∀ n, P10297625716938752936.a n = A020970 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10297625716938752936.correct : P10297625716938752936.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020970, Nat.add_sub_cancel, A020970.P10297625716938752936.a, A020970.P2584163790548123392.a, A019613, A019613.P7805268830255396809.a, A019682, A019682.P8509360231958205220.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 223, -630] [1, -20, 127, -252] [1, -46, 870, -8644, 47473, -136206, 158760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 166, -360] [1, -23, 175, -441] [1, -46, 870, -8644, 47473, -136206, 158760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 127, -252] [1, -26, 223, -630] [1, -46, 870, -8644, 47473, -136206, 158760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020970

/-! ## A020970.P16102109585134671431

`2*A020838(n)-A020782(n)`
-/

namespace A020970.P16102109585134671431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020838 n - A020782 n

end

end A020970.P16102109585134671431

namespace A020970

/-- `2*A020838(n)-A020782(n)` -/
def P16102109585134671431.Spec : Prop :=
  ∀ n, P16102109585134671431.a n = A020970 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16102109585134671431.correct : P16102109585134671431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020970, Nat.add_sub_cancel, A020970.P16102109585134671431.a, A020970.P2584163790548123392.a, A020782, A020782.P5854495140395031670.a, A020838, A020838.P11018076487133169233.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 223, -630] [1, -24, 191, -504] [1, -50, 1038, -11452, 70817, -232722, 317520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 206, -560] [1, -25, 207, -567] [1, -50, 1038, -11452, 70817, -232722, 317520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 191, -504] [1, -26, 223, -630] [1, -50, 1038, -11452, 70817, -232722, 317520] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020970

/-!
# A020971: Expansion of 1/((1-7*x)*(1-9*x)*(1-11*x)).

The programs for A020971, the canonical program `A020971.P12935026841981738138` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020971 has offset 0).

The definition of A020971 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-27x+239x^2-693x^3))` (program `A020971.P12935026841981738138`, by `A020971.P12935026841981738138.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020971.P12935026841981738138

`ogf(1/(1-27x+239x^2-693x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020971

/-- `ogf(1/(1-27x+239x^2-693x^3))` -/
def P12935026841981738138.Spec : Prop :=
  ∀ n, P12935026841981738138.a n = A020971 n

theorem P12935026841981738138.correct : P12935026841981738138.Spec := by
  intro n
  simp only [A020971]

end A020971

/-! ## A020971.P14010666985743969821

`20*a(n-1)-99*a(n-2)+7^n` with `a(0)=1, a(1)=27`
-/

namespace A020971.P14010666985743969821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 27] fun n a =>
  20 * a (n - 1) - 99 * a (n - 2) + (7 ^ n : ℤ)

end

end A020971.P14010666985743969821

namespace A020971

/-- `20*a(n-1)-99*a(n-2)+7^n` -/
def P14010666985743969821.Spec : Prop :=
  ∀ n, P14010666985743969821.a n = A020971 n

/-- Found by the tactic `generating_function`. -/
theorem P14010666985743969821.correct : P14010666985743969821.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020971, Nat.add_sub_cancel, A020971.P14010666985743969821.a, A020971.P12935026841981738138.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020971

/-! ## A020971.P16371065220693933194

`(7^(n+2)-2*9^(n+2)+11^(n+2))/8`
-/

namespace A020971.P16371065220693933194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 2) : ℤ) - (2 * 9 ^ (n + 2) : ℤ) + (11 ^ (n + 2) : ℤ) : ℚ) / 8

end

end A020971.P16371065220693933194

namespace A020971

/-- `(7^(n+2)-2*9^(n+2)+11^(n+2))/8` -/
def P16371065220693933194.Spec : Prop :=
  ∀ n, P16371065220693933194.a n = (A020971 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16371065220693933194.correct : P16371065220693933194.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020971, Nat.add_sub_cancel, A020971.P16371065220693933194.a, A020971.P12935026841981738138.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020971

/-! ## A020971.P8315567198169312772

`7*a(n-1)+A139747(n+1)/2` with `a(0)=1`
-/

namespace A020971.P8315567198169312772
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  7 * a (n - 1) + (A139747 (n + 1) : ℚ) / 2

end

end A020971.P8315567198169312772

namespace A020971

/-- `7*a(n-1)+A139747(n+1)/2` -/
def P8315567198169312772.Spec : Prop :=
  ∀ n, P8315567198169312772.a n = (A020971 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8315567198169312772.correct : P8315567198169312772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020971] [A020971.P8315567198169312772.a, A020971.P12935026841981738138.a] [A139747, A139747.P15390142659135836495.a]

end A020971

/-! ## A020971.P2758239150945071596

`A016190(n)+8*a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A020971.P2758239150945071596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016190 n + 8 * a (n - 1) - a (n - 1)

end

end A020971.P2758239150945071596

namespace A020971

/-- `A016190(n)+8*a(n-1)-a(n-1)` -/
def P2758239150945071596.Spec : Prop :=
  ∀ n, P2758239150945071596.a n = A020971 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2758239150945071596.correct : P2758239150945071596.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020971] [A020971.P2758239150945071596.a, A020971.P12935026841981738138.a] [A016190, A016190.P9198965646890380271.a]

end A020971

/-! ## A020971.P13818884527172256657

`2*A020499(n)-A020000(n)`
-/

namespace A020971.P13818884527172256657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020499 n - A020000 n

end

end A020971.P13818884527172256657

namespace A020971

/-- `2*A020499(n)-A020000(n)` -/
def P13818884527172256657.Spec : Prop :=
  ∀ n, P13818884527172256657.a n = A020971 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13818884527172256657.correct : P13818884527172256657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020971, Nat.add_sub_cancel, A020971.P13818884527172256657.a, A020971.P12935026841981738138.a, A020000, A020000.P5455861845725218706.a, A020499, A020499.P6576316103012567932.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 239, -693] [1, -23, 167, -385] [1, -50, 1027, -11084, 66247, -207746, 266805] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 199, -495] [1, -25, 203, -539] [1, -50, 1027, -11084, 66247, -207746, 266805] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 167, -385] [1, -27, 239, -693] [1, -50, 1027, -11084, 66247, -207746, 266805] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020971

/-!
# A020972: Expansion of 1/((1-7*x)*(1-9*x)*(1-12*x)).

The programs for A020972, the canonical program `A020972.P13879290360524555929` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020972 has offset 0).

The definition of A020972 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-28x+255x^2-756x^3))` (program `A020972.P13879290360524555929`, by `A020972.P13879290360524555929.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020972.P13879290360524555929

`ogf(1/(1-28x+255x^2-756x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020972

/-- `ogf(1/(1-28x+255x^2-756x^3))` -/
def P13879290360524555929.Spec : Prop :=
  ∀ n, P13879290360524555929.a n = A020972 n

theorem P13879290360524555929.correct : P13879290360524555929.Spec := by
  intro n
  simp only [A020972]

end A020972

/-! ## A020972.P12529446559979123082

`21*a(n-1)-108*a(n-2)+7^n` with `a(0)=1, a(1)=28`
-/

namespace A020972.P12529446559979123082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 28] fun n a =>
  21 * a (n - 1) - 108 * a (n - 2) + (7 ^ n : ℤ)

end

end A020972.P12529446559979123082

namespace A020972

/-- `21*a(n-1)-108*a(n-2)+7^n` -/
def P12529446559979123082.Spec : Prop :=
  ∀ n, P12529446559979123082.a n = A020972 n

/-- Found by the tactic `generating_function`. -/
theorem P12529446559979123082.correct : P12529446559979123082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020972, Nat.add_sub_cancel, A020972.P12529446559979123082.a, A020972.P13879290360524555929.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020972

/-! ## A020972.P7989379446029496521

`(2*12^(n+2)-5*9^(n+2)+3*7^(n+2))/30`
-/

namespace A020972.P7989379446029496521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 12 ^ (n + 2) : ℤ) - (5 * 9 ^ (n + 2) : ℤ) + (3 * 7 ^ (n + 2) : ℤ) : ℚ) / 30

end

end A020972.P7989379446029496521

namespace A020972

/-- `(2*12^(n+2)-5*9^(n+2)+3*7^(n+2))/30` -/
def P7989379446029496521.Spec : Prop :=
  ∀ n, P7989379446029496521.a n = (A020972 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7989379446029496521.correct : P7989379446029496521.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020972, Nat.add_sub_cancel, A020972.P7989379446029496521.a, A020972.P13879290360524555929.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020972

/-! ## A020972.P17941914989782186946

`A016178(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A020972.P17941914989782186946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016178 n + 12 * a (n - 1)

end

end A020972.P17941914989782186946

namespace A020972

/-- `A016178(n)+12*a(n-1)` -/
def P17941914989782186946.Spec : Prop :=
  ∀ n, P17941914989782186946.a n = A020972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17941914989782186946.correct : P17941914989782186946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020972] [A020972.P17941914989782186946.a, A020972.P13879290360524555929.a] [A016178, A016178.P15154493142334479972.a]

end A020972

/-! ## A020972.P3327226105290337517

`a(n-1)+A016184(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A020972.P3327226105290337517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016184 n + 8 * a (n - 1))

end

end A020972.P3327226105290337517

namespace A020972

/-- `a(n-1)+A016184(n)+8*a(n-1)` -/
def P3327226105290337517.Spec : Prop :=
  ∀ n, P3327226105290337517.a n = A020972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3327226105290337517.correct : P3327226105290337517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020972] [A020972.P3327226105290337517.a, A020972.P13879290360524555929.a] [A016184, A016184.P7537934679533340713.a]

end A020972

/-! ## A020972.P6824324432821899482

`2*A016324(n)-A016312(n)`
-/

namespace A020972.P6824324432821899482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016324 n - A016312 n

end

end A020972.P6824324432821899482

namespace A020972

/-- `2*A016324(n)-A016312(n)` -/
def P6824324432821899482.Spec : Prop :=
  ∀ n, P6824324432821899482.a n = A020972 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6824324432821899482.correct : P6824324432821899482.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020972, Nat.add_sub_cancel, A020972.P6824324432821899482.a, A020972.P13879290360524555929.a, A016312, A016312.P11406788407636616888.a, A016324, A016324.P13160395799458971181.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 255, -756] [1, -18, 95, -126] [1, -46, 854, -8132, 41361, -103950, 95256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 150, -216] [1, -23, 175, -441] [1, -46, 854, -8132, 41361, -103950, 95256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 95, -126] [1, -28, 255, -756] [1, -46, 854, -8132, 41361, -103950, 95256] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020972

/-! ## A020972.P1286684513912293721

`2*A020577(n)-A020571(n)`
-/

namespace A020972.P1286684513912293721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020577 n - A020571 n

end

end A020972.P1286684513912293721

namespace A020972

/-- `2*A020577(n)-A020571(n)` -/
def P1286684513912293721.Spec : Prop :=
  ∀ n, P1286684513912293721.a n = A020972 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1286684513912293721.correct : P1286684513912293721.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020972, Nat.add_sub_cancel, A020972.P1286684513912293721.a, A020972.P13879290360524555929.a, A020571, A020571.P8608915006524469136.a, A020577, A020577.P16133017287053410303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 255, -756] [1, -22, 159, -378] [1, -50, 1030, -11196, 67761, -216594, 285768] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 198, -504] [1, -25, 207, -567] [1, -50, 1030, -11196, 67761, -216594, 285768] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 159, -378] [1, -28, 255, -756] [1, -50, 1030, -11196, 67761, -216594, 285768] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020972

/-! ## A020972.P8965391930343332605

`2*A020975(n)-A020984(n)`
-/

namespace A020972.P8965391930343332605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020975 n - A020984 n

end

end A020972.P8965391930343332605

namespace A020972

/-- `2*A020975(n)-A020984(n)` -/
def P8965391930343332605.Spec : Prop :=
  ∀ n, P8965391930343332605.a n = A020972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8965391930343332605.correct : P8965391930343332605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020972] [A020972.P8965391930343332605.a, A020972.P13879290360524555929.a] [A020975, A020975.P12728257005022162472.a, A020984, A020984.P15929729813084616417.a]

end A020972

/-! ## A020972.P17339574622026033118

`A019628(n)+A019722(n)-A019613(n)`
-/

namespace A020972.P17339574622026033118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019628 n + (A019722 n - A019613 n)

end

end A020972.P17339574622026033118

namespace A020972

/-- `A019628(n)+A019722(n)-A019613(n)` -/
def P17339574622026033118.Spec : Prop :=
  ∀ n, P17339574622026033118.a n = A020972 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17339574622026033118.correct : P17339574622026033118.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020972, Nat.add_sub_cancel, A020972.P17339574622026033118.a, A020972.P13879290360524555929.a, A019613, A019613.P7805268830255396809.a, A019628, A019628.P3569422243199071373.a, A019722, A019722.P15273333111438988521.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 255, -756] [1, -20, 127, -252] [1, -48, 942, -9664, 54561, -160272, 190512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 192, -432] [1, -23, 175, -441] [1, -48, 942, -9664, 54561, -160272, 190512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 160, -336] [1, -25, 207, -567] [1, -48, 942, -9664, 54561, -160272, 190512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 127, -252] [1, -28, 255, -756] [1, -48, 942, -9664, 54561, -160272, 190512] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020972

/-! ## A020972.P11853418404125631800

`A020970(n)+A020983(n)-A020974(n)`
-/

namespace A020972.P11853418404125631800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020970 n + (A020983 n - A020974 n)

end

end A020972.P11853418404125631800

namespace A020972

/-- `A020970(n)+A020983(n)-A020974(n)` -/
def P11853418404125631800.Spec : Prop :=
  ∀ n, P11853418404125631800.a n = A020972 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11853418404125631800.correct : P11853418404125631800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020972] [A020972.P11853418404125631800.a, A020972.P13879290360524555929.a] [A020970, A020970.P2584163790548123392.a, A020974, A020974.P515431724126619022.a, A020983, A020983.P1877655808977654242.a]

end A020972

/-!
# A020973: Expansion of 1/((1-7*x)*(1-10*x)*(1-11*x)).

The programs for A020973, the canonical program `A020973.P4529278794005261862` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020973 has offset 0).

The definition of A020973 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-28x+257x^2-770x^3))` (program `A020973.P4529278794005261862`, by `A020973.P4529278794005261862.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020973.P17385915781681893038

`21*a(n-1)-110*a(n-2)+7^n` with `a(0)=1, a(1)=28`
-/

namespace A020973.P17385915781681893038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 28] fun n a =>
  21 * a (n - 1) - 110 * a (n - 2) + (7 ^ n : ℤ)

end

end A020973.P17385915781681893038

namespace A020973

/-- `21*a(n-1)-110*a(n-2)+7^n` -/
def P17385915781681893038.Spec : Prop :=
  ∀ n, P17385915781681893038.a n = A020973 n

/-- Found by the tactic `generating_function`. -/
theorem P17385915781681893038.correct : P17385915781681893038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020973, Nat.add_sub_cancel, A020973.P17385915781681893038.a, A020973.P4529278794005261862.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020973

/-! ## A020973.P4529278794005261862

`ogf(1/(1-28x+257x^2-770x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020973

/-- `ogf(1/(1-28x+257x^2-770x^3))` -/
def P4529278794005261862.Spec : Prop :=
  ∀ n, P4529278794005261862.a n = A020973 n

theorem P4529278794005261862.correct : P4529278794005261862.Spec := by
  intro n
  simp only [A020973]

end A020973

/-! ## A020973.P16271835203156780601

`(3*11^(n+2)-4*10^(n+2)+7^(n+2))/12`
-/

namespace A020973.P16271835203156780601
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 11 ^ (n + 2) : ℤ) - (4 * 10 ^ (n + 2) : ℤ) + (7 ^ (n + 2) : ℤ) : ℚ) / 12

end

end A020973.P16271835203156780601

namespace A020973

/-- `(3*11^(n+2)-4*10^(n+2)+7^(n+2))/12` -/
def P16271835203156780601.Spec : Prop :=
  ∀ n, P16271835203156780601.a n = (A020973 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16271835203156780601.correct : P16271835203156780601.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020973, Nat.add_sub_cancel, A020973.P16271835203156780601.a, A020973.P4529278794005261862.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020973

/-! ## A020973.P8556087320624341704

`Δ[A016254(n)-A016252(n)]`
-/

namespace A020973.P8556087320624341704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016254 n - A016252 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020973.P8556087320624341704

namespace A020973

/-- `Δ[A016254(n)-A016252(n)]` -/
def P8556087320624341704.Spec : Prop :=
  ∀ n, P8556087320624341704.a n = A020973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8556087320624341704.correct : P8556087320624341704.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020973, Nat.add_sub_cancel, A020973.P8556087320624341704.f1, A020973.P8556087320624341704.a, A020973.P4529278794005261862.a, A016252, A016252.P12329399153663432711.a, A016254, A016254.P17398425856311350245.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 257, -770] [1, -18, 87, -70] [1, -46, 848, -7902, 38179, -84980, 53900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 95, -77] [1, -27, 240, -700] [1, -46, 848, -7902, 38179, -84980, 53900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 87, -70] [1, -28, 257, -770] [1, -46, 848, -7902, 38179, -84980, 53900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 95, -77] [1, -27, 240, -700] [1, -46, 848, -7902, 38179, -84980, 53900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 87, -70] [1, -28, 257, -770] [1, -46, 848, -7902, 38179, -84980, 53900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020973

/-! ## A020973.P5201462078867313715

`2*A019742(n)-A019623(n)`
-/

namespace A020973.P5201462078867313715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019742 n - A019623 n

end

end A020973.P5201462078867313715

namespace A020973

/-- `2*A019742(n)-A019623(n)` -/
def P5201462078867313715.Spec : Prop :=
  ∀ n, P5201462078867313715.a n = A020973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5201462078867313715.correct : P5201462078867313715.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020973, Nat.add_sub_cancel, A020973.P5201462078867313715.a, A020973.P4529278794005261862.a, A019623, A019623.P5270057527989260971.a, A019742, A019742.P1241657517535043256.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 257, -770] [1, -22, 149, -308] [1, -50, 1022, -10904, 63857, -193886, 237160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 194, -440] [1, -25, 203, -539] [1, -50, 1022, -10904, 63857, -193886, 237160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 149, -308] [1, -28, 257, -770] [1, -50, 1022, -10904, 63857, -193886, 237160] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020973

/-! ## A020973.P1438570930062874455

`2*A020971(n)-A020970(n)`
-/

namespace A020973.P1438570930062874455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020971 n - A020970 n

end

end A020973.P1438570930062874455

namespace A020973

/-- `2*A020971(n)-A020970(n)` -/
def P1438570930062874455.Spec : Prop :=
  ∀ n, P1438570930062874455.a n = A020973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1438570930062874455.correct : P1438570930062874455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020973, Nat.add_sub_cancel, A020973.P1438570930062874455.a, A020973.P4529278794005261862.a, A020970, A020970.P2584163790548123392.a, A020971, A020971.P12935026841981738138.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 257, -770] [1, -26, 223, -630] [1, -54, 1208, -14326, 94971, -333620, 485100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 239, -693] [1, -27, 240, -700] [1, -54, 1208, -14326, 94971, -333620, 485100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 223, -630] [1, -28, 257, -770] [1, -54, 1208, -14326, 94971, -333620, 485100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020973

/-! ## A020973.P11279573187073491181

`A020968(n)+A020977(n)-A020970(n)`
-/

namespace A020973.P11279573187073491181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020968 n + (A020977 n - A020970 n)

end

end A020973.P11279573187073491181

namespace A020973

/-- `A020968(n)+A020977(n)-A020970(n)` -/
def P11279573187073491181.Spec : Prop :=
  ∀ n, P11279573187073491181.a n = A020973 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11279573187073491181.correct : P11279573187073491181.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020973, Nat.add_sub_cancel, A020973.P11279573187073491181.a, A020973.P4529278794005261862.a, A020968, A020968.P1486898332880330173.a, A020970, A020970.P2584163790548123392.a, A020977, A020977.P8877902374104096923.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -28, 257, -770] [1, -52, 1120, -12790, 81679, -276598, 388080] [1, -80, 2833, -58284, 767679, -6713040, 38972627, -144844756, 312717020, -298821600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -28, 259, -792] [1, -52, 1118, -12720, 80773, -271460, 377300] [1, -80, 2833, -58284, 767679, -6713040, 38972627, -144844756, 312717020, -298821600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -26, 223, -630] [1, -54, 1206, -14256, 94065, -328482, 474320] [1, -80, 2833, -58284, 767679, -6713040, 38972627, -144844756, 312717020, -298821600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -26, 221, -616] [1, -54, 1208, -14326, 94971, -333620, 485100] [1, -80, 2833, -58284, 767679, -6713040, 38972627, -144844756, 312717020, -298821600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020973

/-!
# A020974: Expansion of 1/((1-7*x)*(1-10*x)*(1-12*x)).

The programs for A020974, the canonical program `A020974.P515431724126619022` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020974 has offset 0).

The definition of A020974 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-29x+274x^2-840x^3))` (program `A020974.P515431724126619022`, by `A020974.P515431724126619022.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020974.P4256072696377922440

`22*a(n-1)-120*a(n-2)+7^n` with `a(0)=1, a(1)=29`
-/

namespace A020974.P4256072696377922440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 29] fun n a =>
  22 * a (n - 1) - 120 * a (n - 2) + (7 ^ n : ℤ)

end

end A020974.P4256072696377922440

namespace A020974

/-- `22*a(n-1)-120*a(n-2)+7^n` -/
def P4256072696377922440.Spec : Prop :=
  ∀ n, P4256072696377922440.a n = A020974 n

/-- Found by the tactic `generating_function`. -/
theorem P4256072696377922440.correct : P4256072696377922440.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020974, Nat.add_sub_cancel, A020974.P4256072696377922440.a, A020974.P515431724126619022.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020974

/-! ## A020974.P515431724126619022

`ogf(1/(1-29x+274x^2-840x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020974

/-- `ogf(1/(1-29x+274x^2-840x^3))` -/
def P515431724126619022.Spec : Prop :=
  ∀ n, P515431724126619022.a n = A020974 n

theorem P515431724126619022.correct : P515431724126619022.Spec := by
  intro n
  simp only [A020974]

end A020974

/-! ## A020974.P11593378466135897103

`(3*12^(n+2)-5*10^(n+2)+2*7^(n+2))/30`
-/

namespace A020974.P11593378466135897103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 12 ^ (n + 2) : ℤ) - (5 * 10 ^ (n + 2) : ℤ) + (2 * 7 ^ (n + 2) : ℤ) : ℚ) / 30

end

end A020974.P11593378466135897103

namespace A020974

/-- `(3*12^(n+2)-5*10^(n+2)+2*7^(n+2))/30` -/
def P11593378466135897103.Spec : Prop :=
  ∀ n, P11593378466135897103.a n = (A020974 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11593378466135897103.correct : P11593378466135897103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020974, Nat.add_sub_cancel, A020974.P11593378466135897103.a, A020974.P515431724126619022.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020974

/-! ## A020974.P6370231368207235618

`A016184(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A020974.P6370231368207235618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016184 n + 10 * a (n - 1)

end

end A020974.P6370231368207235618

namespace A020974

/-- `A016184(n)+10*a(n-1)` -/
def P6370231368207235618.Spec : Prop :=
  ∀ n, P6370231368207235618.a n = A020974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6370231368207235618.correct : P6370231368207235618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020974] [A020974.P6370231368207235618.a, A020974.P515431724126619022.a] [A016184, A016184.P7537934679533340713.a]

end A020974

/-! ## A020974.P15737065889356033317

`A016181(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A020974.P15737065889356033317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016181 n + 12 * a (n - 1)

end

end A020974.P15737065889356033317

namespace A020974

/-- `A016181(n)+12*a(n-1)` -/
def P15737065889356033317.Spec : Prop :=
  ∀ n, P15737065889356033317.a n = A020974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15737065889356033317.correct : P15737065889356033317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020974] [A020974.P15737065889356033317.a, A020974.P515431724126619022.a] [A016181, A016181.P17332339650957561193.a]

end A020974

/-! ## A020974.P1634635662290033553

`2*A016326(n)-A016313(n)`
-/

namespace A020974.P1634635662290033553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016326 n - A016313 n

end

end A020974.P1634635662290033553

namespace A020974

/-- `2*A016326(n)-A016313(n)` -/
def P1634635662290033553.Spec : Prop :=
  ∀ n, P1634635662290033553.a n = A020974 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1634635662290033553.correct : P1634635662290033553.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020974, Nat.add_sub_cancel, A020974.P1634635662290033553.a, A020974.P515431724126619022.a, A016313, A016313.P8200083047995504706.a, A016326, A016326.P8213885468996060004.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 274, -840] [1, -19, 104, -140] [1, -48, 929, -9202, 48516, -125720, 117600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 164, -240] [1, -24, 189, -490] [1, -48, 929, -9202, 48516, -125720, 117600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 104, -140] [1, -29, 274, -840] [1, -48, 929, -9202, 48516, -125720, 117600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020974

/-! ## A020974.P17799729201673723382

`2*A019747(n)-A019628(n)`
-/

namespace A020974.P17799729201673723382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019747 n - A019628 n

end

end A020974.P17799729201673723382

namespace A020974

/-- `2*A019747(n)-A019628(n)` -/
def P17799729201673723382.Spec : Prop :=
  ∀ n, P17799729201673723382.a n = A020974 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17799729201673723382.correct : P17799729201673723382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020974, Nat.add_sub_cancel, A020974.P17799729201673723382.a, A020974.P515431724126619022.a, A019628, A019628.P3569422243199071373.a, A019747, A019747.P2158911123553019833.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 274, -840] [1, -23, 160, -336] [1, -52, 1101, -12118, 72904, -226464, 282240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 208, -480] [1, -26, 217, -588] [1, -52, 1101, -12118, 72904, -226464, 282240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 160, -336] [1, -29, 274, -840] [1, -52, 1101, -12118, 72904, -226464, 282240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020974

/-! ## A020974.P11260489021920898357

`A019742(n)+A019752(n)-A019628(n)`
-/

namespace A020974.P11260489021920898357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019742 n + (A019752 n - A019628 n)

end

end A020974.P11260489021920898357

namespace A020974

/-- `A019742(n)+A019752(n)-A019628(n)` -/
def P11260489021920898357.Spec : Prop :=
  ∀ n, P11260489021920898357.a n = A020974 n

end A020974

/-! ## A020974.P11957430192032361843

`A020970(n)+A020983(n)-A020972(n)`
-/

namespace A020974.P11957430192032361843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020970 n + (A020983 n - A020972 n)

end

end A020974.P11957430192032361843

namespace A020974

/-- `A020970(n)+A020983(n)-A020972(n)` -/
def P11957430192032361843.Spec : Prop :=
  ∀ n, P11957430192032361843.a n = A020974 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11957430192032361843.correct : P11957430192032361843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020974] [A020974.P11957430192032361843.a, A020974.P515431724126619022.a] [A020970, A020970.P2584163790548123392.a, A020972, A020972.P13879290360524555929.a, A020983, A020983.P1877655808977654242.a]

end A020974

/-!
# A020975: Expansion of 1/((1-7*x)*(1-11*x)*(1-12*x)).

The programs for A020975, the canonical program `A020975.P12728257005022162472` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020975 has offset 0).

The definition of A020975 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-30x+293x^2-924x^3))` (program `A020975.P12728257005022162472`, by `A020975.P12728257005022162472.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020975.P10553929017463583623

`23*a(n-1)-132*a(n-2)+7^n` with `a(0)=1, a(1)=30`
-/

namespace A020975.P10553929017463583623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 30] fun n a =>
  23 * a (n - 1) - 132 * a (n - 2) + (7 ^ n : ℤ)

end

end A020975.P10553929017463583623

namespace A020975

/-- `23*a(n-1)-132*a(n-2)+7^n` -/
def P10553929017463583623.Spec : Prop :=
  ∀ n, P10553929017463583623.a n = A020975 n

/-- Found by the tactic `generating_function`. -/
theorem P10553929017463583623.correct : P10553929017463583623.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020975, Nat.add_sub_cancel, A020975.P10553929017463583623.a, A020975.P12728257005022162472.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020975

/-! ## A020975.P12728257005022162472

`ogf(1/(1-30x+293x^2-924x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020975

/-- `ogf(1/(1-30x+293x^2-924x^3))` -/
def P12728257005022162472.Spec : Prop :=
  ∀ n, P12728257005022162472.a n = A020975 n

theorem P12728257005022162472.correct : P12728257005022162472.Spec := by
  intro n
  simp only [A020975]

end A020975

/-! ## A020975.P18362883658362253407

`49*7^n/20-121*11^n/4+144*12^n/5`
-/

namespace A020975.P18362883658362253407
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (49 * 7 ^ n : ℚ) / 20 - (121 * 11 ^ n : ℚ) / 4 + (144 * 12 ^ n : ℚ) / 5

end

end A020975.P18362883658362253407

namespace A020975

/-- `49*7^n/20-121*11^n/4+144*12^n/5` -/
def P18362883658362253407.Spec : Prop :=
  ∀ n, P18362883658362253407.a n = (A020975 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18362883658362253407.correct : P18362883658362253407.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020975, Nat.add_sub_cancel, A020975.P18362883658362253407.a, A020975.P12728257005022162472.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A020975

/-! ## A020975.P6860311763215161153

`Δ[A016255(n)-A016254(n)]`
-/

namespace A020975.P6860311763215161153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016255 n - A016254 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020975.P6860311763215161153

namespace A020975

/-- `Δ[A016255(n)-A016254(n)]` -/
def P6860311763215161153.Spec : Prop :=
  ∀ n, P6860311763215161153.a n = A020975 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6860311763215161153.correct : P6860311763215161153.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020975, Nat.add_sub_cancel, A020975.P6860311763215161153.f1, A020975.P6860311763215161153.a, A020975.P12728257005022162472.a, A016254, A016254.P17398425856311350245.a, A016255, A016255.P12891042787300831421.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -30, 293, -924] [1, -19, 95, -77] [1, -49, 958, -9418, 47701, -110341, 71148] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 103, -84] [1, -29, 275, -847] [1, -49, 958, -9418, 47701, -110341, 71148] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 95, -77] [1, -30, 293, -924] [1, -49, 958, -9418, 47701, -110341, 71148] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 103, -84] [1, -29, 275, -847] [1, -49, 958, -9418, 47701, -110341, 71148] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 95, -77] [1, -30, 293, -924] [1, -49, 958, -9418, 47701, -110341, 71148] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020975

/-! ## A020975.P15167721660834447541

`(A020984(n)+A020972(n))/2`
-/

namespace A020975.P15167721660834447541
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020984 n + A020972 n : ℚ) / 2

end

end A020975.P15167721660834447541

namespace A020975

/-- `(A020984(n)+A020972(n))/2` -/
def P15167721660834447541.Spec : Prop :=
  ∀ n, P15167721660834447541.a n = (A020975 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15167721660834447541.correct : P15167721660834447541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020975] [A020975.P15167721660834447541.a, A020975.P12728257005022162472.a] [A020972, A020972.P13879290360524555929.a, A020984, A020984.P15929729813084616417.a]

end A020975

/-!
# A020976: Expansion of 1/((1-8*x)*(1-9*x)*(1-10*x)).

The programs for A020976, the canonical program `A020976.P7934533177074195732` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020976 has offset 0).

The definition of A020976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-27x+242x^2-720x^3))` (program `A020976.P7934533177074195732`, by `A020976.P7934533177074195732.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020976.P14501595777380205033

`2^(2+3*(n+1))+2^(n+1)*5^(2+n)-9^(2+n)`
-/

namespace A020976.P14501595777380205033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (2 + 3 * (n + 1)) + 2 ^ (n + 1) * 5 ^ (2 + n) : ℤ) - (9 ^ (2 + n) : ℤ)

end

end A020976.P14501595777380205033

namespace A020976

/-- `2^(2+3*(n+1))+2^(n+1)*5^(2+n)-9^(2+n)` -/
def P14501595777380205033.Spec : Prop :=
  ∀ n, P14501595777380205033.a n = A020976 n

/-- Found by the tactic `generating_function`. -/
theorem P14501595777380205033.correct : P14501595777380205033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020976, Nat.add_sub_cancel, A020976.P14501595777380205033.a, A020976.P7934533177074195732.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020976

/-! ## A020976.P7934533177074195732

`ogf(1/(1-27x+242x^2-720x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020976

/-- `ogf(1/(1-27x+242x^2-720x^3))` -/
def P7934533177074195732.Spec : Prop :=
  ∀ n, P7934533177074195732.a n = A020976 n

theorem P7934533177074195732.correct : P7934533177074195732.Spec := by
  intro n
  simp only [A020976]

end A020976

/-! ## A020976.P3833044767235789896

`27*a(n-1)-242*a(n-2)+720*a(n-3)` with `a(0)=1, a(1)=27, a(2)=487`
-/

namespace A020976.P3833044767235789896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 27, 487] fun n a =>
  27 * a (n - 1) - 242 * a (n - 2) + 720 * a (n - 3)

end

end A020976.P3833044767235789896

namespace A020976

/-- `27*a(n-1)-242*a(n-2)+720*a(n-3)` -/
def P3833044767235789896.Spec : Prop :=
  ∀ n, P3833044767235789896.a n = A020976 n

/-- Found by the tactic `generating_function`. -/
theorem P3833044767235789896.correct : P3833044767235789896.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020976, Nat.add_sub_cancel, A020976.P3833044767235789896.a, A020976.P7934533177074195732.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A020976

/-! ## A020976.P9843430648562578305

`Δ[A016257(n)-A016256(n)]`
-/

namespace A020976.P9843430648562578305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016257 n - A016256 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020976.P9843430648562578305

namespace A020976

/-- `Δ[A016257(n)-A016256(n)]` -/
def P9843430648562578305.Spec : Prop :=
  ∀ n, P9843430648562578305.a n = A020976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9843430648562578305.correct : P9843430648562578305.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020976, Nat.add_sub_cancel, A020976.P9843430648562578305.f1, A020976.P9843430648562578305.a, A020976.P7934533177074195732.a, A016256, A016256.P2089718486846924794.a, A016257, A016257.P13827617299319028666.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 242, -720] [1, -18, 89, -72] [1, -45, 817, -7551, 36442, -81504, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 98, -80] [1, -26, 225, -648] [1, -45, 817, -7551, 36442, -81504, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 89, -72] [1, -27, 242, -720] [1, -45, 817, -7551, 36442, -81504, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 98, -80] [1, -26, 225, -648] [1, -45, 817, -7551, 36442, -81504, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 89, -72] [1, -27, 242, -720] [1, -45, 817, -7551, 36442, -81504, 51840] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020976

/-! ## A020976.P14245220630425716854

`Δ[∑[A016186(n)]-A016256(n)]`
-/

namespace A020976.P14245220630425716854
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016186 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A016256 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020976.P14245220630425716854

namespace A020976

/-- `Δ[∑[A016186(n)]-A016256(n)]` -/
def P14245220630425716854.Spec : Prop :=
  ∀ n, P14245220630425716854.a n = A020976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14245220630425716854.correct : P14245220630425716854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020976] [A020976.P14245220630425716854.f2, A020976.P14245220630425716854.f1, A020976.P14245220630425716854.a, A020976.P7934533177074195732.a] [A016186, A016186.P10502437946572276164.a, A016256, A016256.P2089718486846924794.a]

end A020976

/-! ## A020976.P9857518681342353304

`Δ[A016261(n)-A016257(n)]`
-/

namespace A020976.P9857518681342353304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016261 n - A016257 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020976.P9857518681342353304

namespace A020976

/-- `Δ[A016261(n)-A016257(n)]` -/
def P9857518681342353304.Spec : Prop :=
  ∀ n, P9857518681342353304.a n = A020976 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9857518681342353304.correct : P9857518681342353304.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020976, Nat.add_sub_cancel, A020976.P9857518681342353304.f1, A020976.P9857518681342353304.a, A020976.P7934533177074195732.a, A016257, A016257.P13827617299319028666.a, A016261, A016261.P10488301871074350976.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 242, -720] [1, -19, 98, -80] [1, -46, 853, -8044, 39556, -89920, 57600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 109, -90] [1, -26, 224, -640] [1, -46, 853, -8044, 39556, -89920, 57600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 98, -80] [1, -27, 242, -720] [1, -46, 853, -8044, 39556, -89920, 57600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 109, -90] [1, -26, 224, -640] [1, -46, 853, -8044, 39556, -89920, 57600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 98, -80] [1, -27, 242, -720] [1, -46, 853, -8044, 39556, -89920, 57600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020976

/-!
# A020977: Expansion of 1/((1-8*x)*(1-9*x)*(1-11*x)).

The programs for A020977, the canonical program `A020977.P8877902374104096923` is in `Seq.B000.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020977 has offset 0).

The definition of A020977 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-28x+259x^2-792x^3))` (program `A020977.P8877902374104096923`, by `A020977.P8877902374104096923.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020977.P1069178003751340139

`20*a(n-1)-99*a(n-2)+8^n` with `a(0)=1, a(1)=28`
-/

namespace A020977.P1069178003751340139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 28] fun n a =>
  20 * a (n - 1) - 99 * a (n - 2) + (8 ^ n : ℤ)

end

end A020977.P1069178003751340139

namespace A020977

/-- `20*a(n-1)-99*a(n-2)+8^n` -/
def P1069178003751340139.Spec : Prop :=
  ∀ n, P1069178003751340139.a n = A020977 n

/-- Found by the tactic `generating_function`. -/
theorem P1069178003751340139.correct : P1069178003751340139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020977, Nat.add_sub_cancel, A020977.P1069178003751340139.a, A020977.P8877902374104096923.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020977

/-! ## A020977.P17954067706407940719

`(11^(n+2)-3*9^(n+2)+2*8^(n+2))/6`
-/

namespace A020977.P17954067706407940719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 2) : ℤ) - (3 * 9 ^ (n + 2) : ℤ) + (2 * 8 ^ (n + 2) : ℤ) : ℚ) / 6

end

end A020977.P17954067706407940719

namespace A020977

/-- `(11^(n+2)-3*9^(n+2)+2*8^(n+2))/6` -/
def P17954067706407940719.Spec : Prop :=
  ∀ n, P17954067706407940719.a n = (A020977 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17954067706407940719.correct : P17954067706407940719.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020977, Nat.add_sub_cancel, A020977.P17954067706407940719.a, A020977.P8877902374104096923.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020977

/-! ## A020977.P8877902374104096923

`ogf(1/(1-28x+259x^2-792x^3))`

The canonical program, it is in `Seq.B000.C004`.
-/

namespace A020977

/-- `ogf(1/(1-28x+259x^2-792x^3))` -/
def P8877902374104096923.Spec : Prop :=
  ∀ n, P8877902374104096923.a n = A020977 n

theorem P8877902374104096923.correct : P8877902374104096923.Spec := by
  intro n
  simp only [A020977]

end A020977

/-! ## A020977.P17522142958134589669

`A016190(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A020977.P17522142958134589669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016190 n + 8 * a (n - 1)

end

end A020977.P17522142958134589669

namespace A020977

/-- `A016190(n)+8*a(n-1)` -/
def P17522142958134589669.Spec : Prop :=
  ∀ n, P17522142958134589669.a n = A020977 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17522142958134589669.correct : P17522142958134589669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020977] [A020977.P17522142958134589669.a, A020977.P8877902374104096923.a] [A016190, A016190.P9198965646890380271.a]

end A020977

/-! ## A020977.P18178615588051426122

`Δ[A016262(n)-A016259(n)]`
-/

namespace A020977.P18178615588051426122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016262 n - A016259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020977.P18178615588051426122

namespace A020977

/-- `Δ[A016262(n)-A016259(n)]` -/
def P18178615588051426122.Spec : Prop :=
  ∀ n, P18178615588051426122.a n = A020977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18178615588051426122.correct : P18178615588051426122.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020977, Nat.add_sub_cancel, A020977.P18178615588051426122.f1, A020977.P18178615588051426122.a, A020977.P8877902374104096923.a, A016259, A016259.P4145220330907529218.a, A016262, A016262.P3737077292175158069.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 259, -792] [1, -20, 107, -88] [1, -48, 926, -9056, 46017, -107536, 69696] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 119, -99] [1, -27, 240, -704] [1, -48, 926, -9056, 46017, -107536, 69696] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 107, -88] [1, -28, 259, -792] [1, -48, 926, -9056, 46017, -107536, 69696] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 119, -99] [1, -27, 240, -704] [1, -48, 926, -9056, 46017, -107536, 69696] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 107, -88] [1, -28, 259, -792] [1, -48, 926, -9056, 46017, -107536, 69696] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020977

/-! ## A020977.P11448056627843748971

`2*A020971(n)-A020968(n)`
-/

namespace A020977.P11448056627843748971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020971 n - A020968 n

end

end A020977.P11448056627843748971

namespace A020977

/-- `2*A020971(n)-A020968(n)` -/
def P11448056627843748971.Spec : Prop :=
  ∀ n, P11448056627843748971.a n = A020977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11448056627843748971.correct : P11448056627843748971.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020977, Nat.add_sub_cancel, A020977.P11448056627843748971.a, A020977.P8877902374104096923.a, A020968, A020968.P1486898332880330173.a, A020971, A020971.P12935026841981738138.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 259, -792] [1, -26, 221, -616] [1, -54, 1208, -14330, 95079, -334576, 487872] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 239, -693] [1, -27, 240, -704] [1, -54, 1208, -14330, 95079, -334576, 487872] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 221, -616] [1, -28, 259, -792] [1, -54, 1208, -14330, 95079, -334576, 487872] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020977

/-! ## A020977.P6965541989822148009

`A020593(n)+A020606(n)-A020579(n)`
-/

namespace A020977.P6965541989822148009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020593 n + (A020606 n - A020579 n)

end

end A020977.P6965541989822148009

namespace A020977

/-- `A020593(n)+A020606(n)-A020579(n)` -/
def P6965541989822148009.Spec : Prop :=
  ∀ n, P6965541989822148009.a n = A020977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6965541989822148009.correct : P6965541989822148009.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020977, Nat.add_sub_cancel, A020977.P6965541989822148009.a, A020977.P8877902374104096923.a, A020579, A020579.P4202147418402487725.a, A020593, A020593.P1088088373368363657.a, A020606, A020606.P4607650425599272311.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 259, -792] [1, -23, 174, -432] [1, -51, 1077, -12053, 75378, -249696, 342144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 219, -594] [1, -25, 208, -576] [1, -51, 1077, -12053, 75378, -249696, 342144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 202, -528] [1, -26, 225, -648] [1, -51, 1077, -12053, 75378, -249696, 342144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 174, -432] [1, -28, 259, -792] [1, -51, 1077, -12053, 75378, -249696, 342144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020977

/-! ## A020977.P660096483666321603

`A020970(n)+A020973(n)-A020968(n)`
-/

namespace A020977.P660096483666321603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020970 n + (A020973 n - A020968 n)

end

end A020977.P660096483666321603

namespace A020977

/-- `A020970(n)+A020973(n)-A020968(n)` -/
def P660096483666321603.Spec : Prop :=
  ∀ n, P660096483666321603.a n = A020977 n

/-- Found by the tactic `common_recurrence`. -/
theorem P660096483666321603.correct : P660096483666321603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020977, Nat.add_sub_cancel, A020977.P660096483666321603.a, A020977.P8877902374104096923.a, A020968, A020968.P1486898332880330173.a, A020970, A020970.P2584163790548123392.a, A020973, A020973.P4529278794005261862.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -28, 259, -792] [1, -52, 1120, -12790, 81679, -276598, 388080] [1, -80, 2835, -58410, 771063, -6763260, 39417365, -147194890, 319578336, -307359360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -28, 257, -770] [1, -52, 1122, -12860, 82589, -281808, 399168] [1, -80, 2835, -58410, 771063, -6763260, 39417365, -147194890, 319578336, -307359360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -26, 223, -630] [1, -54, 1208, -14330, 95079, -334576, 487872] [1, -80, 2835, -58410, 771063, -6763260, 39417365, -147194890, 319578336, -307359360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -26, 221, -616] [1, -54, 1210, -14400, 95989, -339786, 498960] [1, -80, 2835, -58410, 771063, -6763260, 39417365, -147194890, 319578336, -307359360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020977

/-!
# A020978: Expansion of 1/((1-8*x)*(1-9*x)*(1-12*x)).

The programs for A020978, the canonical program `A020978.P7583788856405194188` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020978 has offset 0).

The definition of A020978 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-29x+276x^2-864x^3))` (program `A020978.P7583788856405194188`, by `A020978.P7583788856405194188.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020978.P17391881791514292453

`21*a(n-1)-108*a(n-2)+8^n` with `a(0)=1, a(1)=29`
-/

namespace A020978.P17391881791514292453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 29] fun n a =>
  21 * a (n - 1) - 108 * a (n - 2) + (8 ^ n : ℤ)

end

end A020978.P17391881791514292453

namespace A020978

/-- `21*a(n-1)-108*a(n-2)+8^n` -/
def P17391881791514292453.Spec : Prop :=
  ∀ n, P17391881791514292453.a n = A020978 n

/-- Found by the tactic `generating_function`. -/
theorem P17391881791514292453.correct : P17391881791514292453.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020978, Nat.add_sub_cancel, A020978.P17391881791514292453.a, A020978.P7583788856405194188.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020978

/-! ## A020978.P7583788856405194188

`ogf(1/(1-29x+276x^2-864x^3))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020978

/-- `ogf(1/(1-29x+276x^2-864x^3))` -/
def P7583788856405194188.Spec : Prop :=
  ∀ n, P7583788856405194188.a n = A020978 n

theorem P7583788856405194188.correct : P7583788856405194188.Spec := by
  intro n
  simp only [A020978]

end A020978

/-! ## A020978.P11631629437250644497

`(12^(n+2)-4*9^(n+2)+3*8^(n+2))/12`
-/

namespace A020978.P11631629437250644497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 2) : ℤ) - (4 * 9 ^ (n + 2) : ℤ) + (3 * 8 ^ (n + 2) : ℤ) : ℚ) / 12

end

end A020978.P11631629437250644497

namespace A020978

/-- `(12^(n+2)-4*9^(n+2)+3*8^(n+2))/12` -/
def P11631629437250644497.Spec : Prop :=
  ∀ n, P11631629437250644497.a n = (A020978 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11631629437250644497.correct : P11631629437250644497.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020978, Nat.add_sub_cancel, A020978.P11631629437250644497.a, A020978.P7583788856405194188.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020978

/-! ## A020978.P14695184720587479669

`A016185(n+1)+12*a(n-1)` with `a(0)=1`
-/

namespace A020978.P14695184720587479669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016185 (n + 1) + 12 * a (n - 1)

end

end A020978.P14695184720587479669

namespace A020978

/-- `A016185(n+1)+12*a(n-1)` -/
def P14695184720587479669.Spec : Prop :=
  ∀ n, P14695184720587479669.a n = A020978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14695184720587479669.correct : P14695184720587479669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020978] [A020978.P14695184720587479669.a, A020978.P7583788856405194188.a] [A016185, A016185.P15454333231645791196.a]

end A020978

/-! ## A020978.P2643437856843087771

`Δ[A016263(n)-A016260(n)]`
-/

namespace A020978.P2643437856843087771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016263 n - A016260 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020978.P2643437856843087771

namespace A020978

/-- `Δ[A016263(n)-A016260(n)]` -/
def P2643437856843087771.Spec : Prop :=
  ∀ n, P2643437856843087771.a n = A020978 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2643437856843087771.correct : P2643437856843087771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020978, Nat.add_sub_cancel, A020978.P2643437856843087771.f1, A020978.P2643437856843087771.a, A020978.P7583788856405194188.a, A016260, A016260.P5805040481887721675.a, A016263, A016263.P7684716094559499683.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 276, -864] [1, -21, 116, -96] [1, -50, 1001, -10120, 52944, -126720, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -22, 129, -108] [1, -28, 256, -768] [1, -50, 1001, -10120, 52944, -126720, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 116, -96] [1, -29, 276, -864] [1, -50, 1001, -10120, 52944, -126720, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 129, -108] [1, -28, 256, -768] [1, -50, 1001, -10120, 52944, -126720, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 116, -96] [1, -29, 276, -864] [1, -50, 1001, -10120, 52944, -126720, 82944] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020978

/-! ## A020978.P8483329922151586750

`2*A019722(n)-A019664(n)`
-/

namespace A020978.P8483329922151586750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019722 n - A019664 n

end

end A020978.P8483329922151586750

namespace A020978

/-- `2*A019722(n)-A019664(n)` -/
def P8483329922151586750.Spec : Prop :=
  ∀ n, P8483329922151586750.a n = A020978 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8483329922151586750.correct : P8483329922151586750.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020978, Nat.add_sub_cancel, A020978.P8483329922151586750.a, A020978.P7583788856405194188.a, A019664, A019664.P7145517900530001286.a, A019722, A019722.P15273333111438988521.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 276, -864] [1, -21, 140, -288] [1, -50, 1025, -11008, 65136, -200448, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 192, -432] [1, -25, 208, -576] [1, -50, 1025, -11008, 65136, -200448, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 140, -288] [1, -29, 276, -864] [1, -50, 1025, -11008, 65136, -200448, 248832] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020978

/-! ## A020978.P4059282138243565810

`2*A020594(n)-A020579(n)`
-/

namespace A020978.P4059282138243565810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020594 n - A020579 n

end

end A020978.P4059282138243565810

namespace A020978

/-- `2*A020594(n)-A020579(n)` -/
def P4059282138243565810.Spec : Prop :=
  ∀ n, P4059282138243565810.a n = A020978 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4059282138243565810.correct : P4059282138243565810.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020978, Nat.add_sub_cancel, A020978.P4059282138243565810.a, A020978.P7583788856405194188.a, A020579, A020579.P4202147418402487725.a, A020594, A020594.P12427430759810463463.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 276, -864] [1, -23, 174, -432] [1, -52, 1117, -12690, 80424, -269568, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -26, 216, -576] [1, -26, 225, -648] [1, -52, 1117, -12690, 80424, -269568, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 174, -432] [1, -29, 276, -864] [1, -52, 1117, -12690, 80424, -269568, 373248] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020978

/-! ## A020978.P16294156460014879795

`2*A020980(n)-A020983(n)`
-/

namespace A020978.P16294156460014879795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020980 n - A020983 n

end

end A020978.P16294156460014879795

namespace A020978

/-- `2*A020980(n)-A020983(n)` -/
def P16294156460014879795.Spec : Prop :=
  ∀ n, P16294156460014879795.a n = A020978 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16294156460014879795.correct : P16294156460014879795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020978] [A020978.P16294156460014879795.a, A020978.P7583788856405194188.a] [A020980, A020980.P9511233741445216713.a, A020983, A020983.P1877655808977654242.a]

end A020978

/-!
# A020979: Expansion of 1/((1-8*x)*(1-10*x)*(1-11*x)).

The programs for A020979, the canonical program `A020979.P9921577355019025596` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020979 has offset 0).

The definition of A020979 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-29x+278x^2-880x^3))` (program `A020979.P9921577355019025596`, by `A020979.P9921577355019025596.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020979.P5564430262261042235

`21*a(n-1)-110*a(n-2)+8^n` with `a(0)=1, a(1)=29`
-/

namespace A020979.P5564430262261042235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 29] fun n a =>
  21 * a (n - 1) - 110 * a (n - 2) + (8 ^ n : ℤ)

end

end A020979.P5564430262261042235

namespace A020979

/-- `21*a(n-1)-110*a(n-2)+8^n` -/
def P5564430262261042235.Spec : Prop :=
  ∀ n, P5564430262261042235.a n = A020979 n

/-- Found by the tactic `generating_function`. -/
theorem P5564430262261042235.correct : P5564430262261042235.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020979, Nat.add_sub_cancel, A020979.P5564430262261042235.a, A020979.P9921577355019025596.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020979

/-! ## A020979.P9921577355019025596

`ogf(1/(1-29x+278x^2-880x^3))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020979

/-- `ogf(1/(1-29x+278x^2-880x^3))` -/
def P9921577355019025596.Spec : Prop :=
  ∀ n, P9921577355019025596.a n = A020979 n

theorem P9921577355019025596.correct : P9921577355019025596.Spec := by
  intro n
  simp only [A020979]

end A020979

/-! ## A020979.P7267691350736385352

`(2*11^(n+2)-3*10^(n+2)+8^(n+2))/6`
-/

namespace A020979.P7267691350736385352
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 11 ^ (n + 2) : ℤ) - (3 * 10 ^ (n + 2) : ℤ) + (8 ^ (n + 2) : ℤ) : ℚ) / 6

end

end A020979.P7267691350736385352

namespace A020979

/-- `(2*11^(n+2)-3*10^(n+2)+8^(n+2))/6` -/
def P7267691350736385352.Spec : Prop :=
  ∀ n, P7267691350736385352.a n = (A020979 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7267691350736385352.correct : P7267691350736385352.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020979, Nat.add_sub_cancel, A020979.P7267691350736385352.a, A020979.P9921577355019025596.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020979

/-! ## A020979.P3053309358986578607

`Δ[A016259(n)-A016257(n)]`
-/

namespace A020979.P3053309358986578607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016259 n - A016257 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020979.P3053309358986578607

namespace A020979

/-- `Δ[A016259(n)-A016257(n)]` -/
def P3053309358986578607.Spec : Prop :=
  ∀ n, P3053309358986578607.a n = A020979 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3053309358986578607.correct : P3053309358986578607.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020979, Nat.add_sub_cancel, A020979.P3053309358986578607.f1, A020979.P3053309358986578607.a, A020979.P9921577355019025596.a, A016257, A016257.P13827617299319028666.a, A016259, A016259.P4145220330907529218.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 278, -880] [1, -19, 98, -80] [1, -48, 927, -9084, 46284, -108480, 70400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 107, -88] [1, -28, 260, -800] [1, -48, 927, -9084, 46284, -108480, 70400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 98, -80] [1, -29, 278, -880] [1, -48, 927, -9084, 46284, -108480, 70400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 107, -88] [1, -28, 260, -800] [1, -48, 927, -9084, 46284, -108480, 70400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 98, -80] [1, -29, 278, -880] [1, -48, 927, -9084, 46284, -108480, 70400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020979

/-! ## A020979.P5272545563643352279

`2*A020977(n)-A020976(n)`
-/

namespace A020979.P5272545563643352279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020977 n - A020976 n

end

end A020979.P5272545563643352279

namespace A020979

/-- `2*A020977(n)-A020976(n)` -/
def P5272545563643352279.Spec : Prop :=
  ∀ n, P5272545563643352279.a n = A020979 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5272545563643352279.correct : P5272545563643352279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020979, Nat.add_sub_cancel, A020979.P5272545563643352279.a, A020979.P9921577355019025596.a, A020976, A020976.P7934533177074195732.a, A020977, A020977.P8877902374104096923.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 278, -880] [1, -27, 242, -720] [1, -56, 1303, -16124, 111916, -413120, 633600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 259, -792] [1, -28, 260, -800] [1, -56, 1303, -16124, 111916, -413120, 633600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 242, -720] [1, -29, 278, -880] [1, -56, 1303, -16124, 111916, -413120, 633600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020979

/-! ## A020979.P13997314778520173488

`A020976(n)+A020982(n)-A020977(n)`
-/

namespace A020979.P13997314778520173488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020976 n + (A020982 n - A020977 n)

end

end A020979.P13997314778520173488

namespace A020979

/-- `A020976(n)+A020982(n)-A020977(n)` -/
def P13997314778520173488.Spec : Prop :=
  ∀ n, P13997314778520173488.a n = A020979 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13997314778520173488.correct : P13997314778520173488.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020979, Nat.add_sub_cancel, A020979.P13997314778520173488.a, A020979.P9921577355019025596.a, A020976, A020976.P7934533177074195732.a, A020977, A020977.P8877902374104096923.a, A020982, A020982.P14037398491337518063.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -29, 278, -880] [1, -27, 242, -720] [1, -56, 1303, -16124, 111916, -413120, 633600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -30, 299, -990] [1, -26, 224, -640] [1, -56, 1303, -16124, 111916, -413120, 633600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -28, 259, -792] [1, -28, 260, -800] [1, -56, 1303, -16124, 111916, -413120, 633600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 242, -720] [1, -29, 278, -880] [1, -56, 1303, -16124, 111916, -413120, 633600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020979

/-! ## A020979.P1294913012345383467

`2*A020980(n)-A020981(n)`
-/

namespace A020979.P1294913012345383467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020980 n - A020981 n

end

end A020979.P1294913012345383467

namespace A020979

/-- `2*A020980(n)-A020981(n)` -/
def P1294913012345383467.Spec : Prop :=
  ∀ n, P1294913012345383467.a n = A020979 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1294913012345383467.correct : P1294913012345383467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020979] [A020979.P1294913012345383467.a, A020979.P9921577355019025596.a] [A020980, A020980.P9511233741445216713.a, A020981, A020981.P481391324345930960.a]

end A020979

/-! ## A020979.P16874280397670283542

`A020978(n)+A020983(n)-A020981(n)`
-/

namespace A020979.P16874280397670283542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020978 n + (A020983 n - A020981 n)

end

end A020979.P16874280397670283542

namespace A020979

/-- `A020978(n)+A020983(n)-A020981(n)` -/
def P16874280397670283542.Spec : Prop :=
  ∀ n, P16874280397670283542.a n = A020979 n

end A020979

/-!
# A020980: Expansion of 1/((1-8*x)*(1-10*x)*(1-12*x)).

The programs for A020980, the canonical program `A020980.P9511233741445216713` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020980 has offset 0).

The definition of A020980 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-30x+296x^2-960x^3))` (program `A020980.P9511233741445216713`, by `A020980.P9511233741445216713.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020980.P11367559677175431910

`22*a(n-1)-120*a(n-2)+8^n` with `a(0)=1, a(1)=30`
-/

namespace A020980.P11367559677175431910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 30] fun n a =>
  22 * a (n - 1) - 120 * a (n - 2) + (8 ^ n : ℤ)

end

end A020980.P11367559677175431910

namespace A020980

/-- `22*a(n-1)-120*a(n-2)+8^n` -/
def P11367559677175431910.Spec : Prop :=
  ∀ n, P11367559677175431910.a n = A020980 n

/-- Found by the tactic `generating_function`. -/
theorem P11367559677175431910.correct : P11367559677175431910.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020980, Nat.add_sub_cancel, A020980.P11367559677175431910.a, A020980.P9511233741445216713.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020980

/-! ## A020980.P9511233741445216713

`ogf(1/(1-30x+296x^2-960x^3))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020980

/-- `ogf(1/(1-30x+296x^2-960x^3))` -/
def P9511233741445216713.Spec : Prop :=
  ∀ n, P9511233741445216713.a n = A020980 n

theorem P9511233741445216713.correct : P9511233741445216713.Spec := by
  intro n
  simp only [A020980]

end A020980

/-! ## A020980.P6052785063829149942

`(12^(n+2)-2*10^(n+2)+8^(n+2))/8`
-/

namespace A020980.P6052785063829149942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 2) : ℤ) - (2 * 10 ^ (n + 2) : ℤ) + (8 ^ (n + 2) : ℤ) : ℚ) / 8

end

end A020980.P6052785063829149942

namespace A020980

/-- `(12^(n+2)-2*10^(n+2)+8^(n+2))/8` -/
def P6052785063829149942.Spec : Prop :=
  ∀ n, P6052785063829149942.a n = (A020980 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6052785063829149942.correct : P6052785063829149942.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020980, Nat.add_sub_cancel, A020980.P6052785063829149942.a, A020980.P9511233741445216713.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A020980

/-! ## A020980.P13718778837108094257

`2^n*A016103(n)`
-/

namespace A020980.P13718778837108094257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016103 n

end

end A020980.P13718778837108094257

namespace A020980

/-- `2^n*A016103(n)` -/
def P13718778837108094257.Spec : Prop :=
  ∀ n, P13718778837108094257.a n = A020980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13718778837108094257.correct : P13718778837108094257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020980] [A020980.P13718778837108094257.a, A020980.P9511233741445216713.a] [A016103, A016103.P5976294777569307564.a]

end A020980

/-! ## A020980.P14805923241678686377

`A245020(n+2)/2*2^n`
-/

namespace A020980.P14805923241678686377
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245020 (n + 2) : ℚ) / 2 * (2 ^ n : ℚ)

end

end A020980.P14805923241678686377

namespace A020980

/-- `A245020(n+2)/2*2^n` -/
def P14805923241678686377.Spec : Prop :=
  ∀ n, P14805923241678686377.a n = (A020980 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14805923241678686377.correct : P14805923241678686377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020980] [A020980.P14805923241678686377.a, A020980.P9511233741445216713.a] [A245020, A245020.P14869026212502226553.a]

end A020980

/-! ## A020980.P7463726132040712069

`A016186(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A020980.P7463726132040712069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016186 n + 12 * a (n - 1)

end

end A020980.P7463726132040712069

namespace A020980

/-- `A016186(n)+12*a(n-1)` -/
def P7463726132040712069.Spec : Prop :=
  ∀ n, P7463726132040712069.a n = A020980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7463726132040712069.correct : P7463726132040712069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020980] [A020980.P7463726132040712069.a, A020980.P9511233741445216713.a] [A016186, A016186.P10502437946572276164.a]

end A020980

/-! ## A020980.P13065168369742229298

`A016103(n)*A016116(2*n)`
-/

namespace A020980.P13065168369742229298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016103 n * A016116 (2 * n)

end

end A020980.P13065168369742229298

namespace A020980

/-- `A016103(n)*A016116(2*n)` -/
def P13065168369742229298.Spec : Prop :=
  ∀ n, P13065168369742229298.a n = A020980 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13065168369742229298.correct : P13065168369742229298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020980] [A020980.P13065168369742229298.a, A020980.P9511233741445216713.a] [A016103, A016103.P5976294777569307564.a, A016116, A016116.P661627231399665482.a]

end A020980

/-!
# A020981: Expansion of 1/((1-8*x)*(1-11*x)*(1-12*x)).

The programs for A020981, the canonical program `A020981.P481391324345930960` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020981 has offset 0).

The definition of A020981 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020981.P8843607520513158784

`16*8^n/3-121*11^n/3+36*12^n`
-/

namespace A020981.P8843607520513158784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (16 * 8 ^ n : ℚ) / 3 - (121 * 11 ^ n : ℚ) / 3 + (36 * 12 ^ n : ℚ)

end

end A020981.P8843607520513158784

namespace A020981

/-- `16*8^n/3-121*11^n/3+36*12^n` -/
def P8843607520513158784.Spec : Prop :=
  ∀ n, P8843607520513158784.a n = (A020981 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8843607520513158784.correct : P8843607520513158784.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A020981, Nat.add_sub_cancel, A020981.P8843607520513158784.a, A020981.P481391324345930960.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A020981, Nat.add_sub_cancel, A020981.P8843607520513158784.a, A020981.P481391324345930960.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020981

/-! ## A020981.P481391324345930960

`23*a(n-1)-132*a(n-2)+8^n` with `a(0)=1, a(1)=31`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020981

/-- `23*a(n-1)-132*a(n-2)+8^n` -/
def P481391324345930960.Spec : Prop :=
  ∀ n, P481391324345930960.a n = A020981 n

theorem P481391324345930960.correct : P481391324345930960.Spec := by
  intro n
  simp only [A020981]

end A020981

/-! ## A020981.P3138638871544094390

`Δ[A016260(n)-A016259(n)]`
-/

namespace A020981.P3138638871544094390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016260 n - A016259 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020981.P3138638871544094390

namespace A020981

/-- `Δ[A016260(n)-A016259(n)]` -/
def P3138638871544094390.Spec : Prop :=
  ∀ n, P3138638871544094390.a n = A020981 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3138638871544094390.correct : P3138638871544094390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020981] [A020981.P3138638871544094390.f1, A020981.P3138638871544094390.a, A020981.P481391324345930960.a] [A016259, A016259.P4145220330907529218.a, A016260, A016260.P5805040481887721675.a]

end A020981

/-! ## A020981.P331695280821501292

`(A028160(n)+A019752(n))/2`
-/

namespace A020981.P331695280821501292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028160 n + A019752 n : ℚ) / 2

end

end A020981.P331695280821501292

namespace A020981

/-- `(A028160(n)+A019752(n))/2` -/
def P331695280821501292.Spec : Prop :=
  ∀ n, P331695280821501292.a n = (A020981 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P331695280821501292.correct : P331695280821501292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020981] [A020981.P331695280821501292.a, A020981.P481391324345930960.a] [A019752, A019752.P3421644334659185664.a, A028160, A028160.P5454538292376429812.a]

end A020981

/-!
# A020982: Expansion of 1/((1-9*x)*(1-10*x)*(1-11*x)).

The programs for A020982, the canonical program `A020982.P14037398491337518063` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020982 has offset 0).

The definition of A020982 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-30x+299x^2-990x^3))` (program `A020982.P14037398491337518063`, by `A020982.P14037398491337518063.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020982.P8931510276343075646

`21*a(n-1)-110*a(n-2)+9^n` with `a(0)=1, a(1)=30`
-/

namespace A020982.P8931510276343075646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 30] fun n a =>
  21 * a (n - 1) - 110 * a (n - 2) + (9 ^ n : ℤ)

end

end A020982.P8931510276343075646

namespace A020982

/-- `21*a(n-1)-110*a(n-2)+9^n` -/
def P8931510276343075646.Spec : Prop :=
  ∀ n, P8931510276343075646.a n = A020982 n

/-- Found by the tactic `generating_function`. -/
theorem P8931510276343075646.correct : P8931510276343075646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020982, Nat.add_sub_cancel, A020982.P8931510276343075646.a, A020982.P14037398491337518063.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020982

/-! ## A020982.P12078444686535154287

`11^(n+2)/2+9^(n+2)/2-10^(n+2)`
-/

namespace A020982.P12078444686535154287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 ^ (n + 2) : ℚ) / 2 + (9 ^ (n + 2) : ℚ) / 2 - (10 ^ (n + 2) : ℚ)

end

end A020982.P12078444686535154287

namespace A020982

/-- `11^(n+2)/2+9^(n+2)/2-10^(n+2)` -/
def P12078444686535154287.Spec : Prop :=
  ∀ n, P12078444686535154287.a n = (A020982 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12078444686535154287.correct : P12078444686535154287.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020982, Nat.add_sub_cancel, A020982.P12078444686535154287.a, A020982.P14037398491337518063.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A020982

/-! ## A020982.P14037398491337518063

`ogf(1/(1-30x+299x^2-990x^3))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020982

/-- `ogf(1/(1-30x+299x^2-990x^3))` -/
def P14037398491337518063.Spec : Prop :=
  ∀ n, P14037398491337518063.a n = A020982 n

theorem P14037398491337518063.correct : P14037398491337518063.Spec := by
  intro n
  simp only [A020982]

end A020982

/-! ## A020982.P12099414321456318435

`Δ[A016262(n)-A016261(n)]`
-/

namespace A020982.P12099414321456318435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016262 n - A016261 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020982.P12099414321456318435

namespace A020982

/-- `Δ[A016262(n)-A016261(n)]` -/
def P12099414321456318435.Spec : Prop :=
  ∀ n, P12099414321456318435.a n = A020982 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12099414321456318435.correct : P12099414321456318435.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020982, Nat.add_sub_cancel, A020982.P12099414321456318435.f1, A020982.P12099414321456318435.a, A020982.P14037398491337518063.a, A016261, A016261.P10488301871074350976.a, A016262, A016262.P3737077292175158069.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -30, 299, -990] [1, -20, 109, -90] [1, -50, 1008, -10330, 55091, -134820, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 119, -99] [1, -29, 280, -900] [1, -50, 1008, -10330, 55091, -134820, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -20, 109, -90] [1, -30, 299, -990] [1, -50, 1008, -10330, 55091, -134820, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 119, -99] [1, -29, 280, -900] [1, -50, 1008, -10330, 55091, -134820, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 109, -90] [1, -30, 299, -990] [1, -50, 1008, -10330, 55091, -134820, 89100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020982

/-! ## A020982.P16639862941677714681

`Δ[A016265(n)-A016262(n)]`
-/

namespace A020982.P16639862941677714681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016265 n - A016262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020982.P16639862941677714681

namespace A020982

/-- `Δ[A016265(n)-A016262(n)]` -/
def P16639862941677714681.Spec : Prop :=
  ∀ n, P16639862941677714681.a n = A020982 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16639862941677714681.correct : P16639862941677714681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020982, Nat.add_sub_cancel, A020982.P16639862941677714681.f1, A020982.P16639862941677714681.a, A020982.P14037398491337518063.a, A016262, A016262.P3737077292175158069.a, A016265, A016265.P11619284277882755989.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -30, 299, -990] [1, -21, 119, -99] [1, -51, 1048, -10938, 59341, -147411, 98010] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -22, 131, -110] [1, -29, 279, -891] [1, -51, 1048, -10938, 59341, -147411, 98010] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 119, -99] [1, -30, 299, -990] [1, -51, 1048, -10938, 59341, -147411, 98010] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 131, -110] [1, -29, 279, -891] [1, -51, 1048, -10938, 59341, -147411, 98010] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 119, -99] [1, -30, 299, -990] [1, -51, 1048, -10938, 59341, -147411, 98010] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A020982

/-!
# A020983: Expansion of 1/((1-9*x)*(1-10*x)*(1-12*x)).

The programs for A020983, the canonical program `A020983.P1877655808977654242` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020983 has offset 0).

The definition of A020983 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020983.P1877655808977654242

`22*a(n-1)-120*a(n-2)+9^n` with `a(0)=1, a(1)=31`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020983

/-- `22*a(n-1)-120*a(n-2)+9^n` -/
def P1877655808977654242.Spec : Prop :=
  ∀ n, P1877655808977654242.a n = A020983 n

theorem P1877655808977654242.correct : P1877655808977654242.Spec := by
  intro n
  simp only [A020983]

end A020983

/-! ## A020983.P12965846872380037493

`A016196(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A020983.P12965846872380037493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016196 n + 9 * a (n - 1)

end

end A020983.P12965846872380037493

namespace A020983

/-- `A016196(n)+9*a(n-1)` -/
def P12965846872380037493.Spec : Prop :=
  ∀ n, P12965846872380037493.a n = A020983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12965846872380037493.correct : P12965846872380037493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020983] [A020983.P12965846872380037493.a, A020983.P1877655808977654242.a] [A016196, A016196.P17568209083229454691.a]

end A020983

/-! ## A020983.P10452350712105615428

`A016191(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A020983.P10452350712105615428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016191 n + 10 * a (n - 1)

end

end A020983.P10452350712105615428

namespace A020983

/-- `A016191(n)+10*a(n-1)` -/
def P10452350712105615428.Spec : Prop :=
  ∀ n, P10452350712105615428.a n = A020983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10452350712105615428.correct : P10452350712105615428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020983] [A020983.P10452350712105615428.a, A020983.P1877655808977654242.a] [A016191, A016191.P257375239609437461.a]

end A020983

/-! ## A020983.P13594895018998942692

`A016189(n+1)+12*a(n-1)` with `a(0)=1`
-/

namespace A020983.P13594895018998942692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016189 (n + 1) + 12 * a (n - 1)

end

end A020983.P13594895018998942692

namespace A020983

/-- `A016189(n+1)+12*a(n-1)` -/
def P13594895018998942692.Spec : Prop :=
  ∀ n, P13594895018998942692.a n = A020983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13594895018998942692.correct : P13594895018998942692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020983] [A020983.P13594895018998942692.a, A020983.P1877655808977654242.a] [A016189, A016189.P6022811113108631722.a]

end A020983

/-! ## A020983.P401749281738180744

`2*A020978(n)-A020976(n)`
-/

namespace A020983.P401749281738180744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020978 n - A020976 n

end

end A020983.P401749281738180744

namespace A020983

/-- `2*A020978(n)-A020976(n)` -/
def P401749281738180744.Spec : Prop :=
  ∀ n, P401749281738180744.a n = A020983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P401749281738180744.correct : P401749281738180744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020983] [A020983.P401749281738180744.a, A020983.P1877655808977654242.a] [A020976, A020976.P7934533177074195732.a, A020978, A020978.P7583788856405194188.a]

end A020983

/-! ## A020983.P7061010871105822529

`2*A020980(n)-A020978(n)`
-/

namespace A020983.P7061010871105822529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A020980 n - A020978 n

end

end A020983.P7061010871105822529

namespace A020983

/-- `2*A020980(n)-A020978(n)` -/
def P7061010871105822529.Spec : Prop :=
  ∀ n, P7061010871105822529.a n = A020983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7061010871105822529.correct : P7061010871105822529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020983] [A020983.P7061010871105822529.a, A020983.P1877655808977654242.a] [A020978, A020978.P7583788856405194188.a, A020980, A020980.P9511233741445216713.a]

end A020983

/-! ## A020983.P3836183467467956885

`(A020984(n)+A020982(n))/2`
-/

namespace A020983.P3836183467467956885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020984 n + A020982 n : ℚ) / 2

end

end A020983.P3836183467467956885

namespace A020983

/-- `(A020984(n)+A020982(n))/2` -/
def P3836183467467956885.Spec : Prop :=
  ∀ n, P3836183467467956885.a n = (A020983 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3836183467467956885.correct : P3836183467467956885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020983] [A020983.P3836183467467956885.a, A020983.P1877655808977654242.a] [A020982, A020982.P14037398491337518063.a, A020984, A020984.P15929729813084616417.a]

end A020983

/-! ## A020983.P10831008738163386591

`A020979(n)+A020981(n)-A020978(n)`
-/

namespace A020983.P10831008738163386591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020979 n + (A020981 n - A020978 n)

end

end A020983.P10831008738163386591

namespace A020983

/-- `A020979(n)+A020981(n)-A020978(n)` -/
def P10831008738163386591.Spec : Prop :=
  ∀ n, P10831008738163386591.a n = A020983 n

end A020983

/-! ## A020983.P4283773104218521071

`Δ[A016267(n)-A016263(n)]`
-/

namespace A020983.P4283773104218521071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016267 n - A016263 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020983.P4283773104218521071

namespace A020983

/-- `Δ[A016267(n)-A016263(n)]` -/
def P4283773104218521071.Spec : Prop :=
  ∀ n, P4283773104218521071.a n = A020983 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4283773104218521071.correct : P4283773104218521071.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020983] [A020983.P4283773104218521071.f1, A020983.P4283773104218521071.a, A020983.P1877655808977654242.a] [A016263, A016263.P7684716094559499683.a, A016267, A016267.P17363633919416725824.a]

end A020983

/-!
# A020984: Expansion of 1/((1-9*x)*(1-11*x)*(1-12*x)).

The programs for A020984, the canonical program `A020984.P15929729813084616417` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020984 has offset 0).

The definition of A020984 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020984.P12662628521158913731

`4*12^(n+1)-11^(n+2)/2+3*9^(n+1)/2`
-/

namespace A020984.P12662628521158913731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 12 ^ (n + 1) : ℚ) - (11 ^ (n + 2) : ℚ) / 2 + (3 * 9 ^ (n + 1) : ℚ) / 2

end

end A020984.P12662628521158913731

namespace A020984

/-- `4*12^(n+1)-11^(n+2)/2+3*9^(n+1)/2` -/
def P12662628521158913731.Spec : Prop :=
  ∀ n, P12662628521158913731.a n = (A020984 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12662628521158913731.correct : P12662628521158913731.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A020984, Nat.add_sub_cancel, A020984.P12662628521158913731.a, A020984.P15929729813084616417.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A020984, Nat.add_sub_cancel, A020984.P12662628521158913731.a, A020984.P15929729813084616417.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020984

/-! ## A020984.P15929729813084616417

`23*a(n-1)-132*a(n-2)+9^n` with `a(0)=1, a(1)=32`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020984

/-- `23*a(n-1)-132*a(n-2)+9^n` -/
def P15929729813084616417.Spec : Prop :=
  ∀ n, P15929729813084616417.a n = A020984 n

theorem P15929729813084616417.correct : P15929729813084616417.Spec := by
  intro n
  simp only [A020984]

end A020984

/-! ## A020984.P12937578266234037970

`Δ[A016263(n)-A016262(n)]`
-/

namespace A020984.P12937578266234037970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016263 n - A016262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020984.P12937578266234037970

namespace A020984

/-- `Δ[A016263(n)-A016262(n)]` -/
def P12937578266234037970.Spec : Prop :=
  ∀ n, P12937578266234037970.a n = A020984 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12937578266234037970.correct : P12937578266234037970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020984] [A020984.P12937578266234037970.f1, A020984.P12937578266234037970.a, A020984.P15929729813084616417.a] [A016262, A016262.P3737077292175158069.a, A016263, A016263.P7684716094559499683.a]

end A020984

/-!
# A020985: The Rudin-Shapiro or Golay-Rudin-Shapiro sequence (coefficients of the Shapiro polynomials).

The programs for A020985, the canonical program `A020985.P937884151096334327` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020985 has offset 0).

The definition of A020985 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A020985.P937884151096334327

`(-1)^A014081(n)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A020985

/-- `(-1)^A014081(n)` -/
def P937884151096334327.Spec : Prop :=
  ∀ n, P937884151096334327.a n = (A020985 n : ℚ)

end A020985

/-! ## A020985.P9256254008584435717

`1-2*A020987(n)`
-/

namespace A020985.P9256254008584435717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 2 * A020987 n

end

end A020985.P9256254008584435717

namespace A020985

/-- `1-2*A020987(n)` -/
def P9256254008584435717.Spec : Prop :=
  ∀ n, P9256254008584435717.a n = A020985 n

end A020985

/-! ## A020985.P17099815491548477279

`(-1)^A233905(n)`
-/

namespace A020985.P17099815491548477279
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A233905 n : ℤ)

end

end A020985.P17099815491548477279

namespace A020985

/-- `(-1)^A233905(n)` -/
def P17099815491548477279.Spec : Prop :=
  ∀ n, P17099815491548477279.a n = (A020985 n : ℚ)

end A020985

/-! ## A020985.P8650256423806754242

`or(1, -A020987(n))`
-/

namespace A020985.P8650256423806754242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-A020987 n)

end

end A020985.P8650256423806754242

namespace A020985

/-- `or(1, -A020987(n))` -/
def P8650256423806754242.Spec : Prop :=
  ∀ n, P8650256423806754242.a n = A020985 n

end A020985

/-! ## A020985.P42983383019116762

`1-2%A105584(n)`
-/

namespace A020985.P42983383019116762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.tmod 2 (A105584 n)

end

end A020985.P42983383019116762

namespace A020985

/-- `1-2%A105584(n)` -/
def P42983383019116762.Spec : Prop :=
  ∀ n, P42983383019116762.a n = A020985 n

end A020985

/-! ## A020985.P14459407939720830699

`1-and(2, A255454(n))`
-/

namespace A020985.P14459407939720830699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A255454 n)

end

end A020985.P14459407939720830699

namespace A020985

/-- `1-and(2, A255454(n))` -/
def P14459407939720830699.Spec : Prop :=
  ∀ n, P14459407939720830699.a n = A020985 n

end A020985

/-! ## A020985.P10178206576252269290

`A106400(and(n, 2*n))`
-/

namespace A020985.P10178206576252269290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (Nat.land n (2 * n))

end

end A020985.P10178206576252269290

namespace A020985

/-- `A106400(and(n, 2*n))` -/
def P10178206576252269290.Spec : Prop :=
  ∀ n, P10178206576252269290.a n = A020985 n

end A020985

/-! ## A020985.P2757067256815436274

`A186032(and(n, 2*n))`
-/

namespace A020985.P2757067256815436274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186032 (Nat.land n (2 * n))

end

end A020985.P2757067256815436274

namespace A020985

/-- `A186032(and(n, 2*n))` -/
def P2757067256815436274.Spec : Prop :=
  ∀ n, P2757067256815436274.a n = A020985 n

end A020985

/-! ## A020985.P12365427570570077965

`(-1)^A340503(n+1)`
-/

namespace A020985.P12365427570570077965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A340503 (n + 1) : ℤ)

end

end A020985.P12365427570570077965

namespace A020985

/-- `(-1)^A340503(n+1)` -/
def P12365427570570077965.Spec : Prop :=
  ∀ n, P12365427570570077965.a n = (A020985 n : ℚ)

end A020985

/-! ## A020985.P4650329464324675123

`or(1, 1-A100260(n+1))`
-/

namespace A020985.P4650329464324675123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (1 - A100260 (n + 1))

end

end A020985.P4650329464324675123

namespace A020985

/-- `or(1, 1-A100260(n+1))` -/
def P4650329464324675123.Spec : Prop :=
  ∀ n, P4650329464324675123.a n = A020985 n

end A020985

/-! ## A020985.P17540044735454201362

`1-2*char[A022155(n+1)]`
-/

namespace A020985.P17540044735454201362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022155 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((2 * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ)

end

end A020985.P17540044735454201362

namespace A020985

/-- `1-2*char[A022155(n+1)]` -/
def P17540044735454201362.Spec : Prop :=
  ∀ n, P17540044735454201362.a n = A020985 n

end A020985

/-! ## A020985.P7536599488828171589

`A033999(A014081(n))`
-/

namespace A020985.P7536599488828171589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A014081 n).toNat

end

end A020985.P7536599488828171589

namespace A020985

/-- `A033999(A014081(n))` -/
def P7536599488828171589.Spec : Prop :=
  ∀ n, P7536599488828171589.a n = A020985 n

end A020985

/-! ## A020985.P8732726163686651718

`A004718(A245195(n))`
-/

namespace A020985.P8732726163686651718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (A245195 n).toNat

end

end A020985.P8732726163686651718

namespace A020985

/-- `A004718(A245195(n))` -/
def P8732726163686651718.Spec : Prop :=
  ∀ n, P8732726163686651718.a n = A020985 n

end A020985

/-! ## A020985.P8281760466694752455

`A326802(A014081(n)²)`
-/

namespace A020985.P8281760466694752455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326802 (A014081 n ^ 2).toNat

end

end A020985.P8281760466694752455

namespace A020985

/-- `A326802(A014081(n)²)` -/
def P8281760466694752455.Spec : Prop :=
  ∀ n, P8281760466694752455.a n = A020985 n

end A020985

/-! ## A020985.P9237161042394965892

`A062157(A014081(n)+1)`
-/

namespace A020985.P9237161042394965892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A014081 n + 1).toNat

end

end A020985.P9237161042394965892

namespace A020985

/-- `A062157(A014081(n)+1)` -/
def P9237161042394965892.Spec : Prop :=
  ∀ n, P9237161042394965892.a n = A020985 n

end A020985

/-! ## A020985.P14286403684138892577

`A029883(A213370(n)+1)`
-/

namespace A020985.P14286403684138892577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029883 (A213370 n + 1).toNat

end

end A020985.P14286403684138892577

namespace A020985

/-- `A029883(A213370(n)+1)` -/
def P14286403684138892577.Spec : Prop :=
  ∀ n, P14286403684138892577.a n = A020985 n

end A020985

/-! ## A020985.P5840887353705185444

`2-A268676(A318921(n))`
-/

namespace A020985.P5840887353705185444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A268676 (A318921 n).toNat

end

end A020985.P5840887353705185444

namespace A020985

/-- `2-A268676(A318921(n))` -/
def P5840887353705185444.Spec : Prop :=
  ∀ n, P5840887353705185444.a n = A020985 n

end A020985

/-! ## A020985.P16456753501124918911

`A162511(2*A245195(n))`
-/

namespace A020985.P16456753501124918911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162511 (2 * A245195 n).toNat

end

end A020985.P16456753501124918911

namespace A020985

/-- `A162511(2*A245195(n))` -/
def P16456753501124918911.Spec : Prop :=
  ∀ n, P16456753501124918911.a n = A020985 n

end A020985

/-! ## A020985.P9585863200102468901

`A010693(n)-A105584(n)`
-/

namespace A020985.P9585863200102468901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010693 n - A105584 n

end

end A020985.P9585863200102468901

namespace A020985

/-- `A010693(n)-A105584(n)` -/
def P9585863200102468901.Spec : Prop :=
  ∀ n, P9585863200102468901.a n = A020985 n

end A020985

/-! ## A020985.P7470686091552385420

`A009531(A247282(n))`
-/

namespace A020985.P7470686091552385420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (A247282 n).toNat

end

end A020985.P7470686091552385420

namespace A020985

/-- `A009531(A247282(n))` -/
def P7470686091552385420.Spec : Prop :=
  ∀ n, P7470686091552385420.a n = A020985 n

end A020985

/-!
# A020986: a(n) = n-th partial sum of Golay-Rudin-Shapiro sequence A020985.

The programs for A020986, the canonical program `A020986.P18384666563088217064` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020986 has offset 0).

The definition of A020986 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020986.P18384666563088217064

`∑[A020985(n)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A020986

/-- `∑[A020985(n)]` -/
def P18384666563088217064.Spec : Prop :=
  ∀ n, P18384666563088217064.a n = A020986 n

theorem P18384666563088217064.correct : P18384666563088217064.Spec := by
  intro n
  simp only [A020986]

end A020986

/-! ## A020986.P457243267435167144

`∑[(-1)^A014081(n)]`
-/

namespace A020986.P457243267435167144
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A014081 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P457243267435167144

namespace A020986

/-- `∑[(-1)^A014081(n)]` -/
def P457243267435167144.Spec : Prop :=
  ∀ n, P457243267435167144.a n = (A020986 n : ℚ)

end A020986

/-! ## A020986.P6347986434228094757

`∑[(-1)^A233905(n)]`
-/

namespace A020986.P6347986434228094757
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A233905 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P6347986434228094757

namespace A020986

/-- `∑[(-1)^A233905(n)]` -/
def P6347986434228094757.Spec : Prop :=
  ∀ n, P6347986434228094757.a n = (A020986 n : ℚ)

end A020986

/-! ## A020986.P6615483896933606795

`∑[or(1, -A020987(n))]`
-/

namespace A020986.P6615483896933606795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-A020987 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P6615483896933606795

namespace A020986

/-- `∑[or(1, -A020987(n))]` -/
def P6615483896933606795.Spec : Prop :=
  ∀ n, P6615483896933606795.a n = A020986 n

end A020986

/-! ## A020986.P984360222789497469

`∑[A106400(and(n, 2*n))]`
-/

namespace A020986.P984360222789497469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (Nat.land n (2 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P984360222789497469

namespace A020986

/-- `∑[A106400(and(n, 2*n))]` -/
def P984360222789497469.Spec : Prop :=
  ∀ n, P984360222789497469.a n = A020986 n

end A020986

/-! ## A020986.P8758799900157131751

`∑[A033999(A014081(n))]`
-/

namespace A020986.P8758799900157131751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A014081 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P8758799900157131751

namespace A020986

/-- `∑[A033999(A014081(n))]` -/
def P8758799900157131751.Spec : Prop :=
  ∀ n, P8758799900157131751.a n = A020986 n

end A020986

/-! ## A020986.P400453509982774801

`∑[A106400(A048735(n))]`
-/

namespace A020986.P400453509982774801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A048735 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P400453509982774801

namespace A020986

/-- `∑[A106400(A048735(n))]` -/
def P400453509982774801.Spec : Prop :=
  ∀ n, P400453509982774801.a n = A020986 n

end A020986

/-! ## A020986.P3872831175131661504

`∑[A004718(A245195(n))]`
-/

namespace A020986.P3872831175131661504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (A245195 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P3872831175131661504

namespace A020986

/-- `∑[A004718(A245195(n))]` -/
def P3872831175131661504.Spec : Prop :=
  ∀ n, P3872831175131661504.a n = A020986 n

end A020986

/-! ## A020986.P11983813068837226208

`A068915(n+1)+A068915(n)`
-/

namespace A020986.P11983813068837226208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068915 (n + 1) + A068915 n

end

end A020986.P11983813068837226208

namespace A020986

/-- `A068915(n+1)+A068915(n)` -/
def P11983813068837226208.Spec : Prop :=
  ∀ n, P11983813068837226208.a n = A020986 n

end A020986

/-! ## A020986.P6995665466199261154

`∑[A009531(A247282(n))]`
-/

namespace A020986.P6995665466199261154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (A247282 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P6995665466199261154

namespace A020986

/-- `∑[A009531(A247282(n))]` -/
def P6995665466199261154.Spec : Prop :=
  ∀ n, P6995665466199261154.a n = A020986 n

end A020986

/-! ## A020986.P1639705696662229232

`∑[A106400(A048728(n))]`
-/

namespace A020986.P1639705696662229232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A048728 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P1639705696662229232

namespace A020986

/-- `∑[A106400(A048728(n))]` -/
def P1639705696662229232.Spec : Prop :=
  ∀ n, P1639705696662229232.a n = A020986 n

end A020986

/-! ## A020986.P7167716749414060850

`A068915(Δ[n²])`
-/

namespace A020986.P7167716749414060850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068915 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A020986.P7167716749414060850

namespace A020986

/-- `A068915(Δ[n²])` -/
def P7167716749414060850.Spec : Prop :=
  ∀ n, P7167716749414060850.a n = A020986 n

end A020986

/-! ## A020986.P16993299656234147931

`∑[2-A105584(2*n)]`
-/

namespace A020986.P16993299656234147931
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A105584 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P16993299656234147931

namespace A020986

/-- `∑[2-A105584(2*n)]` -/
def P16993299656234147931.Spec : Prop :=
  ∀ n, P16993299656234147931.a n = A020986 n

end A020986

/-! ## A020986.P6529931442485901756

`∑[1-A340504(2*n+1)]`
-/

namespace A020986.P6529931442485901756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A340504 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P6529931442485901756

namespace A020986

/-- `∑[1-A340504(2*n+1)]` -/
def P6529931442485901756.Spec : Prop :=
  ∀ n, P6529931442485901756.a n = A020986 n

end A020986

/-! ## A020986.P2847430187785162142

`A020990(2*n+1)+A020990(n)`
-/

namespace A020986.P2847430187785162142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020990 (2 * n + 1) + A020990 n

end

end A020986.P2847430187785162142

namespace A020986

/-- `A020990(2*n+1)+A020990(n)` -/
def P2847430187785162142.Spec : Prop :=
  ∀ n, P2847430187785162142.a n = A020986 n

end A020986

/-! ## A020986.P11150937013193433843

`A246017(xor(n, 2*n))`
-/

namespace A020986.P11150937013193433843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246017 (Nat.xor n (2 * n))

end

end A020986.P11150937013193433843

namespace A020986

/-- `A246017(xor(n, 2*n))` -/
def P11150937013193433843.Spec : Prop :=
  ∀ n, P11150937013193433843.a n = A020986 n

end A020986

/-! ## A020986.P12670921225642439710

`∑[A106400(A163617(n))]`
-/

namespace A020986.P12670921225642439710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A163617 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P12670921225642439710

namespace A020986

/-- `∑[A106400(A163617(n))]` -/
def P12670921225642439710.Spec : Prop :=
  ∀ n, P12670921225642439710.a n = A020986 n

end A020986

/-! ## A020986.P2070469541658306843

`∑[A033999(A334577(n))]`
-/

namespace A020986.P2070469541658306843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A334577 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020986.P2070469541658306843

namespace A020986

/-- `∑[A033999(A334577(n))]` -/
def P2070469541658306843.Spec : Prop :=
  ∀ n, P2070469541658306843.a n = A020986 n

end A020986

/-! ## A020986.P6410250440404867117

`A334576(2*n+1)-A334577(n)`
-/

namespace A020986.P6410250440404867117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334576 (2 * n + 1) - A334577 n

end

end A020986.P6410250440404867117

namespace A020986

/-- `A334576(2*n+1)-A334577(n)` -/
def P6410250440404867117.Spec : Prop :=
  ∀ n, P6410250440404867117.a n = A020986 n

end A020986

/-!
# A020987: Zero-one version of Golay-Rudin-Shapiro sequence (or word).

The programs for A020987, the canonical program `A020987.P9597873820712649968` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020987 has offset 0).

The definition of A020987 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020987.P16587766319307876209

`(char[xor(7, 4*n)]+a(floor(n/2)))%2` with `a(0)=0, a(1)=0`
-/

namespace A020987.P16587766319307876209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 (4 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  ((if ∃ j, f1 j = n then 1 else 0) + a ⌊(n : ℚ) / 2⌋.toNat) % 2

end

end A020987.P16587766319307876209

namespace A020987

/-- `(char[xor(7, 4*n)]+a(floor(n/2)))%2` -/
def P16587766319307876209.Spec : Prop :=
  ∀ n, (P16587766319307876209.a n : ℤ) = A020987 n

end A020987

/-! ## A020987.P790616216314738560

`((floor(n/2)+a(floor(n/2)))%(lcm(2, n)/2))%2` with `a(0)=0`
-/

namespace A020987.P790616216314738560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.tmod (Int.tmod (⌊(n : ℚ) / 2⌋ + a ⌊(n : ℚ) / 2⌋.toNat) (SequenceMachineLib.roundAway ((Nat.lcm 2 n : ℚ) / 2))) 2

end

end A020987.P790616216314738560

namespace A020987

/-- `((floor(n/2)+a(floor(n/2)))%(lcm(2, n)/2))%2` -/
def P790616216314738560.Spec : Prop :=
  ∀ n, P790616216314738560.a n = A020987 n

end A020987

/-! ## A020987.P14717050845699137970

`and(1, a(floor(n/2))+n-floor(n/(n%2+1))-n%2)` with `a(0)=0`
-/

namespace A020987.P14717050845699137970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.land 1 (a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ) - ⌊(n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)⌋ - ((n % 2 : ℕ) : ℤ))

end

end A020987.P14717050845699137970

namespace A020987

/-- `and(1, a(floor(n/2))+n-floor(n/(n%2+1))-n%2)` -/
def P14717050845699137970.Spec : Prop :=
  ∀ n, P14717050845699137970.a n = A020987 n

end A020987

/-! ## A020987.P704040384412339304

`and(1, floor(n/2)+a(floor(n/2))-n*(1+(-1)^n)/4)` with `a(0)=0`
-/

namespace A020987.P704040384412339304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.land 1 (SequenceMachineLib.roundAway ((⌊(n : ℚ) / 2⌋ + a ⌊(n : ℚ) / 2⌋.toNat : ℚ) - ((n : ℤ) * (1 + (-1) ^ n) : ℚ) / 4))

end

end A020987.P704040384412339304

namespace A020987

/-- `and(1, floor(n/2)+a(floor(n/2))-n*(1+(-1)^n)/4)` -/
def P704040384412339304.Spec : Prop :=
  ∀ n, P704040384412339304.a n = A020987 n

end A020987

/-! ## A020987.P9597873820712649968

`A014081(n)%2`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A020987

/-- `A014081(n)%2` -/
def P9597873820712649968.Spec : Prop :=
  ∀ n, P9597873820712649968.a n = A020987 n

theorem P9597873820712649968.correct : P9597873820712649968.Spec := by
  intro n
  simp only [A020987]

end A020987

/-! ## A020987.P14139511093330826041

`A233905(n)%2`
-/

namespace A020987.P14139511093330826041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A233905 n) 2

end

end A020987.P14139511093330826041

namespace A020987

/-- `A233905(n)%2` -/
def P14139511093330826041.Spec : Prop :=
  ∀ n, P14139511093330826041.a n = A020987 n

end A020987

/-! ## A020987.P16393051035104393491

`floor(log(A105584(n)))`
-/

namespace A020987.P16393051035104393491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (A105584 n : ℝ)⌋

end

end A020987.P16393051035104393491

namespace A020987

/-- `floor(log(A105584(n)))` -/
def P16393051035104393491.Spec : Prop :=
  ∀ n, P16393051035104393491.a n = A020987 n

end A020987

/-! ## A020987.P12164146895149925819

`and(1, log2(A245195(n)))`
-/

namespace A020987.P12164146895149925819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (SequenceMachineLib.roundAway (Real.logb 2 (A245195 n : ℝ)))

end

end A020987.P12164146895149925819

namespace A020987

/-- `and(1, log2(A245195(n)))` -/
def P12164146895149925819.Spec : Prop :=
  ∀ n, P12164146895149925819.a n = A020987 n

end A020987

/-! ## A020987.P5205412059192634230

`char[A022155(n+1)]`
-/

namespace A020987.P5205412059192634230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022155 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A020987.P5205412059192634230

namespace A020987

/-- `char[A022155(n+1)]` -/
def P5205412059192634230.Spec : Prop :=
  ∀ n, (P5205412059192634230.a n : ℤ) = A020987 n

end A020987

/-! ## A020987.P14174118548590823851

`∑[A245194(n)]%2`
-/

namespace A020987.P14174118548590823851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245194 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A020987.P14174118548590823851

namespace A020987

/-- `∑[A245194(n)]%2` -/
def P14174118548590823851.Spec : Prop :=
  ∀ n, P14174118548590823851.a n = A020987 n

end A020987

/-! ## A020987.P13490417587871185939

`dr(and(10, A020985(n)))`
-/

namespace A020987.P13490417587871185939
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.land 10 (A020985 n))

end

end A020987.P13490417587871185939

namespace A020987

/-- `dr(and(10, A020985(n)))` -/
def P13490417587871185939.Spec : Prop :=
  ∀ n, (P13490417587871185939.a n : ℤ) = A020987 n

end A020987

/-! ## A020987.P10125719383630083381

`A340503(n+1)%2`
-/

namespace A020987.P10125719383630083381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A340503 (n + 1)) 2

end

end A020987.P10125719383630083381

namespace A020987

/-- `A340503(n+1)%2` -/
def P10125719383630083381.Spec : Prop :=
  ∀ n, P10125719383630083381.a n = A020987 n

end A020987

/-! ## A020987.P15263434665611023331

`A010060(and(n, 2*n))`
-/

namespace A020987.P15263434665611023331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Nat.land n (2 * n))

end

end A020987.P15263434665611023331

namespace A020987

/-- `A010060(and(n, 2*n))` -/
def P15263434665611023331.Spec : Prop :=
  ∀ n, P15263434665611023331.a n = A020987 n

end A020987

/-! ## A020987.P3884809852914880626

`A036581(and(n, 2*n))`
-/

namespace A020987.P3884809852914880626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036581 (Nat.land n (2 * n))

end

end A020987.P3884809852914880626

namespace A020987

/-- `A036581(and(n, 2*n))` -/
def P3884809852914880626.Spec : Prop :=
  ∀ n, P3884809852914880626.a n = A020987 n

end A020987

/-! ## A020987.P5086655609562480832

`A095190(and(n, 2*n))`
-/

namespace A020987.P5086655609562480832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095190 (Nat.land n (2 * n))

end

end A020987.P5086655609562480832

namespace A020987

/-- `A095190(and(n, 2*n))` -/
def P5086655609562480832.Spec : Prop :=
  ∀ n, P5086655609562480832.a n = A020987 n

end A020987

/-! ## A020987.P3251068749351495106

`A254379(and(n, 2*n))`
-/

namespace A020987.P3251068749351495106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254379 (Nat.land n (2 * n))

end

end A020987.P3251068749351495106

namespace A020987

/-- `A254379(and(n, 2*n))` -/
def P3251068749351495106.Spec : Prop :=
  ∀ n, P3251068749351495106.a n = A020987 n

end A020987

/-! ## A020987.P16764202481978012822

`A316828(and(n, 2*n))`
-/

namespace A020987.P16764202481978012822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316828 (Nat.land n (2 * n))

end

end A020987.P16764202481978012822

namespace A020987

/-- `A316828(and(n, 2*n))` -/
def P16764202481978012822.Spec : Prop :=
  ∀ n, P16764202481978012822.a n = A020987 n

end A020987

/-! ## A020987.P16508606761938324025

`floor(A100260(n+1)/2)`
-/

namespace A020987.P16508606761938324025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A100260 (n + 1) : ℚ) / 2⌋

end

end A020987.P16508606761938324025

namespace A020987

/-- `floor(A100260(n+1)/2)` -/
def P16508606761938324025.Spec : Prop :=
  ∀ n, P16508606761938324025.a n = A020987 n

end A020987

/-! ## A020987.P17130827661030420967

`1-char[A203463(n+1)]`
-/

namespace A020987.P17130827661030420967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203463 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A020987.P17130827661030420967

namespace A020987

/-- `1-char[A203463(n+1)]` -/
def P17130827661030420967.Spec : Prop :=
  ∀ n, P17130827661030420967.a n = A020987 n

end A020987

/-! ## A020987.P15587943709248499585

`A000035(A014081(n))`
-/

namespace A020987.P15587943709248499585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A014081 n).toNat

end

end A020987.P15587943709248499585

namespace A020987

/-- `A000035(A014081(n))` -/
def P15587943709248499585.Spec : Prop :=
  ∀ n, P15587943709248499585.a n = A020987 n

end A020987

/-!
# A020988: a(n) = (2/3)*(4^n-1).

The programs for A020988, the canonical program `A020988.P12877403195261082283` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020988 has offset 0).

The definition of A020988 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2/3*(4^n-1)` (program `A020988.P5492244997853886263`, by `A020988.P5492244997853886263.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020988.P7800188049990453086

`ogf(2x/(1-5x+4x^2))`
-/

namespace A020988.P7800188049990453086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -5, 4] n

end

end A020988.P7800188049990453086

namespace A020988

/-- `ogf(2x/(1-5x+4x^2))` -/
def P7800188049990453086.Spec : Prop :=
  ∀ n, P7800188049990453086.a n = A020988 n

/-- Found by the tactic `generating_function`. -/
theorem P7800188049990453086.correct : P7800188049990453086.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020988, Nat.add_sub_cancel, A020988.P7800188049990453086.a, A020988.P12877403195261082283.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020988

/-! ## A020988.P5492244997853886263

`2/3*(4^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A020988.P5492244997853886263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * ((4 ^ n : ℤ) - 1 : ℚ)

end

end A020988.P5492244997853886263

namespace A020988

/-- `2/3*(4^n-1)` -/
def P5492244997853886263.Spec : Prop :=
  ∀ n, P5492244997853886263.a n = (A020988 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5492244997853886263.correct : P5492244997853886263.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A020988, Nat.add_sub_cancel, A020988.P5492244997853886263.a, A020988.P12877403195261082283.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A020988, Nat.add_sub_cancel, A020988.P5492244997853886263.a, A020988.P12877403195261082283.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020988

/-! ## A020988.P12877403195261082283

`4*a(n-1)+2` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020988

/-- `4*a(n-1)+2` -/
def P12877403195261082283.Spec : Prop :=
  ∀ n, (P12877403195261082283.a n : ℤ) = A020988 n

theorem P12877403195261082283.correct : P12877403195261082283.Spec := by
  intro n
  simp only [A020988]

end A020988

/-! ## A020988.P2243425932996394437

`A007583(n)-1`
-/

namespace A020988.P2243425932996394437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007583 n - 1

end

end A020988.P2243425932996394437

namespace A020988

/-- `A007583(n)-1` -/
def P2243425932996394437.Spec : Prop :=
  ∀ n, P2243425932996394437.a n = A020988 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2243425932996394437.correct : P2243425932996394437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020988] [A020988.P2243425932996394437.a, A020988.P12877403195261082283.a] [A007583, A007583.P12280822276545964020.a]

end A020988

/-! ## A020988.P17413375229846364910

`A193652(2*n)`
-/

namespace A020988.P17413375229846364910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193652 (2 * n)

end

end A020988.P17413375229846364910

namespace A020988

/-- `A193652(2*n)` -/
def P17413375229846364910.Spec : Prop :=
  ∀ n, P17413375229846364910.a n = A020988 n

end A020988

/-! ## A020988.P3807023087491240288

`A039301(n+1)-2`
-/

namespace A020988.P3807023087491240288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039301 (n + 1) - 2

end

end A020988.P3807023087491240288

namespace A020988

/-- `A039301(n+1)-2` -/
def P3807023087491240288.Spec : Prop :=
  ∀ n, P3807023087491240288.a n = A020988 n

end A020988

/-! ## A020988.P14390000458444086012

`A078008(2*n+1)`
-/

namespace A020988.P14390000458444086012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078008 (2 * n + 1)

end

end A020988.P14390000458444086012

namespace A020988

/-- `A078008(2*n+1)` -/
def P14390000458444086012.Spec : Prop :=
  ∀ n, P14390000458444086012.a n = A020988 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14390000458444086012.correct : P14390000458444086012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020988] [A020988.P14390000458444086012.a, A020988.P12877403195261082283.a] [A078008, A078008.P1209086084566211837.a]

end A020988

/-! ## A020988.P18138387122385497512

`A000302(n)-A047849(n)`
-/

namespace A020988.P18138387122385497512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n - A047849 n

end

end A020988.P18138387122385497512

namespace A020988

/-- `A000302(n)-A047849(n)` -/
def P18138387122385497512.Spec : Prop :=
  ∀ n, P18138387122385497512.a n = A020988 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18138387122385497512.correct : P18138387122385497512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020988] [A020988.P18138387122385497512.a, A020988.P12877403195261082283.a] [A000302, A000302.P5166485833484575275.a, A047849, A047849.P12708568966129117375.a]

end A020988

/-! ## A020988.P218096311069994808

`A020522(n)+A000079(n)-A047849(n)`
-/

namespace A020988.P218096311069994808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020522 n + A000079 n - A047849 n

end

end A020988.P218096311069994808

namespace A020988

/-- `A020522(n)+A000079(n)-A047849(n)` -/
def P218096311069994808.Spec : Prop :=
  ∀ n, P218096311069994808.a n = A020988 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P218096311069994808.correct : P218096311069994808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020988] [A020988.P218096311069994808.a, A020988.P12877403195261082283.a] [A000079, A000079.P10855139691139572931.a, A020522, A020522.P10227953348410881457.a, A047849, A047849.P12708568966129117375.a]

end A020988

/-! ## A020988.P4443917393681047857

`lcm(2, floor(4^n/3))`
-/

namespace A020988.P4443917393681047857
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ⌊(4 ^ n : ℚ) / 3⌋

end

end A020988.P4443917393681047857

namespace A020988

/-- `lcm(2, floor(4^n/3))` -/
def P4443917393681047857.Spec : Prop :=
  ∀ n, (P4443917393681047857.a n : ℤ) = A020988 n

end A020988

/-! ## A020988.P12516328409130521062

`record[∑[(-2)^n]-1]`
-/

namespace A020988.P12516328409130521062
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020988.P12516328409130521062

namespace A020988

/-- `record[∑[(-2)^n]-1]` -/
def P12516328409130521062.Spec : Prop :=
  ∀ n, P12516328409130521062.a n = A020988 n

end A020988

/-! ## A020988.P11921812883932885947

`lcm(8, a(n-1))+2` with `a(0)=0`
-/

namespace A020988.P11921812883932885947
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 8 (a (n - 1)) + 2

end

end A020988.P11921812883932885947

namespace A020988

/-- `lcm(8, a(n-1))+2` -/
def P11921812883932885947.Spec : Prop :=
  ∀ n, (P11921812883932885947.a n : ℤ) = A020988 n

end A020988

/-! ## A020988.P8618210361298411950

`or(2, 4*a(n-1))` with `a(0)=0`
-/

namespace A020988.P8618210361298411950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lor 2 (4 * a (n - 1))

end

end A020988.P8618210361298411950

namespace A020988

/-- `or(2, 4*a(n-1))` -/
def P8618210361298411950.Spec : Prop :=
  ∀ n, (P8618210361298411950.a n : ℤ) = A020988 n

end A020988

/-! ## A020988.P16765964835134724949

`xor(2, 4*a(n-1))` with `a(0)=0`
-/

namespace A020988.P16765964835134724949
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.xor 2 (4 * a (n - 1))

end

end A020988.P16765964835134724949

namespace A020988

/-- `xor(2, 4*a(n-1))` -/
def P16765964835134724949.Spec : Prop :=
  ∀ n, (P16765964835134724949.a n : ℤ) = A020988 n

end A020988

/-! ## A020988.P17727329908957076781

`∑[4*a(n-1)]` with `a(0)=0, a(1)=2`
-/

namespace A020988.P17727329908957076781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020988.P17727329908957076781

namespace A020988

/-- `∑[4*a(n-1)]` -/
def P17727329908957076781.Spec : Prop :=
  ∀ n, (P17727329908957076781.a n : ℤ) = A020988 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17727329908957076781.correct : P17727329908957076781.Spec := by
  sequence_tactic Tactics.keepers_merged [A020988] [A020988.P17727329908957076781.f1, A020988.P17727329908957076781.a, A020988.P12877403195261082283.a] []

end A020988

/-! ## A020988.P13839412443940174703

`6-4*(1-a(n-1))` with `a(0)=0`
-/

namespace A020988.P13839412443940174703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  6 - 4 * (1 - a (n - 1))

end

end A020988.P13839412443940174703

namespace A020988

/-- `6-4*(1-a(n-1))` -/
def P13839412443940174703.Spec : Prop :=
  ∀ n, P13839412443940174703.a n = A020988 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13839412443940174703.correct : P13839412443940174703.Spec := by
  sequence_tactic Tactics.keepers_merged [A020988] [A020988.P13839412443940174703.a, A020988.P12877403195261082283.a] []

end A020988

/-! ## A020988.P12226301253670600142

`a(n-1)+4^n/2` with `a(0)=0`
-/

namespace A020988.P12226301253670600142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (4 ^ n : ℚ) / 2

end

end A020988.P12226301253670600142

namespace A020988

/-- `a(n-1)+4^n/2` -/
def P12226301253670600142.Spec : Prop :=
  ∀ n, P12226301253670600142.a n = (A020988 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P12226301253670600142.correct : P12226301253670600142.Spec := by
  sequence_tactic Tactics.keepers_merged [A020988] [A020988.P12226301253670600142.a, A020988.P12877403195261082283.a] []

end A020988

/-! ## A020988.P17144054494692455413

`or(4^n/2, a(n-1))` with `a(0)=0`
-/

namespace A020988.P17144054494692455413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.lor (SequenceMachineLib.roundAway ((4 ^ n : ℚ) / 2)) (a (n - 1))

end

end A020988.P17144054494692455413

namespace A020988

/-- `or(4^n/2, a(n-1))` -/
def P17144054494692455413.Spec : Prop :=
  ∀ n, P17144054494692455413.a n = A020988 n

end A020988

/-! ## A020988.P11830148602610320148

`xor(4^n/2, a(n-1))` with `a(0)=0`
-/

namespace A020988.P11830148602610320148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (SequenceMachineLib.roundAway ((4 ^ n : ℚ) / 2)) (a (n - 1))

end

end A020988.P11830148602610320148

namespace A020988

/-- `xor(4^n/2, a(n-1))` -/
def P11830148602610320148.Spec : Prop :=
  ∀ n, P11830148602610320148.a n = A020988 n

end A020988

/-! ## A020988.P16097347307762610797

`a(n-1)/(1/2)²+2` with `a(0)=0`
-/

namespace A020988.P16097347307762610797
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 + 2

end

end A020988.P16097347307762610797

namespace A020988

/-- `a(n-1)/(1/2)²+2` -/
def P16097347307762610797.Spec : Prop :=
  ∀ n, P16097347307762610797.a n = (A020988 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16097347307762610797.correct : P16097347307762610797.Spec := by
  sequence_tactic Tactics.offset_window_closers [A020988] [A020988.P16097347307762610797.a, A020988.P12877403195261082283.a] []

end A020988

/-!
# A020989: a(n) = (5*4^n - 2)/3.

The programs for A020989, the canonical program `A020989.P9732876431631059566` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020989 has offset 0).

The definition of A020989 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*4^n-2)/3` (program `A020989.P9628038901833114454`, by `A020989.P9628038901833114454.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020989.P16004336220014446344

`ogf((1+x)/(1-5x+4x^2))`
-/

namespace A020989.P16004336220014446344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -5, 4] n

end

end A020989.P16004336220014446344

namespace A020989

/-- `ogf((1+x)/(1-5x+4x^2))` -/
def P16004336220014446344.Spec : Prop :=
  ∀ n, P16004336220014446344.a n = A020989 n

/-- Found by the tactic `generating_function`. -/
theorem P16004336220014446344.correct : P16004336220014446344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020989, Nat.add_sub_cancel, A020989.P16004336220014446344.a, A020989.P9732876431631059566.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A020989

/-! ## A020989.P9732876431631059566

`4*a(n-1)+2` with `a(0)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020989

/-- `4*a(n-1)+2` -/
def P9732876431631059566.Spec : Prop :=
  ∀ n, (P9732876431631059566.a n : ℤ) = A020989 n

theorem P9732876431631059566.correct : P9732876431631059566.Spec := by
  intro n
  simp only [A020989]

end A020989

/-! ## A020989.P12534500549591564926

`A002450(n)+A002450(n+1)`
-/

namespace A020989.P12534500549591564926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002450 n + A002450 (n + 1)

end

end A020989.P12534500549591564926

namespace A020989

/-- `A002450(n)+A002450(n+1)` -/
def P12534500549591564926.Spec : Prop :=
  ∀ n, P12534500549591564926.a n = A020989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12534500549591564926.correct : P12534500549591564926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020989] [A020989.P12534500549591564926.a, A020989.P9732876431631059566.a] [A002450, A002450.P11965591501849022414.a]

end A020989

/-! ## A020989.P9628038901833114454

`(5*4^n-2)/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A020989.P9628038901833114454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 4 ^ n : ℤ) - 2 : ℚ) / 3

end

end A020989.P9628038901833114454

namespace A020989

/-- `(5*4^n-2)/3` -/
def P9628038901833114454.Spec : Prop :=
  ∀ n, P9628038901833114454.a n = (A020989 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9628038901833114454.correct : P9628038901833114454.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A020989, Nat.add_sub_cancel, A020989.P9628038901833114454.a, A020989.P9732876431631059566.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A020989, Nat.add_sub_cancel, A020989.P9628038901833114454.a, A020989.P9732876431631059566.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A020989

/-! ## A020989.P6508498153170423833

`∑{#}[n, A112468(C(n+1, 2)+#)*5^#]`
-/

namespace A020989.P6508498153170423833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A112468 (Nat.choose (n + 1) 2 + k) * (5 ^ k : ℤ)

end

end A020989.P6508498153170423833

namespace A020989

/-- `∑{#}[n, A112468(C(n+1, 2)+#)*5^#]` -/
def P6508498153170423833.Spec : Prop :=
  ∀ n, P6508498153170423833.a n = A020989 n

end A020989

/-! ## A020989.P5389867154479740281

`record[4*T(n-1,k)+2]` with `a(0)=1`
-/

namespace A020989.P5389867154479740281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020989.P5389867154479740281

namespace A020989

/-- `record[4*T(n-1,k)+2]` -/
def P5389867154479740281.Spec : Prop :=
  ∀ n, (P5389867154479740281.a n : ℤ) = A020989 n

end A020989

/-! ## A020989.P15341903409983084346

`or(2, 4*a(n-1))` with `a(0)=1`
-/

namespace A020989.P15341903409983084346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 2 (4 * a (n - 1))

end

end A020989.P15341903409983084346

namespace A020989

/-- `or(2, 4*a(n-1))` -/
def P15341903409983084346.Spec : Prop :=
  ∀ n, (P15341903409983084346.a n : ℤ) = A020989 n

end A020989

/-! ## A020989.P6605023824141761404

`xor(2, 4*a(n-1))` with `a(0)=1`
-/

namespace A020989.P6605023824141761404
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor 2 (4 * a (n - 1))

end

end A020989.P6605023824141761404

namespace A020989

/-- `xor(2, 4*a(n-1))` -/
def P6605023824141761404.Spec : Prop :=
  ∀ n, (P6605023824141761404.a n : ℤ) = A020989 n

end A020989

/-! ## A020989.P11244346237350876724

`∑[4*a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A020989.P11244346237350876724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020989.P11244346237350876724

namespace A020989

/-- `∑[4*a(n-1)]` -/
def P11244346237350876724.Spec : Prop :=
  ∀ n, (P11244346237350876724.a n : ℤ) = A020989 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11244346237350876724.correct : P11244346237350876724.Spec := by
  sequence_tactic Tactics.keepers_merged [A020989] [A020989.P11244346237350876724.f1, A020989.P11244346237350876724.a, A020989.P9732876431631059566.a] []

end A020989

/-! ## A020989.P11229353405676086681

`lcm(8, a(n-1))+2` with `a(0)=1, a(1)=6`
-/

namespace A020989.P11229353405676086681
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6] fun n a =>
  Nat.lcm 8 (a (n - 1)) + 2

end

end A020989.P11229353405676086681

namespace A020989

/-- `lcm(8, a(n-1))+2` -/
def P11229353405676086681.Spec : Prop :=
  ∀ n, (P11229353405676086681.a n : ℤ) = A020989 n

end A020989

/-! ## A020989.P17050167928516993969

`6-4*(1-a(n-1))` with `a(0)=1`
-/

namespace A020989.P17050167928516993969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 - 4 * (1 - a (n - 1))

end

end A020989.P17050167928516993969

namespace A020989

/-- `6-4*(1-a(n-1))` -/
def P17050167928516993969.Spec : Prop :=
  ∀ n, P17050167928516993969.a n = A020989 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17050167928516993969.correct : P17050167928516993969.Spec := by
  sequence_tactic Tactics.keepers_merged [A020989] [A020989.P17050167928516993969.a, A020989.P9732876431631059566.a] []

end A020989

/-! ## A020989.P1724442092512781231

`a(n-1)/(1/2)²+2` with `a(0)=1`
-/

namespace A020989.P1724442092512781231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 + 2

end

end A020989.P1724442092512781231

namespace A020989

/-- `a(n-1)/(1/2)²+2` -/
def P1724442092512781231.Spec : Prop :=
  ∀ n, P1724442092512781231.a n = (A020989 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P1724442092512781231.correct : P1724442092512781231.Spec := by
  sequence_tactic Tactics.offset_window_closers [A020989] [A020989.P1724442092512781231.a, A020989.P9732876431631059566.a] []

end A020989

/-! ## A020989.P15944916113368426337

`∑[a(n-1)/(1/2)²]` with `a(0)=1, a(1)=5`
-/

namespace A020989.P15944916113368426337
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) / ((1 : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020989.P15944916113368426337

namespace A020989

/-- `∑[a(n-1)/(1/2)²]` -/
def P15944916113368426337.Spec : Prop :=
  ∀ n, P15944916113368426337.a n = (A020989 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15944916113368426337.correct : P15944916113368426337.Spec := by
  sequence_tactic Tactics.offset_window_closers [A020989] [A020989.P15944916113368426337.f1, A020989.P15944916113368426337.a, A020989.P9732876431631059566.a] []

end A020989

/-! ## A020989.P17731801723471811908

`2-a(n-1)/(3/4-1)` with `a(0)=1`
-/

namespace A020989.P17731801723471811908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 - a (n - 1) / ((3 : ℚ) / 4 - 1)

end

end A020989.P17731801723471811908

namespace A020989

/-- `2-a(n-1)/(3/4-1)` -/
def P17731801723471811908.Spec : Prop :=
  ∀ n, P17731801723471811908.a n = (A020989 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17731801723471811908.correct : P17731801723471811908.Spec := by
  sequence_tactic Tactics.offset_window_closers [A020989] [A020989.P17731801723471811908.a, A020989.P9732876431631059566.a] []

end A020989

/-! ## A020989.P17348246870098030176

`a(n-1)+a(n-1)+a(n-1)+a(n-1)+2` with `a(0)=1`
-/

namespace A020989.P17348246870098030176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + (a (n - 1) + 2)))

end

end A020989.P17348246870098030176

namespace A020989

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-1)+2` -/
def P17348246870098030176.Spec : Prop :=
  ∀ n, (P17348246870098030176.a n : ℤ) = A020989 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17348246870098030176.correct : P17348246870098030176.Spec := by
  intro n
  simp only [A020989, Nat.add_sub_cancel, A020989.P17348246870098030176.a, A020989.P9732876431631059566.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020989

/-! ## A020989.P17151318693181103246

`∑[A003947(n)]`
-/

namespace A020989.P17151318693181103246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003947 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020989.P17151318693181103246

namespace A020989

/-- `∑[A003947(n)]` -/
def P17151318693181103246.Spec : Prop :=
  ∀ n, P17151318693181103246.a n = A020989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17151318693181103246.correct : P17151318693181103246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020989] [A020989.P17151318693181103246.f1, A020989.P17151318693181103246.a, A020989.P9732876431631059566.a] [A003947, A003947.P11988107082957942923.a]

end A020989

/-! ## A020989.P9870798865236326341

`Δ[A141291(n)]`
-/

namespace A020989.P9870798865236326341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141291 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020989.P9870798865236326341

namespace A020989

/-- `Δ[A141291(n)]` -/
def P9870798865236326341.Spec : Prop :=
  ∀ n, P9870798865236326341.a n = A020989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9870798865236326341.correct : P9870798865236326341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020989] [A020989.P9870798865236326341.f1, A020989.P9870798865236326341.a, A020989.P9732876431631059566.a] [A141291, A141291.P4872413684219490591.a]

end A020989

/-! ## A020989.P2100611802736649486

`A136412(n)-1`
-/

namespace A020989.P2100611802736649486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136412 n - 1

end

end A020989.P2100611802736649486

namespace A020989

/-- `A136412(n)-1` -/
def P2100611802736649486.Spec : Prop :=
  ∀ n, P2100611802736649486.a n = A020989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2100611802736649486.correct : P2100611802736649486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020989] [A020989.P2100611802736649486.a, A020989.P9732876431631059566.a] [A136412, A136412.P16690639814129564488.a]

end A020989

/-! ## A020989.P1249052355794336518

`A135583(n)-2`
-/

namespace A020989.P1249052355794336518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135583 n - 2

end

end A020989.P1249052355794336518

namespace A020989

/-- `A135583(n)-2` -/
def P1249052355794336518.Spec : Prop :=
  ∀ n, P1249052355794336518.a n = A020989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1249052355794336518.correct : P1249052355794336518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020989] [A020989.P1249052355794336518.a, A020989.P9732876431631059566.a] [A135583, A135583.P5233325972027640022.a]

end A020989

/-! ## A020989.P7062507445057324433

`2-A165752(n)`
-/

namespace A020989.P7062507445057324433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A165752 n

end

end A020989.P7062507445057324433

namespace A020989

/-- `2-A165752(n)` -/
def P7062507445057324433.Spec : Prop :=
  ∀ n, P7062507445057324433.a n = A020989 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7062507445057324433.correct : P7062507445057324433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020989] [A020989.P7062507445057324433.a, A020989.P9732876431631059566.a] [A165752, A165752.P7370415444370669443.a]

end A020989

/-!
# A020990: a(n) = Sum_{k=0..n} (-1)^k*A020985(k).

The programs for A020990, the canonical program `A020990.P14114785613548129031` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020990 has offset 0).

The definition of A020990 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020990.P3535669614574366758

`abs(Δ[A068915(n)])`
-/

namespace A020990.P3535669614574366758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068915 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A020990.P3535669614574366758

namespace A020990

/-- `abs(Δ[A068915(n)])` -/
def P3535669614574366758.Spec : Prop :=
  ∀ n, P3535669614574366758.a n = A020990 n

end A020990

/-! ## A020990.P8363888147810452761

`∑[(-1)^A227183(n)]`
-/

namespace A020990.P8363888147810452761
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A227183 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P8363888147810452761

namespace A020990

/-- `∑[(-1)^A227183(n)]` -/
def P8363888147810452761.Spec : Prop :=
  ∀ n, P8363888147810452761.a n = (A020990 n : ℚ)

end A020990

/-! ## A020990.P4518961908201194667

`∑[(-1)^A100260(n+1)]`
-/

namespace A020990.P4518961908201194667
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A100260 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P4518961908201194667

namespace A020990

/-- `∑[(-1)^A100260(n+1)]` -/
def P4518961908201194667.Spec : Prop :=
  ∀ n, P4518961908201194667.a n = (A020990 n : ℚ)

end A020990

/-! ## A020990.P14114785613548129031

`∑[(-1)^n*A020985(n)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A020990

/-- `∑[(-1)^n*A020985(n)]` -/
def P14114785613548129031.Spec : Prop :=
  ∀ n, P14114785613548129031.a n = A020990 n

theorem P14114785613548129031.correct : P14114785613548129031.Spec := by
  intro n
  simp only [A020990]

end A020990

/-! ## A020990.P16234491253740886053

`∑[A033999(n-A014081(n))]`
-/

namespace A020990.P16234491253740886053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 ((n : ℤ) - A014081 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P16234491253740886053

namespace A020990

/-- `∑[A033999(n-A014081(n))]` -/
def P16234491253740886053.Spec : Prop :=
  ∀ n, P16234491253740886053.a n = A020990 n

end A020990

/-! ## A020990.P5756473686561508391

`∑[A020985(n)*A033999(n)]`
-/

namespace A020990.P5756473686561508391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P5756473686561508391

namespace A020990

/-- `∑[A020985(n)*A033999(n)]` -/
def P5756473686561508391.Spec : Prop :=
  ∀ n, P5756473686561508391.a n = A020990 n

/-- Found by the tactic `unfold_references`. -/
theorem P5756473686561508391.correct : P5756473686561508391.Spec := by
  intro n
  simp only [A020990, Nat.add_sub_cancel, A020990.P5756473686561508391.f1, A020990.P5756473686561508391.a, A020990.P14114785613548129031.f1, A020990.P14114785613548129031.a, A020985, A020985.P937884151096334327.a, A033999, A033999.P17703899380244199787.a, A014081, A014081.P14878370479040452879.a, A000120, A000120.P2816527436160941581.a, A069010, A069010.P14932719103722593844.a, A005187, A005187.P3874015513960485494.a, A005811, A005811.P8696411420205566785.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A020990

/-! ## A020990.P3886573806169177842

`abs(A068915(n+1)-A068915(n))`
-/

namespace A020990.P3886573806169177842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A068915 (n + 1) - A068915 n|

end

end A020990.P3886573806169177842

namespace A020990

/-- `abs(A068915(n+1)-A068915(n))` -/
def P3886573806169177842.Spec : Prop :=
  ∀ n, P3886573806169177842.a n = A020990 n

end A020990

/-! ## A020990.P8803263412634546307

`∑[A033999(A014081(n))*A033999(n)]`
-/

namespace A020990.P8803263412634546307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A014081 n).toNat * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P8803263412634546307

namespace A020990

/-- `∑[A033999(A014081(n))*A033999(n)]` -/
def P8803263412634546307.Spec : Prop :=
  ∀ n, P8803263412634546307.a n = A020990 n

end A020990

/-! ## A020990.P13748291564995776970

`∑[A020985(n)/A033999(n+2)]`
-/

namespace A020990.P13748291564995776970
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020985 n : ℚ) / (A033999 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P13748291564995776970

namespace A020990

/-- `∑[A020985(n)/A033999(n+2)]` -/
def P13748291564995776970.Spec : Prop :=
  ∀ n, P13748291564995776970.a n = (A020990 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13748291564995776970.correct : P13748291564995776970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020990] [A020990.P13748291564995776970.f1, A020990.P13748291564995776970.a, A020990.P14114785613548129031.f1, A020990.P14114785613548129031.a] [A020985, A020985.P937884151096334327.a, A033999, A033999.P17703899380244199787.a, A014081, A014081.P14878370479040452879.a, A000120, A000120.P2816527436160941581.a, A069010, A069010.P14932719103722593844.a, A005187, A005187.P3874015513960485494.a, A005811, A005811.P8696411420205566785.a]

end A020990

/-! ## A020990.P12304460697138677069

`∑[A033999(A014081(n)+n)]`
-/

namespace A020990.P12304460697138677069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A014081 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P12304460697138677069

namespace A020990

/-- `∑[A033999(A014081(n)+n)]` -/
def P12304460697138677069.Spec : Prop :=
  ∀ n, P12304460697138677069.a n = A020990 n

end A020990

/-! ## A020990.P6461960057948015640

`∑[A020985(A047599(n+1))]`
-/

namespace A020990.P6461960057948015640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 (A047599 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P6461960057948015640

namespace A020990

/-- `∑[A020985(A047599(n+1))]` -/
def P6461960057948015640.Spec : Prop :=
  ∀ n, P6461960057948015640.a n = A020990 n

end A020990

/-! ## A020990.P8037175272376270648

`∑[A020985(Δ[n²])]`
-/

namespace A020990.P8037175272376270648
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020985 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P8037175272376270648

namespace A020990

/-- `∑[A020985(Δ[n²])]` -/
def P8037175272376270648.Spec : Prop :=
  ∀ n, P8037175272376270648.a n = A020990 n

end A020990

/-! ## A020990.P6379034666505552443

`A068915(2*(n+1))`
-/

namespace A020990.P6379034666505552443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068915 (2 * (n + 1))

end

end A020990.P6379034666505552443

namespace A020990

/-- `A068915(2*(n+1))` -/
def P6379034666505552443.Spec : Prop :=
  ∀ n, P6379034666505552443.a n = A020990 n

end A020990

/-! ## A020990.P8242989935219529723

`∑[A340504(2*(n+1))-2]`
-/

namespace A020990.P8242989935219529723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340504 (2 * (n + 1)) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P8242989935219529723

namespace A020990

/-- `∑[A340504(2*(n+1))-2]` -/
def P8242989935219529723.Spec : Prop :=
  ∀ n, P8242989935219529723.a n = A020990 n

end A020990

/-! ## A020990.P13037071098399544309

`A020986(Δ[n²])-A020986(n)`
-/

namespace A020990.P13037071098399544309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020986 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - A020986 n

end

end A020990.P13037071098399544309

namespace A020990

/-- `A020986(Δ[n²])-A020986(n)` -/
def P13037071098399544309.Spec : Prop :=
  ∀ n, P13037071098399544309.a n = A020990 n

end A020990

/-! ## A020990.P1484483400212238061

`∑[A106400(A048735(2*n+1))]`
-/

namespace A020990.P1484483400212238061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (A048735 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P1484483400212238061

namespace A020990

/-- `∑[A106400(A048735(2*n+1))]` -/
def P1484483400212238061.Spec : Prop :=
  ∀ n, P1484483400212238061.a n = A020990 n

end A020990

/-! ## A020990.P16464869416195975482

`∑[A004718(A245195(2*n+1))]`
-/

namespace A020990.P16464869416195975482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (A245195 (2 * n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P16464869416195975482

namespace A020990

/-- `∑[A004718(A245195(2*n+1))]` -/
def P16464869416195975482.Spec : Prop :=
  ∀ n, P16464869416195975482.a n = A020990 n

end A020990

/-! ## A020990.P14427848500125972726

`∑[A020986(2*n+1)-A020986(2*n)]`
-/

namespace A020990.P14427848500125972726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020986 (2 * n + 1) - A020986 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P14427848500125972726

namespace A020990

/-- `∑[A020986(2*n+1)-A020986(2*n)]` -/
def P14427848500125972726.Spec : Prop :=
  ∀ n, P14427848500125972726.a n = A020990 n

end A020990

/-! ## A020990.P18313939427055146424

`∑[A033999(A334576(n))]`
-/

namespace A020990.P18313939427055146424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A334576 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020990.P18313939427055146424

namespace A020990

/-- `∑[A033999(A334576(n))]` -/
def P18313939427055146424.Spec : Prop :=
  ∀ n, P18313939427055146424.a n = A020990 n

end A020990

/-!
# A020991: Largest value of k for which Golay-Rudin-Shapiro sequence A020986(k) = n.

The programs for A020991, the canonical program `A020991.P15902919447336606549` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020991 has offset 1).

The definition of A020991 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A020991.P15902919447336606549

`A020988(floor(log2(n+1)))+A000695(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A020991

/-- `A020988(floor(log2(n+1)))+A000695(n)` -/
def P15902919447336606549.Spec : Prop :=
  ∀ n, P15902919447336606549.a n = A020991 (n + 1)

theorem P15902919447336606549.correct : P15902919447336606549.Spec := by
  intro n
  simp only [A020991, Nat.add_sub_cancel]

end A020991

/-! ## A020991.P15930944783715995857

`A139250(A053644(n+1))+A000695(n)-1`
-/

namespace A020991.P15930944783715995857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139250 (A053644 (n + 1)).toNat + (A000695 n - 1)

end

end A020991.P15930944783715995857

namespace A020991

/-- `A139250(A053644(n+1))+A000695(n)-1` -/
def P15930944783715995857.Spec : Prop :=
  ∀ n, P15930944783715995857.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P1038466640839656980

`A212591(A003817(1+n))+A000695(n)`
-/

namespace A020991.P1038466640839656980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212591 (A003817 (1 + n)).toNat + A000695 n

end

end A020991.P1038466640839656980

namespace A020991

/-- `A212591(A003817(1+n))+A000695(n)` -/
def P1038466640839656980.Spec : Prop :=
  ∀ n, P1038466640839656980.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P6714664821181835794

`A266530(A062383(n+1))+A000695(n)`
-/

namespace A020991.P6714664821181835794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266530 (A062383 (n + 1)).toNat + A000695 n

end

end A020991.P6714664821181835794

namespace A020991

/-- `A266530(A062383(n+1))+A000695(n)` -/
def P6714664821181835794.Spec : Prop :=
  ∀ n, P6714664821181835794.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P15059969826391721422

`∑[A022156(n)]-A022156(n)`
-/

namespace A020991.P15059969826391721422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022156 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A022156 n

end

end A020991.P15059969826391721422

namespace A020991

/-- `∑[A022156(n)]-A022156(n)` -/
def P15059969826391721422.Spec : Prop :=
  ∀ n, P15059969826391721422.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P17480574527463337993

`A093573(∑[n+1])`
-/

namespace A020991.P17480574527463337993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093573 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A020991.P17480574527463337993

namespace A020991

/-- `A093573(∑[n+1])` -/
def P17480574527463337993.Spec : Prop :=
  ∀ n, P17480574527463337993.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P27419102737726213

`record[A093573(A000217(A324347(n)))]`
-/

namespace A020991.P27419102737726213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093573 (A000217 (A324347 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020991.P27419102737726213

namespace A020991

/-- `record[A093573(A000217(A324347(n)))]` -/
def P27419102737726213.Spec : Prop :=
  ∀ n, P27419102737726213.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P14652848860545183764

`record[A093573(A000217(A344180(n)))]`
-/

namespace A020991.P14652848860545183764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093573 (A000217 (A344180 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020991.P14652848860545183764

namespace A020991

/-- `record[A093573(A000217(A344180(n)))]` -/
def P14652848860545183764.Spec : Prop :=
  ∀ n, P14652848860545183764.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P8566798514189100799

`record[A093573(A000217(A003602(n+1)))]`
-/

namespace A020991.P8566798514189100799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093573 (A000217 (A003602 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020991.P8566798514189100799

namespace A020991

/-- `record[A093573(A000217(A003602(n+1)))]` -/
def P8566798514189100799.Spec : Prop :=
  ∀ n, P8566798514189100799.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P18049905442889000601

`record[A093573(A000217(A026233(n+1)))]`
-/

namespace A020991.P18049905442889000601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093573 (A000217 (A026233 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020991.P18049905442889000601

namespace A020991

/-- `record[A093573(A000217(A026233(n+1)))]` -/
def P18049905442889000601.Spec : Prop :=
  ∀ n, P18049905442889000601.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P5721323315630281295

`A053738(A000695(n)+1)-1`
-/

namespace A020991.P5721323315630281295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053738 (A000695 n + 1).toNat - 1

end

end A020991.P5721323315630281295

namespace A020991

/-- `A053738(A000695(n)+1)-1` -/
def P5721323315630281295.Spec : Prop :=
  ∀ n, P5721323315630281295.a n = A020991 (n + 1)

end A020991

/-! ## A020991.P13435870310299790268

`eq[A030300(n+1), A303827(n)]`
-/

namespace A020991.P13435870310299790268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030300 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303827 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A020991.P13435870310299790268

namespace A020991

/-- `eq[A030300(n+1), A303827(n)]` -/
def P13435870310299790268.Spec : Prop :=
  ∀ n, (P13435870310299790268.a n : ℤ) = A020991 (n + 1)

end A020991

/-!
# A020992: a(n) = a(n-1) + a(n-2) + a(n-3), with a(0) = 0, a(1) = 2, a(2) = 1.

The programs for A020992, the canonical program `A020992.P12214307085020414331` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A020992 has offset 0).

The definition of A020992 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+a(n-3)` (program `A020992.P12214307085020414331`, by `A020992.P12214307085020414331.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A020992.P17744612996676871404

`ogf((2x-x^2)/(1-x-x^2-x^3))`
-/

namespace A020992.P17744612996676871404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1] [1, -1, -1, -1] n

end

end A020992.P17744612996676871404

namespace A020992

/-- `ogf((2x-x^2)/(1-x-x^2-x^3))` -/
def P17744612996676871404.Spec : Prop :=
  ∀ n, P17744612996676871404.a n = A020992 n

/-- Found by the tactic `generating_function`. -/
theorem P17744612996676871404.correct : P17744612996676871404.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A020992, Nat.add_sub_cancel, A020992.P17744612996676871404.a, A020992.P12214307085020414331.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A020992

/-! ## A020992.P12214307085020414331

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=0, a(1)=2, a(2)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A020992

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P12214307085020414331.Spec : Prop :=
  ∀ n, (P12214307085020414331.a n : ℤ) = A020992 n

theorem P12214307085020414331.correct : P12214307085020414331.Spec := by
  intro n
  simp only [A020992]

end A020992

/-! ## A020992.P6335499651776257733

`2*a(n-1)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3`
-/

namespace A020992.P6335499651776257733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1, 3] fun n a =>
  2 * a (n - 1) - a (n - 4)

end

end A020992.P6335499651776257733

namespace A020992

/-- `2*a(n-1)-a(n-4)` -/
def P6335499651776257733.Spec : Prop :=
  ∀ n, P6335499651776257733.a n = A020992 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6335499651776257733.correct : P6335499651776257733.Spec := by
  sequence_tactic Tactics.keepers_merged [A020992] [A020992.P6335499651776257733.a, A020992.P12214307085020414331.a] []

end A020992

/-! ## A020992.P1517209757693874254

`2*A000073(n+1)-A000073(n)`
-/

namespace A020992.P1517209757693874254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000073 (n + 1) - A000073 n

end

end A020992.P1517209757693874254

namespace A020992

/-- `2*A000073(n+1)-A000073(n)` -/
def P1517209757693874254.Spec : Prop :=
  ∀ n, P1517209757693874254.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1517209757693874254.correct : P1517209757693874254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P1517209757693874254.a, A020992.P12214307085020414331.a] [A000073, A000073.P7141908421961241923.a]

end A020992

/-! ## A020992.P432476235858236980

`a(n-1)+a(n-2)+a(n-3)` with `a(0)=0, a(1)=2, a(2)=1`
-/

namespace A020992.P432476235858236980
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 2, 1] fun n a =>
  a (n - 1) + (a (n - 2) + a (n - 3))

end

end A020992.P432476235858236980

namespace A020992

/-- `a(n-1)+a(n-2)+a(n-3)` -/
def P432476235858236980.Spec : Prop :=
  ∀ n, (P432476235858236980.a n : ℤ) = A020992 n

/-- Found by the tactic `unfold_ring`. -/
theorem P432476235858236980.correct : P432476235858236980.Spec := by
  intro n
  simp only [A020992, Nat.add_sub_cancel, A020992.P432476235858236980.a, A020992.P12214307085020414331.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A020992

/-! ## A020992.P8449636232541796932

`a(n-1)-floor(a(n-4)-a(n-1))` with `a(0)=0, a(1)=2, a(2)=1, a(3)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A020992.P8449636232541796932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 1, 3] fun n a =>
  a (n - 1) - (a (n - 4) - a (n - 1))

end

end A020992.P8449636232541796932

namespace A020992

/-- `a(n-1)-floor(a(n-4)-a(n-1))` -/
def P8449636232541796932.Spec : Prop :=
  ∀ n, P8449636232541796932.a n = A020992 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8449636232541796932.correct : P8449636232541796932.Spec := by
  sequence_tactic Tactics.keepers_merged [A020992] [A020992.P8449636232541796932.a, A020992.P12214307085020414331.a] []

end A020992

/-! ## A020992.P3813969356920083861

`A001590(n)+∑[A001590(n)]`
-/

namespace A020992.P3813969356920083861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A020992.P3813969356920083861

namespace A020992

/-- `A001590(n)+∑[A001590(n)]` -/
def P3813969356920083861.Spec : Prop :=
  ∀ n, P3813969356920083861.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3813969356920083861.correct : P3813969356920083861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P3813969356920083861.f1, A020992.P3813969356920083861.a, A020992.P12214307085020414331.a] [A001590, A001590.P10373931554695472874.a]

end A020992

/-! ## A020992.P4449181618874028026

`A001590(n)+A000073(n+1)`
-/

namespace A020992.P4449181618874028026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n + A000073 (n + 1)

end

end A020992.P4449181618874028026

namespace A020992

/-- `A001590(n)+A000073(n+1)` -/
def P4449181618874028026.Spec : Prop :=
  ∀ n, P4449181618874028026.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4449181618874028026.correct : P4449181618874028026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P4449181618874028026.a, A020992.P12214307085020414331.a] [A000073, A000073.P7141908421961241923.a, A001590, A001590.P10373931554695472874.a]

end A020992

/-! ## A020992.P13349780934002536710

`A000073(n+1)+Δ[A000073(n)]`
-/

namespace A020992.P13349780934002536710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 1) + (f1 (n + 1) - f1 n)

end

end A020992.P13349780934002536710

namespace A020992

/-- `A000073(n+1)+Δ[A000073(n)]` -/
def P13349780934002536710.Spec : Prop :=
  ∀ n, P13349780934002536710.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13349780934002536710.correct : P13349780934002536710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P13349780934002536710.f1, A020992.P13349780934002536710.a, A020992.P12214307085020414331.a] [A000073, A000073.P7141908421961241923.a]

end A020992

/-! ## A020992.P8430108093757119378

`Δ[A192804(n)]+2*A001590(n)`
-/

namespace A020992.P8430108093757119378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2 * A001590 n

end

end A020992.P8430108093757119378

namespace A020992

/-- `Δ[A192804(n)]+2*A001590(n)` -/
def P8430108093757119378.Spec : Prop :=
  ∀ n, P8430108093757119378.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8430108093757119378.correct : P8430108093757119378.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P8430108093757119378.f1, A020992.P8430108093757119378.a, A020992.P12214307085020414331.a] [A001590, A001590.P10373931554695472874.a, A192804, A192804.P8468806043529360004.a]

end A020992

/-! ## A020992.P15243509994608476437

`A099329(n+1)+A099330(n+1)+A001590(n)`
-/

namespace A020992.P15243509994608476437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099329 (n + 1) + (A099330 (n + 1) + A001590 n)

end

end A020992.P15243509994608476437

namespace A020992

/-- `A099329(n+1)+A099330(n+1)+A001590(n)` -/
def P15243509994608476437.Spec : Prop :=
  ∀ n, P15243509994608476437.a n = A020992 n

end A020992

/-! ## A020992.P17776512127219573604

`A214727(n)-A001590(n+1)`
-/

namespace A020992.P17776512127219573604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214727 n - A001590 (n + 1)

end

end A020992.P17776512127219573604

namespace A020992

/-- `A214727(n)-A001590(n+1)` -/
def P17776512127219573604.Spec : Prop :=
  ∀ n, P17776512127219573604.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17776512127219573604.correct : P17776512127219573604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P17776512127219573604.a, A020992.P12214307085020414331.a] [A001590, A001590.P10373931554695472874.a, A214727, A214727.P11946142167153470616.a]

end A020992

/-! ## A020992.P18137461676751925623

`A354784(n+1)-A000073(n)`
-/

namespace A020992.P18137461676751925623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354784 (n + 1) - A000073 n

end

end A020992.P18137461676751925623

namespace A020992

/-- `A354784(n+1)-A000073(n)` -/
def P18137461676751925623.Spec : Prop :=
  ∀ n, P18137461676751925623.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18137461676751925623.correct : P18137461676751925623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P18137461676751925623.a, A020992.P12214307085020414331.a] [A000073, A000073.P7141908421961241923.a, A354784, A354784.P12902616897900981970.a]

end A020992

/-! ## A020992.P14316320898262424370

`A001590(n)+Δ[A192804(n+1)]`
-/

namespace A020992.P14316320898262424370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n + (f1 (n + 1) - f1 n)

end

end A020992.P14316320898262424370

namespace A020992

/-- `A001590(n)+Δ[A192804(n+1)]` -/
def P14316320898262424370.Spec : Prop :=
  ∀ n, P14316320898262424370.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14316320898262424370.correct : P14316320898262424370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P14316320898262424370.f1, A020992.P14316320898262424370.a, A020992.P12214307085020414331.a] [A001590, A001590.P10373931554695472874.a, A192804, A192804.P8468806043529360004.a]

end A020992

/-! ## A020992.P16483709129188112443

`Δ[A354784(n)]+A354784(n)/2`
-/

namespace A020992.P16483709129188112443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354784 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) + (A354784 n : ℚ) / 2

end

end A020992.P16483709129188112443

namespace A020992

/-- `Δ[A354784(n)]+A354784(n)/2` -/
def P16483709129188112443.Spec : Prop :=
  ∀ n, P16483709129188112443.a n = (A020992 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16483709129188112443.correct : P16483709129188112443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P16483709129188112443.f1, A020992.P16483709129188112443.a, A020992.P12214307085020414331.a] [A354784, A354784.P12902616897900981970.a]

end A020992

/-! ## A020992.P6451325918971412238

`A081172(n)+A214727(n)-A141036(n)`
-/

namespace A020992.P6451325918971412238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081172 n + (A214727 n - A141036 n)

end

end A020992.P6451325918971412238

namespace A020992

/-- `A081172(n)+A214727(n)-A141036(n)` -/
def P6451325918971412238.Spec : Prop :=
  ∀ n, P6451325918971412238.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6451325918971412238.correct : P6451325918971412238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P6451325918971412238.a, A020992.P12214307085020414331.a] [A081172, A081172.P8597232712458185604.a, A141036, A141036.P12016863932233638323.a, A214727, A214727.P11946142167153470616.a]

end A020992

/-! ## A020992.P5926561809020634121

`A001590(n)-(A000213(n)-A214727(n))`
-/

namespace A020992.P5926561809020634121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001590 n - (A000213 n - A214727 n)

end

end A020992.P5926561809020634121

namespace A020992

/-- `A001590(n)-(A000213(n)-A214727(n))` -/
def P5926561809020634121.Spec : Prop :=
  ∀ n, P5926561809020634121.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5926561809020634121.correct : P5926561809020634121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P5926561809020634121.a, A020992.P12214307085020414331.a] [A000213, A000213.P15684087444544399495.a, A001590, A001590.P10373931554695472874.a, A214727, A214727.P11946142167153470616.a]

end A020992

/-! ## A020992.P6543136538658890902

`A000073(n+1)+A275778(n)-A000213(n)`
-/

namespace A020992.P6543136538658890902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 (n + 1) + (A275778 n - A000213 n)

end

end A020992.P6543136538658890902

namespace A020992

/-- `A000073(n+1)+A275778(n)-A000213(n)` -/
def P6543136538658890902.Spec : Prop :=
  ∀ n, P6543136538658890902.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6543136538658890902.correct : P6543136538658890902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P6543136538658890902.a, A020992.P12214307085020414331.a] [A000073, A000073.P7141908421961241923.a, A000213, A000213.P15684087444544399495.a, A275778, A275778.P8831256019444750021.a]

end A020992

/-! ## A020992.P14083839799414778415

`A000073(n)+A214727(n)-A081172(n+1)`
-/

namespace A020992.P14083839799414778415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000073 n + (A214727 n - A081172 (n + 1))

end

end A020992.P14083839799414778415

namespace A020992

/-- `A000073(n)+A214727(n)-A081172(n+1)` -/
def P14083839799414778415.Spec : Prop :=
  ∀ n, P14083839799414778415.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14083839799414778415.correct : P14083839799414778415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P14083839799414778415.a, A020992.P12214307085020414331.a] [A000073, A000073.P7141908421961241923.a, A081172, A081172.P8597232712458185604.a, A214727, A214727.P11946142167153470616.a]

end A020992

/-! ## A020992.P15200009986113151543

`A000213(n+1)+A001590(n)-A081172(n+1)`
-/

namespace A020992.P15200009986113151543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (n + 1) + (A001590 n - A081172 (n + 1))

end

end A020992.P15200009986113151543

namespace A020992

/-- `A000213(n+1)+A001590(n)-A081172(n+1)` -/
def P15200009986113151543.Spec : Prop :=
  ∀ n, P15200009986113151543.a n = A020992 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15200009986113151543.correct : P15200009986113151543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A020992] [A020992.P15200009986113151543.a, A020992.P12214307085020414331.a] [A000213, A000213.P15684087444544399495.a, A001590, A001590.P10373931554695472874.a, A081172, A081172.P8597232712458185604.a]

end A020992

/-!
# A020994: Primes that are both left-truncatable and right-truncatable.

The programs for A020994, there is no canonical definition to state claims against.
-/

/-! ## A020994.P17364941442757129002

`A323396(n+59)`
-/

namespace A020994.P17364941442757129002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323396 (n + 59)

end

end A020994.P17364941442757129002

/-! ## A020994.P17100425855105739223

`∩[A024770(n+1), A024785(n+1)]`
-/

namespace A020994.P17100425855105739223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A020994.P17100425855105739223

/-! ## A020994.P4302415624930241128

`∩[A024770(n+1), A033664(n+1)]`
-/

namespace A020994.P4302415624930241128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033664 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A020994.P4302415624930241128

/-! ## A020994.P483624979743477701

`∩[A024770(n+1), A308711(n+1)]`
-/

namespace A020994.P483624979743477701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308711 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A020994.P483624979743477701

/-! ## A020994.P16162183358514413677

`∩[A024770(n+1), A400420(n+1)]`
-/

namespace A020994.P16162183358514413677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024770 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A020994.P16162183358514413677

/-!
# A020995: Numbers k such that the sum of the digits of Fibonacci(k) is k.

The programs for A020995, there is no canonical definition to state claims against.
-/

/-! ## A020995.P4454662689462710497

`eq[0, A280185(n)]`
-/

namespace A020995.P4454662689462710497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280185 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020995.P4454662689462710497

/-! ## A020995.P3070234405716317004

`eq[n, A004090(n)]`
-/

namespace A020995.P3070234405716317004
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004090 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020995.P3070234405716317004

/-! ## A020995.P17907120090062976083

`A004090(record[gcd(n, A004090(n))])`
-/

namespace A020995.P17907120090062976083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A004090 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004090 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A020995.P17907120090062976083

/-! ## A020995.P4644886093299932408

`record[gcd(A103205(n), A280185(n))]`
-/

namespace A020995.P4644886093299932408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A103205 n) (A280185 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A020995.P4644886093299932408

/-! ## A020995.P11949809653020880258

`∑{digits}[A067515(n+1), #]`
-/

namespace A020995.P11949809653020880258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067515 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A020995.P11949809653020880258

/-!
# A020997: Numbers n such that the sum of the digits of Lucas(n) is n.

The programs for A020997, there is no canonical definition to state claims against.
-/

/-! ## A020997.P6499716722832398408

`eq[n, A139374(n)]`
-/

namespace A020997.P6499716722832398408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139374 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A020997.P6499716722832398408

/-! ## A020997.P3914682954013979682

`lt[A028310(n)%A139374(n), 1]`
-/

namespace A020997.P3914682954013979682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028310 n) (A139374 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A020997.P3914682954013979682

/-!
# A020999: Conjectured number of irreducible multiple zeta values of depth n and weight 3n (confirmed up to n=7).

The programs for A020999, there is no canonical definition to state claims against.
-/

/-! ## A020999.P14432360618746164527

`A008616(A000267(∑[A126042(n)]))`
-/

namespace A020999.P14432360618746164527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126042 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A000267 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A020999.P14432360618746164527

/-! ## A020999.P3761177220034081243

`Δ[A135660(A357884(n+1)+A000204(n+1))]`
-/

namespace A020999.P3761177220034081243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135660 (A357884 (n + 1) + A000204 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A020999.P3761177220034081243

