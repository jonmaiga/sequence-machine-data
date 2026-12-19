import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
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
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A029702: Q(sqrt(n)) has class number 2.

The programs for A029702, there is no canonical definition to state claims against.
-/

/-! ## A029702.P18069502342501682921

`filter[A146209(n+1), A368281(#)]`
-/

namespace A029702.P18069502342501682921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146209 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A368281 (f1 j).toNat = 1) n)

end

end A029702.P18069502342501682921

/-! ## A029702.P8295580232251730651

`A332671(A276985(n+1))+A146209(n+1)`
-/

namespace A029702.P8295580232251730651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332671 (A276985 (n + 1)).toNat + A146209 (n + 1)

end

end A029702.P8295580232251730651

/-! ## A029702.P16537890831419304084

`∩[A276541(n+1), A353866(n+1)]`
-/

namespace A029702.P16537890831419304084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353866 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029702.P16537890831419304084

/-! ## A029702.P14114879337322677066

`∩[A276541(n+1), A357862(n+1)]`
-/

namespace A029702.P14114879337322677066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357862 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029702.P14114879337322677066

/-!
# A029704: Q(sqrt(n)) has class number 4.

The programs for A029704, there is no canonical definition to state claims against.
-/

/-! ## A029704.P4742740895566873675

`eq[A055642(A006567(n+1)), A202053(n+1)]+1`
-/

namespace A029704.P4742740895566873675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A006567 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A029704.P4742740895566873675

/-! ## A029704.P2756378412848468048

`eq[A055642(A124065(n+3)), A202053(n+1)]+1`
-/

namespace A029704.P2756378412848468048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A124065 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A029704.P2756378412848468048

/-!
# A029705: Squarefree n such that Q(sqrt(n)) has class number 5.

The programs for A029705, there is no canonical definition to state claims against.
-/

/-! ## A029705.P11037997380052578970

`eq[5, A202053(A233583(n+1))]`
-/

namespace A029705.P11037997380052578970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202053 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029705.P11037997380052578970

/-!
# A029706: Sum C(n,k)*b(k), k=1..n, where b(k) is given by A001861.

The programs for A029706, there is no canonical definition to state claims against.
-/

/-! ## A029706.P15490518746606296693

`∑[2*A355247(n)]`
-/

namespace A029706.P15490518746606296693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A355247 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029706.P15490518746606296693

/-! ## A029706.P11044890510996057458

`A035009(2+n)-1`
-/

namespace A029706.P11044890510996057458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035009 (2 + n) - 1

end

end A029706.P11044890510996057458

/-! ## A029706.P5443822852428561312

`xor(1, A035009(n+2))`
-/

namespace A029706.P5443822852428561312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A035009 (n + 2))

end

end A029706.P5443822852428561312

/-! ## A029706.P17879752272929970774

`∑[abs(Δ[A035009(1+n)])]`
-/

namespace A029706.P17879752272929970774
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035009 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029706.P17879752272929970774

/-! ## A029706.P8501829392149353411

`2*(A324133(n+2)-1)`
-/

namespace A029706.P8501829392149353411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A324133 (n + 2) - 1)

end

end A029706.P8501829392149353411

/-! ## A029706.P10549382626280946760

`A001861(n+2)/2-1`
-/

namespace A029706.P10549382626280946760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001861 (n + 2) : ℚ) / 2 - 1

end

end A029706.P10549382626280946760

/-! ## A029706.P13886473677985773399

`record[A260196(n)+A035009(n)]`
-/

namespace A029706.P13886473677985773399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n + A035009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029706.P13886473677985773399

/-! ## A029706.P11477926816489081162

`A335975(A027379(n+2))-1`
-/

namespace A029706.P11477926816489081162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335975 (A027379 (n + 2)).toNat - 1

end

end A029706.P11477926816489081162

/-!
# A029707: Numbers k such that the k-th and the (k+1)-st primes are twin primes.

The programs for A029707, the canonical program `A029707.P9008410581696676488` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029707 has offset 1).

The definition of A029707 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A107770, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A029707.P9008410581696676488

`A107770(n+1)-1`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A029707

/-- `A107770(n+1)-1` -/
def P9008410581696676488.Spec : Prop :=
  ∀ n, P9008410581696676488.a n = A029707 (n + 1)

theorem P9008410581696676488.correct : P9008410581696676488.Spec := by
  intro n
  simp only [A029707, Nat.add_sub_cancel]

end A029707

/-! ## A029707.P6085927805768729743

`A155752(1+n)+1`
-/

namespace A029707.P6085927805768729743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155752 (1 + n) + 1

end

end A029707.P6085927805768729743

namespace A029707

/-- `A155752(1+n)+1` -/
def P6085927805768729743.Spec : Prop :=
  ∀ n, P6085927805768729743.a n = A029707 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6085927805768729743.correct : P6085927805768729743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029707] [A029707.P6085927805768729743.a, A029707.P9008410581696676488.a] [A107770, A107770.P11208098202551847983.a, A155752, A155752.P6228689506561445427.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006512, A006512.P8157243218962949380.a, A001359, A001359.P8865495035699438537.a, A077800, A077800.P16009445446139691322.a]

end A029707

/-! ## A029707.P9157915946838587551

`∑[A242767(n+2)]+1`
-/

namespace A029707.P9157915946838587551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242767 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A029707.P9157915946838587551

namespace A029707

/-- `∑[A242767(n+2)]+1` -/
def P9157915946838587551.Spec : Prop :=
  ∀ n, P9157915946838587551.a n = A029707 (n + 1)

end A029707

/-! ## A029707.P17626137522058553033

`A027833(n)+a(n-1)` with `a(0)=2`
-/

namespace A029707.P17626137522058553033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A027833 n + a (n - 1)

end

end A029707.P17626137522058553033

namespace A029707

/-- `A027833(n)+a(n-1)` -/
def P17626137522058553033.Spec : Prop :=
  ∀ n, P17626137522058553033.a n = A029707 (n + 1)

end A029707

/-! ## A029707.P7673767285044770026

`2*record[(n+1)/A001223(n+1)]`
-/

namespace A029707.P7673767285044770026
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A001223 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029707.P7673767285044770026

namespace A029707

/-- `2*record[(n+1)/A001223(n+1)]` -/
def P7673767285044770026.Spec : Prop :=
  ∀ n, P7673767285044770026.a n = (A029707 (n + 1) : ℚ)

end A029707

/-! ## A029707.P7339684877955494109

`A001359(n+1)-A169643(n+1)`
-/

namespace A029707.P7339684877955494109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1) - A169643 (n + 1)

end

end A029707.P7339684877955494109

namespace A029707

/-- `A001359(n+1)-A169643(n+1)` -/
def P7339684877955494109.Spec : Prop :=
  ∀ n, P7339684877955494109.a n = A029707 (n + 1)

end A029707

/-! ## A029707.P9885215812317682858

`eq[2, A001223(n+1)]+1`
-/

namespace A029707.P9885215812317682858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A029707.P9885215812317682858

namespace A029707

/-- `eq[2, A001223(n+1)]+1` -/
def P9885215812317682858.Spec : Prop :=
  ∀ n, (P9885215812317682858.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P15779324082070251961

`A334142(A004277(n))`
-/

namespace A029707.P15779324082070251961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (A004277 n).toNat

end

end A029707.P15779324082070251961

namespace A029707

/-- `A334142(A004277(n))` -/
def P15779324082070251961.Spec : Prop :=
  ∀ n, P15779324082070251961.a n = A029707 (n + 1)

end A029707

/-! ## A029707.P5324288448876129840

`A334142(2*(n+1))-A027833(n+1)`
-/

namespace A029707.P5324288448876129840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (2 * (n + 1)) - A027833 (n + 1)

end

end A029707.P5324288448876129840

namespace A029707

/-- `A334142(2*(n+1))-A027833(n+1)` -/
def P5324288448876129840.Spec : Prop :=
  ∀ n, P5324288448876129840.a n = A029707 (n + 1)

end A029707

/-! ## A029707.P15707887916837691990

`∩[A270192(n+1), A334142(n+1)]`
-/

namespace A029707.P15707887916837691990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270192 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029707.P15707887916837691990

namespace A029707

/-- `∩[A270192(n+1), A334142(n+1)]` -/
def P15707887916837691990.Spec : Prop :=
  ∀ n, (P15707887916837691990.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P8006864935085180214

`∩[A133677(n+1), A334142(n+1)]`
-/

namespace A029707.P8006864935085180214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133677 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334142 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029707.P8006864935085180214

namespace A029707

/-- `∩[A133677(n+1), A334142(n+1)]` -/
def P8006864935085180214.Spec : Prop :=
  ∀ n, (P8006864935085180214.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P8112830819554408778

`eq[2, A075526(n)]`
-/

namespace A029707.P8112830819554408778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P8112830819554408778

namespace A029707

/-- `eq[2, A075526(n)]` -/
def P8112830819554408778.Spec : Prop :=
  ∀ n, (P8112830819554408778.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P2616903221550337678

`eq[2, Δ[A028815(n)]]`
-/

namespace A029707.P2616903221550337678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P2616903221550337678

namespace A029707

/-- `eq[2, Δ[A028815(n)]]` -/
def P2616903221550337678.Spec : Prop :=
  ∀ n, (P2616903221550337678.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P15655898829899661406

`eq[1, A062301(n+1)]`
-/

namespace A029707.P15655898829899661406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062301 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P15655898829899661406

namespace A029707

/-- `eq[1, A062301(n+1)]` -/
def P15655898829899661406.Spec : Prop :=
  ∀ n, (P15655898829899661406.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P14393128074587105087

`eq[1, A237260(n+1)]`
-/

namespace A029707.P14393128074587105087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237260 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P14393128074587105087

namespace A029707

/-- `eq[1, A237260(n+1)]` -/
def P14393128074587105087.Spec : Prop :=
  ∀ n, (P14393128074587105087.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P702625111042734364

`eq[2, A125266(n+1)]`
-/

namespace A029707.P702625111042734364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P702625111042734364

namespace A029707

/-- `eq[2, A125266(n+1)]` -/
def P702625111042734364.Spec : Prop :=
  ∀ n, (P702625111042734364.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P15973493680036458031

`eq[3, A076368(n+1)]`
-/

namespace A029707.P15973493680036458031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P15973493680036458031

namespace A029707

/-- `eq[3, A076368(n+1)]` -/
def P15973493680036458031.Spec : Prop :=
  ∀ n, (P15973493680036458031.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P9292831207926513609

`eq[3, A230846(n+1)]`
-/

namespace A029707.P9292831207926513609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230846 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P9292831207926513609

namespace A029707

/-- `eq[3, A230846(n+1)]` -/
def P9292831207926513609.Spec : Prop :=
  ∀ n, (P9292831207926513609.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P3612455142272895859

`fp[A082462(n+1)]+1`
-/

namespace A029707.P3612455142272895859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082462 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A029707.P3612455142272895859

namespace A029707

/-- `fp[A082462(n+1)]+1` -/
def P3612455142272895859.Spec : Prop :=
  ∀ n, (P3612455142272895859.a n : ℤ) = A029707 (n + 1)

end A029707

/-! ## A029707.P17796688152335189502

`eq[2, A230849(2*n+1)]`
-/

namespace A029707.P17796688152335189502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230849 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029707.P17796688152335189502

namespace A029707

/-- `eq[2, A230849(2*n+1)]` -/
def P17796688152335189502.Spec : Prop :=
  ∀ n, (P17796688152335189502.a n : ℤ) = A029707 (n + 1)

end A029707

/-!
# A029708: Numbers k such that k-2 and k+2 are consecutive primes.

The programs for A029708, there is no canonical definition to state claims against.
-/

/-! ## A029708.P6499607969040322283

`A029710(n+1)+2`
-/

namespace A029708.P6499607969040322283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029710 (n + 1) + 2

end

end A029708.P6499607969040322283

/-! ## A029708.P15288198853572677579

`A031505(n+1)-2`
-/

namespace A029708.P15288198853572677579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031505 (n + 1) - 2

end

end A029708.P15288198853572677579

/-! ## A029708.P6742836034425617259

`3*A157834(n+1)`
-/

namespace A029708.P6742836034425617259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A157834 (n + 1)

end

end A029708.P6742836034425617259

/-! ## A029708.P5697827191537721294

`∑[A053320(n+1)]+5`
-/

namespace A029708.P5697827191537721294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5

end

end A029708.P5697827191537721294

/-! ## A029708.P6578683844286914341

`2*A111981(n+1)+1`
-/

namespace A029708.P6578683844286914341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111981 (n + 1) + 1

end

end A029708.P6578683844286914341

/-! ## A029708.P13498462016202464228

`6*A056956(n+1)+3`
-/

namespace A029708.P13498462016202464228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A056956 (n + 1) + 3

end

end A029708.P13498462016202464228

/-! ## A029708.P17267611566930112475

`A087679(n+1)+A053320(n+1)`
-/

namespace A029708.P17267611566930112475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087679 (n + 1) + A053320 (n + 1)

end

end A029708.P17267611566930112475

/-! ## A029708.P2409567747997762440

`A087679(2+n)`
-/

namespace A029708.P2409567747997762440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087679 (2 + n)

end

end A029708.P2409567747997762440

/-! ## A029708.P15818670052782711259

`2+A015913(2+n)`
-/

namespace A029708.P15818670052782711259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A015913 (2 + n)

end

end A029708.P15818670052782711259

/-! ## A029708.P9177823099225675476

`A046132(2+n)-2`
-/

namespace A029708.P9177823099225675476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046132 (2 + n) - 2

end

end A029708.P9177823099225675476

/-! ## A029708.P13000071299561045607

`ceil(sqrt(A143206(n+2)))`
-/

namespace A029708.P13000071299561045607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A143206 (n + 2) : ℝ)⌉

end

end A029708.P13000071299561045607

/-! ## A029708.P1719909650615566686

`Δ[A172112(n+1)]+2`
-/

namespace A029708.P1719909650615566686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 2

end

end A029708.P1719909650615566686

/-! ## A029708.P10453575398607877634

`2*A088762(n+2)+1`
-/

namespace A029708.P10453575398607877634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088762 (n + 2) + 1

end

end A029708.P10453575398607877634

/-! ## A029708.P8263354186924572211

`A165986(n+2)/2+2`
-/

namespace A029708.P8263354186924572211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165986 (n + 2) : ℚ) / 2 + 2

end

end A029708.P8263354186924572211

/-! ## A029708.P17644560947027485689

`2*(A047847(n+2)+1)+1`
-/

namespace A029708.P17644560947027485689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A047847 (n + 2) + 1) + 1

end

end A029708.P17644560947027485689

/-! ## A029708.P7647459664596811122

`A143206(n+2)/A046132(n+2)+2`
-/

namespace A029708.P7647459664596811122
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143206 (n + 2) : ℚ) / (A046132 (n + 2) : ℚ) + 2

end

end A029708.P7647459664596811122

/-! ## A029708.P993827959302079733

`A172238(n+3)+2`
-/

namespace A029708.P993827959302079733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172238 (n + 3) + 2

end

end A029708.P993827959302079733

/-! ## A029708.P11915996107551879463

`A067830(n+3)-2`
-/

namespace A029708.P11915996107551879463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067830 (n + 3) - 2

end

end A029708.P11915996107551879463

/-! ## A029708.P16020637678555453667

`p?[A056772(n+2)]+2`
-/

namespace A029708.P16020637678555453667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056772 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2

end

end A029708.P16020637678555453667

/-! ## A029708.P1829736778548478811

`A111980(Δ[n²])+2`
-/

namespace A029708.P1829736778548478811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111980 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A029708.P1829736778548478811

/-!
# A029709: Numbers k such that k-th and (k+1)-th primes differ by 4.

The programs for A029709, the canonical program `A029709.P13486042084338906989` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029709 has offset 1).

The definition of A029709 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5419 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029709.P13486042084338906989

`eq[4, A001223(n+1)]+1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029709

/-- `eq[4, A001223(n+1)]+1` -/
def P13486042084338906989.Spec : Prop :=
  ∀ n, (P13486042084338906989.a n : ℤ) = A029709 (n + 1)

theorem P13486042084338906989.correct : P13486042084338906989.Spec := by
  intro n
  simp only [A029709, Nat.add_sub_cancel]

end A029709

/-! ## A029709.P1630477456279109538

`∩[A098015(n+1), A113451(n+1)]`
-/

namespace A029709.P1630477456279109538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098015 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113451 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029709.P1630477456279109538

namespace A029709

/-- `∩[A098015(n+1), A113451(n+1)]` -/
def P1630477456279109538.Spec : Prop :=
  ∀ n, (P1630477456279109538.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P15175409524613378235

`eq[4, A075526(n)]`
-/

namespace A029709.P15175409524613378235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P15175409524613378235

namespace A029709

/-- `eq[4, A075526(n)]` -/
def P15175409524613378235.Spec : Prop :=
  ∀ n, (P15175409524613378235.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P13473427269119387169

`eq[4, Δ[A028815(n)]]`
-/

namespace A029709.P13473427269119387169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P13473427269119387169

namespace A029709

/-- `eq[4, Δ[A028815(n)]]` -/
def P13473427269119387169.Spec : Prop :=
  ∀ n, (P13473427269119387169.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P12924113408153580639

`eq[4, A054541(n+1)]`
-/

namespace A029709.P12924113408153580639
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P12924113408153580639

namespace A029709

/-- `eq[4, A054541(n+1)]` -/
def P12924113408153580639.Spec : Prop :=
  ∀ n, (P12924113408153580639.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P14892036285743463312

`eq[4, A125266(n+1)]`
-/

namespace A029709.P14892036285743463312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P14892036285743463312

namespace A029709

/-- `eq[4, A125266(n+1)]` -/
def P14892036285743463312.Spec : Prop :=
  ∀ n, (P14892036285743463312.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P9179435232773164268

`eq[4, A181346(n+1)]`
-/

namespace A029709.P9179435232773164268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181346 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P9179435232773164268

namespace A029709

/-- `eq[4, A181346(n+1)]` -/
def P9179435232773164268.Spec : Prop :=
  ∀ n, (P9179435232773164268.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P7931063200134779940

`eq[5, A076368(n+1)]`
-/

namespace A029709.P7931063200134779940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076368 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P7931063200134779940

namespace A029709

/-- `eq[5, A076368(n+1)]` -/
def P7931063200134779940.Spec : Prop :=
  ∀ n, (P7931063200134779940.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P2814776614739649006

`eq[5, A230846(n+1)]`
-/

namespace A029709.P2814776614739649006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230846 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P2814776614739649006

namespace A029709

/-- `eq[5, A230846(n+1)]` -/
def P2814776614739649006.Spec : Prop :=
  ∀ n, (P2814776614739649006.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P8015204564366649153

`eq[5, A230847(n+1)]`
-/

namespace A029709.P8015204564366649153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230847 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P8015204564366649153

namespace A029709

/-- `eq[5, A230847(n+1)]` -/
def P8015204564366649153.Spec : Prop :=
  ∀ n, (P8015204564366649153.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P4000314132401226258

`eq[4, Δ[A008578(n+1)]]`
-/

namespace A029709.P4000314132401226258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P4000314132401226258

namespace A029709

/-- `eq[4, Δ[A008578(n+1)]]` -/
def P4000314132401226258.Spec : Prop :=
  ∀ n, (P4000314132401226258.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P15287198270401983123

`eq[12, Δ[A112773(n+1)]]`
-/

namespace A029709.P15287198270401983123
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112773 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P15287198270401983123

namespace A029709

/-- `eq[12, Δ[A112773(n+1)]]` -/
def P15287198270401983123.Spec : Prop :=
  ∀ n, (P15287198270401983123.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P3055783908882718077

`eq[2, A083269(n+1)]+1`
-/

namespace A029709.P3055783908882718077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083269 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A029709.P3055783908882718077

namespace A029709

/-- `eq[2, A083269(n+1)]+1` -/
def P3055783908882718077.Spec : Prop :=
  ∀ n, (P3055783908882718077.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P13447791515427369108

`eq[2, A028334(n+2)]+2`
-/

namespace A029709.P13447791515427369108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028334 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A029709.P13447791515427369108

namespace A029709

/-- `eq[2, A028334(n+2)]+2` -/
def P13447791515427369108.Spec : Prop :=
  ∀ n, (P13447791515427369108.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P8070773967611169947

`eq[4, A230849(2*n+1)]`
-/

namespace A029709.P8070773967611169947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230849 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P8070773967611169947

namespace A029709

/-- `eq[4, A230849(2*n+1)]` -/
def P8070773967611169947.Spec : Prop :=
  ∀ n, (P8070773967611169947.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P14527206726422961408

`eq[1, Δ[A162177(n+1)]-2]`
-/

namespace A029709.P14527206726422961408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P14527206726422961408

namespace A029709

/-- `eq[1, Δ[A162177(n+1)]-2]` -/
def P14527206726422961408.Spec : Prop :=
  ∀ n, (P14527206726422961408.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P15180408635669502967

`eq[2, Δ[A000040(n+1)]-2]+1`
-/

namespace A029709.P15180408635669502967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A029709.P15180408635669502967

namespace A029709

/-- `eq[2, Δ[A000040(n+1)]-2]+1` -/
def P15180408635669502967.Spec : Prop :=
  ∀ n, (P15180408635669502967.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P1003314023341047563

`eq[2, Δ[A000040(n+2)]/2]+2`
-/

namespace A029709.P1003314023341047563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) - f3 n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n + 2

end

end A029709.P1003314023341047563

namespace A029709

/-- `eq[2, Δ[A000040(n+2)]/2]+2` -/
def P1003314023341047563.Spec : Prop :=
  ∀ n, (P1003314023341047563.a n : ℤ) = A029709 (n + 1)

end A029709

/-! ## A029709.P17954417353150548245

`A009056(eq[2, A028334(n+2)])`
-/

namespace A029709.P17954417353150548245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028334 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009056 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A029709.P17954417353150548245

namespace A029709

/-- `A009056(eq[2, A028334(n+2)])` -/
def P17954417353150548245.Spec : Prop :=
  ∀ n, P17954417353150548245.a n = A029709 (n + 1)

end A029709

/-! ## A029709.P16467580164175660254

`eq[2, A001223(A028310(n))-2]`
-/

namespace A029709.P16467580164175660254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A028310 n).toNat - 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029709.P16467580164175660254

namespace A029709

/-- `eq[2, A001223(A028310(n))-2]` -/
def P16467580164175660254.Spec : Prop :=
  ∀ n, (P16467580164175660254.a n : ℤ) = A029709 (n + 1)

end A029709

/-!
# A029710: Primes such that next prime is 4 greater.

The programs for A029710, there is no canonical definition to state claims against.
-/

/-! ## A029710.P12770265218048956061

`A029708(n+1)-2`
-/

namespace A029710.P12770265218048956061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029708 (n + 1) - 2

end

end A029710.P12770265218048956061

/-! ## A029710.P1849771655600216941

`A031505(n+1)-4`
-/

namespace A029710.P1849771655600216941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031505 (n + 1) - 4

end

end A029710.P1849771655600216941

/-! ## A029710.P929442674706595682

`3*A157834(n+1)-2`
-/

namespace A029710.P929442674706595682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A157834 (n + 1) - 2

end

end A029710.P929442674706595682

/-! ## A029710.P5388283574252739788

`∑[A053320(n+1)]+3`
-/

namespace A029710.P5388283574252739788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A029710.P5388283574252739788

/-! ## A029710.P13689854391839725615

`2*A111981(n+1)-1`
-/

namespace A029710.P13689854391839725615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111981 (n + 1) - 1

end

end A029710.P13689854391839725615

/-! ## A029710.P3372615474137759521

`A053320(n+1)+A015913(n+1)`
-/

namespace A029710.P3372615474137759521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053320 (n + 1) + A015913 (n + 1)

end

end A029710.P3372615474137759521

/-! ## A029710.P10065075180733229401

`A015913(2+n)`
-/

namespace A029710.P10065075180733229401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015913 (2 + n)

end

end A029710.P10065075180733229401

/-! ## A029710.P16129547350030615502

`Δ[A172112(n+1)]`
-/

namespace A029710.P16129547350030615502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172112 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029710.P16129547350030615502

/-! ## A029710.P12049686255992729994

`A087679(n+2)-2`
-/

namespace A029710.P12049686255992729994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087679 (n + 2) - 2

end

end A029710.P12049686255992729994

/-! ## A029710.P15138220325659996748

`A046132(n+2)-4`
-/

namespace A029710.P15138220325659996748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046132 (n + 2) - 4

end

end A029710.P15138220325659996748

/-! ## A029710.P5030590210910560833

`A165986(n+2)/2`
-/

namespace A029710.P5030590210910560833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165986 (n + 2) : ℚ) / 2

end

end A029710.P5030590210910560833

/-! ## A029710.P5174103475120694440

`2*A047847(n+2)+1`
-/

namespace A029710.P5174103475120694440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047847 (n + 2) + 1

end

end A029710.P5174103475120694440

/-! ## A029710.P10927673543723950409

`2*A088762(n+2)-1`
-/

namespace A029710.P10927673543723950409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088762 (n + 2) - 1

end

end A029710.P10927673543723950409

/-! ## A029710.P2891810258254361962

`ceil(sqrt(A143206(n+2)))-2`
-/

namespace A029710.P2891810258254361962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A143206 (n + 2) : ℝ)⌉ - 2

end

end A029710.P2891810258254361962

/-! ## A029710.P5146414036500223449

`A088762(n+2)+A047847(n+2)`
-/

namespace A029710.P5146414036500223449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088762 (n + 2) + A047847 (n + 2)

end

end A029710.P5146414036500223449

/-! ## A029710.P15280043153384675975

`A172112(n+2)-A172112(n+1)`
-/

namespace A029710.P15280043153384675975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172112 (n + 2) - A172112 (n + 1)

end

end A029710.P15280043153384675975

/-! ## A029710.P10808074636951422382

`A143206(n+2)/A031505(n+1)`
-/

namespace A029710.P10808074636951422382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143206 (n + 2) : ℚ) / (A031505 (n + 1) : ℚ)

end

end A029710.P10808074636951422382

/-! ## A029710.P12755702948676912192

`A143206(n+2)/A046132(n+2)`
-/

namespace A029710.P12755702948676912192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A143206 (n + 2) : ℚ) / (A046132 (n + 2) : ℚ)

end

end A029710.P12755702948676912192

/-! ## A029710.P4536603829478716534

`A056956(n+1)+A157834(n+1)+A047847(n+2)`
-/

namespace A029710.P4536603829478716534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056956 (n + 1) + (A157834 (n + 1) + A047847 (n + 2))

end

end A029710.P4536603829478716534

/-! ## A029710.P16940870471539184947

`A172238(n+3)`
-/

namespace A029710.P16940870471539184947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172238 (n + 3)

end

end A029710.P16940870471539184947

/-! ## A029710.P11022582948727298407

`p?[p?[a(n-1)+3]-4]` with `a(0)=2`
-/

namespace A029710.P11022582948727298407
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A029710.P11022582948727298407

/-!
# A029711: a(n) = n^(n+1) + (n-1)^2.

The programs for A029711, the canonical program `A029711.P15920591540948397863` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029711 has offset 0).

The definition of A029711 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^(n+1)+(n-1)²` (program `A029711.P15920591540948397863`, by `A029711.P15920591540948397863.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A029711.P15920591540948397863

`n^(n+1)+(n-1)²`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029711

/-- `n^(n+1)+(n-1)²` -/
def P15920591540948397863.Spec : Prop :=
  ∀ n, P15920591540948397863.a n = A029711 n

theorem P15920591540948397863.correct : P15920591540948397863.Spec := by
  intro n
  simp only [A029711]

end A029711

/-!
# A029712: PDan numbers: numbers n of the form 3^A * 5^B * 7^C * 11^D with n+-2 and n+-4 prime.

The programs for A029712, there is no canonical definition to state claims against.
-/

/-! ## A029712.P15790813585095939871

`filter[A173037(n+1), A393834(#)]`
-/

namespace A029712.P15790813585095939871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173037 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A393834 (f1 j).toNat = 1) n)

end

end A029712.P15790813585095939871

/-! ## A029712.P12813543540503316021

`A173037(eq[A280586(n), A338868(n+1)])`
-/

namespace A029712.P12813543540503316021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280586 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338868 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173037 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029712.P12813543540503316021

/-!
# A029713: Theta series of 6-dimensional 8-modular lattice of minimal norm 4.

The programs for A029713, there is no canonical definition to state claims against.
-/

/-! ## A029713.P14681154425357992723

`and(A101418(2*n+1), A101418(A101399(n)))`
-/

namespace A029713.P14681154425357992723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A101418 (2 * n + 1)) (A101418 (A101399 n).toNat)

end

end A029713.P14681154425357992723

/-!
# A029714: a(n) = Sum_{k divides 3^n} S(k), where S is the Kempner function A002034.

The programs for A029714, the canonical program `A029714.P5145015103366028874` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029714 has offset 0).

The definition of A029714 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029714.P5145015103366028874

`∑[A007844(n)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029714

/-- `∑[A007844(n)]` -/
def P5145015103366028874.Spec : Prop :=
  ∀ n, P5145015103366028874.a n = A029714 n

theorem P5145015103366028874.correct : P5145015103366028874.Spec := by
  intro n
  simp only [A029714]

end A029714

/-! ## A029714.P1919280715716938724

`∑[A080579(n+1)-n]-n`
-/

namespace A029714.P1919280715716938724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080579 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A029714.P1919280715716938724

namespace A029714

/-- `∑[A080579(n+1)-n]-n` -/
def P1919280715716938724.Spec : Prop :=
  ∀ n, P1919280715716938724.a n = A029714 n

end A029714

/-! ## A029714.P11620496030297136190

`3*A120503(n)+a(n-1)` with `a(0)=1`
-/

namespace A029714.P11620496030297136190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * A120503 n + a (n - 1)

end

end A029714.P11620496030297136190

namespace A029714

/-- `3*A120503(n)+a(n-1)` -/
def P11620496030297136190.Spec : Prop :=
  ∀ n, P11620496030297136190.a n = A029714 n

end A029714

/-! ## A029714.P18376307716895000722

`A007844(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A029714.P18376307716895000722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007844 n + a (A023443 n).toNat

end

end A029714.P18376307716895000722

namespace A029714

/-- `A007844(n)+a(A023443(n))` -/
def P18376307716895000722.Spec : Prop :=
  ∀ n, P18376307716895000722.a n = A029714 n

end A029714

/-! ## A029714.P13631701307526323206

`a(n-1)-A007844(n)*A057428(n)` with `a(0)=1`
-/

namespace A029714.P13631701307526323206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A007844 n * A057428 n

end

end A029714.P13631701307526323206

namespace A029714

/-- `a(n-1)-A007844(n)*A057428(n)` -/
def P13631701307526323206.Spec : Prop :=
  ∀ n, P13631701307526323206.a n = A029714 n

end A029714

/-! ## A029714.P18155763686659343111

`A327625(a(n-1))+A007844(n)` with `a(0)=1`
-/

namespace A029714.P18155763686659343111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A327625 (a (n - 1)).toNat + A007844 n

end

end A029714.P18155763686659343111

namespace A029714

/-- `A327625(a(n-1))+A007844(n)` -/
def P18155763686659343111.Spec : Prop :=
  ∀ n, P18155763686659343111.a n = A029714 n

end A029714

/-! ## A029714.P907016268536145209

`A007844(n)+a(A002262(A027379(n)))` with `a(0)=1`
-/

namespace A029714.P907016268536145209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A007844 n + a (A002262 (A027379 n).toNat).toNat

end

end A029714.P907016268536145209

namespace A029714

/-- `A007844(n)+a(A002262(A027379(n)))` -/
def P907016268536145209.Spec : Prop :=
  ∀ n, P907016268536145209.a n = A029714 n

end A029714

/-!
# A029715: a(n) = Sum_{k divides 2^n} S(k), where S is the Kempner function A002034.

The programs for A029715, the canonical program `A029715.P4140309927833293615` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029715 has offset 0).

The definition of A029715 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029715.P2121076608744453847

`∑[comp[a(floor(n/2))+n]-n]` with `a(0)=0, a(1)=2`
-/

namespace A029715.P2121076608744453847
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029715.P2121076608744453847

namespace A029715

/-- `∑[comp[a(floor(n/2))+n]-n]` -/
def P2121076608744453847.Spec : Prop :=
  ∀ n, P2121076608744453847.a n = A029715 n

end A029715

/-! ## A029715.P7831336631930614835

`∑[comp[a(n-1)+val(n, 2)]-n]+1` with `a(0)=1`
-/

namespace A029715.P7831336631930614835
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + SequenceMachineLib.valuation n 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A029715.P7831336631930614835

namespace A029715

/-- `∑[comp[a(n-1)+val(n, 2)]-n]+1` -/
def P7831336631930614835.Spec : Prop :=
  ∀ n, P7831336631930614835.a n = A029715 n

end A029715

/-! ## A029715.P18149054756957845922

`comp[a(floor(n/2))+n]-(n-a(n-1))` with `a(0)=1`
-/

namespace A029715.P18149054756957845922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 ⌊(n : ℚ) / 2⌋.toNat + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - ((n : ℤ) - a (n - 1))

end

end A029715.P18149054756957845922

namespace A029715

/-- `comp[a(floor(n/2))+n]-(n-a(n-1))` -/
def P18149054756957845922.Spec : Prop :=
  ∀ n, P18149054756957845922.a n = A029715 n

end A029715

/-! ## A029715.P4140309927833293615

`∑[A007843(n)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A029715

/-- `∑[A007843(n)]` -/
def P4140309927833293615.Spec : Prop :=
  ∀ n, P4140309927833293615.a n = A029715 n

theorem P4140309927833293615.correct : P4140309927833293615.Spec := by
  intro n
  simp only [A029715]

end A029715

/-! ## A029715.P15714692758986978669

`∑[2*A046699(n+1)]-1`
-/

namespace A029715.P15714692758986978669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A029715.P15714692758986978669

namespace A029715

/-- `∑[2*A046699(n+1)]-1` -/
def P15714692758986978669.Spec : Prop :=
  ∀ n, P15714692758986978669.a n = A029715 n

end A029715

/-! ## A029715.P2244880216337888261

`∑[A080578(n+1)-n]-n`
-/

namespace A029715.P2244880216337888261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080578 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A029715.P2244880216337888261

namespace A029715

/-- `∑[A080578(n+1)-n]-n` -/
def P2244880216337888261.Spec : Prop :=
  ∀ n, P2244880216337888261.a n = A029715 n

end A029715

/-! ## A029715.P13053442949050696891

`a(n-1)+A100661(n)+n` with `a(0)=1`
-/

namespace A029715.P13053442949050696891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A100661 n + (n : ℤ))

end

end A029715.P13053442949050696891

namespace A029715

/-- `a(n-1)+A100661(n)+n` -/
def P13053442949050696891.Spec : Prop :=
  ∀ n, P13053442949050696891.a n = A029715 n

end A029715

/-! ## A029715.P17241834647312595829

`∑[A005843(A046699(n+1))]-1`
-/

namespace A029715.P17241834647312595829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A046699 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A029715.P17241834647312595829

namespace A029715

/-- `∑[A005843(A046699(n+1))]-1` -/
def P17241834647312595829.Spec : Prop :=
  ∀ n, P17241834647312595829.a n = A029715 n

end A029715

/-! ## A029715.P1873205787930445980

`∑[A080578(n+1)]-A000096(n)`
-/

namespace A029715.P1873205787930445980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080578 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000096 n

end

end A029715.P1873205787930445980

namespace A029715

/-- `∑[A080578(n+1)]-A000096(n)` -/
def P1873205787930445980.Spec : Prop :=
  ∀ n, P1873205787930445980.a n = A029715 n

end A029715

/-! ## A029715.P849300175961523610

`∑[A046699(A080578(n+1))]`
-/

namespace A029715.P849300175961523610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046699 (A080578 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029715.P849300175961523610

namespace A029715

/-- `∑[A046699(A080578(n+1))]` -/
def P849300175961523610.Spec : Prop :=
  ∀ n, P849300175961523610.a n = A029715 n

end A029715

/-! ## A029715.P11507032630335985803

`∑[record[1-A213714(n)+n]-n]`
-/

namespace A029715.P11507032630335985803
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A213714 n + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029715.P11507032630335985803

namespace A029715

/-- `∑[record[1-A213714(n)+n]-n]` -/
def P11507032630335985803.Spec : Prop :=
  ∀ n, P11507032630335985803.a n = A029715 n

end A029715

/-! ## A029715.P9306877404549513340

`A004273(∑[A046699(n+1)])`
-/

namespace A029715.P9306877404549513340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046699 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A029715.P9306877404549513340

namespace A029715

/-- `A004273(∑[A046699(n+1)])` -/
def P9306877404549513340.Spec : Prop :=
  ∀ n, P9306877404549513340.a n = A029715 n

end A029715

/-!
# A029716: Partial sums of Kempner numbers A002034.

The programs for A029716, there is no canonical definition to state claims against.
-/

/-! ## A029716.P4981168008899890963

`∑[A002034(1+n)]`
-/

namespace A029716.P4981168008899890963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P4981168008899890963

/-! ## A029716.P7085632486810596409

`∑[A064760(1+n)]+1`
-/

namespace A029716.P7085632486810596409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064760 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A029716.P7085632486810596409

/-! ## A029716.P12106742714156889360

`∑[A122416(1+n)-1]`
-/

namespace A029716.P12106742714156889360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122416 (1 + n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P12106742714156889360

/-! ## A029716.P676112796243070510

`∑[∑[A029717(C(2, n)+n)]]`
-/

namespace A029716.P676112796243070510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029717 (Nat.choose 2 n + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P676112796243070510

/-! ## A029716.P17232090988847861943

`∑[A061243(1+n)-(n+1)]`
-/

namespace A029716.P17232090988847861943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061243 (1 + n) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P17232090988847861943

/-! ## A029716.P2248303013330836194

`∑[A029717(n)+a(n-1)]` with `a(0)=1`
-/

namespace A029716.P2248303013330836194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A029717 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P2248303013330836194

/-! ## A029716.P7571639728936359725

`∑[1-A072480(n+1)+n]+1`
-/

namespace A029716.P7571639728936359725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A072480 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A029716.P7571639728936359725

/-! ## A029716.P14375906662397520206

`∑[∑[A029717(A028310(n))]]`
-/

namespace A029716.P14375906662397520206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029717 (A028310 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P14375906662397520206

/-! ## A029716.P9198570538419117174

`∑[A057108(n+1)+A006530(n+1)]`
-/

namespace A029716.P9198570538419117174
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057108 (n + 1) + A006530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P9198570538419117174

/-! ## A029716.P15593806835054264444

`∑[A034699(n+1)-A057110(n+1)]`
-/

namespace A029716.P15593806835054264444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 1) - A057110 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P15593806835054264444

/-! ## A029716.P16292967586737112592

`∑[A345931(n+1)*A345932(n+1)]`
-/

namespace A029716.P16292967586737112592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345931 (n + 1) * A345932 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P16292967586737112592

/-! ## A029716.P4184139800713608866

`a(n-1)+A002034(n+1)-A007814(A007843(n)+1)` with `a(0)=1`
-/

namespace A029716.P4184139800713608866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A002034 (n + 1) - A007814 (A007843 n + 1).toNat)

end

end A029716.P4184139800713608866

/-! ## A029716.P13210915334480956090

`∑[A002260(A061243(n+1)+∑[n])]`
-/

namespace A029716.P13210915334480956090
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A061243 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P13210915334480956090

/-! ## A029716.P5831287281274900055

`∑[A002024(C(A122416(n+1), 2))]`
-/

namespace A029716.P5831287281274900055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (Nat.choose (A122416 (n + 1)).toNat 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029716.P5831287281274900055

/-!
# A029717: First differences of Kempner numbers A002034.

The programs for A029717, there is no canonical definition to state claims against.
-/

/-! ## A029717.P9293118242188126960

`Δ[A028310(n)-A072480(n+1)]`
-/

namespace A029717.P9293118242188126960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - A072480 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029717.P9293118242188126960

/-! ## A029717.P15232135396463463651

`Δ[A057108(n+1)+A006530(n+1)]`
-/

namespace A029717.P15232135396463463651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057108 (n + 1) + A006530 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029717.P15232135396463463651

/-! ## A029717.P17254740503671777778

`Δ[A034699(n+1)-A057110(n+1)]`
-/

namespace A029717.P17254740503671777778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034699 (n + 1) - A057110 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029717.P17254740503671777778

/-! ## A029717.P14951220654542849899

`Δ[A002034(1+n)]`
-/

namespace A029717.P14951220654542849899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029717.P14951220654542849899

/-! ## A029717.P6104326447845596603

`Δ[A122416(1+n)]`
-/

namespace A029717.P6104326447845596603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122416 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029717.P6104326447845596603

/-! ## A029717.P5412630269497911606

`Δ[A061243(n+1)]-1`
-/

namespace A029717.P5412630269497911606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061243 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A029717.P5412630269497911606

/-! ## A029717.P12880911088275632500

`Δ[A028310(A064760(n+1))]`
-/

namespace A029717.P12880911088275632500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A064760 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029717.P12880911088275632500

/-! ## A029717.P17286448247361128381

`Δ[A064760(n+1)+A000007(n)]`
-/

namespace A029717.P17286448247361128381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064760 (n + 1) + A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029717.P17286448247361128381

/-! ## A029717.P13642890882194193334

`A002034(n+2)-A002034(n+1)`
-/

namespace A029717.P13642890882194193334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (n + 2) - A002034 (n + 1)

end

end A029717.P13642890882194193334

/-! ## A029717.P13222785865436801027

`A122416(n+2)-A122416(n+1)`
-/

namespace A029717.P13222785865436801027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122416 (n + 2) - A122416 (n + 1)

end

end A029717.P13222785865436801027

/-! ## A029717.P16495866552633621364

`A061243(n+2)-(A061243(n+1)+1)`
-/

namespace A029717.P16495866552633621364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061243 (n + 2) - (A061243 (n + 1) + 1)

end

end A029717.P16495866552633621364

/-! ## A029717.P3153141625478313365

`A061243(n+2)-A020725(A061243(n+1))`
-/

namespace A029717.P3153141625478313365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061243 (n + 2) - A020725 (A061243 (n + 1)).toNat

end

end A029717.P3153141625478313365

/-!
# A029718: Numbers of form 2x^2 + 2xy + 3y^2.

The programs for A029718, there is no canonical definition to state claims against.
-/

/-! ## A029718.P10410368403854858137

`lt[0, A028586(n)]`
-/

namespace A029718.P10410368403854858137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028586 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029718.P10410368403854858137

/-! ## A029718.P9518968900334590382

`eq[0, A000038(A028586(n)²)]`
-/

namespace A029718.P9518968900334590382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A028586 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029718.P9518968900334590382

/-! ## A029718.P9996153315994115836

`eq[0, A028586(A028586(n)²)]`
-/

namespace A029718.P9996153315994115836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028586 (A028586 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029718.P9996153315994115836

/-! ## A029718.P16371332837436364901

`eq[2, A040001(2*A028586(n))]`
-/

namespace A029718.P16371332837436364901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (2 * A028586 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029718.P16371332837436364901

/-! ## A029718.P11063854407041103130

`eq[A040000(n), A040001(A028586(n))]`
-/

namespace A029718.P11063854407041103130
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A028586 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029718.P11063854407041103130

/-! ## A029718.P5039507702571377379

`lt[0, A033718(2*n)]`
-/

namespace A029718.P5039507702571377379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033718 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029718.P5039507702571377379

/-! ## A029718.P16322556154037173721

`lt[1, A033718(n+n)+1]`
-/

namespace A029718.P16322556154037173721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033718 (n + n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029718.P16322556154037173721

/-! ## A029718.P4500940493203943158

`record[A025480(A020669(n+1))]`
-/

namespace A029718.P4500940493203943158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A020669 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029718.P4500940493203943158

/-! ## A029718.P6760978514231462059

`eq[A046698(A033718(2*n)²), A046698(n+1)]`
-/

namespace A029718.P6760978514231462059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046698 (A033718 (2 * n) ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046698 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029718.P6760978514231462059

/-! ## A029718.P3718721125242060694

`eq[A107393(A033718(2*n)²), A107393(2*n)]`
-/

namespace A029718.P3718721125242060694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (A033718 (2 * n) ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029718.P3718721125242060694

/-! ## A029718.P2853993614181989657

`eq[A046698(A033718(3*n)), A046698(n+1)]`
-/

namespace A029718.P2853993614181989657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046698 (A033718 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046698 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029718.P2853993614181989657

/-! ## A029718.P7002214854180602003

`eq[A107393(A033718(3*n)), A107393(2*n)]`
-/

namespace A029718.P7002214854180602003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (A033718 (3 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107393 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029718.P7002214854180602003

/-!
# A029720: Theta series of 8-dimensional strongly 6-modular lattice O(6) with minimal norm 3.

The programs for A029720, there is no canonical definition to state claims against.
-/

/-! ## A029720.P1366793882470460395

`∑{d}[A135806(n), #%4]`
-/

namespace A029720.P1366793882470460395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135806 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d % 4

end

end A029720.P1366793882470460395

/-! ## A029720.P16826893334788029376

`and(A151217(n)², A083787(n+1))`
-/

namespace A029720.P16826893334788029376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A151217 n ^ 2) (A083787 (n + 1))

end

end A029720.P16826893334788029376

/-! ## A029720.P10755156602458271979

`record[A000005(A190152(n))]*A190165(n)`
-/

namespace A029720.P10755156602458271979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A190152 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A190165 n

end

end A029720.P10755156602458271979

/-!
# A029724: Odd numbers congruent to 7 mod 8 such that (2^(h(-n)+2)-n) is a square, where h(-n) is the class number.

The programs for A029724, there is no canonical definition to state claims against.
-/

/-! ## A029724.P8876539625059012226

`4*∑[A005811(A045780(n+1))]+3`
-/

namespace A029724.P8876539625059012226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A045780 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f1 j) + 3

end

end A029724.P8876539625059012226

/-! ## A029724.P2548883318470247250

`A004767(∑[A005811(A045780(n+1))])`
-/

namespace A029724.P2548883318470247250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (A045780 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A029724.P2548883318470247250

/-! ## A029724.P10219749153971952930

`A004771(eq[A000523(n+1), A261104(n)])`
-/

namespace A029724.P10219749153971952930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004771 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029724.P10219749153971952930

/-! ## A029724.P13209264455985475827

`record[or(7, A000005(A338520(n+1)))]`
-/

namespace A029724.P13209264455985475827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 7 (A000005 (A338520 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029724.P13209264455985475827

/-!
# A029725: Number of distinct subgroups of alternating group A_n, counting conjugates as distinct.

The programs for A029725, there is no canonical definition to state claims against.
-/

/-! ## A029725.P6876129051019526108

`∏{p}[(1-A007146(n+1))², #]`
-/

namespace A029725.P6876129051019526108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A007146 (n + 1)) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A029725.P6876129051019526108

/-! ## A029725.P5346617725520509584

`A124156(∑{d}[A294293(n), #])`
-/

namespace A029725.P5346617725520509584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294293 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124156 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A029725.P5346617725520509584

/-! ## A029725.P3069033010115313460

`A248610(∏[∑[A005916(n)]])`
-/

namespace A029725.P3069033010115313460
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005916 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248610 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A029725.P3069033010115313460

/-!
# A029727: Complete list of solutions to y^2 = x^3 + 17; sequence gives y values.

The programs for A029727, there is no canonical definition to state claims against.
-/

/-! ## A029727.P1795455493320556122

`A124451(C(2, C(3, n²))+n)`
-/

namespace A029727.P1795455493320556122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124451 (Nat.choose 2 (Nat.choose 3 (n ^ 2)) + n)

end

end A029727.P1795455493320556122

/-! ## A029727.P15932854429103332014

`record[A124451(ceil(xor(1, n)/2)+1)]`
-/

namespace A029727.P15932854429103332014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124451 (⌈(Nat.xor 1 n : ℚ) / 2⌉ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029727.P15932854429103332014

/-! ## A029727.P7924624633531604719

`A124451(n+1)+floor(acot(n-1))`
-/

namespace A029727.P7924624633531604719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124451 (n + 1) + ⌊SequenceMachineLib.acot ((n : ℤ) - 1 : ℝ)⌋

end

end A029727.P7924624633531604719

/-! ## A029727.P5065869185198581288

`record[A124451(Δ[ceil(n²/12)]+1)]`
-/

namespace A029727.P5065869185198581288
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 12⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124451 (f2 (n + 1) - f2 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029727.P5065869185198581288

/-!
# A029728: Complete list of solutions to y^2 = x^3 + 17; sequence gives x values.

The programs for A029728, there is no canonical definition to state claims against.
-/

/-! ## A029728.P16743341463753927120

`A124439(C(2, C(3, n²))+n)`
-/

namespace A029728.P16743341463753927120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124439 (Nat.choose 2 (Nat.choose 3 (n ^ 2)) + n)

end

end A029728.P16743341463753927120

/-! ## A029728.P17498292088264504138

`xor(char[n^5], A124439(n+1))`
-/

namespace A029728.P17498292088264504138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 5

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A124439 (n + 1))

end

end A029728.P17498292088264504138

/-! ## A029728.P16177337819781532834

`record[A124439(ceil(xor(1, n)/2)+1)]`
-/

namespace A029728.P16177337819781532834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124439 (⌈(Nat.xor 1 n : ℚ) / 2⌉ + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029728.P16177337819781532834

/-! ## A029728.P15254450663699054683

`record[A124439(Δ[ceil(n²/12)]+1)]`
-/

namespace A029728.P15254450663699054683
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℚ) / 12⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124439 (f2 (n + 1) - f2 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029728.P15254450663699054683

/-!
# A029730: Numbers that are palindromic in base 16.

The programs for A029730, there is no canonical definition to state claims against.
-/

/-! ## A029730.P15694185555731892638

`eq[0, A055965(n)]`
-/

namespace A029730.P15694185555731892638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055965 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029730.P15694185555731892638

/-! ## A029730.P6456221268203998756

`eq[n, A056962(n)]`
-/

namespace A029730.P6456221268203998756
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056962 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029730.P6456221268203998756

/-! ## A029730.P16973565729473142544

`eq[2*n, A055964(n)]`
-/

namespace A029730.P16973565729473142544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055964 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029730.P16973565729473142544

/-! ## A029730.P4106731047790098410

`lt[(A005408(n)-A055964(n))², 2]`
-/

namespace A029730.P4106731047790098410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A005408 n - A055964 n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A029730.P4106731047790098410

/-! ## A029730.P9244763876409813887

`lt[A000010(abs(n-A056962(n))+1), 2]`
-/

namespace A029730.P9244763876409813887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (|(n : ℤ) - A056962 n| + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A029730.P9244763876409813887

/-! ## A029730.P15551830671220501990

`lt[(n-A056962(n))², A000010(n+1)]`
-/

namespace A029730.P15551830671220501990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A056962 n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A029730.P15551830671220501990

/-! ## A029730.P8530688863571700425

`eq[n, A055964(A004525(n))]/2`
-/

namespace A029730.P8530688863571700425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055964 (A004525 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A029730.P8530688863571700425

/-! ## A029730.P11795461608603641971

`eq[n, A004525(A055964(n))]`
-/

namespace A029730.P11795461608603641971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A055964 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029730.P11795461608603641971

/-! ## A029730.P10645278446230208070

`eq[A004277(n), A004277(A055964(n)-n)]`
-/

namespace A029730.P10645278446230208070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A055964 n - (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029730.P10645278446230208070

/-! ## A029730.P11949417282354233002

`A297289(A028310(n))%A024537(n)`
-/

namespace A029730.P11949417282354233002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A297289 (A028310 n).toNat) (A024537 n)

end

end A029730.P11949417282354233002

/-! ## A029730.P7992985530653356437

`A297289(A028310(n))-A065803(A293514(n+1))`
-/

namespace A029730.P7992985530653356437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297289 (A028310 n).toNat - A065803 (A293514 (n + 1)).toNat

end

end A029730.P7992985530653356437

/-!
# A029731: Palindromic in bases 10 and 16.

The programs for A029731, there is no canonical definition to state claims against.
-/

/-! ## A029731.P3463022580486667035

`∩[A002113(n+1), A029730(n+1)]`
-/

namespace A029731.P3463022580486667035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029730 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029731.P3463022580486667035

/-! ## A029731.P13078902665648462842

`eq[n, A056962(A004086(n))]`
-/

namespace A029731.P13078902665648462842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056962 (A004086 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029731.P13078902665648462842

/-! ## A029731.P15476407489203728275

`eq[n, A261423(A056962(n))]`
-/

namespace A029731.P15476407489203728275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261423 (A056962 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029731.P15476407489203728275

/-! ## A029731.P18213243424104560101

`eq[n, A056962(A262038(n))]`
-/

namespace A029731.P18213243424104560101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056962 (A262038 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029731.P18213243424104560101

/-! ## A029731.P2399964002540333178

`eq[n, A056962(A331472(n))]`
-/

namespace A029731.P2399964002540333178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056962 (A331472 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029731.P2399964002540333178

/-!
# A029732: Palindromic primes in base 16 (or hexadecimal), but written here in base 10.

The programs for A029732, there is no canonical definition to state claims against.
-/

/-! ## A029732.P2729444449616040472

`p?[A029730(n+1)]`
-/

namespace A029732.P2729444449616040472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029730 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A029732.P2729444449616040472

/-! ## A029732.P12400487545732458292

`∩[A029730(n+1), A049569(n+1)]`
-/

namespace A029732.P12400487545732458292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029730 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049569 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029732.P12400487545732458292

/-! ## A029732.P9455672102976780817

`∩[A029730(n+1), A216885(n+1)]`
-/

namespace A029732.P9455672102976780817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029730 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216885 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029732.P9455672102976780817

/-! ## A029732.P13816839399854599041

`∩[A000040(n+1), A029730(n+1)]`
-/

namespace A029732.P13816839399854599041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029730 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029732.P13816839399854599041

/-! ## A029732.P8117973788837661725

`filter[A029730(n+2), A010051(#)]`
-/

namespace A029732.P8117973788837661725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029730 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A029732.P8117973788837661725

/-!
# A029733: Numbers k such that k^2 is palindromic in base 16.

The programs for A029733, there is no canonical definition to state claims against.
-/

/-! ## A029733.P10327226373677522273

`sqrt(A029734(1+n))`
-/

namespace A029733.P10327226373677522273
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029734 (1 + n) : ℝ)

end

end A029733.P10327226373677522273

/-! ## A029733.P11695420443034268877

`col(2*A029734(n+1))`
-/

namespace A029733.P11695420443034268877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (2 * A029734 (n + 1)).toNat

end

end A029733.P11695420443034268877

/-! ## A029733.P5087962491391227171

`record[sqrt(A029734(ceil(C(or(1, n), n)/2)))]`
-/

namespace A029733.P5087962491391227171
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029734 ⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉.toNat : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029733.P5087962491391227171

/-! ## A029733.P605293489044588166

`A029734(A000027(n+1))^(1/2)`
-/

namespace A029733.P605293489044588166
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029734 (A000027 (n + 1)).toNat : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A029733.P605293489044588166

/-! ## A029733.P4900812018939387112

`A029734(A028242(2*n))^(1/2)`
-/

namespace A029733.P4900812018939387112
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029734 (A028242 (2 * n)).toNat : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A029733.P4900812018939387112

/-!
# A029734: Palindromic squares in base 16.

The programs for A029734, there is no canonical definition to state claims against.
-/

/-! ## A029734.P4521348476060890589

`A029733(1+n)²`
-/

namespace A029734.P4521348476060890589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029733 (1 + n) ^ 2

end

end A029734.P4521348476060890589

/-! ## A029734.P2811413666654229585

`A029733(n+1)^2`
-/

namespace A029734.P2811413666654229585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029733 (n + 1) ^ 2

end

end A029734.P2811413666654229585

/-! ## A029734.P12192799860643739169

`record[A029733(A126759(n))²]`
-/

namespace A029734.P12192799860643739169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029733 (A126759 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029734.P12192799860643739169

/-! ## A029734.P13518538249938787612

`record[A029733(A152271(n))²]`
-/

namespace A029734.P13518538249938787612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029733 (A152271 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029734.P13518538249938787612

/-! ## A029734.P5718251232357944638

`record[A029733(A152271(n))]*A029733(n+1)`
-/

namespace A029734.P5718251232357944638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029733 (A152271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A029733 (n + 1)

end

end A029734.P5718251232357944638

/-! ## A029734.P2923648425416479099

`A029733(A000027(n+1))*A029733(n+1)`
-/

namespace A029734.P2923648425416479099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029733 (A000027 (n + 1)).toNat * A029733 (n + 1)

end

end A029734.P2923648425416479099

/-!
# A029735: Numbers k such that k^3 is palindromic in base 16.

The programs for A029735, there is no canonical definition to state claims against.
-/

/-! ## A029735.P4311476734928920882

`A029736(n+1)^(1/3)`
-/

namespace A029735.P4311476734928920882
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029736 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A029735.P4311476734928920882

/-! ## A029735.P2163517149560133813

`A102489(A256495(n+1))`
-/

namespace A029735.P2163517149560133813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102489 (A256495 (n + 1)).toNat

end

end A029735.P2163517149560133813

/-! ## A029735.P6008048487685193066

`A102489(A087988(n+1))`
-/

namespace A029735.P6008048487685193066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102489 (A087988 (n + 1)).toNat

end

end A029735.P6008048487685193066

/-!
# A029736: Palindromic cubes in base 16.

The programs for A029736, there is no canonical definition to state claims against.
-/

/-! ## A029736.P10366872832750428515

`A029735(n+1)^3`
-/

namespace A029736.P10366872832750428515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029735 (n + 1) ^ 3

end

end A029736.P10366872832750428515

/-! ## A029736.P13407561630912176872

`A000578(A029735(n+1))`
-/

namespace A029736.P13407561630912176872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A029735 (n + 1)).toNat

end

end A029736.P13407561630912176872

/-! ## A029736.P5355981721595977579

`A102489(A256495(n+1))^3`
-/

namespace A029736.P5355981721595977579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102489 (A256495 (n + 1)).toNat ^ 3

end

end A029736.P5355981721595977579

/-!
# A029737: Numbers whose square is palindromic in base 12.

The programs for A029737, there is no canonical definition to state claims against.
-/

/-! ## A029737.P4922098996807122625

`sqrt(A029738(1+n))`
-/

namespace A029737.P4922098996807122625
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029738 (1 + n) : ℝ)

end

end A029737.P4922098996807122625

/-! ## A029737.P15335007818772946664

`record[sqrt(A029738(ceil(C(or(1, n), n)/2)))]`
-/

namespace A029737.P15335007818772946664
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029738 ⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉.toNat : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029737.P15335007818772946664

/-! ## A029737.P3709461258696986406

`A029738(n+1)^(1/A040000(n))`
-/

namespace A029737.P3709461258696986406
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029738 (n + 1) : ℝ) ^ (1 / (A040000 n : ℚ) : ℝ)

end

end A029737.P3709461258696986406

/-! ## A029737.P3059509087848996388

`A029738(A028242(2*n))^(1-1/2)`
-/

namespace A029737.P3059509087848996388
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029738 (A028242 (2 * n)).toNat : ℝ) ^ (1 - (1 : ℚ) / 2 : ℝ)

end

end A029737.P3059509087848996388

/-! ## A029737.P2963975210832156490

`A056926(A029738(n+1))`
-/

namespace A029737.P2963975210832156490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A029738 (n + 1)).toNat

end

end A029737.P2963975210832156490

/-!
# A029738: Palindromic squares in base 12.

The programs for A029738, there is no canonical definition to state claims against.
-/

/-! ## A029738.P14672177960917015271

`A029737(n+1)²`
-/

namespace A029738.P14672177960917015271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029737 (n + 1) ^ 2

end

end A029738.P14672177960917015271

/-! ## A029738.P2853048725403775943

`record[A029737(A126759(n))²]`
-/

namespace A029738.P2853048725403775943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029737 (A126759 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029738.P2853048725403775943

/-! ## A029738.P15033602587409637394

`A029737(A000027(1+n))^2`
-/

namespace A029738.P15033602587409637394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029737 (A000027 (1 + n)).toNat ^ 2

end

end A029738.P15033602587409637394

/-! ## A029738.P2020893094861967333

`A029737(A028310(n+1))^2`
-/

namespace A029738.P2020893094861967333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029737 (A028310 (n + 1)).toNat ^ 2

end

end A029738.P2020893094861967333

/-! ## A029738.P4356308336242361777

`A029737(A023443(n+2))^2`
-/

namespace A029738.P4356308336242361777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029737 (A023443 (n + 2)).toNat ^ 2

end

end A029738.P4356308336242361777

/-! ## A029738.P11213331228266252764

`A029737(A025480(2*(n+1)))^2`
-/

namespace A029738.P11213331228266252764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029737 (A025480 (2 * (n + 1))).toNat ^ 2

end

end A029738.P11213331228266252764

/-! ## A029738.P6570841543185765372

`A029737(n+1)^(A000007(n)+2)`
-/

namespace A029738.P6570841543185765372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029737 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A029738.P6570841543185765372

/-! ## A029738.P14067050506181883952

`A029737(n+1)^A100063(3*n)`
-/

namespace A029738.P14067050506181883952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029737 (n + 1) : ℚ) ^ (A100063 (3 * n) : ℤ)

end

end A029738.P14067050506181883952

/-! ## A029738.P7966487447988068595

`A029737(n+1)^abs(A138034(3*n))`
-/

namespace A029738.P7966487447988068595
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029737 (n + 1) : ℚ) ^ (|A138034 (3 * n)| : ℤ)

end

end A029738.P7966487447988068595

/-!
# A029739: Numbers that are congruent to {1, 3, 4} mod 6.

The programs for A029739, the canonical program `A029739.P13820620008039963941` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029739 has offset 1).

The definition of A029739 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A029739.anchor (n : ℕ) (hn : 1 ≤ n) : A029739 n = (Nat.nth (fun k => k % 6 ∈ ({1, 3, 4} : Finset ℕ)) (n - 1) : ℤ)` in `Proof.A029.A029739`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A029739.P5728547204300992149

`ogf((1+2x+x^2+2x^3)/(1-x-x^3+x^4))`
-/

namespace A029739.P5728547204300992149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, 2] [1, -1, 0, -1, 1] n

end

end A029739.P5728547204300992149

namespace A029739

/-- `ogf((1+2x+x^2+2x^3)/(1-x-x^3+x^4))` -/
def P5728547204300992149.Spec : Prop :=
  ∀ n, P5728547204300992149.a n = A029739 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5728547204300992149.correct : P5728547204300992149.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029739, Nat.add_sub_cancel, A029739.P5728547204300992149.a, A029739.P13820620008039963941.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029739

/-! ## A029739.P13820620008039963941

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=7`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029739

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P13820620008039963941.Spec : Prop :=
  ∀ n, P13820620008039963941.a n = A029739 (n + 1)

theorem P13820620008039963941.correct : P13820620008039963941.Spec := by
  intro n
  simp only [A029739, Nat.add_sub_cancel]

end A029739

/-! ## A029739.P17360902439294506148

`2*(3*(n+1)-2-cos(2*(n+1)*π/3))/3`
-/

namespace A029739.P17360902439294506148
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * (((3 * (n + 1) : ℤ) - 2 : ℝ) - Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3)) / 3

end

end A029739.P17360902439294506148

namespace A029739

/-- `2*(3*(n+1)-2-cos(2*(n+1)*π/3))/3` -/
def P17360902439294506148.Spec : Prop :=
  ∀ n, P17360902439294506148.a n = (A029739 (n + 1) : ℝ)

end A029739

/-! ## A029739.P6389458999847687992

`∑[3-n%3]-2`
-/

namespace A029739.P6389458999847687992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((n % 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A029739.P6389458999847687992

namespace A029739

/-- `∑[3-n%3]-2` -/
def P6389458999847687992.Spec : Prop :=
  ∀ n, P6389458999847687992.a n = A029739 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6389458999847687992.correct : P6389458999847687992.Spec := by
  sequence_tactic Tactics.keepers_merged [A029739] [A029739.P6389458999847687992.f1, A029739.P6389458999847687992.a, A029739.P13820620008039963941.a] []

end A029739

/-! ## A029739.P11719885586467808506

`comp[(2+n)%3*n]`
-/

namespace A029739.P11719885586467808506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 + n) % 3 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A029739.P11719885586467808506

namespace A029739

/-- `comp[(2+n)%3*n]` -/
def P11719885586467808506.Spec : Prop :=
  ∀ n, (P11719885586467808506.a n : ℤ) = A029739 (n + 1)

end A029739

/-! ## A029739.P8136223578921416264

`comp[n*(n-1)%3]`
-/

namespace A029739.P8136223578921416264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod ((n : ℤ) - 1) 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029739.P8136223578921416264

namespace A029739

/-- `comp[n*(n-1)%3]` -/
def P8136223578921416264.Spec : Prop :=
  ∀ n, (P8136223578921416264.a n : ℤ) = A029739 (n + 1)

end A029739

/-! ## A029739.P8583365624000263003

`Δ[n²-floor(n/3)]`
-/

namespace A029739.P8583365624000263003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - ⌊(n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029739.P8583365624000263003

namespace A029739

/-- `Δ[n²-floor(n/3)]` -/
def P8583365624000263003.Spec : Prop :=
  ∀ n, P8583365624000263003.a n = A029739 (n + 1)

end A029739

/-! ## A029739.P4455426542539082877

`a(n-3)+6` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A029739.P4455426542539082877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  a (n - 3) + 6

end

end A029739.P4455426542539082877

namespace A029739

/-- `a(n-3)+6` -/
def P4455426542539082877.Spec : Prop :=
  ∀ n, (P4455426542539082877.a n : ℤ) = A029739 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P4455426542539082877.correct : P4455426542539082877.Spec := by
  sequence_tactic Tactics.keepers_merged [A029739] [A029739.P4455426542539082877.a, A029739.P13820620008039963941.a] []

end A029739

/-! ## A029739.P3879085208949563543

`∑[dr(6*n)/3]+1`
-/

namespace A029739.P3879085208949563543
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (6 * n : ℤ) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A029739.P3879085208949563543

namespace A029739

/-- `∑[dr(6*n)/3]+1` -/
def P3879085208949563543.Spec : Prop :=
  ∀ n, P3879085208949563543.a n = (A029739 (n + 1) : ℚ)

end A029739

/-! ## A029739.P9999196917014312979

`record[xor(n+1, n²%3)]`
-/

namespace A029739.P9999196917014312979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (n ^ 2 % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029739.P9999196917014312979

namespace A029739

/-- `record[xor(n+1, n²%3)]` -/
def P9999196917014312979.Spec : Prop :=
  ∀ n, (P9999196917014312979.a n : ℤ) = A029739 (n + 1)

end A029739

/-! ## A029739.P9173133924450035452

`∑[abs(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=3`
-/

namespace A029739.P9173133924450035452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029739.P9173133924450035452

namespace A029739

/-- `∑[abs(a(n-3))]` -/
def P9173133924450035452.Spec : Prop :=
  ∀ n, (P9173133924450035452.a n : ℤ) = A029739 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9173133924450035452.correct : P9173133924450035452.Spec := by
  sequence_tactic Tactics.keepers_merged [A029739] [A029739.P9173133924450035452.f1, A029739.P9173133924450035452.a, A029739.P13820620008039963941.a] []

end A029739

/-! ## A029739.P6614511379049593304

`∑[dr(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=3`
-/

namespace A029739.P6614511379049593304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 3] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029739.P6614511379049593304

namespace A029739

/-- `∑[dr(a(n-3))]` -/
def P6614511379049593304.Spec : Prop :=
  ∀ n, (P6614511379049593304.a n : ℤ) = A029739 (n + 1)

end A029739

/-! ## A029739.P10949233678011439204

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A029739.P10949233678011439204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029739.P10949233678011439204

namespace A029739

/-- `∑[floor(a(n-3))]` -/
def P10949233678011439204.Spec : Prop :=
  ∀ n, (P10949233678011439204.a n : ℤ) = A029739 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10949233678011439204.correct : P10949233678011439204.Spec := by
  sequence_tactic Tactics.keepers_merged [A029739] [A029739.P10949233678011439204.f1, A029739.P10949233678011439204.a, A029739.P13820620008039963941.a] []

end A029739

/-! ## A029739.P2796357565986184715

`∑[ceil(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A029739.P2796357565986184715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029739.P2796357565986184715

namespace A029739

/-- `∑[ceil(a(n-3))]` -/
def P2796357565986184715.Spec : Prop :=
  ∀ n, (P2796357565986184715.a n : ℤ) = A029739 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2796357565986184715.correct : P2796357565986184715.Spec := by
  sequence_tactic Tactics.keepers_merged [A029739] [A029739.P2796357565986184715.f1, A029739.P2796357565986184715.a, A029739.P13820620008039963941.a] []

end A029739

/-! ## A029739.P16795980828211183222

`∑[round(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=3`

`round` is left out, it is the identity on integers.
-/

namespace A029739.P16795980828211183222
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029739.P16795980828211183222

namespace A029739

/-- `∑[round(a(n-3))]` -/
def P16795980828211183222.Spec : Prop :=
  ∀ n, (P16795980828211183222.a n : ℤ) = A029739 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16795980828211183222.correct : P16795980828211183222.Spec := by
  sequence_tactic Tactics.keepers_merged [A029739] [A029739.P16795980828211183222.f1, A029739.P16795980828211183222.a, A029739.P13820620008039963941.a] []

end A029739

/-! ## A029739.P2592157867741612529

`(n+1)²%3+2*n`
-/

namespace A029739.P2592157867741612529
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 % 3 + 2 * n

end

end A029739.P2592157867741612529

namespace A029739

/-- `(n+1)²%3+2*n` -/
def P2592157867741612529.Spec : Prop :=
  ∀ n, (P2592157867741612529.a n : ℤ) = A029739 (n + 1)

end A029739

/-! ## A029739.P15036866514908461553

`or(2*n, (2-n)²%3)`
-/

namespace A029739.P15036866514908461553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 * n : ℤ) (Int.tmod ((2 - (n : ℤ)) ^ 2) 3)

end

end A029739.P15036866514908461553

namespace A029739

/-- `or(2*n, (2-n)²%3)` -/
def P15036866514908461553.Spec : Prop :=
  ∀ n, P15036866514908461553.a n = A029739 (n + 1)

end A029739

/-! ## A029739.P8439761479944247406

`comp[lcm(n+2, (n+1)%3)]`
-/

namespace A029739.P8439761479944247406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 2) ((n + 1) % 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A029739.P8439761479944247406

namespace A029739

/-- `comp[lcm(n+2, (n+1)%3)]` -/
def P8439761479944247406.Spec : Prop :=
  ∀ n, (P8439761479944247406.a n : ℤ) = A029739 (n + 1)

end A029739

/-! ## A029739.P176339363868665410

`∑[and(3, a(n-3))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=3`
-/

namespace A029739.P176339363868665410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1, 3] fun n f1 =>
  Nat.land 3 (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029739.P176339363868665410

namespace A029739

/-- `∑[and(3, a(n-3))]` -/
def P176339363868665410.Spec : Prop :=
  ∀ n, (P176339363868665410.a n : ℤ) = A029739 (n + 1)

end A029739

/-! ## A029739.P15187633422281435208

`∑[4-a(a(n-2))]` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A029739.P15187633422281435208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 1] fun n f1 =>
  4 - f1 (f1 (n - 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029739.P15187633422281435208

namespace A029739

/-- `∑[4-a(a(n-2))]` -/
def P15187633422281435208.Spec : Prop :=
  ∀ n, P15187633422281435208.a n = A029739 (n + 1)

end A029739

/-!
# A029740: Odd numbers with distinct digits.

The programs for A029740, there is no canonical definition to state claims against.
-/

/-! ## A029740.P619217809888464575

`∩[2*n+1, A010784(n+1)]`
-/

namespace A029740.P619217809888464575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029740.P619217809888464575

/-! ## A029740.P7368108883269692543

`∩[A010784(n+1), A060747(n)]`
-/

namespace A029740.P7368108883269692543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029740.P7368108883269692543

/-! ## A029740.P15807480273821837277

`∩[A010784(n+1), A005843(n)+1]`
-/

namespace A029740.P15807480273821837277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029740.P15807480273821837277

/-! ## A029740.P14307754474739142595

`record[A137564(or(1, n))]`
-/

namespace A029740.P14307754474739142595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029740.P14307754474739142595

/-! ## A029740.P5369708524304202444

`record[A320485(or(1, n))]`
-/

namespace A029740.P5369708524304202444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320485 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029740.P5369708524304202444

/-! ## A029740.P3489300678629809159

`record[A320486(or(1, n))]`
-/

namespace A029740.P3489300678629809159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320486 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029740.P3489300678629809159

/-! ## A029740.P4320622784578372108

`record[A137564(Δ[n²])]`
-/

namespace A029740.P4320622784578372108
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029740.P4320622784578372108

/-! ## A029740.P12894652749457987949

`record[A320485(Δ[n²])]`
-/

namespace A029740.P12894652749457987949
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320485 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029740.P12894652749457987949

/-! ## A029740.P6464162657297328889

`eq[gcd(2, n), A178788(n)]`
-/

namespace A029740.P6464162657297328889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029740.P6464162657297328889

/-! ## A029740.P129545515784650032

`eq[or(1, n), A137564(n)]`
-/

namespace A029740.P129545515784650032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029740.P129545515784650032

/-! ## A029740.P896231024138372744

`record[A320486(2*n+1)]`
-/

namespace A029740.P896231024138372744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320486 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029740.P896231024138372744

/-! ## A029740.P7409935405420022873

`filter[2*n+1, A178788(#)]`
-/

namespace A029740.P7409935405420022873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178788 (f1 j) = 1) n)

end

end A029740.P7409935405420022873

/-! ## A029740.P12548246412832626655

`eq[A027656(n), A107846(n)]`
-/

namespace A029740.P12548246412832626655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P12548246412832626655

/-! ## A029740.P4488679813025548279

`eq[A035363(n), A107846(n)]`
-/

namespace A029740.P4488679813025548279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P4488679813025548279

/-! ## A029740.P14788680172560831005

`eq[A035385(n), A107846(n)]`
-/

namespace A029740.P14788680172560831005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035385 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P14788680172560831005

/-! ## A029740.P10727752262942259477

`eq[A035457(n), A107846(n)]`
-/

namespace A029740.P10727752262942259477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035457 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P10727752262942259477

/-! ## A029740.P1522213198248097790

`eq[A010123(n), A178788(n)]`
-/

namespace A029740.P1522213198248097790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010123 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P1522213198248097790

/-! ## A029740.P11429245032489703626

`eq[A010127(n), A178788(n)]`
-/

namespace A029740.P11429245032489703626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010127 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P11429245032489703626

/-! ## A029740.P9967342356141764958

`eq[A010131(n), A178788(n)]`
-/

namespace A029740.P9967342356141764958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010131 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P9967342356141764958

/-! ## A029740.P1034933458157069271

`eq[A010132(n), A178788(n)]`
-/

namespace A029740.P1034933458157069271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029740.P1034933458157069271

/-!
# A029741: Even numbers with distinct digits.

The programs for A029741, there is no canonical definition to state claims against.
-/

/-! ## A029741.P12647028783667257905

`∩[2*n, A010784(n+1)]`
-/

namespace A029741.P12647028783667257905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029741.P12647028783667257905

/-! ## A029741.P10898323269836255416

`∩[A010784(n+1), A005843(n)]`
-/

namespace A029741.P10898323269836255416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029741.P10898323269836255416

/-! ## A029741.P11554380759004473542

`record[A137564(2*n)]`
-/

namespace A029741.P11554380759004473542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029741.P11554380759004473542

/-! ## A029741.P7971441870822234424

`record[A320485(2*n)]`
-/

namespace A029741.P7971441870822234424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320485 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029741.P7971441870822234424

/-! ## A029741.P15145015589671514740

`record[A320486(2*n)]`
-/

namespace A029741.P15145015589671514740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320486 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029741.P15145015589671514740

/-! ## A029741.P3050453397080770422

`comp[or(n, A178788(n))]`
-/

namespace A029741.P3050453397080770422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A178788 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029741.P3050453397080770422

/-! ## A029741.P3488078299396900968

`filter[2*n, A178788(#)]`
-/

namespace A029741.P3488078299396900968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A178788 (f1 j) = 1) n)

end

end A029741.P3488078299396900968

/-! ## A029741.P12629543280597764414

`eq[lcm(2, n), A137564(n)]`
-/

namespace A029741.P12629543280597764414
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029741.P12629543280597764414

/-! ## A029741.P737765905141255497

`2*eq[1, A178788(2*n)]`
-/

namespace A029741.P737765905141255497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029741.P737765905141255497

/-! ## A029741.P13487444336326590713

`2*lt[A107846(2*n), 1]`
-/

namespace A029741.P13487444336326590713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A029741.P13487444336326590713

/-! ## A029741.P12214179863522153836

`eq[6*n%2, A107846(n)]`
-/

namespace A029741.P12214179863522153836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (n % 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029741.P12214179863522153836

/-! ## A029741.P14305756749919150565

`eq[n, A137564(and(n, n+1))]`
-/

namespace A029741.P14305756749919150565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 (Nat.land n (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029741.P14305756749919150565

/-! ## A029741.P16580612589785398062

`eq[A010675(n), A107846(n)]`
-/

namespace A029741.P16580612589785398062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010675 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029741.P16580612589785398062

/-! ## A029741.P3060731415600264324

`eq[A010676(n), A107846(n)]`
-/

namespace A029741.P3060731415600264324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010676 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029741.P3060731415600264324

/-! ## A029741.P1142883318390317859

`eq[A010677(n), A107846(n)]`
-/

namespace A029741.P1142883318390317859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010677 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029741.P1142883318390317859

/-! ## A029741.P470914084773405842

`eq[A010678(n), A107846(n)]`
-/

namespace A029741.P470914084773405842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010678 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029741.P470914084773405842

/-! ## A029741.P1031231924018448015

`eq[A010679(n), A107846(n)]`
-/

namespace A029741.P1031231924018448015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010679 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029741.P1031231924018448015

/-! ## A029741.P2312655541766564138

`eq[A010681(n), A107846(n)]`
-/

namespace A029741.P2312655541766564138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010681 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029741.P2312655541766564138

/-! ## A029741.P5220572791407742957

`eq[n, A038608(A137564(n))]`
-/

namespace A029741.P5220572791407742957
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (A137564 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029741.P5220572791407742957

/-! ## A029741.P836976046670651488

`eq[A000034(n), A178788(n)]`
-/

namespace A029741.P836976046670651488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178788 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029741.P836976046670651488

/-!
# A029742: Nonpalindromic numbers.

The programs for A029742, the canonical program `A029742.P171420543975748930` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029742 has offset 1).

The definition of A029742 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9802 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029742.P4209688148007679328

`comp[A261914(n)]`
-/

namespace A029742.P4209688148007679328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261914 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029742.P4209688148007679328

namespace A029742

/-- `comp[A261914(n)]` -/
def P4209688148007679328.Spec : Prop :=
  ∀ n, (P4209688148007679328.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P3061367471795338590

`comp[A330420(n)]`
-/

namespace A029742.P3061367471795338590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330420 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029742.P3061367471795338590

namespace A029742

/-- `comp[A330420(n)]` -/
def P3061367471795338590.Spec : Prop :=
  ∀ n, (P3061367471795338590.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P3323641404056682551

`lt[0, A261424(n)]`
-/

namespace A029742.P3323641404056682551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261424 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029742.P3323641404056682551

namespace A029742

/-- `lt[0, A261424(n)]` -/
def P3323641404056682551.Spec : Prop :=
  ∀ n, (P3323641404056682551.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P8613722174574382822

`lt[1, A261913(n)]`
-/

namespace A029742.P8613722174574382822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261913 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029742.P8613722174574382822

namespace A029742

/-- `lt[1, A261913(n)]` -/
def P8613722174574382822.Spec : Prop :=
  ∀ n, (P8613722174574382822.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P8932863110937958350

`sqrt(A319440(n+1))`
-/

namespace A029742.P8932863110937958350
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A319440 (n + 1) : ℝ)

end

end A029742.P8932863110937958350

namespace A029742

/-- `sqrt(A319440(n+1))` -/
def P8932863110937958350.Spec : Prop :=
  ∀ n, P8932863110937958350.a n = (A029742 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8932863110937958350.correct : P8932863110937958350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029742] [A029742.P8932863110937958350.a, A029742.P171420543975748930.f1, A029742.P171420543975748930.a] [A262037, A262037.P5725581086224179713.a, A319440, A319440.P13665761079487371990.a, A000030, A000030.P4990867543733972260.a, A010879, A010879.P10561743211919002802.a, A051022, A051022.P12829567687202286752.a]

end A029742

/-! ## A029742.P7961064989067623473

`comp[A002113(n+1)]`
-/

namespace A029742.P7961064989067623473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029742.P7961064989067623473

namespace A029742

/-- `comp[A002113(n+1)]` -/
def P7961064989067623473.Spec : Prop :=
  ∀ n, (P7961064989067623473.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P15859020371620706464

`comp[eq[n, A004086(n)]]`
-/

namespace A029742.P15859020371620706464
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A029742.P15859020371620706464

namespace A029742

/-- `comp[eq[n, A004086(n)]]` -/
def P15859020371620706464.Spec : Prop :=
  ∀ n, (P15859020371620706464.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P13346940674892740735

`∑[runs[n-A136687(n)]]`
-/

namespace A029742.P13346940674892740735
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A136687 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029742.P13346940674892740735

namespace A029742

/-- `∑[runs[n-A136687(n)]]` -/
def P13346940674892740735.Spec : Prop :=
  ∀ n, (P13346940674892740735.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P17615160879397502346

`A319441(n+1)/A319440(n+1)`
-/

namespace A029742.P17615160879397502346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319441 (n + 1) : ℚ) / (A319440 (n + 1) : ℚ)

end

end A029742.P17615160879397502346

namespace A029742

/-- `A319441(n+1)/A319440(n+1)` -/
def P17615160879397502346.Spec : Prop :=
  ∀ n, P17615160879397502346.a n = (A029742 (n + 1) : ℚ)

end A029742

/-! ## A029742.P17320624550176781037

`∪[A124334(n+1), A124404(n+1)]`
-/

namespace A029742.P17320624550176781037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124334 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124404 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029742.P17320624550176781037

namespace A029742

/-- `∪[A124334(n+1), A124404(n+1)]` -/
def P17320624550176781037.Spec : Prop :=
  ∀ n, (P17320624550176781037.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P171420543975748930

`comp[A262037(n)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A029742

/-- `comp[A262037(n)]` -/
def P171420543975748930.Spec : Prop :=
  ∀ n, (P171420543975748930.a n : ℤ) = A029742 (n + 1)

theorem P171420543975748930.correct : P171420543975748930.Spec := by
  intro n
  simp only [A029742, Nat.add_sub_cancel]

end A029742

/-! ## A029742.P1332219893270726238

`comp[A262038(n)]`
-/

namespace A029742.P1332219893270726238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262038 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029742.P1332219893270726238

namespace A029742

/-- `comp[A262038(n)]` -/
def P1332219893270726238.Spec : Prop :=
  ∀ n, (P1332219893270726238.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P8549892530839260901

`lt[0, A256756(n)]`
-/

namespace A029742.P8549892530839260901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256756 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029742.P8549892530839260901

namespace A029742

/-- `lt[0, A256756(n)]` -/
def P8549892530839260901.Spec : Prop :=
  ∀ n, (P8549892530839260901.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P2734561779991434703

`lt[0, A319387(n)]`
-/

namespace A029742.P2734561779991434703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319387 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029742.P2734561779991434703

namespace A029742

/-- `lt[0, A319387(n)]` -/
def P2734561779991434703.Spec : Prop :=
  ∀ n, (P2734561779991434703.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P1945116386426431085

`lt[0, A338827(n)]`
-/

namespace A029742.P1945116386426431085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338827 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029742.P1945116386426431085

namespace A029742

/-- `lt[0, A338827(n)]` -/
def P1945116386426431085.Spec : Prop :=
  ∀ n, (P1945116386426431085.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P12966041812767716487

`lt[A047813(n), n]`
-/

namespace A029742.P12966041812767716487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047813 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A029742.P12966041812767716487

namespace A029742

/-- `lt[A047813(n), n]` -/
def P12966041812767716487.Spec : Prop :=
  ∀ n, (P12966041812767716487.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P1328494050691293414

`eq[A260254(n), A319468(n)]`
-/

namespace A029742.P1328494050691293414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260254 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319468 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029742.P1328494050691293414

namespace A029742

/-- `eq[A260254(n), A319468(n)]` -/
def P1328494050691293414.Spec : Prop :=
  ∀ n, (P1328494050691293414.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P6143247919769065460

`comp[A261423(n)]`
-/

namespace A029742.P6143247919769065460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261423 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029742.P6143247919769065460

namespace A029742

/-- `comp[A261423(n)]` -/
def P6143247919769065460.Spec : Prop :=
  ∀ n, (P6143247919769065460.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P13279930002430002511

`lt[0, A241173(n)]`
-/

namespace A029742.P13279930002430002511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241173 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029742.P13279930002430002511

namespace A029742

/-- `lt[0, A241173(n)]` -/
def P13279930002430002511.Spec : Prop :=
  ∀ n, (P13279930002430002511.a n : ℤ) = A029742 (n + 1)

end A029742

/-! ## A029742.P17829631310023281566

`lt[1, ∑[n]*A262257(n)]`
-/

namespace A029742.P17829631310023281566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ) * A262257 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029742.P17829631310023281566

namespace A029742

/-- `lt[1, ∑[n]*A262257(n)]` -/
def P17829631310023281566.Spec : Prop :=
  ∀ n, (P17829631310023281566.a n : ℤ) = A029742 (n + 1)

end A029742

/-!
# A029743: Primes with distinct digits.

The programs for A029743, there is no canonical definition to state claims against.
-/

/-! ## A029743.P15644453105144951494

`∩[A050757(n+1), A052085(n+1)]`
-/

namespace A029743.P15644453105144951494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050757 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P15644453105144951494

/-! ## A029743.P14935992260995463204

`p?[A010784(n+1)]`
-/

namespace A029743.P14935992260995463204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A029743.P14935992260995463204

/-! ## A029743.P14904100263793762914

`record[A006530(A010784(n+3))]`
-/

namespace A029743.P14904100263793762914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A010784 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029743.P14904100263793762914

/-! ## A029743.P13064334163684298989

`filter[A010784(n+2), A010051(#)]`
-/

namespace A029743.P13064334163684298989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A029743.P13064334163684298989

/-! ## A029743.P15538659530226641754

`∩[A000040(n+1), A010784(n+1)]`
-/

namespace A029743.P15538659530226641754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P15538659530226641754

/-! ## A029743.P5566634116868056724

`∩[A010784(n+1), A050757(n+1)]`
-/

namespace A029743.P5566634116868056724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050757 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P5566634116868056724

/-! ## A029743.P9832059397975584945

`∩[A010784(n+1), A052085(n+1)]`
-/

namespace A029743.P9832059397975584945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P9832059397975584945

/-! ## A029743.P4011583522737470508

`∩[A010784(n+1), A082646(n+1)]`
-/

namespace A029743.P4011583522737470508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P4011583522737470508

/-! ## A029743.P3403379883428916919

`∩[A010784(n+1), A106118(n+1)]`
-/

namespace A029743.P3403379883428916919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P3403379883428916919

/-! ## A029743.P17170829652207389721

`∩[A050757(n+1), A266279(n+1)]`
-/

namespace A029743.P17170829652207389721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050757 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266279 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P17170829652207389721

/-! ## A029743.P13257482445230627558

`∩[A106118(n+1), A266279(n+1)]`
-/

namespace A029743.P13257482445230627558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266279 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P13257482445230627558

/-! ## A029743.P5180627946656371391

`p?[fp[A178787(n)]]`
-/

namespace A029743.P5180627946656371391
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178787 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A029743.P5180627946656371391

/-! ## A029743.P12126189987684329803

`∩[A043096(n+1), A052085(n+1)]`
-/

namespace A029743.P12126189987684329803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P12126189987684329803

/-! ## A029743.P4377396883742680602

`∩[A043096(n+1), A082646(n+1)]`
-/

namespace A029743.P4377396883742680602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043096 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P4377396883742680602

/-! ## A029743.P12198926704780524414

`∩[A082646(n+1), A160542(n+1)]`
-/

namespace A029743.P12198926704780524414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160542 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P12198926704780524414

/-! ## A029743.P14650203307493761248

`∩[A082646(n+1), A241157(n+1)]`
-/

namespace A029743.P14650203307493761248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241157 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P14650203307493761248

/-! ## A029743.P6295368150538859216

`∩[A082646(n+1), A241158(n+1)]`
-/

namespace A029743.P6295368150538859216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082646 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241158 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029743.P6295368150538859216

/-! ## A029743.P5537784195644659024

`p?[record[A137564(n)]]`
-/

namespace A029743.P5537784195644659024
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137564 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A029743.P5537784195644659024

/-! ## A029743.P6240055054617495036

`p?[record[A320485(n)]]`
-/

namespace A029743.P6240055054617495036
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320485 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A029743.P6240055054617495036

/-! ## A029743.P15937856496788481581

`p?[record[A320486(n)]]`
-/

namespace A029743.P15937856496788481581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320486 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A029743.P15937856496788481581

/-!
# A029744: Numbers of the form 2^k or 3*2^k.

The programs for A029744, the canonical program `A029744.P1115822501332250061` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029744 has offset 1).

The definition of A029744 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029744.P7303904969279326925

`ogf((1+2x+x^2)/(1-2x^2))`
-/

namespace A029744.P7303904969279326925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, 0, -2] n

end

end A029744.P7303904969279326925

namespace A029744

/-- `ogf((1+2x+x^2)/(1-2x^2))` -/
def P7303904969279326925.Spec : Prop :=
  ∀ n, P7303904969279326925.a n = A029744 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7303904969279326925.correct : P7303904969279326925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029744, Nat.add_sub_cancel, A029744.P7303904969279326925.a, A029744.P1115822501332250061.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A029744

/-! ## A029744.P1115822501332250061

`2*a(n-2)` with `a(0)=1, a(1)=2, a(2)=3`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029744

/-- `2*a(n-2)` -/
def P1115822501332250061.Spec : Prop :=
  ∀ n, (P1115822501332250061.a n : ℤ) = A029744 (n + 1)

theorem P1115822501332250061.correct : P1115822501332250061.Spec := by
  intro n
  simp only [A029744, Nat.add_sub_cancel]

end A029744

/-! ## A029744.P12776613881417686242

`a(n-1)+a(n-2)-gcd(a(n-1), a(n-2))` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A029744.P12776613881417686242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 1) + a (n - 2) - (Int.gcd (a (n - 1)) (a (n - 2)) : ℤ)

end

end A029744.P12776613881417686242

namespace A029744

/-- `a(n-1)+a(n-2)-gcd(a(n-1), a(n-2))` -/
def P12776613881417686242.Spec : Prop :=
  ∀ n, P12776613881417686242.a n = A029744 (n + 1)

end A029744

/-! ## A029744.P3884112080944504870

`2*A000029(n)-A000031(n)`
-/

namespace A029744.P3884112080944504870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000029 n - A000031 n

end

end A029744.P3884112080944504870

namespace A029744

/-- `2*A000029(n)-A000031(n)` -/
def P3884112080944504870.Spec : Prop :=
  ∀ n, P3884112080944504870.a n = A029744 (n + 1)

end A029744

/-! ## A029744.P12102587352024054644

`A064216(A246360(n+1))`
-/

namespace A029744.P12102587352024054644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064216 (A246360 (n + 1)).toNat

end

end A029744.P12102587352024054644

namespace A029744

/-- `A064216(A246360(n+1))` -/
def P12102587352024054644.Spec : Prop :=
  ∀ n, P12102587352024054644.a n = A029744 (n + 1)

end A029744

/-! ## A029744.P10368890534572825039

`∑[2^∑[char[2*(n+2)]]]`
-/

namespace A029744.P10368890534572825039
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 2)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029744.P10368890534572825039

namespace A029744

/-- `∑[2^∑[char[2*(n+2)]]]` -/
def P10368890534572825039.Spec : Prop :=
  ∀ n, (P10368890534572825039.a n : ℤ) = A029744 (n + 1)

end A029744

/-! ## A029744.P11945459564923898161

`a(n-2)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A029744.P11945459564923898161
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 2) + a (n - 2)

end

end A029744.P11945459564923898161

namespace A029744

/-- `a(n-2)+a(n-2)` -/
def P11945459564923898161.Spec : Prop :=
  ∀ n, (P11945459564923898161.a n : ℤ) = A029744 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P11945459564923898161.correct : P11945459564923898161.Spec := by
  intro n
  simp only [A029744, Nat.add_sub_cancel, A029744.P11945459564923898161.a, A029744.P1115822501332250061.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A029744

/-! ## A029744.P17156309591452443952

`a(n-2)/(1-1/2)` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A029744.P17156309591452443952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 2) / (1 - (1 : ℚ) / 2)

end

end A029744.P17156309591452443952

namespace A029744

/-- `a(n-2)/(1-1/2)` -/
def P17156309591452443952.Spec : Prop :=
  ∀ n, P17156309591452443952.a n = (A029744 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17156309591452443952.correct : P17156309591452443952.Spec := by
  sequence_tactic Tactics.offset_window_closers [A029744] [A029744.P17156309591452443952.a, A029744.P1115822501332250061.a] []

end A029744

/-! ## A029744.P11762814478086960602

`1-floor(1-a(n-2)-a(n-2))` with `a(0)=1, a(1)=2, a(2)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A029744.P11762814478086960602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  1 - (1 - a (n - 2) - a (n - 2))

end

end A029744.P11762814478086960602

namespace A029744

/-- `1-floor(1-a(n-2)-a(n-2))` -/
def P11762814478086960602.Spec : Prop :=
  ∀ n, P11762814478086960602.a n = A029744 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11762814478086960602.correct : P11762814478086960602.Spec := by
  sequence_tactic Tactics.keepers_merged [A029744] [A029744.P11762814478086960602.a, A029744.P1115822501332250061.a] []

end A029744

/-! ## A029744.P8501600444181740359

`∑[A158780(n)]+1`
-/

namespace A029744.P8501600444181740359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158780 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A029744.P8501600444181740359

namespace A029744

/-- `∑[A158780(n)]+1` -/
def P8501600444181740359.Spec : Prop :=
  ∀ n, P8501600444181740359.a n = A029744 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8501600444181740359.correct : P8501600444181740359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029744] [A029744.P8501600444181740359.f1, A029744.P8501600444181740359.a, A029744.P1115822501332250061.a] [A158780, A158780.P14805444417345533651.a]

end A029744

/-! ## A029744.P86082792881888035

`A029750(A004271(n+1))`
-/

namespace A029744.P86082792881888035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (A004271 (n + 1)).toNat

end

end A029744.P86082792881888035

namespace A029744

/-- `A029750(A004271(n+1))` -/
def P86082792881888035.Spec : Prop :=
  ∀ n, P86082792881888035.a n = A029744 (n + 1)

end A029744

/-! ## A029744.P17231623630486411187

`A000034(n)*A074323(n)`
-/

namespace A029744.P17231623630486411187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A074323 n

end

end A029744.P17231623630486411187

namespace A029744

/-- `A000034(n)*A074323(n)` -/
def P17231623630486411187.Spec : Prop :=
  ∀ n, P17231623630486411187.a n = A029744 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17231623630486411187.correct : P17231623630486411187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029744] [A029744.P17231623630486411187.a, A029744.P1115822501332250061.a] [A000034, A000034.P10773112074177680709.a, A074323, A074323.P17540863446012312962.a]

end A029744

/-! ## A029744.P15359332634513158088

`lcm(A072345(n), A074323(n))`
-/

namespace A029744.P15359332634513158088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A072345 n) (A074323 n)

end

end A029744.P15359332634513158088

namespace A029744

/-- `lcm(A072345(n), A074323(n))` -/
def P15359332634513158088.Spec : Prop :=
  ∀ n, (P15359332634513158088.a n : ℤ) = A029744 (n + 1)

end A029744

/-! ## A029744.P7722355012840039326

`∪[A000079(n), A063759(n)]`
-/

namespace A029744.P7722355012840039326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029744.P7722355012840039326

namespace A029744

/-- `∪[A000079(n), A063759(n)]` -/
def P7722355012840039326.Spec : Prop :=
  ∀ n, (P7722355012840039326.a n : ℤ) = A029744 (n + 1)

end A029744

/-! ## A029744.P268653003537967226

`∪[A001901(n), A063759(n)]`
-/

namespace A029744.P268653003537967226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001901 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029744.P268653003537967226

namespace A029744

/-- `∪[A001901(n), A063759(n)]` -/
def P268653003537967226.Spec : Prop :=
  ∀ n, (P268653003537967226.a n : ℤ) = A029744 (n + 1)

end A029744

/-! ## A029744.P13509571545800617494

`∪[A063759(n), A098232(n)]`
-/

namespace A029744.P13509571545800617494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098232 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029744.P13509571545800617494

namespace A029744

/-- `∪[A063759(n), A098232(n)]` -/
def P13509571545800617494.Spec : Prop :=
  ∀ n, (P13509571545800617494.a n : ℤ) = A029744 (n + 1)

end A029744

/-! ## A029744.P9953039493710364296

`A029747(A133223(n+1)-1)`
-/

namespace A029744.P9953039493710364296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029747 (A133223 (n + 1) - 1).toNat

end

end A029744.P9953039493710364296

namespace A029744

/-- `A029747(A133223(n+1)-1)` -/
def P9953039493710364296.Spec : Prop :=
  ∀ n, P9953039493710364296.a n = A029744 (n + 1)

end A029744

/-! ## A029744.P546065707481898087

`A158780(n+1)+A131572(n)`
-/

namespace A029744.P546065707481898087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158780 (n + 1) + A131572 n

end

end A029744.P546065707481898087

namespace A029744

/-- `A158780(n+1)+A131572(n)` -/
def P546065707481898087.Spec : Prop :=
  ∀ n, P546065707481898087.a n = A029744 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P546065707481898087.correct : P546065707481898087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029744] [A029744.P546065707481898087.a, A029744.P1115822501332250061.a] [A131572, A131572.P9577111679709135137.a, A158780, A158780.P14805444417345533651.a]

end A029744

/-! ## A029744.P6292757865180167053

`(A000035(n)+1)*A074323(n)`
-/

namespace A029744.P6292757865180167053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n + 1) * A074323 n

end

end A029744.P6292757865180167053

namespace A029744

/-- `(A000035(n)+1)*A074323(n)` -/
def P6292757865180167053.Spec : Prop :=
  ∀ n, P6292757865180167053.a n = A029744 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6292757865180167053.correct : P6292757865180167053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029744] [A029744.P6292757865180167053.a, A029744.P1115822501332250061.a] [A000035, A000035.P2023072528413494694.a, A074323, A074323.P17540863446012312962.a]

end A029744

/-! ## A029744.P17215327531574237705

`∩[A003401(n+1), A029748(n)]`
-/

namespace A029744.P17215327531574237705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029744.P17215327531574237705

namespace A029744

/-- `∩[A003401(n+1), A029748(n)]` -/
def P17215327531574237705.Spec : Prop :=
  ∀ n, (P17215327531574237705.a n : ℤ) = A029744 (n + 1)

end A029744

/-!
# A029745: Expansion of (1 + 2x + 6x^2 + x^3)/(1 - 2x^2).

The programs for A029745, the canonical program `A029745.P550331357082442530` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029745 has offset 1).

The definition of A029745 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x+6x^2+x^3)/(1-2x^2))` (program `A029745.P550331357082442530`, by `A029745.P550331357082442530.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A029745.P550331357082442530

`ogf((1+2x+6x^2+x^3)/(1-2x^2))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029745

/-- `ogf((1+2x+6x^2+x^3)/(1-2x^2))` -/
def P550331357082442530.Spec : Prop :=
  ∀ n, P550331357082442530.a n = A029745 (n + 1)

theorem P550331357082442530.correct : P550331357082442530.Spec := by
  intro n
  simp only [A029745, Nat.add_sub_cancel]

end A029745

/-! ## A029745.P17968957235829768865

`2*a(n-2)` with `a(0)=1, a(1)=2, a(2)=8, a(3)=5`
-/

namespace A029745.P17968957235829768865
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 8, 5] fun n a =>
  2 * a (n - 2)

end

end A029745.P17968957235829768865

namespace A029745

/-- `2*a(n-2)` -/
def P17968957235829768865.Spec : Prop :=
  ∀ n, (P17968957235829768865.a n : ℤ) = A029745 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17968957235829768865.correct : P17968957235829768865.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029745, Nat.add_sub_cancel, A029745.P17968957235829768865.a, A029745.P550331357082442530.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029745

/-! ## A029745.P12923087502172366175

`a(n-2)/sqrt(1/4)` with `a(0)=1, a(1)=2, a(2)=8, a(3)=5`
-/

namespace A029745.P12923087502172366175
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 2, 8, 5] fun n a =>
  a (n - 2) / Real.sqrt ((1 : ℚ) / 4 : ℝ)

end

end A029745.P12923087502172366175

namespace A029745

/-- `a(n-2)/sqrt(1/4)` -/
def P12923087502172366175.Spec : Prop :=
  ∀ n, P12923087502172366175.a n = (A029745 (n + 1) : ℝ)

/-- Found by the tactic `generating_function`. -/
theorem P12923087502172366175.correct : P12923087502172366175.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029745, Nat.add_sub_cancel, A029745.P12923087502172366175.a, A029745.P550331357082442530.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029745

/-! ## A029745.P12405896334710423370

`a(n-2)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=8, a(3)=5`
-/

namespace A029745.P12405896334710423370
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 8, 5] fun n a =>
  a (n - 2) + a (n - 2)

end

end A029745.P12405896334710423370

namespace A029745

/-- `a(n-2)+a(n-2)` -/
def P12405896334710423370.Spec : Prop :=
  ∀ n, (P12405896334710423370.a n : ℤ) = A029745 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12405896334710423370.correct : P12405896334710423370.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029745, Nat.add_sub_cancel, A029745.P12405896334710423370.a, A029745.P550331357082442530.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029745

/-! ## A029745.P549931585724050659

`A040001(n)*A094958(n+1)`
-/

namespace A029745.P549931585724050659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 n * A094958 (n + 1)

end

end A029745.P549931585724050659

namespace A029745

/-- `A040001(n)*A094958(n+1)` -/
def P549931585724050659.Spec : Prop :=
  ∀ n, P549931585724050659.a n = A029745 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P549931585724050659.correct : P549931585724050659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029745] [A029745.P549931585724050659.a, A029745.P550331357082442530.a] [A040001, A040001.P3736219326973752799.a, A094958, A094958.P10548225227132967451.a]

end A029745

/-!
# A029746: Numbers of the form 2^k or 7*2^k.

The programs for A029746, the canonical program `A029746.P15943029397173327638` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029746 has offset 0).

The definition of A029746 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029746.P15943029397173327638

`ogf((1+2x+2x^2+3x^3)/(1-2x^2))`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029746

/-- `ogf((1+2x+2x^2+3x^3)/(1-2x^2))` -/
def P15943029397173327638.Spec : Prop :=
  ∀ n, P15943029397173327638.a n = A029746 n

theorem P15943029397173327638.correct : P15943029397173327638.Spec := by
  intro n
  simp only [A029746]

end A029746

/-! ## A029746.P17595604577966932198

`record[2*T(n-1,k)]` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`
-/

namespace A029746.P17595604577966932198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 7] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029746.P17595604577966932198

namespace A029746

/-- `record[2*T(n-1,k)]` -/
def P17595604577966932198.Spec : Prop :=
  ∀ n, (P17595604577966932198.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P8203565641869592779

`record[2*T(n-1,k-1)]` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7, a(4)=4`
-/

namespace A029746.P8203565641869592779
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 7, 4] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029746.P8203565641869592779

namespace A029746

/-- `record[2*T(n-1,k-1)]` -/
def P8203565641869592779.Spec : Prop :=
  ∀ n, (P8203565641869592779.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P3582207995524018342

`2*a(n-2)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`
-/

namespace A029746.P3582207995524018342
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 7] fun n a =>
  2 * a (n - 2)

end

end A029746.P3582207995524018342

namespace A029746

/-- `2*a(n-2)` -/
def P3582207995524018342.Spec : Prop :=
  ∀ n, (P3582207995524018342.a n : ℤ) = A029746 n

/-- Found by the tactic `generating_function`. -/
theorem P3582207995524018342.correct : P3582207995524018342.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029746, Nat.add_sub_cancel, A029746.P3582207995524018342.a, A029746.P15943029397173327638.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029746

/-! ## A029746.P9179045490899126365

`a(n-2)/sqrt(1/4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`
-/

namespace A029746.P9179045490899126365
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 2, 4, 7] fun n a =>
  a (n - 2) / Real.sqrt ((1 : ℚ) / 4 : ℝ)

end

end A029746.P9179045490899126365

namespace A029746

/-- `a(n-2)/sqrt(1/4)` -/
def P9179045490899126365.Spec : Prop :=
  ∀ n, P9179045490899126365.a n = (A029746 n : ℝ)

/-- Found by the tactic `generating_function`. -/
theorem P9179045490899126365.correct : P9179045490899126365.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029746, Nat.add_sub_cancel, A029746.P9179045490899126365.a, A029746.P15943029397173327638.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029746

/-! ## A029746.P9776419732740051291

`a(n-2)+a(n-2)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`
-/

namespace A029746.P9776419732740051291
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 7] fun n a =>
  a (n - 2) + a (n - 2)

end

end A029746.P9776419732740051291

namespace A029746

/-- `a(n-2)+a(n-2)` -/
def P9776419732740051291.Spec : Prop :=
  ∀ n, (P9776419732740051291.a n : ℤ) = A029746 n

/-- Found by the tactic `generating_function`. -/
theorem P9776419732740051291.correct : P9776419732740051291.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029746, Nat.add_sub_cancel, A029746.P9776419732740051291.a, A029746.P15943029397173327638.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029746

/-! ## A029746.P8922241565783603616

`∩[A029748(n), A029749(n)]`
-/

namespace A029746.P8922241565783603616
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P8922241565783603616

namespace A029746

/-- `∩[A029748(n), A029749(n)]` -/
def P8922241565783603616.Spec : Prop :=
  ∀ n, (P8922241565783603616.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P2201031178907115938

`A029749(comp[Δ[A029714(n)]])`
-/

namespace A029746.P2201031178907115938
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029714 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A029746.P2201031178907115938

namespace A029746

/-- `A029749(comp[Δ[A029714(n)]])` -/
def P2201031178907115938.Spec : Prop :=
  ∀ n, P2201031178907115938.a n = A029746 n

end A029746

/-! ## A029746.P204291659487832070

`∪[A000079(n), A005009(n)]`
-/

namespace A029746.P204291659487832070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005009 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P204291659487832070

namespace A029746

/-- `∪[A000079(n), A005009(n)]` -/
def P204291659487832070.Spec : Prop :=
  ∀ n, (P204291659487832070.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P17164999729934965785

`∪[A000079(n), A135092(n)]`
-/

namespace A029746.P17164999729934965785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135092 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P17164999729934965785

namespace A029746

/-- `∪[A000079(n), A135092(n)]` -/
def P17164999729934965785.Spec : Prop :=
  ∀ n, (P17164999729934965785.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P6284223828150465529

`∪[2*A133600(n+1), A133600(n+1)]`
-/

namespace A029746.P6284223828150465529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A133600 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133600 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P6284223828150465529

namespace A029746

/-- `∪[2*A133600(n+1), A133600(n+1)]` -/
def P6284223828150465529.Spec : Prop :=
  ∀ n, (P6284223828150465529.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P17490397130424130680

`∩[A003591(n+1), A029748(n)]`
-/

namespace A029746.P17490397130424130680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P17490397130424130680

namespace A029746

/-- `∩[A003591(n+1), A029748(n)]` -/
def P17490397130424130680.Spec : Prop :=
  ∀ n, (P17490397130424130680.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P5741264314451389873

`∩[A003591(n+1), A029749(n)]`
-/

namespace A029746.P5741264314451389873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P5741264314451389873

namespace A029746

/-- `∩[A003591(n+1), A029749(n)]` -/
def P5741264314451389873.Spec : Prop :=
  ∀ n, (P5741264314451389873.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P11884385994400722951

`∩[A003591(n+1), A029750(n+1)]`
-/

namespace A029746.P11884385994400722951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P11884385994400722951

namespace A029746

/-- `∩[A003591(n+1), A029750(n+1)]` -/
def P11884385994400722951.Spec : Prop :=
  ∀ n, (P11884385994400722951.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P12023696924184365544

`∩[A003591(n+1), A103969(n+1)]`
-/

namespace A029746.P12023696924184365544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P12023696924184365544

namespace A029746

/-- `∩[A003591(n+1), A103969(n+1)]` -/
def P12023696924184365544.Spec : Prop :=
  ∀ n, (P12023696924184365544.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P15028469879365510856

`∩[A003591(n+1), A246074(n+1)]`
-/

namespace A029746.P15028469879365510856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246074 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P15028469879365510856

namespace A029746

/-- `∩[A003591(n+1), A246074(n+1)]` -/
def P15028469879365510856.Spec : Prop :=
  ∀ n, (P15028469879365510856.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P14142479898617172304

`∩[A003591(n+1), A246075(n+1)]`
-/

namespace A029746.P14142479898617172304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P14142479898617172304

namespace A029746

/-- `∩[A003591(n+1), A246075(n+1)]` -/
def P14142479898617172304.Spec : Prop :=
  ∀ n, (P14142479898617172304.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P2264611394764389892

`∩[A003591(n+1), A246077(n+1)]`
-/

namespace A029746.P2264611394764389892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003591 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246077 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P2264611394764389892

namespace A029746

/-- `∩[A003591(n+1), A246077(n+1)]` -/
def P2264611394764389892.Spec : Prop :=
  ∀ n, (P2264611394764389892.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P985815500354103669

`record[gcd(A029748(2*n+1), A029748(n))]`
-/

namespace A029746.P985815500354103669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029748 (2 * n + 1)) (A029748 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029746.P985815500354103669

namespace A029746

/-- `record[gcd(A029748(2*n+1), A029748(n))]` -/
def P985815500354103669.Spec : Prop :=
  ∀ n, (P985815500354103669.a n : ℤ) = A029746 n

end A029746

/-! ## A029746.P12194518637704056195

`∩[A023758(n+1), A029749(n)]`
-/

namespace A029746.P12194518637704056195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029746.P12194518637704056195

namespace A029746

/-- `∩[A023758(n+1), A029749(n)]` -/
def P12194518637704056195.Spec : Prop :=
  ∀ n, (P12194518637704056195.a n : ℤ) = A029746 n

end A029746

/-!
# A029747: Numbers of the form 2^k times 1, 3 or 5.

The programs for A029747, the canonical program `A029747.P10564958797820143106` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029747 has offset 1).

The definition of A029747 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029747.P10564958797820143106

`2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029747

/-- `2*a(n-3)` -/
def P10564958797820143106.Spec : Prop :=
  ∀ n, (P10564958797820143106.a n : ℤ) = A029747 (n + 1)

theorem P10564958797820143106.correct : P10564958797820143106.Spec := by
  intro n
  simp only [A029747, Nat.add_sub_cancel]

end A029747

/-! ## A029747.P8310220622988239234

`ogf((1+2x+3x^2+2x^3+x^4)/(1-2x^3))`
-/

namespace A029747.P8310220622988239234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 2, 1] [1, 0, 0, -2] n

end

end A029747.P8310220622988239234

namespace A029747

/-- `ogf((1+2x+3x^2+2x^3+x^4)/(1-2x^3))` -/
def P8310220622988239234.Spec : Prop :=
  ∀ n, P8310220622988239234.a n = A029747 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8310220622988239234.correct : P8310220622988239234.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029747, Nat.add_sub_cancel, A029747.P8310220622988239234.a, A029747.P10564958797820143106.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029747

/-! ## A029747.P1767469589108851509

`record[2*T(n-1,k-1)]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5`
-/

namespace A029747.P1767469589108851509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 4, 5] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029747.P1767469589108851509

namespace A029747

/-- `record[2*T(n-1,k-1)]` -/
def P1767469589108851509.Spec : Prop :=
  ∀ n, (P1767469589108851509.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P5559401087186734084

`∑[ceil(2^(floor(n/3)-1))]`
-/

namespace A029747.P5559401087186734084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ (⌊(n : ℚ) / 3⌋ - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029747.P5559401087186734084

namespace A029747

/-- `∑[ceil(2^(floor(n/3)-1))]` -/
def P5559401087186734084.Spec : Prop :=
  ∀ n, P5559401087186734084.a n = A029747 (n + 1)

end A029747

/-! ## A029747.P9134950238459925532

`record[2*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=5`
-/

namespace A029747.P9134950238459925532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 3, 4, 5] fun n f1 =>
  2 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029747.P9134950238459925532

namespace A029747

/-- `record[2*T(n-1,k)]` -/
def P9134950238459925532.Spec : Prop :=
  ∀ n, (P9134950238459925532.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P2680467536117696675

`a(n-3)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5`
-/

namespace A029747.P2680467536117696675
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3, 4, 5] fun n a =>
  a (n - 3) + a (n - 3)

end

end A029747.P2680467536117696675

namespace A029747

/-- `a(n-3)+a(n-3)` -/
def P2680467536117696675.Spec : Prop :=
  ∀ n, (P2680467536117696675.a n : ℤ) = A029747 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P2680467536117696675.correct : P2680467536117696675.Spec := by
  intro n
  simp only [A029747, Nat.add_sub_cancel, A029747.P2680467536117696675.a, A029747.P10564958797820143106.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A029747

/-! ## A029747.P12455497053645604239

`A246074(A004279(n))`
-/

namespace A029747.P12455497053645604239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246074 (A004279 n).toNat

end

end A029747.P12455497053645604239

namespace A029747

/-- `A246074(A004279(n))` -/
def P12455497053645604239.Spec : Prop :=
  ∀ n, P12455497053645604239.a n = A029747 (n + 1)

end A029747

/-! ## A029747.P15953987969102325257

`A029750(A107750(n)+1)`
-/

namespace A029747.P15953987969102325257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (A107750 n + 1).toNat

end

end A029747.P15953987969102325257

namespace A029747

/-- `A029750(A107750(n)+1)` -/
def P15953987969102325257.Spec : Prop :=
  ∀ n, P15953987969102325257.a n = A029747 (n + 1)

end A029747

/-! ## A029747.P1703139206407021104

`∪[A094958(n+1), A063759(n)]`
-/

namespace A029747.P1703139206407021104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P1703139206407021104

namespace A029747

/-- `∪[A094958(n+1), A063759(n)]` -/
def P1703139206407021104.Spec : Prop :=
  ∀ n, (P1703139206407021104.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P14332751575468599002

`∩[A003401(n+1), A029750(n+1)]`
-/

namespace A029747.P14332751575468599002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P14332751575468599002

namespace A029747

/-- `∩[A003401(n+1), A029750(n+1)]` -/
def P14332751575468599002.Spec : Prop :=
  ∀ n, (P14332751575468599002.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P17539467519053539027

`∩[A003401(n+1), A246075(n+1)]`
-/

namespace A029747.P17539467519053539027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003401 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P17539467519053539027

namespace A029747

/-- `∩[A003401(n+1), A246075(n+1)]` -/
def P17539467519053539027.Spec : Prop :=
  ∀ n, (P17539467519053539027.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P10895883169533887047

`∪[A003945(n), A094958(n+1)]`
-/

namespace A029747.P10895883169533887047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P10895883169533887047

namespace A029747

/-- `∪[A003945(n), A094958(n+1)]` -/
def P10895883169533887047.Spec : Prop :=
  ∀ n, (P10895883169533887047.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P9470254206591705749

`∪[A007283(n), A094958(n+1)]`
-/

namespace A029747.P9470254206591705749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P9470254206591705749

namespace A029747

/-- `∪[A007283(n), A094958(n+1)]` -/
def P9470254206591705749.Spec : Prop :=
  ∀ n, (P9470254206591705749.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P305347679138197893

`∪[A042950(n), A094958(n+1)]`
-/

namespace A029747.P305347679138197893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P305347679138197893

namespace A029747

/-- `∪[A042950(n), A094958(n+1)]` -/
def P305347679138197893.Spec : Prop :=
  ∀ n, (P305347679138197893.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P929667108802514002

`∪[A063759(n), A084215(n)]`
-/

namespace A029747.P929667108802514002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P929667108802514002

namespace A029747

/-- `∪[A063759(n), A084215(n)]` -/
def P929667108802514002.Spec : Prop :=
  ∀ n, (P929667108802514002.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P2012655013908588435

`∪[A020714(n), A029744(n+1)]`
-/

namespace A029747.P2012655013908588435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P2012655013908588435

namespace A029747

/-- `∪[A020714(n), A029744(n+1)]` -/
def P2012655013908588435.Spec : Prop :=
  ∀ n, (P2012655013908588435.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P13553080419818411855

`∪[A029744(n+1), A084215(n)]`
-/

namespace A029747.P13553080419818411855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P13553080419818411855

namespace A029747

/-- `∪[A029744(n+1), A084215(n)]` -/
def P13553080419818411855.Spec : Prop :=
  ∀ n, (P13553080419818411855.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P15377447035739098025

`∪[A029744(n+1), A146523(n)]`
-/

namespace A029747.P15377447035739098025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146523 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P15377447035739098025

namespace A029747

/-- `∪[A029744(n+1), A146523(n)]` -/
def P15377447035739098025.Spec : Prop :=
  ∀ n, (P15377447035739098025.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P12222554506332929791

`∪[A084215(n), A163978(n+1)]`
-/

namespace A029747.P12222554506332929791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163978 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P12222554506332929791

namespace A029747

/-- `∪[A084215(n), A163978(n+1)]` -/
def P12222554506332929791.Spec : Prop :=
  ∀ n, (P12222554506332929791.a n : ℤ) = A029747 (n + 1)

end A029747

/-! ## A029747.P13993035031140095075

`∪[A084215(n), A164090(n+1)]`
-/

namespace A029747.P13993035031140095075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029747.P13993035031140095075

namespace A029747

/-- `∪[A084215(n), A164090(n+1)]` -/
def P13993035031140095075.Spec : Prop :=
  ∀ n, (P13993035031140095075.a n : ℤ) = A029747 (n + 1)

end A029747

/-!
# A029748: Numbers of the form 2^k times 1, 3 or 7.

The programs for A029748, the canonical program `A029748.P11017937729132809984` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029748 has offset 0).

The definition of A029748 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029748.P11017937729132809984

`2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=6, a(5)=7`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029748

/-- `2*a(n-3)` -/
def P11017937729132809984.Spec : Prop :=
  ∀ n, (P11017937729132809984.a n : ℤ) = A029748 n

theorem P11017937729132809984.correct : P11017937729132809984.Spec := by
  intro n
  simp only [A029748]

end A029748

/-! ## A029748.P11221341756004139267

`ogf((1+2x+3x^2+2x^3+2x^4+x^5)/(1-2x^3))`
-/

namespace A029748.P11221341756004139267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 2, 2, 1] [1, 0, 0, -2] n

end

end A029748.P11221341756004139267

namespace A029748

/-- `ogf((1+2x+3x^2+2x^3+2x^4+x^5)/(1-2x^3))` -/
def P11221341756004139267.Spec : Prop :=
  ∀ n, P11221341756004139267.a n = A029748 n

/-- Found by the tactic `generating_function`. -/
theorem P11221341756004139267.correct : P11221341756004139267.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029748, Nat.add_sub_cancel, A029748.P11221341756004139267.a, A029748.P11017937729132809984.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029748

/-! ## A029748.P1180616002678061857

`record[or(2*T(n-1,k), T(n-1,k-1))]` with `a(0)=1, a(1)=-2, a(2)=1, a(3)=1, a(4)=1`
-/

namespace A029748.P1180616002678061857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 1, 1, 1] fun n f1 =>
  Int.lor (2 * SequenceMachineLib.triUp f1 n) (SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029748.P1180616002678061857

namespace A029748

/-- `record[or(2*T(n-1,k), T(n-1,k-1))]` -/
def P1180616002678061857.Spec : Prop :=
  ∀ n, P1180616002678061857.a n = A029748 n

end A029748

/-! ## A029748.P14503048552608531535

`∑[A076736(∑[n²%3]+1)]`
-/

namespace A029748.P14503048552608531535
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 % 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076736 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029748.P14503048552608531535

namespace A029748

/-- `∑[A076736(∑[n²%3]+1)]` -/
def P14503048552608531535.Spec : Prop :=
  ∀ n, P14503048552608531535.a n = A029748 n

end A029748

/-! ## A029748.P4757506598290541820

`∑[A076736(round((2*n+1)/3)+1)]`
-/

namespace A029748.P4757506598290541820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076736 (SequenceMachineLib.roundAway ((2 * n + 1 : ℚ) / 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029748.P4757506598290541820

namespace A029748

/-- `∑[A076736(round((2*n+1)/3)+1)]` -/
def P4757506598290541820.Spec : Prop :=
  ∀ n, P4757506598290541820.a n = A029748 n

end A029748

/-! ## A029748.P1814155689972325214

`A029750(A319371(n+1))`
-/

namespace A029748.P1814155689972325214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (A319371 (n + 1)).toNat

end

end A029748.P1814155689972325214

namespace A029748

/-- `A029750(A319371(n+1))` -/
def P1814155689972325214.Spec : Prop :=
  ∀ n, P1814155689972325214.a n = A029748 n

end A029748

/-! ## A029748.P7571876707542679311

`∪[A029746(n), A063759(n)]`
-/

namespace A029748.P7571876707542679311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P7571876707542679311

namespace A029748

/-- `∪[A029746(n), A063759(n)]` -/
def P7571876707542679311.Spec : Prop :=
  ∀ n, (P7571876707542679311.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P10603869097760644320

`A029749(n)-A158780(A004523(n))`
-/

namespace A029748.P10603869097760644320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n - A158780 (A004523 n).toNat

end

end A029748.P10603869097760644320

namespace A029748

/-- `A029749(n)-A158780(A004523(n))` -/
def P10603869097760644320.Spec : Prop :=
  ∀ n, P10603869097760644320.a n = A029748 n

end A029748

/-! ## A029748.P16438549156350724412

`∪[A003945(n), A029746(n)]`
-/

namespace A029748.P16438549156350724412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P16438549156350724412

namespace A029748

/-- `∪[A003945(n), A029746(n)]` -/
def P16438549156350724412.Spec : Prop :=
  ∀ n, (P16438549156350724412.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P15935636734984576446

`∪[A007283(n), A029746(n)]`
-/

namespace A029748.P15935636734984576446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P15935636734984576446

namespace A029748

/-- `∪[A007283(n), A029746(n)]` -/
def P15935636734984576446.Spec : Prop :=
  ∀ n, (P15935636734984576446.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P11969841592441734074

`∪[A029746(n), A042950(n)]`
-/

namespace A029748.P11969841592441734074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P11969841592441734074

namespace A029748

/-- `∪[A029746(n), A042950(n)]` -/
def P11969841592441734074.Spec : Prop :=
  ∀ n, (P11969841592441734074.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P4246271419578182811

`∩[A023758(n+1), A029750(n+1)]`
-/

namespace A029748.P4246271419578182811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P4246271419578182811

namespace A029748

/-- `∩[A023758(n+1), A029750(n+1)]` -/
def P4246271419578182811.Spec : Prop :=
  ∀ n, (P4246271419578182811.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P8910752976770354045

`∩[A023758(n+1), A246075(n+1)]`
-/

namespace A029748.P8910752976770354045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246075 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P8910752976770354045

namespace A029748

/-- `∩[A023758(n+1), A246075(n+1)]` -/
def P8910752976770354045.Spec : Prop :=
  ∀ n, (P8910752976770354045.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P1405791841235765105

`record[A000959(A002260(n+1))*A130321(n)]`
-/

namespace A029748.P1405791841235765105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000959 (A002260 (n + 1)).toNat * A130321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029748.P1405791841235765105

namespace A029748

/-- `record[A000959(A002260(n+1))*A130321(n)]` -/
def P1405791841235765105.Spec : Prop :=
  ∀ n, P1405791841235765105.a n = A029748 n

end A029748

/-! ## A029748.P481447971602531259

`record[A002061(A002262(n))*A057728(n+1)]`
-/

namespace A029748.P481447971602531259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A002262 n).toNat * A057728 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029748.P481447971602531259

namespace A029748

/-- `record[A002061(A002262(n))*A057728(n+1)]` -/
def P481447971602531259.Spec : Prop :=
  ∀ n, P481447971602531259.a n = A029748 n

end A029748

/-! ## A029748.P2393680278890202388

`∩[A029750(n+1), A108319(n+1)]`
-/

namespace A029748.P2393680278890202388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108319 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P2393680278890202388

namespace A029748

/-- `∩[A029750(n+1), A108319(n+1)]` -/
def P2393680278890202388.Spec : Prop :=
  ∀ n, (P2393680278890202388.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P13415973021142792479

`∩[A029750(n+1), A191281(n+1)]`
-/

namespace A029748.P13415973021142792479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P13415973021142792479

namespace A029748

/-- `∩[A029750(n+1), A191281(n+1)]` -/
def P13415973021142792479.Spec : Prop :=
  ∀ n, (P13415973021142792479.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P16472359906303682720

`∩[A103969(n+1), A191281(n+1)]`
-/

namespace A029748.P16472359906303682720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P16472359906303682720

namespace A029748

/-- `∩[A103969(n+1), A191281(n+1)]` -/
def P16472359906303682720.Spec : Prop :=
  ∀ n, (P16472359906303682720.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P18201529588313157322

`∩[A108319(n+1), A191281(n+1)]`
-/

namespace A029748.P18201529588313157322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P18201529588313157322

namespace A029748

/-- `∩[A108319(n+1), A191281(n+1)]` -/
def P18201529588313157322.Spec : Prop :=
  ∀ n, (P18201529588313157322.a n : ℤ) = A029748 n

end A029748

/-! ## A029748.P1709174401654569128

`∩[A191281(n+1), A246074(n+1)]`
-/

namespace A029748.P1709174401654569128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191281 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246074 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029748.P1709174401654569128

namespace A029748

/-- `∩[A191281(n+1), A246074(n+1)]` -/
def P1709174401654569128.Spec : Prop :=
  ∀ n, (P1709174401654569128.a n : ℤ) = A029748 n

end A029748

/-!
# A029749: Numbers of the form 2^k times 1, 5 or 7.

The programs for A029749, the canonical program `A029749.P3177627627170957820` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029749 has offset 0).

The definition of A029749 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029749.P3177627627170957820

`2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=5, a(4)=7`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029749

/-- `2*a(n-3)` -/
def P3177627627170957820.Spec : Prop :=
  ∀ n, (P3177627627170957820.a n : ℤ) = A029749 n

theorem P3177627627170957820.correct : P3177627627170957820.Spec := by
  intro n
  simp only [A029749]

end A029749

/-! ## A029749.P15617907055639330889

`ogf((1+2x+4x^2+3x^3+3x^4)/(1-2x^3))`
-/

namespace A029749.P15617907055639330889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 4, 3, 3] [1, 0, 0, -2] n

end

end A029749.P15617907055639330889

namespace A029749

/-- `ogf((1+2x+4x^2+3x^3+3x^4)/(1-2x^3))` -/
def P15617907055639330889.Spec : Prop :=
  ∀ n, P15617907055639330889.a n = A029749 n

/-- Found by the tactic `generating_function`. -/
theorem P15617907055639330889.correct : P15617907055639330889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029749, Nat.add_sub_cancel, A029749.P15617907055639330889.a, A029749.P3177627627170957820.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029749

/-! ## A029749.P2964389225534771273

`a(n-3)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=5, a(4)=7`
-/

namespace A029749.P2964389225534771273
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 5, 7] fun n a =>
  a (n - 3) + a (n - 3)

end

end A029749.P2964389225534771273

namespace A029749

/-- `a(n-3)+a(n-3)` -/
def P2964389225534771273.Spec : Prop :=
  ∀ n, (P2964389225534771273.a n : ℤ) = A029749 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2964389225534771273.correct : P2964389225534771273.Spec := by
  intro n
  simp only [A029749, Nat.add_sub_cancel, A029749.P2964389225534771273.a, A029749.P3177627627170957820.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A029749

/-! ## A029749.P7687148709424753492

`∪[A094958(n+1), A029746(n)]`
-/

namespace A029749.P7687148709424753492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P7687148709424753492

namespace A029749

/-- `∪[A094958(n+1), A029746(n)]` -/
def P7687148709424753492.Spec : Prop :=
  ∀ n, (P7687148709424753492.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P1674051268104655197

`∪[A029746(n), A164682(n+1)]`
-/

namespace A029749.P1674051268104655197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164682 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P1674051268104655197

namespace A029749

/-- `∪[A029746(n), A164682(n+1)]` -/
def P1674051268104655197.Spec : Prop :=
  ∀ n, (P1674051268104655197.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P10847114992945576925

`∑[A000079((n+1)%A086161(n))]`
-/

namespace A029749.P10847114992945576925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (Int.tmod (n + 1 : ℤ) (A086161 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029749.P10847114992945576925

namespace A029749

/-- `∑[A000079((n+1)%A086161(n))]` -/
def P10847114992945576925.Spec : Prop :=
  ∀ n, P10847114992945576925.a n = A029749 n

end A029749

/-! ## A029749.P8844537821753212394

`∑[abs(A117575(A173773(n)%(n+2)+1))]`
-/

namespace A029749.P8844537821753212394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117575 (Int.tmod (A173773 n) (n + 2 : ℤ) + 1).toNat|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029749.P8844537821753212394

namespace A029749

/-- `∑[abs(A117575(A173773(n)%(n+2)+1))]` -/
def P8844537821753212394.Spec : Prop :=
  ∀ n, P8844537821753212394.a n = A029749 n

end A029749

/-! ## A029749.P6528448592887513078

`A158780(A004523(n))+A029748(n)`
-/

namespace A029749.P6528448592887513078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158780 (A004523 n).toNat + A029748 n

end

end A029749.P6528448592887513078

namespace A029749

/-- `A158780(A004523(n))+A029748(n)` -/
def P6528448592887513078.Spec : Prop :=
  ∀ n, P6528448592887513078.a n = A029749 n

end A029749

/-! ## A029749.P4796023696468602961

`∪[A000079(n), A070875(n)]`
-/

namespace A029749.P4796023696468602961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070875 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P4796023696468602961

namespace A029749

/-- `∪[A000079(n), A070875(n)]` -/
def P4796023696468602961.Spec : Prop :=
  ∀ n, (P4796023696468602961.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P1891406432866125259

`∪[A029746(n), A070875(n)]`
-/

namespace A029749.P1891406432866125259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070875 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P1891406432866125259

namespace A029749

/-- `∪[A029746(n), A070875(n)]` -/
def P1891406432866125259.Spec : Prop :=
  ∀ n, (P1891406432866125259.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P17228687492130026144

`∪[A005009(n), A094958(n+1)]`
-/

namespace A029749.P17228687492130026144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005009 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P17228687492130026144

namespace A029749

/-- `∪[A005009(n), A094958(n+1)]` -/
def P17228687492130026144.Spec : Prop :=
  ∀ n, (P17228687492130026144.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P7514801779479210124

`∪[A070875(n), A094958(n+1)]`
-/

namespace A029749.P7514801779479210124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070875 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P7514801779479210124

namespace A029749

/-- `∪[A070875(n), A094958(n+1)]` -/
def P7514801779479210124.Spec : Prop :=
  ∀ n, (P7514801779479210124.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P15072651552218230852

`∪[A094958(n+1), A135092(n)]`
-/

namespace A029749.P15072651552218230852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094958 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135092 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P15072651552218230852

namespace A029749

/-- `∪[A094958(n+1), A135092(n)]` -/
def P15072651552218230852.Spec : Prop :=
  ∀ n, (P15072651552218230852.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P4449926021203995476

`3*A029747(n)-a(n-1)` with `a(0)=1`
-/

namespace A029749.P4449926021203995476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * A029747 n - a (n - 1)

end

end A029749.P4449926021203995476

namespace A029749

/-- `3*A029747(n)-a(n-1)` -/
def P4449926021203995476.Spec : Prop :=
  ∀ n, P4449926021203995476.a n = A029749 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4449926021203995476.correct : P4449926021203995476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A029749] [A029749.P4449926021203995476.a, A029749.P3177627627170957820.a] [A029747, A029747.P10564958797820143106.a]

end A029749

/-! ## A029749.P17917987120101070426

`∪[A020714(n), A029746(n)]`
-/

namespace A029749.P17917987120101070426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P17917987120101070426

namespace A029749

/-- `∪[A020714(n), A029746(n)]` -/
def P17917987120101070426.Spec : Prop :=
  ∀ n, (P17917987120101070426.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P18322559461294716076

`∪[A029746(n), A084215(n)]`
-/

namespace A029749.P18322559461294716076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P18322559461294716076

namespace A029749

/-- `∪[A029746(n), A084215(n)]` -/
def P18322559461294716076.Spec : Prop :=
  ∀ n, (P18322559461294716076.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P3210533432493360993

`∪[A029746(n), A146523(n)]`
-/

namespace A029749.P3210533432493360993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146523 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P3210533432493360993

namespace A029749

/-- `∪[A029746(n), A146523(n)]` -/
def P3210533432493360993.Spec : Prop :=
  ∀ n, (P3210533432493360993.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P13489043572197364740

`∑[A059268(lt[A059268(n+4), 5])]`
-/

namespace A029749.P13489043572197364740
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (n + 4)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029749.P13489043572197364740

namespace A029749

/-- `∑[A059268(lt[A059268(n+4), 5])]` -/
def P13489043572197364740.Spec : Prop :=
  ∀ n, P13489043572197364740.a n = A029749 n

end A029749

/-! ## A029749.P3253718899010060625

`record[gcd(A029750(3*n+1), A029750(n+1))]`
-/

namespace A029749.P3253718899010060625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029750 (3 * n + 1)) (A029750 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029749.P3253718899010060625

namespace A029749

/-- `record[gcd(A029750(3*n+1), A029750(n+1))]` -/
def P3253718899010060625.Spec : Prop :=
  ∀ n, (P3253718899010060625.a n : ℤ) = A029749 n

end A029749

/-! ## A029749.P8239149237557024105

`∩[A029750(n+1), A108513(n+1)]`
-/

namespace A029749.P8239149237557024105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029750 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108513 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029749.P8239149237557024105

namespace A029749

/-- `∩[A029750(n+1), A108513(n+1)]` -/
def P8239149237557024105.Spec : Prop :=
  ∀ n, (P8239149237557024105.a n : ℤ) = A029749 n

end A029749

/-!
# A029750: List of numbers of the form 2^k times 1, 3, 5 or 7.

The programs for A029750, the canonical program `A029750.P3814528908333376430` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029750 has offset 1).

The definition of A029750 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029750.P3814528908333376430

`2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029750

/-- `2*a(n-4)` -/
def P3814528908333376430.Spec : Prop :=
  ∀ n, (P3814528908333376430.a n : ℤ) = A029750 (n + 1)

theorem P3814528908333376430.correct : P3814528908333376430.Spec := by
  intro n
  simp only [A029750, Nat.add_sub_cancel]

end A029750

/-! ## A029750.P13379433225646764649

`ogf((1+2x+3x^2+4x^3+3x^4+2x^5+x^6)/(1-2x^4))`
-/

namespace A029750.P13379433225646764649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 4, 3, 2, 1] [1, 0, 0, 0, -2] n

end

end A029750.P13379433225646764649

namespace A029750

/-- `ogf((1+2x+3x^2+4x^3+3x^4+2x^5+x^6)/(1-2x^4))` -/
def P13379433225646764649.Spec : Prop :=
  ∀ n, P13379433225646764649.a n = A029750 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13379433225646764649.correct : P13379433225646764649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A029750, Nat.add_sub_cancel, A029750.P13379433225646764649.a, A029750.P3814528908333376430.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A029750

/-! ## A029750.P7856746960217052692

`∑[ceil(2^(floor(n/4)-1))]`
-/

namespace A029750.P7856746960217052692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ (⌊(n : ℚ) / 4⌋ - 1 : ℤ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029750.P7856746960217052692

namespace A029750

/-- `∑[ceil(2^(floor(n/4)-1))]` -/
def P7856746960217052692.Spec : Prop :=
  ∀ n, P7856746960217052692.a n = A029750 (n + 1)

end A029750

/-! ## A029750.P11675650161639988130

`A385396(n+1)+1`
-/

namespace A029750.P11675650161639988130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385396 (n + 1) + 1

end

end A029750.P11675650161639988130

namespace A029750

/-- `A385396(n+1)+1` -/
def P11675650161639988130.Spec : Prop :=
  ∀ n, P11675650161639988130.a n = A029750 (n + 1)

end A029750

/-! ## A029750.P11351353645765932568

`∪[A029748(n), A029749(n)]`
-/

namespace A029750.P11351353645765932568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P11351353645765932568

namespace A029750

/-- `∪[A029748(n), A029749(n)]` -/
def P11351353645765932568.Spec : Prop :=
  ∀ n, (P11351353645765932568.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P5722587985055432987

`∪[A029749(n), A063759(n)]`
-/

namespace A029750.P5722587985055432987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063759 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P5722587985055432987

namespace A029750

/-- `∪[A029749(n), A063759(n)]` -/
def P5722587985055432987.Spec : Prop :=
  ∀ n, (P5722587985055432987.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P12773919654610791332

`A011782(A002265(n))+a(n-1)` with `a(0)=1`
-/

namespace A029750.P12773919654610791332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011782 (A002265 n).toNat + a (n - 1)

end

end A029750.P12773919654610791332

namespace A029750

/-- `A011782(A002265(n))+a(n-1)` -/
def P12773919654610791332.Spec : Prop :=
  ∀ n, P12773919654610791332.a n = A029750 (n + 1)

end A029750

/-! ## A029750.P8660267615640958870

`A166444(A047201(n+1)-n)+a(n-1)` with `a(0)=1`
-/

namespace A029750.P8660267615640958870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A166444 (A047201 (n + 1) - (n : ℤ)).toNat + a (n - 1)

end

end A029750.P8660267615640958870

namespace A029750

/-- `A166444(A047201(n+1)-n)+a(n-1)` -/
def P8660267615640958870.Spec : Prop :=
  ∀ n, P8660267615640958870.a n = A029750 (n + 1)

end A029750

/-! ## A029750.P2292040066235661948

`∪[A029748(n), A070875(n)]`
-/

namespace A029750.P2292040066235661948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070875 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P2292040066235661948

namespace A029750

/-- `∪[A029748(n), A070875(n)]` -/
def P2292040066235661948.Spec : Prop :=
  ∀ n, (P2292040066235661948.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P9876644281261246003

`∪[A003945(n), A029749(n)]`
-/

namespace A029750.P9876644281261246003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P9876644281261246003

namespace A029750

/-- `∪[A003945(n), A029749(n)]` -/
def P9876644281261246003.Spec : Prop :=
  ∀ n, (P9876644281261246003.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P17635569271719789115

`∪[A007283(n), A029749(n)]`
-/

namespace A029750.P17635569271719789115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P17635569271719789115

namespace A029750

/-- `∪[A007283(n), A029749(n)]` -/
def P17635569271719789115.Spec : Prop :=
  ∀ n, (P17635569271719789115.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P2655253450755286111

`∪[A029749(n), A042950(n)]`
-/

namespace A029750.P2655253450755286111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029749 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042950 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P2655253450755286111

namespace A029750

/-- `∪[A029749(n), A042950(n)]` -/
def P2655253450755286111.Spec : Prop :=
  ∀ n, (P2655253450755286111.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P12459495204591263016

`∪[A029746(n), A029747(A114119(n))]`
-/

namespace A029750.P12459495204591263016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029747 (A114119 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P12459495204591263016

namespace A029750

/-- `∪[A029746(n), A029747(A114119(n))]` -/
def P12459495204591263016.Spec : Prop :=
  ∀ n, (P12459495204591263016.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P17927601036926278816

`∪[A020714(n), A029748(n)]`
-/

namespace A029750.P17927601036926278816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020714 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P17927601036926278816

namespace A029750

/-- `∪[A020714(n), A029748(n)]` -/
def P17927601036926278816.Spec : Prop :=
  ∀ n, (P17927601036926278816.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P5372844509749960488

`∪[A029748(n), A084215(n)]`
-/

namespace A029750.P5372844509749960488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084215 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P5372844509749960488

namespace A029750

/-- `∪[A029748(n), A084215(n)]` -/
def P5372844509749960488.Spec : Prop :=
  ∀ n, (P5372844509749960488.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P1776406758955295809

`∪[A029748(n), A146523(n)]`
-/

namespace A029750.P1776406758955295809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029748 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146523 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P1776406758955295809

namespace A029750

/-- `∪[A029748(n), A146523(n)]` -/
def P1776406758955295809.Spec : Prop :=
  ∀ n, (P1776406758955295809.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P14155379742704052662

`record[A257727(n+1)]`
-/

namespace A029750.P14155379742704052662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029750.P14155379742704052662

namespace A029750

/-- `record[A257727(n+1)]` -/
def P14155379742704052662.Spec : Prop :=
  ∀ n, P14155379742704052662.a n = A029750 (n + 1)

end A029750

/-! ## A029750.P14616925166170808965

`record[A246377(A257730(n+1))]`
-/

namespace A029750.P14616925166170808965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246377 (A257730 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029750.P14616925166170808965

namespace A029750

/-- `record[A246377(A257730(n+1))]` -/
def P14616925166170808965.Spec : Prop :=
  ∀ n, P14616925166170808965.a n = A029750 (n + 1)

end A029750

/-! ## A029750.P13713130285693357456

`∩[A002473(n+1), A254099(n+1)]`
-/

namespace A029750.P13713130285693357456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P13713130285693357456

namespace A029750

/-- `∩[A002473(n+1), A254099(n+1)]` -/
def P13713130285693357456.Spec : Prop :=
  ∀ n, (P13713130285693357456.a n : ℤ) = A029750 (n + 1)

end A029750

/-! ## A029750.P1498138750333451181

`∩[A171987(n+1), A254099(n+1)]`
-/

namespace A029750.P1498138750333451181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254099 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029750.P1498138750333451181

namespace A029750

/-- `∩[A171987(n+1), A254099(n+1)]` -/
def P1498138750333451181.Spec : Prop :=
  ∀ n, (P1498138750333451181.a n : ℤ) = A029750 (n + 1)

end A029750

/-!
# A029752: Theta series of any of the 5 extremal odd unimodular 32-dimensional lattices (with minimal norm 4).

The programs for A029752, there is no canonical definition to state claims against.
-/

/-! ## A029752.P13665348355162682246

`A001844(n)*A327197(A006355(n))`
-/

namespace A029752.P13665348355162682246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n * A327197 (A006355 n).toNat

end

end A029752.P13665348355162682246

/-!
# A029757: a(n) = 5^n mod 2^n.

The programs for A029757, the canonical program `A029757.P11747235013291575974` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029757 has offset 0).

The definition of A029757 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5^n)%(2^n)` (program `A029757.P11747235013291575974`, by `A029757.P11747235013291575974.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A029757.P11747235013291575974

`(5^n)%(2^n)`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029757

/-- `(5^n)%(2^n)` -/
def P11747235013291575974.Spec : Prop :=
  ∀ n, (P11747235013291575974.a n : ℤ) = A029757 n

theorem P11747235013291575974.correct : P11747235013291575974.Spec := by
  intro n
  simp only [A029757]

end A029757

/-! ## A029757.P15189150904944241081

`A139735(n)/2^n`
-/

namespace A029757.P15189150904944241081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139735 n : ℚ) / (2 ^ n : ℚ)

end

end A029757.P15189150904944241081

namespace A029757

/-- `A139735(n)/2^n` -/
def P15189150904944241081.Spec : Prop :=
  ∀ n, P15189150904944241081.a n = (A029757 n : ℚ)

end A029757

/-! ## A029757.P4268817618054596725

`and(A000225(n), A138589(n))`
-/

namespace A029757.P4268817618054596725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000225 n) (A138589 n)

end

end A029757.P4268817618054596725

namespace A029757

/-- `and(A000225(n), A138589(n))` -/
def P4268817618054596725.Spec : Prop :=
  ∀ n, P4268817618054596725.a n = A029757 n

end A029757

/-! ## A029757.P9724468012751002746

`and(A036563(n), A138589(n))`
-/

namespace A029757.P9724468012751002746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A036563 n) (A138589 n)

end

end A029757.P9724468012751002746

namespace A029757

/-- `and(A036563(n), A138589(n))` -/
def P9724468012751002746.Spec : Prop :=
  ∀ n, P9724468012751002746.a n = A029757 n

end A029757

/-! ## A029757.P2621978362361051072

`and(A099393(n), A138589(n))`
-/

namespace A029757.P2621978362361051072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A099393 n) (A138589 n)

end

end A029757.P2621978362361051072

namespace A029757

/-- `and(A099393(n), A138589(n))` -/
def P2621978362361051072.Spec : Prop :=
  ∀ n, P2621978362361051072.a n = A029757 n

end A029757

/-! ## A029757.P16477057796175469723

`and(A138589(n), A166956(n))`
-/

namespace A029757.P16477057796175469723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A138589 n) (A166956 n)

end

end A029757.P16477057796175469723

namespace A029757

/-- `and(A138589(n), A166956(n))` -/
def P16477057796175469723.Spec : Prop :=
  ∀ n, P16477057796175469723.a n = A029757 n

end A029757

/-! ## A029757.P14605912302192042127

`and(A138589(n), A255047(n))`
-/

namespace A029757.P14605912302192042127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A138589 n) (A255047 n)

end

end A029757.P14605912302192042127

namespace A029757

/-- `and(A138589(n), A255047(n))` -/
def P14605912302192042127.Spec : Prop :=
  ∀ n, P14605912302192042127.a n = A029757 n

end A029757

/-! ## A029757.P9233160841001895783

`and(A000918(n)+1, A138589(n))`
-/

namespace A029757.P9233160841001895783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000918 n + 1) (A138589 n)

end

end A029757.P9233160841001895783

namespace A029757

/-- `and(A000918(n)+1, A138589(n))` -/
def P9233160841001895783.Spec : Prop :=
  ∀ n, P9233160841001895783.a n = A029757 n

end A029757

/-! ## A029757.P1574323549511140376

`and(A092431(n+1), A138589(n))`
-/

namespace A029757.P1574323549511140376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A092431 (n + 1)) (A138589 n)

end

end A029757.P1574323549511140376

namespace A029757

/-- `and(A092431(n+1), A138589(n))` -/
def P1574323549511140376.Spec : Prop :=
  ∀ n, P1574323549511140376.a n = A029757 n

end A029757

/-! ## A029757.P514858334037993033

`and(2^n-1, 5^n)`
-/

namespace A029757.P514858334037993033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((2 ^ n : ℤ) - 1) (5 ^ n : ℤ)

end

end A029757.P514858334037993033

namespace A029757

/-- `and(2^n-1, 5^n)` -/
def P514858334037993033.Spec : Prop :=
  ∀ n, P514858334037993033.a n = A029757 n

end A029757

/-!
# A029758: Number of AVL trees of height n.

The programs for A029758, the canonical program `A029758.P8138977406896934418` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029758 has offset 0).

The definition of A029758 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029758.P8138977406896934418

`a(n-1)*(a(n-1)+2*a(n-2))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029758

/-- `a(n-1)*(a(n-1)+2*a(n-2))` -/
def P8138977406896934418.Spec : Prop :=
  ∀ n, (P8138977406896934418.a n : ℤ) = A029758 n

theorem P8138977406896934418.correct : P8138977406896934418.Spec := by
  intro n
  simp only [A029758]

end A029758

/-! ## A029758.P8621983659408405878

`(a(n-1)+a(n-2))²-a(n-2)²` with `a(0)=1, a(1)=1`
-/

namespace A029758.P8621983659408405878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (a (n - 1) + a (n - 2)) ^ 2 - a (n - 2) ^ 2

end

end A029758.P8621983659408405878

namespace A029758

/-- `(a(n-1)+a(n-2))²-a(n-2)²` -/
def P8621983659408405878.Spec : Prop :=
  ∀ n, P8621983659408405878.a n = A029758 n

end A029758

/-! ## A029758.P10815060719487517476

`(2-(2*(1-a(n-2))-a(n-1)))*a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A029758.P10815060719487517476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 - (2 * (1 - a (n - 2)) - a (n - 1))) * a (n - 1)

end

end A029758.P10815060719487517476

namespace A029758

/-- `(2-(2*(1-a(n-2))-a(n-1)))*a(n-1)` -/
def P10815060719487517476.Spec : Prop :=
  ∀ n, P10815060719487517476.a n = A029758 n

end A029758

/-! ## A029758.P15254080166331784792

`floor(ratio[A029846(n+1)])`
-/

namespace A029758.P15254080166331784792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029846 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌋

end

end A029758.P15254080166331784792

namespace A029758

/-- `floor(ratio[A029846(n+1)])` -/
def P15254080166331784792.Spec : Prop :=
  ∀ n, P15254080166331784792.a n = A029758 n

end A029758

/-!
# A029759: Number of permutations which are the union of an increasing and a decreasing subsequence.

The programs for A029759, the canonical program `A029759.P13990774175886808026` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029759 has offset 0).

The definition of A029759 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029759.P13990774175886808026

`∑{#}[n, (-1)^#*A000984(floor(#/2))*A038207(C(n+1, 2)+#)]`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029759

/-- `∑{#}[n, (-1)^#*A000984(floor(#/2))*A038207(C(n+1, 2)+#)]` -/
def P13990774175886808026.Spec : Prop :=
  ∀ n, P13990774175886808026.a n = A029759 n

theorem P13990774175886808026.correct : P13990774175886808026.Spec := by
  intro n
  simp only [A029759]

end A029759

/-! ## A029759.P12226599410356748804

`(A126966(n)+A000984(n))/2`
-/

namespace A029759.P12226599410356748804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126966 n + A000984 n : ℚ) / 2

end

end A029759.P12226599410356748804

namespace A029759

/-- `(A126966(n)+A000984(n))/2` -/
def P12226599410356748804.Spec : Prop :=
  ∀ n, P12226599410356748804.a n = (A029759 n : ℚ)

end A029759

/-! ## A029759.P11279605090538466212

`A000984(n)+A000984(n)-A188622(n)`
-/

namespace A029759.P11279605090538466212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A000984 n - A188622 n)

end

end A029759.P11279605090538466212

namespace A029759

/-- `A000984(n)+A000984(n)-A188622(n)` -/
def P11279605090538466212.Spec : Prop :=
  ∀ n, P11279605090538466212.a n = A029759 n

end A029759

/-! ## A029759.P14138912094742245737

`A126966(n)-(A000984(n)-A188622(n))`
-/

namespace A029759.P14138912094742245737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n - (A000984 n - A188622 n)

end

end A029759.P14138912094742245737

namespace A029759

/-- `A126966(n)-(A000984(n)-A188622(n))` -/
def P14138912094742245737.Spec : Prop :=
  ∀ n, P14138912094742245737.a n = A029759 n

end A029759

/-! ## A029759.P13186341030016419584

`A028329(n)-A188622(n)`
-/

namespace A029759.P13186341030016419584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028329 n - A188622 n

end

end A029759.P13186341030016419584

namespace A029759

/-- `A028329(n)-A188622(n)` -/
def P13186341030016419584.Spec : Prop :=
  ∀ n, P13186341030016419584.a n = A029759 n

end A029759

/-! ## A029759.P18428145621192551416

`2*A000984(n)-A188622(n)`
-/

namespace A029759.P18428145621192551416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000984 n - A188622 n

end

end A029759.P18428145621192551416

namespace A029759

/-- `2*A000984(n)-A188622(n)` -/
def P18428145621192551416.Spec : Prop :=
  ∀ n, P18428145621192551416.a n = A029759 n

end A029759

/-! ## A029759.P4684233955982783288

`2*A082590(n)-A372611(n)`
-/

namespace A029759.P4684233955982783288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082590 n - A372611 n

end

end A029759.P4684233955982783288

namespace A029759

/-- `2*A082590(n)-A372611(n)` -/
def P4684233955982783288.Spec : Prop :=
  ∀ n, P4684233955982783288.a n = A029759 n

end A029759

/-! ## A029759.P6408429399261890254

`2*A188622(n)-A372420(n)`
-/

namespace A029759.P6408429399261890254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A188622 n - A372420 n

end

end A029759.P6408429399261890254

namespace A029759

/-- `2*A188622(n)-A372420(n)` -/
def P6408429399261890254.Spec : Prop :=
  ∀ n, P6408429399261890254.a n = A029759 n

end A029759

/-! ## A029759.P17370226748125397610

`A063886(2*n+1)-A188622(n)`
-/

namespace A029759.P17370226748125397610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063886 (2 * n + 1) - A188622 n

end

end A029759.P17370226748125397610

namespace A029759

/-- `A063886(2*n+1)-A188622(n)` -/
def P17370226748125397610.Spec : Prop :=
  ∀ n, P17370226748125397610.a n = A029759 n

end A029759

/-! ## A029759.P9763890594159099093

`A082590(n)+A126966(n)-A188622(n)`
-/

namespace A029759.P9763890594159099093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082590 n + (A126966 n - A188622 n)

end

end A029759.P9763890594159099093

namespace A029759

/-- `A082590(n)+A126966(n)-A188622(n)` -/
def P9763890594159099093.Spec : Prop :=
  ∀ n, P9763890594159099093.a n = A029759 n

end A029759

/-! ## A029759.P13001956492771855677

`A126966(n)+A372420(n)-A082590(n)`
-/

namespace A029759.P13001956492771855677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n + (A372420 n - A082590 n)

end

end A029759.P13001956492771855677

namespace A029759

/-- `A126966(n)+A372420(n)-A082590(n)` -/
def P13001956492771855677.Spec : Prop :=
  ∀ n, P13001956492771855677.a n = A029759 n

end A029759

/-! ## A029759.P13376225737309125353

`A082590(n)+A188622(n)-A372239(n)`
-/

namespace A029759.P13376225737309125353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082590 n + (A188622 n - A372239 n)

end

end A029759.P13376225737309125353

namespace A029759

/-- `A082590(n)+A188622(n)-A372239(n)` -/
def P13376225737309125353.Spec : Prop :=
  ∀ n, P13376225737309125353.a n = A029759 n

end A029759

/-! ## A029759.P6154678403366680504

`A000984(n)+A372420(n)-A372239(n)`
-/

namespace A029759.P6154678403366680504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A372420 n - A372239 n)

end

end A029759.P6154678403366680504

namespace A029759

/-- `A000984(n)+A372420(n)-A372239(n)` -/
def P6154678403366680504.Spec : Prop :=
  ∀ n, P6154678403366680504.a n = A029759 n

end A029759

/-! ## A029759.P11381142619350719587

`A000984(n)+A372239(n)-A372611(n)`
-/

namespace A029759.P11381142619350719587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n + (A372239 n - A372611 n)

end

end A029759.P11381142619350719587

namespace A029759

/-- `A000984(n)+A372239(n)-A372611(n)` -/
def P11381142619350719587.Spec : Prop :=
  ∀ n, P11381142619350719587.a n = A029759 n

end A029759

/-! ## A029759.P14440973952928682746

`A126966(n)+A372611(n)-A372239(n)`
-/

namespace A029759.P14440973952928682746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126966 n + (A372611 n - A372239 n)

end

end A029759.P14440973952928682746

namespace A029759

/-- `A126966(n)+A372611(n)-A372239(n)` -/
def P14440973952928682746.Spec : Prop :=
  ∀ n, P14440973952928682746.a n = A029759 n

end A029759

/-! ## A029759.P8638561686386781305

`A188622(n)+A372420(n)-A372611(n)`
-/

namespace A029759.P8638561686386781305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188622 n + (A372420 n - A372611 n)

end

end A029759.P8638561686386781305

namespace A029759

/-- `A188622(n)+A372420(n)-A372611(n)` -/
def P8638561686386781305.Spec : Prop :=
  ∀ n, P8638561686386781305.a n = A029759 n

end A029759

/-! ## A029759.P9710220974776468676

`A000984(n)-(A082590(n)-A188622(n))`
-/

namespace A029759.P9710220974776468676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 n - (A082590 n - A188622 n)

end

end A029759.P9710220974776468676

namespace A029759

/-- `A000984(n)-(A082590(n)-A188622(n))` -/
def P9710220974776468676.Spec : Prop :=
  ∀ n, P9710220974776468676.a n = A029759 n

end A029759

/-! ## A029759.P3257189220176229727

`A028270(n+1)+A188622(n)-A188622(n+1)`
-/

namespace A029759.P3257189220176229727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028270 (n + 1) + (A188622 n - A188622 (n + 1))

end

end A029759.P3257189220176229727

namespace A029759

/-- `A028270(n+1)+A188622(n)-A188622(n+1)` -/
def P3257189220176229727.Spec : Prop :=
  ∀ n, P3257189220176229727.a n = A029759 n

end A029759

/-! ## A029759.P3504373866953587930

`A000984(n+1)-(A372611(n)+A126966(n+1))`
-/

namespace A029759.P3504373866953587930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (n + 1) - (A372611 n + A126966 (n + 1))

end

end A029759.P3504373866953587930

namespace A029759

/-- `A000984(n+1)-(A372611(n)+A126966(n+1))` -/
def P3504373866953587930.Spec : Prop :=
  ∀ n, P3504373866953587930.a n = A029759 n

end A029759

/-! ## A029759.P9536972867306630959

`A082590(n+1)-(A372611(n)+A000984(n+1))`
-/

namespace A029759.P9536972867306630959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082590 (n + 1) - (A372611 n + A000984 (n + 1))

end

end A029759.P9536972867306630959

namespace A029759

/-- `A082590(n+1)-(A372611(n)+A000984(n+1))` -/
def P9536972867306630959.Spec : Prop :=
  ∀ n, P9536972867306630959.a n = A029759 n

end A029759

/-!
# A029760: A sum with next-to-central binomial coefficients of even order, Catalan related.

The programs for A029760, the canonical program `A029760.P4645521871129629501` is in `Seq.B001.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029760 has offset 0).

The definition of A029760 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029760.P4645521871129629501

`(n+3)²*A000108(n+2)/2-2^(2*n+3)`

The canonical program, it is in `Seq.B001.C001`.
-/

namespace A029760

/-- `(n+3)²*A000108(n+2)/2-2^(2*n+3)` -/
def P4645521871129629501.Spec : Prop :=
  ∀ n, P4645521871129629501.a n = (A029760 n : ℚ)

end A029760

/-! ## A029760.P2199867526944807751

`A139262(2+n)`
-/

namespace A029760.P2199867526944807751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139262 (2 + n)

end

end A029760.P2199867526944807751

namespace A029760

/-- `A139262(2+n)` -/
def P2199867526944807751.Spec : Prop :=
  ∀ n, P2199867526944807751.a n = A029760 n

end A029760

/-! ## A029760.P11939804507917239568

`A191309(2*(2+n))`
-/

namespace A029760.P11939804507917239568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191309 (2 * (2 + n))

end

end A029760.P11939804507917239568

namespace A029760

/-- `A191309(2*(2+n))` -/
def P11939804507917239568.Spec : Prop :=
  ∀ n, P11939804507917239568.a n = A029760 n

end A029760

/-! ## A029760.P8866176049787945831

`record[A139262(abs(2-n))]`
-/

namespace A029760.P8866176049787945831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139262 |2 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029760.P8866176049787945831

namespace A029760

/-- `record[A139262(abs(2-n))]` -/
def P8866176049787945831.Spec : Prop :=
  ∀ n, P8866176049787945831.a n = A029760 n

end A029760

/-! ## A029760.P15112248383179856385

`∑{#}[n+1, C(n+1, #)*A344504(#)]`
-/

namespace A029760.P15112248383179856385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A344504 k

end

end A029760.P15112248383179856385

namespace A029760

/-- `∑{#}[n+1, C(n+1, #)*A344504(#)]` -/
def P15112248383179856385.Spec : Prop :=
  ∀ n, P15112248383179856385.a n = A029760 n

end A029760

/-! ## A029760.P11910317071394122734

`A002011(n)-A038602(n)`
-/

namespace A029760.P11910317071394122734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002011 n - A038602 n

end

end A029760.P11910317071394122734

namespace A029760

/-- `A002011(n)-A038602(n)` -/
def P11910317071394122734.Spec : Prop :=
  ∀ n, P11910317071394122734.a n = A029760 n

end A029760

/-! ## A029760.P7029342276703685956

`record[A056040(n)-A294175(n+1)]`
-/

namespace A029760.P7029342276703685956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056040 n - A294175 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029760.P7029342276703685956

namespace A029760

/-- `record[A056040(n)-A294175(n+1)]` -/
def P7029342276703685956.Spec : Prop :=
  ∀ n, P7029342276703685956.a n = A029760 n

end A029760

/-! ## A029760.P12701853743882014842

`A002457(n+1)-A000346(n+1)`
-/

namespace A029760.P12701853743882014842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002457 (n + 1) - A000346 (n + 1)

end

end A029760.P12701853743882014842

namespace A029760

/-- `A002457(n+1)-A000346(n+1)` -/
def P12701853743882014842.Spec : Prop :=
  ∀ n, P12701853743882014842.a n = A029760 n

end A029760

/-! ## A029760.P14078378757480052258

`A172060(n+1)-A008549(n+1)`
-/

namespace A029760.P14078378757480052258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172060 (n + 1) - A008549 (n + 1)

end

end A029760.P14078378757480052258

namespace A029760

/-- `A172060(n+1)-A008549(n+1)` -/
def P14078378757480052258.Spec : Prop :=
  ∀ n, P14078378757480052258.a n = A029760 n

end A029760

/-! ## A029760.P9057242421706890033

`A116078(n+2)-A000984(n+2)`
-/

namespace A029760.P9057242421706890033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116078 (n + 2) - A000984 (n + 2)

end

end A029760.P9057242421706890033

namespace A029760

/-- `A116078(n+2)-A000984(n+2)` -/
def P9057242421706890033.Spec : Prop :=
  ∀ n, P9057242421706890033.a n = A029760 n

end A029760

/-! ## A029760.P14239263351487140424

`A394529(n+2)-A008549(n+2)`
-/

namespace A029760.P14239263351487140424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394529 (n + 2) - A008549 (n + 2)

end

end A029760.P14239263351487140424

namespace A029760

/-- `A394529(n+2)-A008549(n+2)` -/
def P14239263351487140424.Spec : Prop :=
  ∀ n, P14239263351487140424.a n = A029760 n

end A029760

/-! ## A029760.P17790883211694235279

`A097070(n+3)-A081294(n+2)`
-/

namespace A029760.P17790883211694235279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097070 (n + 3) - A081294 (n + 2)

end

end A029760.P17790883211694235279

namespace A029760

/-- `A097070(n+3)-A081294(n+2)` -/
def P17790883211694235279.Spec : Prop :=
  ∀ n, P17790883211694235279.a n = A029760 n

end A029760

/-! ## A029760.P2016393010924477980

`A340568(2*n+3)-A191389(2*n+3)`
-/

namespace A029760.P2016393010924477980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340568 (2 * n + 3) - A191389 (2 * n + 3)

end

end A029760.P2016393010924477980

namespace A029760

/-- `A340568(2*n+3)-A191389(2*n+3)` -/
def P2016393010924477980.Spec : Prop :=
  ∀ n, P2016393010924477980.a n = A029760 n

end A029760

/-! ## A029760.P15330023723951766801

`A001700(n+1)+A000917(n)-A000346(n+1)`
-/

namespace A029760.P15330023723951766801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 (n + 1) + (A000917 n - A000346 (n + 1))

end

end A029760.P15330023723951766801

namespace A029760

/-- `A001700(n+1)+A000917(n)-A000346(n+1)` -/
def P15330023723951766801.Spec : Prop :=
  ∀ n, P15330023723951766801.a n = A029760 n

end A029760

/-! ## A029760.P12482386592381256384

`A000917(n)-A008549(n+1)-A008549(n+1)`
-/

namespace A029760.P12482386592381256384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000917 n - A008549 (n + 1) - A008549 (n + 1)

end

end A029760.P12482386592381256384

namespace A029760

/-- `A000917(n)-A008549(n+1)-A008549(n+1)` -/
def P12482386592381256384.Spec : Prop :=
  ∀ n, P12482386592381256384.a n = A029760 n

end A029760

/-! ## A029760.P13154351841335158828

`A296770(n+1)-(A008549(n+1)+A001700(n+1))`
-/

namespace A029760.P13154351841335158828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296770 (n + 1) - (A008549 (n + 1) + A001700 (n + 1))

end

end A029760.P13154351841335158828

namespace A029760

/-- `A296770(n+1)-(A008549(n+1)+A001700(n+1))` -/
def P13154351841335158828.Spec : Prop :=
  ∀ n, P13154351841335158828.a n = A029760 n

end A029760

/-! ## A029760.P8122018781947993855

`A191309(Δ[(n+2)²])/2`
-/

namespace A029760.P8122018781947993855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191309 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 2

end

end A029760.P8122018781947993855

namespace A029760

/-- `A191309(Δ[(n+2)²])/2` -/
def P8122018781947993855.Spec : Prop :=
  ∀ n, P8122018781947993855.a n = (A029760 n : ℚ)

end A029760

/-! ## A029760.P12865227469400618254

`A000531(n+2)-A002457(n+1)`
-/

namespace A029760.P12865227469400618254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000531 (n + 2) - A002457 (n + 1)

end

end A029760.P12865227469400618254

namespace A029760

/-- `A000531(n+2)-A002457(n+1)` -/
def P12865227469400618254.Spec : Prop :=
  ∀ n, P12865227469400618254.a n = A029760 n

end A029760

/-! ## A029760.P1434331600516653451

`A000531(n+2)-A046212(2*(n+2))`
-/

namespace A029760.P1434331600516653451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000531 (n + 2) - A046212 (2 * (n + 2))

end

end A029760.P1434331600516653451

namespace A029760

/-- `A000531(n+2)-A046212(2*(n+2))` -/
def P1434331600516653451.Spec : Prop :=
  ∀ n, P1434331600516653451.a n = A029760 n

end A029760

/-! ## A029760.P8742755962997212717

`A000531(n+2)-(A172060(n+1)+A000302(n+1))`
-/

namespace A029760.P8742755962997212717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000531 (n + 2) - (A172060 (n + 1) + A000302 (n + 1))

end

end A029760.P8742755962997212717

namespace A029760

/-- `A000531(n+2)-(A172060(n+1)+A000302(n+1))` -/
def P8742755962997212717.Spec : Prop :=
  ∀ n, P8742755962997212717.a n = A029760 n

end A029760

/-! ## A029760.P7794735310162781516

`∑{#}[n+1, C(2*(n+1)+2, #)*(n+1-#)]`
-/

namespace A029760.P7794735310162781516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (2 * (n + 1) + 2) k : ℤ) * ((n + 1 : ℤ) - (k : ℤ))

end

end A029760.P7794735310162781516

namespace A029760

/-- `∑{#}[n+1, C(2*(n+1)+2, #)*(n+1-#)]` -/
def P7794735310162781516.Spec : Prop :=
  ∀ n, P7794735310162781516.a n = A029760 n

end A029760

/-!
# A029761: Partial sums of A005001.

The programs for A029761, there is no canonical definition to state claims against.
-/

/-! ## A029761.P798493814232172976

`∑[∑[A000110(n)]]`
-/

namespace A029761.P798493814232172976
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P798493814232172976

/-! ## A029761.P15578673534711267009

`∑[A005001(1+n)]`
-/

namespace A029761.P15578673534711267009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005001 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P15578673534711267009

/-! ## A029761.P791161652582928855

`∑[∑[abs(A292935(n))]]`
-/

namespace A029761.P791161652582928855
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A292935 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P791161652582928855

/-! ## A029761.P12896852432903135355

`∑[∑[A011971(∑[n])]]`
-/

namespace A029761.P12896852432903135355
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P12896852432903135355

/-! ## A029761.P1273270653395811666

`∑[∑[A095149(∑[n])]]`
-/

namespace A029761.P1273270653395811666
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095149 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P1273270653395811666

/-! ## A029761.P6405574900872025632

`∑[∑[A108087(∑[n])]]`
-/

namespace A029761.P6405574900872025632
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108087 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P6405574900872025632

/-! ## A029761.P3167786939003130025

`∑[∑[A123081(∑[n])]]`
-/

namespace A029761.P3167786939003130025
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123081 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P3167786939003130025

/-! ## A029761.P3200868270166699520

`∑[∑[A186020(∑[n])]]`
-/

namespace A029761.P3200868270166699520
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186020 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P3200868270166699520

/-! ## A029761.P12037611821183532140

`∑[∑[A212431(∑[n])]]`
-/

namespace A029761.P12037611821183532140
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212431 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P12037611821183532140

/-! ## A029761.P1960939855220836791

`∑[∑[A259691(∑[n])]]`
-/

namespace A029761.P1960939855220836791
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259691 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A029761.P1960939855220836791

/-!
# A029763: Denominator of Bernoulli(2n+2) - Bernoulli(2n).

The programs for A029763, the canonical program `A029763.P9262175537561063165` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029763 has offset 0).

The definition of A029763 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 643 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029763.P12691815443190013612

`A029765(n)/A122553(n)`
-/

namespace A029763.P12691815443190013612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029765 n : ℚ) / (A122553 n : ℚ)

end

end A029763.P12691815443190013612

namespace A029763

/-- `A029765(n)/A122553(n)` -/
def P12691815443190013612.Spec : Prop :=
  ∀ n, P12691815443190013612.a n = (A029763 n : ℚ)

end A029763

/-! ## A029763.P15125767851086256786

`A002445(n+1)/A020793(n)*A177735(n)`
-/

namespace A029763.P15125767851086256786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002445 (n + 1) : ℚ) / (A020793 n : ℚ) * (A177735 n : ℚ)

end

end A029763.P15125767851086256786

namespace A029763

/-- `A002445(n+1)/A020793(n)*A177735(n)` -/
def P15125767851086256786.Spec : Prop :=
  ∀ n, P15125767851086256786.a n = (A029763 n : ℚ)

end A029763

/-! ## A029763.P9262175537561063165

`A027762(n+1)/A020793(n)*A177735(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A029763

/-- `A027762(n+1)/A020793(n)*A177735(n)` -/
def P9262175537561063165.Spec : Prop :=
  ∀ n, P9262175537561063165.a n = (A029763 n : ℚ)

end A029763

/-! ## A029763.P10867611065368182925

`A027762(n+1)/A002445(n)*A177735(n)²`
-/

namespace A029763.P10867611065368182925
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027762 (n + 1) : ℚ) / (A002445 n : ℚ) * (A177735 n ^ 2 : ℚ)

end

end A029763.P10867611065368182925

namespace A029763

/-- `A027762(n+1)/A002445(n)*A177735(n)²` -/
def P10867611065368182925.Spec : Prop :=
  ∀ n, P10867611065368182925.a n = (A029763 n : ℚ)

end A029763

/-! ## A029763.P13002740685323880088

`A029765(n)/A014963(A048883(n))`
-/

namespace A029763.P13002740685323880088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029765 n : ℚ) / (A014963 (A048883 n).toNat : ℚ)

end

end A029763.P13002740685323880088

namespace A029763

/-- `A029765(n)/A014963(A048883(n))` -/
def P13002740685323880088.Spec : Prop :=
  ∀ n, P13002740685323880088.a n = (A029763 n : ℚ)

end A029763

/-!
# A029765: Denominator of |Bernoulli(2n+2)| - |Bernoulli(2n)|.

The programs for A029765, the canonical program `A029765.P12397679119740762320` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029765 has offset 0).

The definition of A029765 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 643 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A029765.P12397679119740762320

`lcm(3, A029763(n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A029765

/-- `lcm(3, A029763(n))` -/
def P12397679119740762320.Spec : Prop :=
  ∀ n, (P12397679119740762320.a n : ℤ) = A029765 n

theorem P12397679119740762320.correct : P12397679119740762320.Spec := by
  intro n
  simp only [A029765]

end A029765

/-! ## A029765.P12417032647385651780

`A029763(n)*A122553(n)`
-/

namespace A029765.P12417032647385651780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029763 n * A122553 n

end

end A029765.P12417032647385651780

namespace A029765

/-- `A029763(n)*A122553(n)` -/
def P12417032647385651780.Spec : Prop :=
  ∀ n, P12417032647385651780.a n = A029765 n

end A029765

/-! ## A029765.P9310201996887401536

`A029763(n)*A062069(A008578(n+1))`
-/

namespace A029765.P9310201996887401536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029763 n * A062069 (A008578 (n + 1)).toNat

end

end A029765.P9310201996887401536

namespace A029765

/-- `A029763(n)*A062069(A008578(n+1))` -/
def P9310201996887401536.Spec : Prop :=
  ∀ n, P9310201996887401536.a n = A029765 n

end A029765

/-! ## A029765.P720927685985638140

`lcm(A001897(n+1), A306821(2*n))`
-/

namespace A029765.P720927685985638140
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001897 (n + 1)) (A306821 (2 * n))

end

end A029765.P720927685985638140

namespace A029765

/-- `lcm(A001897(n+1), A306821(2*n))` -/
def P720927685985638140.Spec : Prop :=
  ∀ n, (P720927685985638140.a n : ℤ) = A029765 n

end A029765

/-! ## A029765.P1572708781593795321

`A014963(A048883(n))*A029763(n)`
-/

namespace A029765.P1572708781593795321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A048883 n).toNat * A029763 n

end

end A029765.P1572708781593795321

namespace A029765

/-- `A014963(A048883(n))*A029763(n)` -/
def P1572708781593795321.Spec : Prop :=
  ∀ n, P1572708781593795321.a n = A029765 n

end A029765

/-! ## A029765.P16766758297446699415

`A051721(2*n)+A000038(n)`
-/

namespace A029765.P16766758297446699415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051721 (2 * n) + A000038 n

end

end A029765.P16766758297446699415

namespace A029765

/-- `A051721(2*n)+A000038(n)` -/
def P16766758297446699415.Spec : Prop :=
  ∀ n, P16766758297446699415.a n = A029765 n

end A029765

/-! ## A029765.P1091598808206527162

`A051721(2*n)+A000122(2*n+1)*A000122(2*n)`
-/

namespace A029765.P1091598808206527162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051721 (2 * n) + A000122 (2 * n + 1) * A000122 (2 * n)

end

end A029765.P1091598808206527162

namespace A029765

/-- `A051721(2*n)+A000122(2*n+1)*A000122(2*n)` -/
def P1091598808206527162.Spec : Prop :=
  ∀ n, P1091598808206527162.a n = A029765 n

end A029765

/-! ## A029765.P9988408442936710163

`A029763(n)*A062069(A190222(n+1))`
-/

namespace A029765.P9988408442936710163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029763 n * A062069 (A190222 (n + 1)).toNat

end

end A029765.P9988408442936710163

namespace A029765

/-- `A029763(n)*A062069(A190222(n+1))` -/
def P9988408442936710163.Spec : Prop :=
  ∀ n, P9988408442936710163.a n = A029765 n

end A029765

/-! ## A029765.P6608117077504739090

`or(A000034(A053799(n)), A051721(2*n))`
-/

namespace A029765.P6608117077504739090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000034 (A053799 n).toNat) (A051721 (2 * n))

end

end A029765.P6608117077504739090

namespace A029765

/-- `or(A000034(A053799(n)), A051721(2*n))` -/
def P6608117077504739090.Spec : Prop :=
  ∀ n, P6608117077504739090.a n = A029765 n

end A029765

/-! ## A029765.P11613833781511044314

`A051721(2*n)+A000122(n²+1)`
-/

namespace A029765.P11613833781511044314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051721 (2 * n) + A000122 (n ^ 2 + 1)

end

end A029765.P11613833781511044314

namespace A029765

/-- `A051721(2*n)+A000122(n²+1)` -/
def P11613833781511044314.Spec : Prop :=
  ∀ n, P11613833781511044314.a n = A029765 n

end A029765

/-!
# A029766: Unary-binary rooted trees with n nodes.

The programs for A029766, there is no canonical definition to state claims against.
-/

/-! ## A029766.P7558992824188689401

`n!*floor(Δ[A000123(n)]/2)`
-/

namespace A029766.P7558992824188689401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * ⌊(f1 (n + 1) - f1 n : ℚ) / 2⌋

end

end A029766.P7558992824188689401

/-! ## A029766.P13158496233094235425

`n!*A004526(Δ[A000123(n)])`
-/

namespace A029766.P13158496233094235425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A004526 (f1 (n + 1) - f1 n).toNat

end

end A029766.P13158496233094235425

/-! ## A029766.P13880501396739788672

`A000142(n)*A004526(Δ[A000123(n)])`
-/

namespace A029766.P13880501396739788672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A004526 (f1 (n + 1) - f1 n).toNat

end

end A029766.P13880501396739788672

/-! ## A029766.P7257787644485876582

`A000142(n)*A029578(Δ[A000123(n)])`
-/

namespace A029766.P7257787644485876582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A029578 (f1 (n + 1) - f1 n).toNat

end

end A029766.P7257787644485876582

/-! ## A029766.P4507858737526209841

`A000142(n)*A246277(Δ[A000123(n)])`
-/

namespace A029766.P4507858737526209841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A246277 (f1 (n + 1) - f1 n).toNat

end

end A029766.P4507858737526209841

/-! ## A029766.P6036887271035530033

`A000142(n)*A004526(A018819(n+1))`
-/

namespace A029766.P6036887271035530033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A004526 (A018819 (n + 1)).toNat

end

end A029766.P6036887271035530033

/-!
# A029767: a(n) = (n-1)!*(2^n-1) for n>=1, a(0)=0.

The programs for A029767, the canonical program `A029767.P2465766707118979982` is in `Seq.B000.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A029767 has offset 0).

The definition of A029767 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A029767.P2465766707118979982

`n!*∑{#}[n-1, C(n-1, #)/(#+1)]`

The canonical program, it is in `Seq.B000.C007`.
-/

namespace A029767

/-- `n!*∑{#}[n-1, C(n-1, #)/(#+1)]` -/
def P2465766707118979982.Spec : Prop :=
  ∀ n, P2465766707118979982.a n = (A029767 n : ℚ)

end A029767

/-! ## A029767.P2773081963625563030

`(2^n-1)*abs(1-n)!`
-/

namespace A029767.P2773081963625563030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - 1) * (Nat.factorial |1 - (n : ℤ)|.toNat : ℤ)

end

end A029767.P2773081963625563030

namespace A029767

/-- `(2^n-1)*abs(1-n)!` -/
def P2773081963625563030.Spec : Prop :=
  ∀ n, P2773081963625563030.a n = A029767 n

end A029767

/-! ## A029767.P10522703814168401976

`∑{#}[n-1, 2^#*(n-1)!]`
-/

namespace A029767.P10522703814168401976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ k * Nat.factorial ((n : ℤ) - 1).toNat

end

end A029767.P10522703814168401976

namespace A029767

/-- `∑{#}[n-1, 2^#*(n-1)!]` -/
def P10522703814168401976.Spec : Prop :=
  ∀ n, (P10522703814168401976.a n : ℤ) = A029767 n

end A029767

/-! ## A029767.P8837785489466384352

`∑{#}[n-1, (n-1)!*C(n, #)]`
-/

namespace A029767.P8837785489466384352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.factorial ((n : ℤ) - 1).toNat * Nat.choose n k

end

end A029767.P8837785489466384352

namespace A029767

/-- `∑{#}[n-1, (n-1)!*C(n, #)]` -/
def P8837785489466384352.Spec : Prop :=
  ∀ n, (P8837785489466384352.a n : ℤ) = A029767 n

end A029767

/-! ## A029767.P14757014070786632416

`(n-1)!+(abs(2-n)+n)*a(n-1)` with `a(0)=0`
-/

namespace A029767.P14757014070786632416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (Nat.factorial ((n : ℤ) - 1).toNat : ℤ) + (|2 - (n : ℤ)| + (n : ℤ)) * a (n - 1)

end

end A029767.P14757014070786632416

namespace A029767

/-- `(n-1)!+(abs(2-n)+n)*a(n-1)` -/
def P14757014070786632416.Spec : Prop :=
  ∀ n, P14757014070786632416.a n = A029767 n

end A029767

/-! ## A029767.P10320816569447074720

`∑{#}[n-1, n!/(n-#)!*(n-1)!/#!]`
-/

namespace A029767.P10320816569447074720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.factorial n : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ) * ((Nat.factorial ((n : ℤ) - 1).toNat : ℚ) / (Nat.factorial k : ℚ))

end

end A029767.P10320816569447074720

namespace A029767

/-- `∑{#}[n-1, n!/(n-#)!*(n-1)!/#!]` -/
def P10320816569447074720.Spec : Prop :=
  ∀ n, P10320816569447074720.a n = (A029767 n : ℚ)

end A029767

/-! ## A029767.P6694511926690707905

`A131222(∑[n]+1)`
-/

namespace A029767.P6694511926690707905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131222 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A029767.P6694511926690707905

namespace A029767

/-- `A131222(∑[n]+1)` -/
def P6694511926690707905.Spec : Prop :=
  ∀ n, P6694511926690707905.a n = A029767 n

end A029767

/-! ## A029767.P14407666561801266835

`A199660(2*n)-n!`
-/

namespace A029767.P14407666561801266835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199660 (2 * n) - (Nat.factorial n : ℤ)

end

end A029767.P14407666561801266835

namespace A029767

/-- `A199660(2*n)-n!` -/
def P14407666561801266835.Spec : Prop :=
  ∀ n, P14407666561801266835.a n = A029767 n

end A029767

/-! ## A029767.P10715306000797343216

`A052840(n+1)/(n+1)`
-/

namespace A029767.P10715306000797343216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052840 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A029767.P10715306000797343216

namespace A029767

/-- `A052840(n+1)/(n+1)` -/
def P10715306000797343216.Spec : Prop :=
  ∀ n, P10715306000797343216.a n = (A029767 n : ℚ)

end A029767

/-! ## A029767.P4562964070888085055

`(2^n-1)*A104150(n)`
-/

namespace A029767.P4562964070888085055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - 1) * A104150 n

end

end A029767.P4562964070888085055

namespace A029767

/-- `(2^n-1)*A104150(n)` -/
def P4562964070888085055.Spec : Prop :=
  ∀ n, P4562964070888085055.a n = A029767 n

end A029767

/-!
# A029768: Number of increasing mobiles with n elements.

The programs for A029768, there is no canonical definition to state claims against.
-/

/-! ## A029768.P7004328541716191430

`Δ[A174632(log2(A011782(n)))]`
-/

namespace A029768.P7004328541716191430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029768.P7004328541716191430

/-! ## A029768.P8123679429634718241

`Δ[A174632(A289207(1+n))]`
-/

namespace A029768.P8123679429634718241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 (A289207 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029768.P8123679429634718241

/-! ## A029768.P14808665807824530326

`Δ[A174632(A057428(n)+n)]`
-/

namespace A029768.P14808665807824530326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 (A057428 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029768.P14808665807824530326

/-! ## A029768.P13678314244658247656

`Δ[A174632(n-A057427(n))]`
-/

namespace A029768.P13678314244658247656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 ((n : ℤ) - A057427 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029768.P13678314244658247656

/-! ## A029768.P7034091482435105532

`Δ[A174632(n-A178334(n))]`
-/

namespace A029768.P7034091482435105532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 ((n : ℤ) - A178334 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029768.P7034091482435105532

/-! ## A029768.P4189175773666237085

`Δ[A174632(n-A057428(n)²)]`
-/

namespace A029768.P4189175773666237085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 ((n : ℤ) - A057428 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029768.P4189175773666237085

/-! ## A029768.P5276820412906693828

`Δ[A174632(A289207(2*n)/2)]`
-/

namespace A029768.P5276820412906693828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 (SequenceMachineLib.roundAway ((A289207 (2 * n) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A029768.P5276820412906693828

/-! ## A029768.P4530257223766516540

`A174632(n)-A174632(log2(A011782(n)))`
-/

namespace A029768.P4530257223766516540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 n - A174632 (SequenceMachineLib.roundAway (Real.logb 2 (A011782 n : ℝ))).toNat

end

end A029768.P4530257223766516540

/-! ## A029768.P10430468816572513021

`A174632(n)-A174632(A289207(n+1))`
-/

namespace A029768.P10430468816572513021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 n - A174632 (A289207 (n + 1)).toNat

end

end A029768.P10430468816572513021

/-! ## A029768.P2168863880407088942

`A174632(n)-A174632(A057428(n)+n)`
-/

namespace A029768.P2168863880407088942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174632 n - A174632 (A057428 n + (n : ℤ)).toNat

end

end A029768.P2168863880407088942

/-!
# A029770: Theta series of 10-dimensional lattice (C6 X SU(4,2)):C2 with minimal norm 4.

The programs for A029770, there is no canonical definition to state claims against.
-/

/-! ## A029770.P11390964057404305601

`A306434(Δ[n²])`
-/

namespace A029770.P11390964057404305601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306434 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A029770.P11390964057404305601

/-!
# A029772: Every digit that appears in k also appears at least once in k^2.

The programs for A029772, there is no canonical definition to state claims against.
-/

/-! ## A029772.P3794350146281810080

`sqrt(A029773(n+1))`
-/

namespace A029772.P3794350146281810080
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029773 (n + 1) : ℝ)

end

end A029772.P3794350146281810080

/-! ## A029772.P5769285898628793774

`A029773(n+1)^(A028310(n)/A004277(n))`
-/

namespace A029772.P5769285898628793774
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029773 (n + 1) : ℝ) ^ ((A028310 n : ℚ) / (A004277 n : ℚ) : ℝ)

end

end A029772.P5769285898628793774

/-! ## A029772.P4412215914793601442

`eq[0, A109072(n)]`
-/

namespace A029772.P4412215914793601442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109072 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029772.P4412215914793601442

/-! ## A029772.P3639076018535928467

`eq[2, A373203(n)]`
-/

namespace A029772.P3639076018535928467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373203 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029772.P3639076018535928467

/-! ## A029772.P12680331472255382180

`eq[A107846(n)+A076493(n), A055642(n)]`
-/

namespace A029772.P12680331472255382180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n + A076493 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029772.P12680331472255382180

/-! ## A029772.P8271510250293679938

`A029773(n+1)^(A233583(n+1)/A004277(n))`
-/

namespace A029772.P8271510250293679938
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029773 (n + 1) : ℝ) ^ ((A233583 (n + 1) : ℚ) / (A004277 n : ℚ) : ℝ)

end

end A029772.P8271510250293679938

/-!
# A029773: Squares k^2 in which the digits of k appear.

The programs for A029773, there is no canonical definition to state claims against.
-/

/-! ## A029773.P3687464335488552168

`A029772(n+1)²`
-/

namespace A029773.P3687464335488552168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029772 (n + 1) ^ 2

end

end A029773.P3687464335488552168

/-! ## A029773.P2390432784229053241

`A029772(A000027(n+1))^2`
-/

namespace A029773.P2390432784229053241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029772 (A000027 (n + 1)).toNat ^ 2

end

end A029773.P2390432784229053241

/-! ## A029773.P6918737089159903977

`(A029772(n+1)+A000007(n))*A029772(n+1)`
-/

namespace A029773.P6918737089159903977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A029772 (n + 1) + A000007 n) * A029772 (n + 1)

end

end A029773.P6918737089159903977

/-! ## A029773.P8061089388038331504

`eq[0, A109072(n)]²`
-/

namespace A029773.P8061089388038331504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109072 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A029773.P8061089388038331504

/-! ## A029773.P13827714615067910016

`eq[2, A373203(n)]²`
-/

namespace A029773.P13827714615067910016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373203 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A029773.P13827714615067910016

/-! ## A029773.P6698556210620585719

`eq[A107846(n)+A076493(n), A055642(n)]²`
-/

namespace A029773.P6698556210620585719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107846 n + A076493 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A029773.P6698556210620585719

/-! ## A029773.P6918276228344396375

`A000290(2*A029772(n+1)-A029772(n+1))`
-/

namespace A029773.P6918276228344396375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (2 * A029772 (n + 1) - A029772 (n + 1)).toNat

end

end A029773.P6918276228344396375

/-! ## A029773.P2928561311698490002

`A002620(2*A029772(n+1))`
-/

namespace A029773.P2928561311698490002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A029772 (n + 1)).toNat

end

end A029773.P2928561311698490002

/-!
# A029774: Numbers k in which the digits of k^2 appear.

The programs for A029774, there is no canonical definition to state claims against.
-/

/-! ## A029774.P10560855252886609592

`sqrt(A029775(n+1))`
-/

namespace A029774.P10560855252886609592
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029775 (n + 1) : ℝ)

end

end A029774.P10560855252886609592

/-! ## A029774.P5614188003080250565

`A029775(A000027(n+1))^(1/2)`
-/

namespace A029774.P5614188003080250565
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029775 (A000027 (n + 1)).toNat : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A029774.P5614188003080250565

/-! ## A029774.P17637886183260322666

`A029775(1+n)^(1/A040000(n))`
-/

namespace A029774.P17637886183260322666
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029775 (1 + n) : ℝ) ^ (1 / (A040000 n : ℚ) : ℝ)

end

end A029774.P17637886183260322666

/-! ## A029774.P15086599514858392847

`A029775(n+1)^(A008486(n)/A008458(n))`
-/

namespace A029774.P15086599514858392847
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029775 (n + 1) : ℝ) ^ ((A008486 n : ℚ) / (A008458 n : ℚ) : ℝ)

end

end A029774.P15086599514858392847

/-!
# A029775: Squares k^2 whose digits appear in k.

The programs for A029775, there is no canonical definition to state claims against.
-/

/-! ## A029775.P105364944297606720

`A029774(n+1)²`
-/

namespace A029775.P105364944297606720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029774 (n + 1) ^ 2

end

end A029775.P105364944297606720

/-! ## A029775.P1694347190366237744

`record[A029774(A291769(n))²]`
-/

namespace A029775.P1694347190366237744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029774 (A291769 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029775.P1694347190366237744

/-! ## A029775.P6408235649514528231

`record[A029774(A328396(n))²]`
-/

namespace A029775.P6408235649514528231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029774 (A328396 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029775.P6408235649514528231

/-! ## A029775.P2583790326873200441

`record[A029774(A329048(n))²]`
-/

namespace A029775.P2583790326873200441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029774 (A329048 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029775.P2583790326873200441

/-! ## A029775.P4674498072093181794

`A029774(n+1)^(A000007(n)+2)`
-/

namespace A029775.P4674498072093181794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029774 (n + 1) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A029775.P4674498072093181794

/-! ## A029775.P6200991707888316395

`record[A029774(A291769(n))]*A029774(n+1)`
-/

namespace A029775.P6200991707888316395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029774 (A291769 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A029774 (n + 1)

end

end A029775.P6200991707888316395

/-! ## A029775.P5562927957216775610

`record[A029774(A328396(n))]*A029774(n+1)`
-/

namespace A029775.P5562927957216775610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029774 (A328396 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A029774 (n + 1)

end

end A029775.P5562927957216775610

/-! ## A029775.P17704139849582964100

`record[A029774(A329048(n))]*A029774(n+1)`
-/

namespace A029775.P17704139849582964100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029774 (A329048 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A029774 (n + 1)

end

end A029775.P17704139849582964100

/-! ## A029775.P4464788783734424599

`A029774(n+1)^A020639(A000010(n+2))`
-/

namespace A029775.P4464788783734424599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029774 (n + 1) : ℚ) ^ (A020639 (A000010 (n + 2)).toNat : ℤ)

end

end A029775.P4464788783734424599

/-! ## A029775.P3298863584513078965

`A029774(n+1)^A020639(A006093(n+1))`
-/

namespace A029775.P3298863584513078965
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029774 (n + 1) : ℚ) ^ (A020639 (A006093 (n + 1)).toNat : ℤ)

end

end A029775.P3298863584513078965

/-! ## A029775.P7102039455576091494

`A029774(n+1)^(A000035(A000040(n+1))+1)`
-/

namespace A029775.P7102039455576091494
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029774 (n + 1) : ℚ) ^ (A000035 (A000040 (n + 1)).toNat + 1 : ℤ)

end

end A029775.P7102039455576091494

/-! ## A029775.P12506342424417072741

`A029774(n+1)^A055874(A100484(n+1))`
-/

namespace A029775.P12506342424417072741
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029774 (n + 1) : ℚ) ^ (A055874 (A100484 (n + 1)).toNat : ℤ)

end

end A029775.P12506342424417072741

/-!
# A029776: Digits of n appear in n^3.

The programs for A029776, there is no canonical definition to state claims against.
-/

/-! ## A029776.P11547493419590341328

`A029777(1+n)^(1/3)`
-/

namespace A029776.P11547493419590341328
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029777 (1 + n) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A029776.P11547493419590341328

/-! ## A029776.P13281737779046589250

`A100196(ceil(sqrt(A029777(1+n))))`
-/

namespace A029776.P13281737779046589250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 ⌈Real.sqrt (A029777 (1 + n) : ℝ)⌉.toNat

end

end A029776.P13281737779046589250

/-! ## A029776.P3219453012319065737

`A064931(A028310(n))%A161138(n+1)`
-/

namespace A029776.P3219453012319065737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064931 (A028310 n).toNat) (A161138 (n + 1))

end

end A029776.P3219453012319065737

/-! ## A029776.P5605857667650288878

`A064931(A233583(n+1))%A161138(n+1)`
-/

namespace A029776.P5605857667650288878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064931 (A233583 (n + 1)).toNat) (A161138 (n + 1))

end

end A029776.P5605857667650288878

/-! ## A029776.P6006731602427736922

`A064931(A007318(∑[n]+1))%A161138(n+1)`
-/

namespace A029776.P6006731602427736922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064931 (A007318 (∑ j ∈ Finset.range (n + 1), f1 j + 1)).toNat) (A161138 (n + 1))

end

end A029776.P6006731602427736922

/-!
# A029777: Cubes k such that digits of cube root of k appear in k.

The programs for A029777, there is no canonical definition to state claims against.
-/

/-! ## A029777.P5392378017296019468

`A029776(n+1)^3`
-/

namespace A029777.P5392378017296019468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029776 (n + 1) ^ 3

end

end A029777.P5392378017296019468

/-! ## A029777.P3599420800171396316

`record[A029776(A291769(n))^3]`
-/

namespace A029777.P3599420800171396316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029776 (A291769 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029777.P3599420800171396316

/-! ## A029777.P4677852874288360741

`record[A029776(A331742(n))^3]`
-/

namespace A029777.P4677852874288360741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029776 (A331742 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029777.P4677852874288360741

/-! ## A029777.P17843601758914652606

`A000578(A029776(1+n))`
-/

namespace A029777.P17843601758914652606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A029776 (1 + n)).toNat

end

end A029777.P17843601758914652606

/-! ## A029777.P15530683619971402545

`A034828(2*A029776(n+1))`
-/

namespace A029777.P15530683619971402545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034828 (2 * A029776 (n + 1)).toNat

end

end A029777.P15530683619971402545

/-!
# A029778: Digits of n^3 appear in n.

The programs for A029778, there is no canonical definition to state claims against.
-/

/-! ## A029778.P5828749885976164989

`A029779(n+1)^(1/3)`
-/

namespace A029778.P5828749885976164989
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029779 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A029778.P5828749885976164989

/-! ## A029778.P8497812994805426937

`root(A029779(1+n), 3)`
-/

namespace A029778.P8497812994805426937
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029779 (1 + n) : ℝ) ^ (1 / (3 : ℝ))

end

end A029778.P8497812994805426937

/-!
# A029779: Numbers n such that digits of n appear in cube root of n.

The programs for A029779, there is no canonical definition to state claims against.
-/

/-! ## A029779.P8093448920968112827

`A029778(n+1)^3`
-/

namespace A029779.P8093448920968112827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (n + 1) ^ 3

end

end A029779.P8093448920968112827

/-! ## A029779.P11281348170568990033

`record[A029778(A152271(n))^3]`
-/

namespace A029779.P11281348170568990033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (A152271 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029779.P11281348170568990033

/-! ## A029779.P16254937759215091468

`A029778(n+1)²*A029778(A187829(n+1))`
-/

namespace A029779.P16254937759215091468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (n + 1) ^ 2 * A029778 (A187829 (n + 1)).toNat

end

end A029779.P16254937759215091468

/-! ## A029779.P9291964398787330172

`A029778(n+1)²*A029778(A032559(n+1))`
-/

namespace A029779.P9291964398787330172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (n + 1) ^ 2 * A029778 (A032559 (n + 1)).toNat

end

end A029779.P9291964398787330172

/-!
# A029780: Numbers k such that every digit that appears in k also appears at least once in both k^2 and k^3.

The programs for A029780, there is no canonical definition to state claims against.
-/

/-! ## A029780.P10294255228989373777

`sqrt(A029781(1+n))`
-/

namespace A029780.P10294255228989373777
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029781 (1 + n) : ℝ)

end

end A029780.P10294255228989373777

/-! ## A029780.P13353985667819159240

`A029781(n+1)^(1/2)`
-/

namespace A029780.P13353985667819159240
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029781 (n + 1) : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A029780.P13353985667819159240

/-! ## A029780.P11620300067111765006

`A029782(1+n)^(1/3)`
-/

namespace A029780.P11620300067111765006
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029782 (1 + n) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A029780.P11620300067111765006

/-! ## A029780.P6982206514709994851

`∩[A029772(n+1), A029776(n+1)]`
-/

namespace A029780.P6982206514709994851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029780.P6982206514709994851

/-! ## A029780.P13951232156373068481

`A056926(A029781(n+1))`
-/

namespace A029780.P13951232156373068481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A029781 (n + 1)).toNat

end

end A029780.P13951232156373068481

/-!
# A029781: Squares such that digits of sqrt(n) appear in both n and n^(3/2).

The programs for A029781, there is no canonical definition to state claims against.
-/

/-! ## A029781.P159523269168226374

`A029780(n+1)²`
-/

namespace A029781.P159523269168226374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029780 (n + 1) ^ 2

end

end A029781.P159523269168226374

/-! ## A029781.P11354863365981436715

`A029782(1+n)^(2/3)`
-/

namespace A029781.P11354863365981436715
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029782 (1 + n) : ℝ) ^ ((2 : ℚ) / 3 : ℝ)

end

end A029781.P11354863365981436715

/-! ## A029781.P509150034990453394

`sqrt(A029780(n+1)*A029782(n+1))`
-/

namespace A029781.P509150034990453394
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029780 (n + 1) * A029782 (n + 1) : ℝ)

end

end A029781.P509150034990453394

/-! ## A029781.P14687171882810331514

`A029780(n+1)^A000032(C(2, n+1))`
-/

namespace A029781.P14687171882810331514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029780 (n + 1) : ℚ) ^ (A000032 (Nat.choose 2 (n + 1)) : ℤ)

end

end A029781.P14687171882810331514

/-! ## A029781.P6163059967855110702

`A029780(n+1)^A020639(A000010(n+1))`
-/

namespace A029781.P6163059967855110702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029780 (n + 1) : ℚ) ^ (A020639 (A000010 (n + 1)).toNat : ℤ)

end

end A029781.P6163059967855110702

/-! ## A029781.P9969913423512024953

`∩[A029772(n+1), A029776(n+1)]²`
-/

namespace A029781.P9969913423512024953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029772 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029776 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A029781.P9969913423512024953

/-! ## A029781.P11138726883721077923

`A002620(2*A029780(n+1))`
-/

namespace A029781.P11138726883721077923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A029780 (n + 1)).toNat

end

end A029781.P11138726883721077923

/-!
# A029782: Cubes such that digits of cube root of n appear in both n^(2/3) and n.

The programs for A029782, there is no canonical definition to state claims against.
-/

/-! ## A029782.P6626263580878177539

`A029780(n+1)^3`
-/

namespace A029782.P6626263580878177539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029780 (n + 1) ^ 3

end

end A029782.P6626263580878177539

/-! ## A029782.P7324198156935384431

`sqrt(A029781(n+1)^3)`
-/

namespace A029782.P7324198156935384431
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029781 (n + 1) ^ 3 : ℝ)

end

end A029782.P7324198156935384431

/-! ## A029782.P6466622853441668122

`A029780(1+n)*A029781(n+1)`
-/

namespace A029782.P6466622853441668122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029780 (1 + n) * A029781 (n + 1)

end

end A029782.P6466622853441668122

/-! ## A029782.P16820254477099230301

`A029781(n+1)^(3/A040000(n))`
-/

namespace A029782.P16820254477099230301
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029781 (n + 1) : ℝ) ^ (3 / (A040000 n : ℚ) : ℝ)

end

end A029782.P16820254477099230301

/-! ## A029782.P1840558299331380796

`A000578(A029780(n+1))`
-/

namespace A029782.P1840558299331380796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A029780 (n + 1)).toNat

end

end A029782.P1840558299331380796

/-!
# A029783: Exclusionary squares: numbers n such that no digit of n is present in n^2.

The programs for A029783, there is no canonical definition to state claims against.
-/

/-! ## A029783.P12235127537702077473

`sqrt(A029784(1+n))`
-/

namespace A029783.P12235127537702077473
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029784 (1 + n) : ℝ)

end

end A029783.P12235127537702077473

/-! ## A029783.P16251590192407894059

`root(A029784(n+1), 2)`
-/

namespace A029783.P16251590192407894059
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029784 (n + 1) : ℝ) ^ (1 / (2 : ℝ))

end

end A029783.P16251590192407894059

/-! ## A029783.P8907287968184116678

`∪[A029790(n+1), A253601(n+1)]`
-/

namespace A029783.P8907287968184116678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A029783.P8907287968184116678

/-! ## A029783.P5017207003890019018

`eq[0, A076493(n)]`
-/

namespace A029783.P5017207003890019018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076493 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A029783.P5017207003890019018

/-! ## A029783.P18002113154251361605

`lt[2, A253600(n)]`
-/

namespace A029783.P18002113154251361605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253600 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029783.P18002113154251361605

/-! ## A029783.P14525285987813894401

`comp[A189056(n+1)]`
-/

namespace A029783.P14525285987813894401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189056 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A029783.P14525285987813894401

/-! ## A029783.P10659103523403608769

`lt[∑[n], A258682(n)]`
-/

namespace A029783.P10659103523403608769
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A029783.P10659103523403608769

/-! ## A029783.P8308520667777597187

`record[A258682(n+2)/(n+2)]`
-/

namespace A029783.P8308520667777597187
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258682 (n + 2) : ℚ) / (n + 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029783.P8308520667777597187

/-! ## A029783.P17895978055398527556

`eq[(n+1)², A258682(n+1)]+1`
-/

namespace A029783.P17895978055398527556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A029783.P17895978055398527556

/-! ## A029783.P10121302393441593746

`eq[A055642(n), A109072(n)]`
-/

namespace A029783.P10121302393441593746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109072 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029783.P10121302393441593746

/-! ## A029783.P4203108076268335180

`eq[A253909(n), A258682(n)]`
-/

namespace A029783.P4203108076268335180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029783.P4203108076268335180

/-! ## A029783.P3623817338115025966

`eq[A253909(n), A387070(n)]`
-/

namespace A029783.P3623817338115025966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387070 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A029783.P3623817338115025966

/-!
# A029784: Squares such that digits of sqrt(n) are not present in n.

The programs for A029784, there is no canonical definition to state claims against.
-/

/-! ## A029784.P8230048963736759646

`A029783(n+1)²`
-/

namespace A029784.P8230048963736759646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029783 (n + 1) ^ 2

end

end A029784.P8230048963736759646

/-! ## A029784.P17781856964786126395

`A029783(1+n)^2`
-/

namespace A029784.P17781856964786126395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029783 (1 + n) ^ 2

end

end A029784.P17781856964786126395

/-! ## A029784.P9916009509716263645

`record[A029783(A324346(n))²]`
-/

namespace A029784.P9916009509716263645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029783 (A324346 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029784.P9916009509716263645

/-! ## A029784.P16932947966311266513

`record[A029783(A324346(n))]*A029783(n+1)`
-/

namespace A029784.P16932947966311266513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029783 (A324346 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A029783 (n + 1)

end

end A029784.P16932947966311266513

/-! ## A029784.P8264232838654838296

`A029783(A000027(n+1))*A029783(n+1)`
-/

namespace A029784.P8264232838654838296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029783 (A000027 (n + 1)).toNat * A029783 (n + 1)

end

end A029784.P8264232838654838296

/-! ## A029784.P13821648099266889230

`A029783(A008619(2*n+1))*A029783(n+1)`
-/

namespace A029784.P13821648099266889230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029783 (A008619 (2 * n + 1)).toNat * A029783 (n + 1)

end

end A029784.P13821648099266889230

/-! ## A029784.P10426005896249393226

`eq[0, A076493(n)]²`
-/

namespace A029784.P10426005896249393226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076493 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2

end

end A029784.P10426005896249393226

/-! ## A029784.P14441015558695130799

`lt[2, A253600(n)]²`
-/

namespace A029784.P14441015558695130799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253600 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2

end

end A029784.P14441015558695130799

/-! ## A029784.P2381787927648050012

`lt[∑[n], A258682(n)]²`
-/

namespace A029784.P2381787927648050012
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n ^ 2

end

end A029784.P2381787927648050012

/-! ## A029784.P17908189765573089370

`record[A258682(n+2)/(n+2)]²`
-/

namespace A029784.P17908189765573089370
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258682 (n + 2) : ℚ) / (n + 2 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A029784.P17908189765573089370

/-! ## A029784.P4928359543578678281

`eq[A055642(n), A109072(n)]²`
-/

namespace A029784.P4928359543578678281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109072 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A029784.P4928359543578678281

/-! ## A029784.P6342872635896115581

`eq[A253909(n), A258682(n)]²`
-/

namespace A029784.P6342872635896115581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n ^ 2

end

end A029784.P6342872635896115581

/-! ## A029784.P18400520833834217688

`A258682(lt[∑[n], A258682(n)])`
-/

namespace A029784.P18400520833834217688
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n)

end

end A029784.P18400520833834217688

/-! ## A029784.P4800604947881622562

`A387070(A029783(2*n+1-n))`
-/

namespace A029784.P4800604947881622562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387070 (A029783 (2 * n + 1 - n)).toNat

end

end A029784.P4800604947881622562

/-! ## A029784.P15037487671502024465

`lt[2, A253600(n)]*A029783(n+1)`
-/

namespace A029784.P15037487671502024465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253600 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) * A029783 (n + 1)

end

end A029784.P15037487671502024465

/-! ## A029784.P17764976731729545732

`A253909(eq[A253909(n), A258682(n)])`
-/

namespace A029784.P17764976731729545732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258682 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253909 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A029784.P17764976731729545732

/-! ## A029784.P14866141411922705142

`A000290(A029783(A000290(n+1)/(n+1)))`
-/

namespace A029784.P14866141411922705142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A029783 (SequenceMachineLib.roundAway ((A000290 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat).toNat

end

end A029784.P14866141411922705142

/-! ## A029784.P12678666512354500116

`A000463(2*A029783(n+1))`
-/

namespace A029784.P12678666512354500116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (2 * A029783 (n + 1)).toNat

end

end A029784.P12678666512354500116

/-!
# A029785: Numbers k whose cube k^3 has no digit in common with k.

The programs for A029785, there is no canonical definition to state claims against.
-/

/-! ## A029785.P16953992449666621166

`root(A029786(n+1), 3)`
-/

namespace A029785.P16953992449666621166
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029786 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A029785.P16953992449666621166

/-!
# A029786: Cubes such that digits of cube root of n are not present in n.

The programs for A029786, there is no canonical definition to state claims against.
-/

/-! ## A029786.P17612585512935490688

`A029785(1+n)^3`
-/

namespace A029786.P17612585512935490688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029785 (1 + n) ^ 3

end

end A029786.P17612585512935490688

/-! ## A029786.P3433423045938017925

`record[A029785(A133310(n))^3]`
-/

namespace A029786.P3433423045938017925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029785 (A133310 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029786.P3433423045938017925

/-! ## A029786.P7602664886555079834

`record[A029785(A291766(n))^3]`
-/

namespace A029786.P7602664886555079834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029785 (A291766 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029786.P7602664886555079834

/-! ## A029786.P17219228992560117553

`A029785(n+1)²*A029785(n+1)`
-/

namespace A029786.P17219228992560117553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029785 (n + 1) ^ 2 * A029785 (n + 1)

end

end A029786.P17219228992560117553

/-! ## A029786.P4916564090456029234

`record[A029785(A134478(n))^3]`
-/

namespace A029786.P4916564090456029234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029785 (A134478 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029786.P4916564090456029234

/-! ## A029786.P12883488878641345147

`A000578(A029785(n+1))`
-/

namespace A029786.P12883488878641345147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A029785 (n + 1)).toNat

end

end A029786.P12883488878641345147

/-! ## A029786.P16614372094471979480

`A109816(3*A029785(n+1))`
-/

namespace A029786.P16614372094471979480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109816 (3 * A029785 (n + 1)).toNat

end

end A029786.P16614372094471979480

/-!
# A029787: Numbers k such that k^2 and k^3 do not have any common digits.

The programs for A029787, there is no canonical definition to state claims against.
-/

/-! ## A029787.P2203588415625855834

`sqrt(A029788(n+1))`
-/

namespace A029787.P2203588415625855834
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029788 (n + 1) : ℝ)

end

end A029787.P2203588415625855834

/-! ## A029787.P9815717867451419589

`root(A029789(n+1), 3)`
-/

namespace A029787.P9815717867451419589
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029789 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A029787.P9815717867451419589

/-! ## A029787.P3898325761232185897

`A029789(n+1)/A029788(n+1)`
-/

namespace A029787.P3898325761232185897
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029789 (n + 1) : ℚ) / (A029788 (n + 1) : ℚ)

end

end A029787.P3898325761232185897

/-! ## A029787.P14306224993272780052

`A002260(2*A029788(n+1))`
-/

namespace A029787.P14306224993272780052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (2 * A029788 (n + 1)).toNat

end

end A029787.P14306224993272780052

/-!
# A029788: Squares such that digits of sqrt(n) are not present in n^(3/2).

The programs for A029788, there is no canonical definition to state claims against.
-/

/-! ## A029788.P2468110490367585437

`A029787(n+1)²`
-/

namespace A029788.P2468110490367585437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (n + 1) ^ 2

end

end A029788.P2468110490367585437

/-! ## A029788.P15725080110859975554

`root(A029789(n+1), 3)²`
-/

namespace A029788.P15725080110859975554
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((A029789 (n + 1) : ℝ) ^ (1 / (3 : ℝ))) ^ 2

end

end A029788.P15725080110859975554

/-! ## A029788.P17482009642906179633

`A029787(gcd(n, n+1)+n)^2`
-/

namespace A029788.P17482009642906179633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (Nat.gcd n (n + 1) + n) ^ 2

end

end A029788.P17482009642906179633

/-! ## A029788.P7454870317324703419

`record[A029787(A020986(n))²]`
-/

namespace A029788.P7454870317324703419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (A020986 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029788.P7454870317324703419

/-! ## A029788.P4783838599221364099

`record[A029787(A351080(n))²]`
-/

namespace A029788.P4783838599221364099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (A351080 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029788.P4783838599221364099

/-!
# A029789: Cubes such that digits of n^(2/3) are not present in n.

The programs for A029789, there is no canonical definition to state claims against.
-/

/-! ## A029789.P8807899591440338715

`A029787(n+1)^3`
-/

namespace A029789.P8807899591440338715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (n + 1) ^ 3

end

end A029789.P8807899591440338715

/-! ## A029789.P13770132051586874892

`sqrt(A029788(n+1)^3)`
-/

namespace A029789.P13770132051586874892
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029788 (n + 1) ^ 3 : ℝ)

end

end A029789.P13770132051586874892

/-! ## A029789.P17438746459379224662

`A029787(n+1)*A029788(n+1)`
-/

namespace A029789.P17438746459379224662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (n + 1) * A029788 (n + 1)

end

end A029789.P17438746459379224662

/-! ## A029789.P5246798699105581471

`record[A029787(A020986(n))²]*A029787(n+1)`
-/

namespace A029789.P5246798699105581471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (A020986 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A029787 (n + 1)

end

end A029789.P5246798699105581471

/-! ## A029789.P5426221334621837074

`A029787(n+1)²*A029787(A000027(n+1))`
-/

namespace A029789.P5426221334621837074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029787 (n + 1) ^ 2 * A029787 (A000027 (n + 1)).toNat

end

end A029789.P5426221334621837074

/-!
# A029790: None of the digits in k is present in k^2 or k^3.

The programs for A029790, there is no canonical definition to state claims against.
-/

/-! ## A029790.P11955255233789473356

`sqrt(A029791(n+1))`
-/

namespace A029790.P11955255233789473356
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029791 (n + 1) : ℝ)

end

end A029790.P11955255233789473356

/-! ## A029790.P2932991468380558983

`root(A029792(n+1), 3)`
-/

namespace A029790.P2932991468380558983
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029792 (n + 1) : ℝ) ^ (1 / (3 : ℝ))

end

end A029790.P2932991468380558983

/-! ## A029790.P7997294104639970602

`A029792(n+1)/A029791(n+1)`
-/

namespace A029790.P7997294104639970602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029792 (n + 1) : ℚ) / (A029791 (n + 1) : ℚ)

end

end A029790.P7997294104639970602

/-! ## A029790.P1289333941689611482

`∩[A029783(n+1), A029785(n+1)]`
-/

namespace A029790.P1289333941689611482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029785 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A029790.P1289333941689611482

/-! ## A029790.P1980286529891893471

`lt[3, A253600(n)]`
-/

namespace A029790.P1980286529891893471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253600 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A029790.P1980286529891893471

/-!
# A029791: Squares k such that digits of sqrt(k) are not present in k or k^(3/2).

The programs for A029791, there is no canonical definition to state claims against.
-/

/-! ## A029791.P6345378399330673676

`A029790(n+1)²`
-/

namespace A029791.P6345378399330673676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (n + 1) ^ 2

end

end A029791.P6345378399330673676

/-! ## A029791.P12294151594540718634

`A029790(1+n)^2`
-/

namespace A029791.P12294151594540718634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (1 + n) ^ 2

end

end A029791.P12294151594540718634

/-! ## A029791.P15763208699459150143

`record[A029790(A141256(n))²]`
-/

namespace A029791.P15763208699459150143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (A141256 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029791.P15763208699459150143

/-! ## A029791.P16800175145534622467

`record[A029790(A236858(n))²]`
-/

namespace A029791.P16800175145534622467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (A236858 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029791.P16800175145534622467

/-! ## A029791.P3227127061237363458

`A029792(n+1)/A029790(n+1)`
-/

namespace A029791.P3227127061237363458
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029792 (n + 1) : ℚ) / (A029790 (n + 1) : ℚ)

end

end A029791.P3227127061237363458

/-!
# A029792: Cubes k such that digits of cube root of k are not present in k^(2/3) or k.

The programs for A029792, there is no canonical definition to state claims against.
-/

/-! ## A029792.P552595459344852784

`A029790(n+1)^3`
-/

namespace A029792.P552595459344852784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (n + 1) ^ 3

end

end A029792.P552595459344852784

/-! ## A029792.P7308106285207784520

`sqrt(A029791(n+1)^3)`
-/

namespace A029792.P7308106285207784520
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029791 (n + 1) ^ 3 : ℝ)

end

end A029792.P7308106285207784520

/-! ## A029792.P14124307460221287048

`record[A029790(A141256(n))^3]`
-/

namespace A029792.P14124307460221287048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (A141256 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029792.P14124307460221287048

/-! ## A029792.P1876150987187832457

`record[A029790(A236858(n))^3]`
-/

namespace A029792.P1876150987187832457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (A236858 n).toNat ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029792.P1876150987187832457

/-! ## A029792.P17824813646753281066

`A029790(n+1)*A029791(n+1)`
-/

namespace A029792.P17824813646753281066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029790 (n + 1) * A029791 (n + 1)

end

end A029792.P17824813646753281066

/-!
# A029793: Numbers k such that k and k^2 have the same set of digits.

The programs for A029793, there is no canonical definition to state claims against.
-/

/-! ## A029793.P10249193238947302613

`sqrt(A029794(1+n))`
-/

namespace A029793.P10249193238947302613
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029794 (1 + n) : ℝ)

end

end A029793.P10249193238947302613

/-! ## A029793.P6043078247912717666

`col(2*A029794(n+1))`
-/

namespace A029793.P6043078247912717666
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (2 * A029794 (n + 1)).toNat

end

end A029793.P6043078247912717666

/-! ## A029793.P6699153359805505142

`A029794(n+1)^(1/A040000(n))`
-/

namespace A029793.P6699153359805505142
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029794 (n + 1) : ℝ) ^ (1 / (A040000 n : ℚ) : ℝ)

end

end A029793.P6699153359805505142

/-! ## A029793.P4282007169812606120

`A029794(n+1)^(A008486(n)/A008458(n))`
-/

namespace A029793.P4282007169812606120
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029794 (n + 1) : ℝ) ^ ((A008486 n : ℚ) / (A008458 n : ℚ) : ℝ)

end

end A029793.P4282007169812606120

/-!
# A029794: Squares n such that sqrt(n) and n have the same set of digits.

The programs for A029794, there is no canonical definition to state claims against.
-/

/-! ## A029794.P14885349688271401340

`A029793(n+1)²`
-/

namespace A029794.P14885349688271401340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029793 (n + 1) ^ 2

end

end A029794.P14885349688271401340

/-! ## A029794.P7389880451059234263

`A029793(1+n)^2`
-/

namespace A029794.P7389880451059234263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029793 (1 + n) ^ 2

end

end A029794.P7389880451059234263

/-! ## A029794.P17513063478283179213

`A029793(1+n)*A029793(n+1)`
-/

namespace A029794.P17513063478283179213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029793 (1 + n) * A029793 (n + 1)

end

end A029794.P17513063478283179213

/-! ## A029794.P12783197218358476301

`A000290(A029793(1+n))`
-/

namespace A029794.P12783197218358476301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A029793 (1 + n)).toNat

end

end A029794.P12783197218358476301

/-!
# A029795: Numbers k such that k and k^3 have the same set of digits.

The programs for A029795, there is no canonical definition to state claims against.
-/

/-! ## A029795.P1631601425354431093

`A029796(n+1)^(1/3)`
-/

namespace A029795.P1631601425354431093
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029796 (n + 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A029795.P1631601425354431093

/-! ## A029795.P6243453391419743103

`record[gcd(A029778(n+1), A282133(n+1))]`
-/

namespace A029795.P6243453391419743103
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029778 (n + 1)) (A282133 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029795.P6243453391419743103

/-! ## A029795.P1099784307818424081

`A029778(A243759(n)+A032559(n+1))`
-/

namespace A029795.P1099784307818424081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (A243759 n + A032559 (n + 1)).toNat

end

end A029795.P1099784307818424081

/-!
# A029796: Cubes k such that cube root of k and k have the same set of digits.

The programs for A029796, there is no canonical definition to state claims against.
-/

/-! ## A029796.P5640561292770586111

`A029795(n+1)^3`
-/

namespace A029796.P5640561292770586111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029795 (n + 1) ^ 3

end

end A029796.P5640561292770586111

/-! ## A029796.P2283571132067992635

`record[gcd(A029779(n+1), A282133(n+1))]`
-/

namespace A029796.P2283571132067992635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029779 (n + 1)) (A282133 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A029796.P2283571132067992635

/-! ## A029796.P10761361825709797562

`A029779(A243759(n)+A032559(n+1))`
-/

namespace A029796.P10761361825709797562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029779 (A243759 n + A032559 (n + 1)).toNat

end

end A029796.P10761361825709797562

/-! ## A029796.P434377779547412696

`A029778(A243759(n)+A032559(n+1))^3`
-/

namespace A029796.P434377779547412696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029778 (A243759 n + A032559 (n + 1)).toNat ^ 3

end

end A029796.P434377779547412696

/-!
# A029797: Numbers k such that k^2 and k^3 have the same set of digits.

The programs for A029797, there is no canonical definition to state claims against.
-/

/-! ## A029797.P12431673326724754711

`sqrt(A029798(n+1))`
-/

namespace A029797.P12431673326724754711
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029798 (n + 1) : ℝ)

end

end A029797.P12431673326724754711

/-! ## A029797.P15850893567570286333

`A029799(1+n)^(1/3)`
-/

namespace A029797.P15850893567570286333
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029799 (1 + n) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)

end

end A029797.P15850893567570286333

/-!
# A029798: Squares k such that k and k^(3/2) have the same set of digits.

The programs for A029798, there is no canonical definition to state claims against.
-/

/-! ## A029798.P9590975627940298585

`A029797(n+1)²`
-/

namespace A029798.P9590975627940298585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029797 (n + 1) ^ 2

end

end A029798.P9590975627940298585

/-! ## A029798.P6995891233687916848

`A029799(1+n)^(2/3)`
-/

namespace A029798.P6995891233687916848
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A029799 (1 + n) : ℝ) ^ ((2 : ℚ) / 3 : ℝ)

end

end A029798.P6995891233687916848

/-! ## A029798.P17440929535429545564

`A029797(1+n)^(A000007(n)+2)`
-/

namespace A029798.P17440929535429545564
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029797 (1 + n) : ℚ) ^ (A000007 n + 2 : ℤ)

end

end A029798.P17440929535429545564

/-! ## A029798.P9208325289039785346

`A029797(n+1)^(A040000(n)%3)`
-/

namespace A029798.P9208325289039785346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A029797 (n + 1) : ℚ) ^ (Int.tmod (A040000 n) 3 : ℤ)

end

end A029798.P9208325289039785346

/-! ## A029798.P7305275481509087283

`A029797(A000027(n+1))*A029797(n+1)`
-/

namespace A029798.P7305275481509087283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029797 (A000027 (n + 1)).toNat * A029797 (n + 1)

end

end A029798.P7305275481509087283

/-!
# A029799: Cubes k such that k^(2/3) and k have same digits.

The programs for A029799, there is no canonical definition to state claims against.
-/

/-! ## A029799.P4837124830291507656

`A029797(n+1)^3`
-/

namespace A029799.P4837124830291507656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029797 (n + 1) ^ 3

end

end A029799.P4837124830291507656

/-! ## A029799.P3243117625207379003

`sqrt(A029798(n+1)^3)`
-/

namespace A029799.P3243117625207379003
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A029798 (n + 1) ^ 3 : ℝ)

end

end A029799.P3243117625207379003

/-! ## A029799.P2037753025310478386

`A029797(n+1)*A029798(n+1)`
-/

namespace A029799.P2037753025310478386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029797 (n + 1) * A029798 (n + 1)

end

end A029799.P2037753025310478386

/-! ## A029799.P4997568049468852863

`A029797(A000027(n+1))²*A029797(n+1)`
-/

namespace A029799.P4997568049468852863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029797 (A000027 (n + 1)).toNat ^ 2 * A029797 (n + 1)

end

end A029799.P4997568049468852863

/-! ## A029799.P17456829138589688775

`A000578(A029797(n+1))`
-/

namespace A029799.P17456829138589688775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (A029797 (n + 1)).toNat

end

end A029799.P17456829138589688775

