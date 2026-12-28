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
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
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
import Seq.B008.C001
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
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
import Tactics.Generated.keepers_merged_references
import Tactics.Generated.unfold_grind_references
import Tactics.Generated.window7_closers_references
import Tactics.unfold_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A376300: Numbers whose digits can be rearranged to form a substring of 123456789012345678901234....

The programs for A376300, there is no canonical definition to state claims against.
-/

/-! ## A376300.P4697306349000183566

`A118759(A357142(n+1))`
-/

namespace A376300.P4697306349000183566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118759 (A357142 (n + 1)).toNat

end

end A376300.P4697306349000183566

/-! ## A376300.P16057848659498191610

`A226005(A357142(n+1)²+1)`
-/

namespace A376300.P16057848659498191610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226005 (A357142 (n + 1) ^ 2 + 1).toNat

end

end A376300.P16057848659498191610

/-! ## A376300.P3988334799658002186

`A357142(n+1)%A357129(n+5)`
-/

namespace A376300.P3988334799658002186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A357142 (n + 1)) (A357129 (n + 5))

end

end A376300.P3988334799658002186

/-! ## A376300.P1379184200721687346

`A357142(n+1)^A284992(A359215(n))`
-/

namespace A376300.P1379184200721687346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A357142 (n + 1) : ℚ) ^ (A284992 (A359215 n).toNat : ℤ)

end

end A376300.P1379184200721687346

/-! ## A376300.P6735170432919381696

`A357142(n+1)/A001222(A000043(n+1))`
-/

namespace A376300.P6735170432919381696
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A357142 (n + 1) : ℚ) / (A001222 (A000043 (n + 1)).toNat : ℚ)

end

end A376300.P6735170432919381696

/-!
# A376303: Numbers k such that no 7-smooth number ends in k.

The programs for A376303, there is no canonical definition to state claims against.
-/

/-! ## A376303.P9245174572632431631

`lt[A376301(n), 0]`
-/

namespace A376303.P9245174572632431631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376301 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A376303.P9245174572632431631

/-! ## A376303.P5409972690902276676

`eq[A057428(n), A376301(n)]`
-/

namespace A376303.P5409972690902276676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376303.P5409972690902276676

/-! ## A376303.P2618111285427216313

`eq[A260196(n), A376301(n)]`
-/

namespace A376303.P2618111285427216313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376303.P2618111285427216313

/-! ## A376303.P3832663532639346997

`eq[A153881(n+1), A376301(n)]`
-/

namespace A376303.P3832663532639346997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376303.P3832663532639346997

/-! ## A376303.P12894591951110992770

`eq[A089263(2*n+1), A376301(n)]`
-/

namespace A376303.P12894591951110992770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089263 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376303.P12894591951110992770

/-! ## A376303.P3383820722100874950

`eq[A003264(2*n+1), A376301(n)]`
-/

namespace A376303.P3383820722100874950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003264 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376301 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376303.P3383820722100874950

/-!
# A376305: Run-compression of the sequence of first differences of squarefree numbers.

The programs for A376305, the canonical program `A376305.P13743662100620247843` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376305 has offset 1).

The definition of A376305 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8316 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376305.P13743662100620247843

`A376307(n+1)/A376306(n+1)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A376305

/-- `A376307(n+1)/A376306(n+1)` -/
def P13743662100620247843.Spec : Prop :=
  ∀ n, P13743662100620247843.a n = (A376305 (n + 1) : ℚ)

end A376305

/-! ## A376305.P9071913334266495245

`A076259(A376592(n+1))`
-/

namespace A376305.P9071913334266495245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076259 (A376592 (n + 1)).toNat

end

end A376305.P9071913334266495245

namespace A376305

/-- `A076259(A376592(n+1))` -/
def P9071913334266495245.Spec : Prop :=
  ∀ n, P9071913334266495245.a n = A376305 (n + 1)

end A376305

/-! ## A376305.P16375523363125251191

`A074944(A206399(n+1))`
-/

namespace A376305.P16375523363125251191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074944 (A206399 (n + 1)).toNat

end

end A376305.P16375523363125251191

namespace A376305

/-- `A074944(A206399(n+1))` -/
def P16375523363125251191.Spec : Prop :=
  ∀ n, P16375523363125251191.a n = A376305 (n + 1)

end A376305

/-! ## A376305.P10116361461432337044

`A074093(A200839(n+2))`
-/

namespace A376305.P10116361461432337044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074093 (A200839 (n + 2)).toNat

end

end A376305.P10116361461432337044

namespace A376305

/-- `A074093(A200839(n+2))` -/
def P10116361461432337044.Spec : Prop :=
  ∀ n, P10116361461432337044.a n = A376305 (n + 1)

end A376305

/-! ## A376305.P1703077175285476390

`A184166(A347295(n+2))`
-/

namespace A376305.P1703077175285476390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184166 (A347295 (n + 2)).toNat

end

end A376305.P1703077175285476390

namespace A376305

/-- `A184166(A347295(n+2))` -/
def P1703077175285476390.Spec : Prop :=
  ∀ n, P1703077175285476390.a n = A376305 (n + 1)

end A376305

/-!
# A376306: Run-lengths of the sequence of first differences of squarefree numbers.

The programs for A376306, the canonical program `A376306.P16843711171949289841` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376306 has offset 1).

The definition of A376306 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6841 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376306.P14428387622479044436

`A376307(n+1)/A376305(n+1)`
-/

namespace A376306.P14428387622479044436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376307 (n + 1) : ℚ) / (A376305 (n + 1) : ℚ)

end

end A376306.P14428387622479044436

namespace A376306

/-- `A376307(n+1)/A376305(n+1)` -/
def P14428387622479044436.Spec : Prop :=
  ∀ n, P14428387622479044436.a n = (A376306 (n + 1) : ℚ)

end A376306

/-! ## A376306.P8546843486083915599

`runs[runs[A287882(n+1)]]`
-/

namespace A376306.P8546843486083915599
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287882 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P8546843486083915599

namespace A376306

/-- `runs[runs[A287882(n+1)]]` -/
def P8546843486083915599.Spec : Prop :=
  ∀ n, (P8546843486083915599.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P16843711171949289841

`runs[A076259(1+n)]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A376306

/-- `runs[A076259(1+n)]` -/
def P16843711171949289841.Spec : Prop :=
  ∀ n, (P16843711171949289841.a n : ℤ) = A376306 (n + 1)

theorem P16843711171949289841.correct : P16843711171949289841.Spec := by
  intro n
  simp only [A376306, Nat.add_sub_cancel]

end A376306

/-! ## A376306.P17870376591018458590

`runs[Δ[A005117(n+1)]]`
-/

namespace A376306.P17870376591018458590
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P17870376591018458590

namespace A376306

/-- `runs[Δ[A005117(n+1)]]` -/
def P17870376591018458590.Spec : Prop :=
  ∀ n, (P17870376591018458590.a n : ℤ) = A376306 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17870376591018458590.correct : P17870376591018458590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376306] [A376306.P17870376591018458590.f2, A376306.P17870376591018458590.f1, A376306.P17870376591018458590.a, A376306.P16843711171949289841.f1, A376306.P16843711171949289841.a] [A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A076259, A076259.P17974691457858298678.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A376306

/-! ## A376306.P2489261137143372524

`runs[Δ[A133466(n+1)]]`
-/

namespace A376306.P2489261137143372524
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133466 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P2489261137143372524

namespace A376306

/-- `runs[Δ[A133466(n+1)]]` -/
def P2489261137143372524.Spec : Prop :=
  ∀ n, (P2489261137143372524.a n : ℤ) = A376306 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P2489261137143372524.correct : P2489261137143372524.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A376306] [A376306.P2489261137143372524.f2, A376306.P2489261137143372524.f1, A376306.P2489261137143372524.a, A376306.P16843711171949289841.f1, A376306.P16843711171949289841.a] [A076259, A076259.P17974691457858298678.a, A133466, A133466.P7898642945469282061.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A376306

/-! ## A376306.P13244303456328374727

`runs[Δ[A243348(n+1)]]`
-/

namespace A376306.P13244303456328374727
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243348 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P13244303456328374727

namespace A376306

/-- `runs[Δ[A243348(n+1)]]` -/
def P13244303456328374727.Spec : Prop :=
  ∀ n, (P13244303456328374727.a n : ℤ) = A376306 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P13244303456328374727.correct : P13244303456328374727.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A376306] [A376306.P13244303456328374727.f2, A376306.P13244303456328374727.f1, A376306.P13244303456328374727.a, A376306.P16843711171949289841.f1, A376306.P16843711171949289841.a] [A076259, A076259.P17974691457858298678.a, A243348, A243348.P5579662287376898014.a, A005117, A005117.P8954503998193661401.f1, A005117.P8954503998193661401.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A376306

/-! ## A376306.P4788052965436553489

`runs[Δ[A243351(n+1)]]`
-/

namespace A376306.P4788052965436553489
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243351 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P4788052965436553489

namespace A376306

/-- `runs[Δ[A243351(n+1)]]` -/
def P4788052965436553489.Spec : Prop :=
  ∀ n, (P4788052965436553489.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P13648086321034566890

`runs[fp[A376592(n+1)]]`
-/

namespace A376306.P13648086321034566890
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376592 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P13648086321034566890

namespace A376306

/-- `runs[fp[A376592(n+1)]]` -/
def P13648086321034566890.Spec : Prop :=
  ∀ n, (P13648086321034566890.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P17711593344309410843

`runs[Δ[record[∏{p}[n+1, #]]]]`
-/

namespace A376306.P17711593344309410843
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f4 n), p

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P17711593344309410843

namespace A376306

/-- `runs[Δ[record[∏{p}[n+1, #]]]]` -/
def P17711593344309410843.Spec : Prop :=
  ∀ n, (P17711593344309410843.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P9351448743949507053

`runs[runs[A002321(n+1)]]`
-/

namespace A376306.P9351448743949507053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002321 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P9351448743949507053

namespace A376306

/-- `runs[runs[A002321(n+1)]]` -/
def P9351448743949507053.Spec : Prop :=
  ∀ n, (P9351448743949507053.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P16226112139429579074

`runs[runs[A054585(n+1)]]`
-/

namespace A376306.P16226112139429579074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054585 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P16226112139429579074

namespace A376306

/-- `runs[runs[A054585(n+1)]]` -/
def P16226112139429579074.Spec : Prop :=
  ∀ n, (P16226112139429579074.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P9834890086821184278

`runs[runs[A062562(n+1)]]`
-/

namespace A376306.P9834890086821184278
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062562 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P9834890086821184278

namespace A376306

/-- `runs[runs[A062562(n+1)]]` -/
def P9834890086821184278.Spec : Prop :=
  ∀ n, (P9834890086821184278.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P7275846991118487254

`runs[runs[A062563(n+1)]]`
-/

namespace A376306.P7275846991118487254
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062563 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P7275846991118487254

namespace A376306

/-- `runs[runs[A062563(n+1)]]` -/
def P7275846991118487254.Spec : Prop :=
  ∀ n, (P7275846991118487254.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P17964345450617119836

`runs[runs[A062820(n+1)]]`
-/

namespace A376306.P17964345450617119836
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062820 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P17964345450617119836

namespace A376306

/-- `runs[runs[A062820(n+1)]]` -/
def P17964345450617119836.Spec : Prop :=
  ∀ n, (P17964345450617119836.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P3217262898101635678

`runs[runs[A066779(n+1)]]`
-/

namespace A376306.P3217262898101635678
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066779 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P3217262898101635678

namespace A376306

/-- `runs[runs[A066779(n+1)]]` -/
def P3217262898101635678.Spec : Prop :=
  ∀ n, (P3217262898101635678.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P2791613241818868626

`runs[runs[A068340(n+1)]]`
-/

namespace A376306.P2791613241818868626
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068340 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P2791613241818868626

namespace A376306

/-- `runs[runs[A068340(n+1)]]` -/
def P2791613241818868626.Spec : Prop :=
  ∀ n, (P2791613241818868626.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P10826441398413562340

`runs[runs[A069201(n+1)]]`
-/

namespace A376306.P10826441398413562340
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069201 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P10826441398413562340

namespace A376306

/-- `runs[runs[A069201(n+1)]]` -/
def P10826441398413562340.Spec : Prop :=
  ∀ n, (P10826441398413562340.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P8914653567762846747

`runs[runs[A070321(n+1)]]`
-/

namespace A376306.P8914653567762846747
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070321 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P8914653567762846747

namespace A376306

/-- `runs[runs[A070321(n+1)]]` -/
def P8914653567762846747.Spec : Prop :=
  ∀ n, (P8914653567762846747.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P12703869632642013066

`runs[runs[A081238(n+1)]]`
-/

namespace A376306.P12703869632642013066
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081238 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P12703869632642013066

namespace A376306

/-- `runs[runs[A081238(n+1)]]` -/
def P12703869632642013066.Spec : Prop :=
  ∀ n, (P12703869632642013066.a n : ℤ) = A376306 (n + 1)

end A376306

/-! ## A376306.P4705379841731366168

`runs[runs[A081240(n+1)]]`
-/

namespace A376306.P4705379841731366168
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081240 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376306.P4705379841731366168

namespace A376306

/-- `runs[runs[A081240(n+1)]]` -/
def P4705379841731366168.Spec : Prop :=
  ∀ n, (P4705379841731366168.a n : ℤ) = A376306 (n + 1)

end A376306

/-!
# A376307: Run-sums of the sequence of first differences of squarefree numbers.

The programs for A376307, the canonical program `A376307.P16057523340261752395` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376307 has offset 1).

The definition of A376307 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6842 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376307.P7445547356674662706

`A376305(1+n)*A376306(n+1)`
-/

namespace A376307.P7445547356674662706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376305 (1 + n) * A376306 (n + 1)

end

end A376307.P7445547356674662706

namespace A376307

/-- `A376305(1+n)*A376306(n+1)` -/
def P7445547356674662706.Spec : Prop :=
  ∀ n, P7445547356674662706.a n = A376307 (n + 1)

end A376307

/-! ## A376307.P16057523340261752395

`A076259(∑[A376306(n+1)])*A376306(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376307

/-- `A076259(∑[A376306(n+1)])*A376306(n+1)` -/
def P16057523340261752395.Spec : Prop :=
  ∀ n, P16057523340261752395.a n = A376307 (n + 1)

theorem P16057523340261752395.correct : P16057523340261752395.Spec := by
  intro n
  simp only [A376307, Nat.add_sub_cancel]

end A376307

/-! ## A376307.P12919823958678303181

`runs[A076259(∑[A008966(n+1)])]`
-/

namespace A376307.P12919823958678303181
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008966 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076259 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376307.P12919823958678303181

namespace A376307

/-- `runs[A076259(∑[A008966(n+1)])]` -/
def P12919823958678303181.Spec : Prop :=
  ∀ n, (P12919823958678303181.a n : ℤ) = A376307 (n + 1)

end A376307

/-!
# A376308: Run-compression of the sequence of first differences of prime-powers.

The programs for A376308, there is no canonical definition to state claims against.
-/

/-! ## A376308.P6392384910842985542

`A057820(∑[runs[A057820(1+n)]])`
-/

namespace A376308.P6392384910842985542
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376308.P6392384910842985542

/-! ## A376308.P5898884659987893698

`A376310(n+1)/A376309(n+1)`
-/

namespace A376308.P5898884659987893698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376310 (n + 1) : ℚ) / (A376309 (n + 1) : ℚ)

end

end A376308.P5898884659987893698

/-! ## A376308.P1206633008092493489

`A057820(A376598(n+1))`
-/

namespace A376308.P1206633008092493489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (A376598 (n + 1)).toNat

end

end A376308.P1206633008092493489

/-!
# A376309: Run-lengths of the sequence of first differences of prime-powers.

The programs for A376309, the canonical program `A376309.P9204094703779637658` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376309 has offset 1).

The definition of A376309 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9255 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376309.P18413693176819499162

`runs[∑[A376596(n+1)]]`
-/

namespace A376309.P18413693176819499162
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376596 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P18413693176819499162

namespace A376309

/-- `runs[∑[A376596(n+1)]]` -/
def P18413693176819499162.Spec : Prop :=
  ∀ n, (P18413693176819499162.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P16918243790899530543

`runs[A057820(2+n)]`
-/

namespace A376309.P16918243790899530543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P16918243790899530543

namespace A376309

/-- `runs[A057820(2+n)]` -/
def P16918243790899530543.Spec : Prop :=
  ∀ n, (P16918243790899530543.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P1379453405319685031

`runs[A275120(2+n)]`
-/

namespace A376309.P1379453405319685031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275120 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P1379453405319685031

namespace A376309

/-- `runs[A275120(2+n)]` -/
def P1379453405319685031.Spec : Prop :=
  ∀ n, (P1379453405319685031.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P14942850878273901381

`runs[Δ[A246655(n+1)]]`
-/

namespace A376309.P14942850878273901381
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P14942850878273901381

namespace A376309

/-- `runs[Δ[A246655(n+1)]]` -/
def P14942850878273901381.Spec : Prop :=
  ∀ n, (P14942850878273901381.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P3733194728944381477

`runs[A237709(3+n)]`
-/

namespace A376309.P3733194728944381477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237709 (3 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P3733194728944381477

namespace A376309

/-- `runs[A237709(3+n)]` -/
def P3733194728944381477.Spec : Prop :=
  ∀ n, (P3733194728944381477.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P17383018191510245851

`runs[Δ[A000961(n+2)]]`
-/

namespace A376309.P17383018191510245851
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P17383018191510245851

namespace A376309

/-- `runs[Δ[A000961(n+2)]]` -/
def P17383018191510245851.Spec : Prop :=
  ∀ n, (P17383018191510245851.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P17355977793638870594

`runs[Δ[A138929(n+2)]]`
-/

namespace A376309.P17355977793638870594
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138929 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P17355977793638870594

namespace A376309

/-- `runs[Δ[A138929(n+2)]]` -/
def P17355977793638870594.Spec : Prop :=
  ∀ n, (P17355977793638870594.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P14348609171038494837

`runs[Δ[A181062(n+2)]]`
-/

namespace A376309.P14348609171038494837
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P14348609171038494837

namespace A376309

/-- `runs[Δ[A181062(n+2)]]` -/
def P14348609171038494837.Spec : Prop :=
  ∀ n, (P14348609171038494837.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P9204094703779637658

`runs[runs[A025528(n+2)]]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A376309

/-- `runs[runs[A025528(n+2)]]` -/
def P9204094703779637658.Spec : Prop :=
  ∀ n, (P9204094703779637658.a n : ℤ) = A376309 (n + 1)

theorem P9204094703779637658.correct : P9204094703779637658.Spec := by
  intro n
  simp only [A376309, Nat.add_sub_cancel]

end A376309

/-! ## A376309.P3799208411705298326

`runs[runs[A380117(n+2)]]`
-/

namespace A376309.P3799208411705298326
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380117 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P3799208411705298326

namespace A376309

/-- `runs[runs[A380117(n+2)]]` -/
def P3799208411705298326.Spec : Prop :=
  ∀ n, (P3799208411705298326.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P5392097729696150939

`runs[runs[A031218(n+2)]]`
-/

namespace A376309.P5392097729696150939
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031218 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P5392097729696150939

namespace A376309

/-- `runs[runs[A031218(n+2)]]` -/
def P5392097729696150939.Spec : Prop :=
  ∀ n, (P5392097729696150939.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P8853967410436505890

`runs[runs[A065515(n+2)]]`
-/

namespace A376309.P8853967410436505890
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065515 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P8853967410436505890

namespace A376309

/-- `runs[runs[A065515(n+2)]]` -/
def P8853967410436505890.Spec : Prop :=
  ∀ n, (P8853967410436505890.a n : ℤ) = A376309 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8853967410436505890.correct : P8853967410436505890.Spec := by
  sequence_tactic Tactics.window7_closers_references [A376309] [A376309.P8853967410436505890.f2, A376309.P8853967410436505890.f1, A376309.P8853967410436505890.a, A376309.P9204094703779637658.f2, A376309.P9204094703779637658.f1, A376309.P9204094703779637658.a] [A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A065515, A065515.P15129427044826637405.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a]

end A376309

/-! ## A376309.P11930851122872503858

`runs[runs[A074793(n+2)]]`
-/

namespace A376309.P11930851122872503858
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074793 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P11930851122872503858

namespace A376309

/-- `runs[runs[A074793(n+2)]]` -/
def P11930851122872503858.Spec : Prop :=
  ∀ n, (P11930851122872503858.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P1028884497082278189

`runs[runs[A096624(n+2)]]`
-/

namespace A376309.P1028884497082278189
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096624 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P1028884497082278189

namespace A376309

/-- `runs[runs[A096624(n+2)]]` -/
def P1028884497082278189.Spec : Prop :=
  ∀ n, (P1028884497082278189.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P7034673016571187649

`runs[runs[A307743(n+2)]]`
-/

namespace A376309.P7034673016571187649
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307743 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P7034673016571187649

namespace A376309

/-- `runs[runs[A307743(n+2)]]` -/
def P7034673016571187649.Spec : Prop :=
  ∀ n, (P7034673016571187649.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P12532784223090522017

`runs[runs[A342766(n+2)]]`
-/

namespace A376309.P12532784223090522017
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342766 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P12532784223090522017

namespace A376309

/-- `runs[runs[A342766(n+2)]]` -/
def P12532784223090522017.Spec : Prop :=
  ∀ n, (P12532784223090522017.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P11965160749101542253

`runs[runs[A000015(n+3)]]`
-/

namespace A376309.P11965160749101542253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P11965160749101542253

namespace A376309

/-- `runs[runs[A000015(n+3)]]` -/
def P11965160749101542253.Spec : Prop :=
  ∀ n, (P11965160749101542253.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P6185093545647495895

`runs[runs[A238898(n+3)]]`
-/

namespace A376309.P6185093545647495895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238898 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P6185093545647495895

namespace A376309

/-- `runs[runs[A238898(n+3)]]` -/
def P6185093545647495895.Spec : Prop :=
  ∀ n, (P6185093545647495895.a n : ℤ) = A376309 (n + 1)

end A376309

/-! ## A376309.P8821571513093548750

`runs[runs[A025556(n+1)]]`
-/

namespace A376309.P8821571513093548750
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025556 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P8821571513093548750

namespace A376309

/-- `runs[runs[A025556(n+1)]]` -/
def P8821571513093548750.Spec : Prop :=
  ∀ n, (P8821571513093548750.a n : ℤ) = A376309 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8821571513093548750.correct : P8821571513093548750.Spec := by
  sequence_tactic Tactics.window7_closers_references [A376309] [A376309.P8821571513093548750.f2, A376309.P8821571513093548750.f1, A376309.P8821571513093548750.a, A376309.P9204094703779637658.f2, A376309.P9204094703779637658.f1, A376309.P9204094703779637658.a] [A025528, A025528.P16801658268274976616.f1, A025528.P16801658268274976616.a, A025556, A025556.P8005776244439152155.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A002321, A002321.P7959854109443984184.f2, A002321.P7959854109443984184.f1, A002321.P7959854109443984184.a]

end A376309

/-! ## A376309.P8436559445972218588

`runs[runs[A056793(n+2)]]`
-/

namespace A376309.P8436559445972218588
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056793 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376309.P8436559445972218588

namespace A376309

/-- `runs[runs[A056793(n+2)]]` -/
def P8436559445972218588.Spec : Prop :=
  ∀ n, (P8436559445972218588.a n : ℤ) = A376309 (n + 1)

end A376309

/-!
# A376310: Run-sums of the sequence of first differences of prime-powers.

The programs for A376310, there is no canonical definition to state claims against.
-/

/-! ## A376310.P2359626659360259443

`A376308(1+n)*A376309(n+1)`
-/

namespace A376310.P2359626659360259443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376308 (1 + n) * A376309 (n + 1)

end

end A376310.P2359626659360259443

/-!
# A376311: Position of first appearance of n in the sequence of first differences of squarefree numbers, or the sequence ends if there is none.

The programs for A376311, there is no canonical definition to state claims against.
-/

/-! ## A376311.P5807239957921210597

`A013928(A020755(n+1))`
-/

namespace A376311.P5807239957921210597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013928 (A020755 (n + 1)).toNat

end

end A376311.P5807239957921210597

/-! ## A376311.P15995633080188726352

`A107079(A020754(n+1))`
-/

namespace A376311.P15995633080188726352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107079 (A020754 (n + 1)).toNat

end

end A376311.P15995633080188726352

/-!
# A376312: Run-compression of first differences (A078147) of nonsquarefree numbers (A013929).

The programs for A376312, the canonical program `A376312.P17389790893385201761` is in `Seq.B008.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376312 has offset 1).

The definition of A376312 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7062 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376312.P17389790893385201761

`A078147(∑[A376267(n+1)])`

The canonical program, it is in `Seq.B008.C001`.
-/

namespace A376312

/-- `A078147(∑[A376267(n+1)])` -/
def P17389790893385201761.Spec : Prop :=
  ∀ n, P17389790893385201761.a n = A376312 (n + 1)

theorem P17389790893385201761.correct : P17389790893385201761.Spec := by
  intro n
  simp only [A376312, Nat.add_sub_cancel]

end A376312

/-! ## A376312.P7483550987853153067

`A376264(n+1)/A376267(n+1)`
-/

namespace A376312.P7483550987853153067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376264 (n + 1) : ℚ) / (A376267 (n + 1) : ℚ)

end

end A376312.P7483550987853153067

namespace A376312

/-- `A376264(n+1)/A376267(n+1)` -/
def P7483550987853153067.Spec : Prop :=
  ∀ n, P7483550987853153067.a n = (A376312 (n + 1) : ℚ)

end A376312

/-! ## A376312.P10128183075131533264

`A375707(∑[runs[A375707(1+n)]])+1`
-/

namespace A376312.P10128183075131533264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375707 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375707 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A376312.P10128183075131533264

namespace A376312

/-- `A375707(∑[runs[A375707(1+n)]])+1` -/
def P10128183075131533264.Spec : Prop :=
  ∀ n, P10128183075131533264.a n = A376312 (n + 1)

end A376312

/-! ## A376312.P14737422184239172585

`A376264(n+1)/runs[runs[A132345(n+4)]]`
-/

namespace A376312.P14737422184239172585
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132345 (n + 4)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376264 (n + 1) : ℚ) / ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℚ)

end

end A376312.P14737422184239172585

namespace A376312

/-- `A376264(n+1)/runs[runs[A132345(n+4)]]` -/
def P14737422184239172585.Spec : Prop :=
  ∀ n, P14737422184239172585.a n = (A376312 (n + 1) : ℚ)

end A376312

/-! ## A376312.P11061861975708130911

`A078147(A376595(1+n))`
-/

namespace A376312.P11061861975708130911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078147 (A376595 (1 + n)).toNat

end

end A376312.P11061861975708130911

namespace A376312

/-- `A078147(A376595(1+n))` -/
def P11061861975708130911.Spec : Prop :=
  ∀ n, P11061861975708130911.a n = A376312 (n + 1)

end A376312

/-! ## A376312.P9937004624266641997

`A375707(A376595(n+1))+1`
-/

namespace A376312.P9937004624266641997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375707 (A376595 (n + 1)).toNat + 1

end

end A376312.P9937004624266641997

namespace A376312

/-- `A375707(A376595(n+1))+1` -/
def P9937004624266641997.Spec : Prop :=
  ∀ n, P9937004624266641997.a n = A376312 (n + 1)

end A376312

/-!
# A376313: Independence number of the 2-supertoken graph FF_2(C_n) of the cycle C_n on n vertices.

The programs for A376313, the canonical program `A376313.P12859774813288649294` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376313 has offset 2).

The definition of A376313 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376313.P12859774813288649294

`ogf((2+x+x^2)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A376313

/-- `ogf((2+x+x^2)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P12859774813288649294.Spec : Prop :=
  ∀ n, P12859774813288649294.a n = A376313 (n + 2)

theorem P12859774813288649294.correct : P12859774813288649294.Spec := by
  intro n
  simp only [A376313, Nat.add_sub_cancel]

end A376313

/-! ## A376313.P9082292573657528016

`or(2, n+2)*∑[char[4*n]]`
-/

namespace A376313.P9082292573657528016
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (n + 2) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376313.P9082292573657528016

namespace A376313

/-- `or(2, n+2)*∑[char[4*n]]` -/
def P9082292573657528016.Spec : Prop :=
  ∀ n, (P9082292573657528016.a n : ℤ) = A376313 (n + 2)

end A376313

/-! ## A376313.P9491920907559516398

`floor((n+3)*or(1, n+2)/4)`
-/

namespace A376313.P9491920907559516398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 3 : ℚ) * ((Nat.lor 1 (n + 2) : ℚ) / 4)⌋

end

end A376313.P9491920907559516398

namespace A376313

/-- `floor((n+3)*or(1, n+2)/4)` -/
def P9491920907559516398.Spec : Prop :=
  ∀ n, P9491920907559516398.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P7000693591890018170

`floor((1+floor(n/2)/2)*(n+2))`
-/

namespace A376313.P7000693591890018170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + (⌊(n : ℚ) / 2⌋ : ℚ) / 2) * (n + 2 : ℚ)⌋

end

end A376313.P7000693591890018170

namespace A376313

/-- `floor((1+floor(n/2)/2)*(n+2))` -/
def P7000693591890018170.Spec : Prop :=
  ∀ n, P7000693591890018170.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P15323398562256022624

`∑[∑[char[4*n]]+∑[n+1]%(n+2)]`
-/

namespace A376313.P15323398562256022624
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (∑ j ∈ Finset.range (n + 1), f4 j) % (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376313.P15323398562256022624

namespace A376313

/-- `∑[∑[char[4*n]]+∑[n+1]%(n+2)]` -/
def P15323398562256022624.Spec : Prop :=
  ∀ n, (P15323398562256022624.a n : ℤ) = A376313 (n + 2)

end A376313

/-! ## A376313.P1348878818235611968

`A008805(n)+∑[∑[char[4*n]]]`
-/

namespace A376313.P1348878818235611968
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A376313.P1348878818235611968

namespace A376313

/-- `A008805(n)+∑[∑[char[4*n]]]` -/
def P1348878818235611968.Spec : Prop :=
  ∀ n, P1348878818235611968.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P5473499221414052664

`A106466(n)+A087811(n+1)`
-/

namespace A376313.P5473499221414052664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106466 n + A087811 (n + 1)

end

end A376313.P5473499221414052664

namespace A376313

/-- `A106466(n)+A087811(n+1)` -/
def P5473499221414052664.Spec : Prop :=
  ∀ n, P5473499221414052664.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P3667953103045176743

`A186351(n+1)-A124072(n)`
-/

namespace A376313.P3667953103045176743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186351 (n + 1) - A124072 n

end

end A376313.P3667953103045176743

namespace A376313

/-- `A186351(n+1)-A124072(n)` -/
def P3667953103045176743.Spec : Prop :=
  ∀ n, P3667953103045176743.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P17808026934047392404

`A165718(n+1)-A186347(n+1)`
-/

namespace A376313.P17808026934047392404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165718 (n + 1) - A186347 (n + 1)

end

end A376313.P17808026934047392404

namespace A376313

/-- `A165718(n+1)-A186347(n+1)` -/
def P17808026934047392404.Spec : Prop :=
  ∀ n, P17808026934047392404.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P6192393023552412889

`Δ[A002623(n)-floor((floor(n/2)/2+1)²)]`
-/

namespace A376313.P6192393023552412889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002623 n - ⌊((⌊(n : ℚ) / 2⌋ : ℚ) / 2 + 1) ^ 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376313.P6192393023552412889

namespace A376313

/-- `Δ[A002623(n)-floor((floor(n/2)/2+1)²)]` -/
def P6192393023552412889.Spec : Prop :=
  ∀ n, P6192393023552412889.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P12163905126642827213

`A008726(or(1, n)+n)`
-/

namespace A376313.P12163905126642827213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008726 (Nat.lor 1 n + n)

end

end A376313.P12163905126642827213

namespace A376313

/-- `A008726(or(1, n)+n)` -/
def P12163905126642827213.Spec : Prop :=
  ∀ n, P12163905126642827213.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P16863953971413824344

`A236294(A042964(n+1))`
-/

namespace A376313.P16863953971413824344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236294 (A042964 (n + 1)).toNat

end

end A376313.P16863953971413824344

namespace A376313

/-- `A236294(A042964(n+1))` -/
def P16863953971413824344.Spec : Prop :=
  ∀ n, P16863953971413824344.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P9160842098808609808

`A361202(A014601(n+1))`
-/

namespace A376313.P9160842098808609808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361202 (A014601 (n + 1)).toNat

end

end A376313.P9160842098808609808

namespace A376313

/-- `A361202(A014601(n+1))` -/
def P9160842098808609808.Spec : Prop :=
  ∀ n, P9160842098808609808.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P9032945611261738558

`A008736(A047463(n+1))`
-/

namespace A376313.P9032945611261738558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008736 (A047463 (n + 1)).toNat

end

end A376313.P9032945611261738558

namespace A376313

/-- `A008736(A047463(n+1))` -/
def P9032945611261738558.Spec : Prop :=
  ∀ n, P9032945611261738558.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P3691535541620629648

`A061885(A001972(n))`
-/

namespace A376313.P3691535541620629648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061885 (A001972 n).toNat

end

end A376313.P3691535541620629648

namespace A376313

/-- `A061885(A001972(n))` -/
def P3691535541620629648.Spec : Prop :=
  ∀ n, P3691535541620629648.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P3027785455475561994

`filter[A361202(n+1), A118175(#)]`
-/

namespace A376313.P3027785455475561994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361202 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A118175 (f1 j).toNat = 1) n)

end

end A376313.P3027785455475561994

namespace A376313

/-- `filter[A361202(n+1), A118175(#)]` -/
def P3027785455475561994.Spec : Prop :=
  ∀ n, P3027785455475561994.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P5437478862152773241

`A004526(A265225(n+1))`
-/

namespace A376313.P5437478862152773241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A265225 (n + 1)).toNat

end

end A376313.P5437478862152773241

namespace A376313

/-- `A004526(A265225(n+1))` -/
def P5437478862152773241.Spec : Prop :=
  ∀ n, P5437478862152773241.a n = A376313 (n + 2)

end A376313

/-! ## A376313.P1235179323827383424

`A123108((n+2)*(A008619(n)+1))`
-/

namespace A376313.P1235179323827383424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 ((n + 2 : ℤ) * (A008619 n + 1)).toNat

end

end A376313.P1235179323827383424

namespace A376313

/-- `A123108((n+2)*(A008619(n)+1))` -/
def P1235179323827383424.Spec : Prop :=
  ∀ n, P1235179323827383424.a n = A376313 (n + 2)

end A376313

/-!
# A376314: Nonnegative numbers k with digital sum d such that any positive integer <= d is the sum of contiguous digits of k.

The programs for A376314, there is no canonical definition to state claims against.
-/

/-! ## A376314.P15065980881322951863

`lt[A055013(n), A258881(A071281(n+3))]`
-/

namespace A376314.P15065980881322951863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055013 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258881 (A071281 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376314.P15065980881322951863

/-! ## A376314.P1270074841582927442

`lt[A055013(n), A000005(A022267(n+3))]`
-/

namespace A376314.P1270074841582927442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055013 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A022267 (n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376314.P1270074841582927442

/-! ## A376314.P5589538847139226612

`lt[A003132(n), A053735(A014591(3*n+4))]`
-/

namespace A376314.P5589538847139226612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 (A014591 (3 * n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376314.P5589538847139226612

/-! ## A376314.P3125161926659114858

`lt[A003132(n), A109866(A000124(n))]`
-/

namespace A376314.P3125161926659114858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003132 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109866 (A000124 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376314.P3125161926659114858

/-! ## A376314.P18022743546795292267

`A007089(lt[A004016(2*n), A106377(n+4)])`
-/

namespace A376314.P18022743546795292267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004016 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106377 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A376314.P18022743546795292267

/-!
# A376315: Positive numbers k such that 2*k^k is a cube.

The programs for A376315, the canonical program `A376315.P13218378912747687137` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376315 has offset 1).

The definition of A376315 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 897 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376315.P13218378912747687137

`∪[2*A033431(3*n+1), A033431(3*n+1)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376315

/-- `∪[2*A033431(3*n+1), A033431(3*n+1)]` -/
def P13218378912747687137.Spec : Prop :=
  ∀ n, (P13218378912747687137.a n : ℤ) = A376315 (n + 1)

theorem P13218378912747687137.correct : P13218378912747687137.Spec := by
  intro n
  simp only [A376315, Nat.add_sub_cancel]

end A376315

/-!
# A376316: Number of primes between successive primitive practical numbers. That is, number of primes p such that A267124(n) < p <= A267124(n+1).

The programs for A376316, there is no canonical definition to state claims against.
-/

/-! ## A376316.P10260370464415102801

`Δ[A000720(A267124(1+n))]`
-/

namespace A376316.P10260370464415102801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A267124 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376316.P10260370464415102801

/-! ## A376316.P517389676959693496

`Δ[A000720(record[A378202(1+n)])]`
-/

namespace A376316.P517389676959693496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378202 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376316.P517389676959693496

/-! ## A376316.P10009380218791633659

`Δ[A000720(record[A379325(n+1)])]`
-/

namespace A376316.P10009380218791633659
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379325 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376316.P10009380218791633659

/-! ## A376316.P9851740710090766566

`Δ[A000720(eq[1, A378454(n+1)]+1)]`
-/

namespace A376316.P9851740710090766566
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378454 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376316.P9851740710090766566

/-!
# A376317: a(n) = P(n+1, n+1) where P(n, m) = P(n, m-1) + P(n-1, m + f(m-n)) for n < m with P(n, m) = P(n-1, m) for 0 <= m <= n and P(0, m) = 1 for m >= 0 and where f(n) = [(n mod 4) > 0].

The programs for A376317, there is no canonical definition to state claims against.
-/

/-! ## A376317.P601402852687447427

`A215973(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A376317.P601402852687447427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A215973 n + (1 - a (n - 1))

end

end A376317.P601402852687447427

/-! ## A376317.P7778800675124230297

`A168009(A003600(n))`
-/

namespace A376317.P7778800675124230297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168009 (A003600 n).toNat

end

end A376317.P7778800675124230297

/-!
# A376318: The number of distinct values of x+y+z (mod n) when x*y*z = 1 (mod n).

The programs for A376318, there is no canonical definition to state claims against.
-/

/-! ## A376318.P10414190036610294800

`A353269(A005248(n))+A003958(n+1)`
-/

namespace A376318.P10414190036610294800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353269 (A005248 n).toNat + A003958 (n + 1)

end

end A376318.P10414190036610294800

/-! ## A376318.P1375206210059114800

`A348747(n+1)+A341994(A001429(n+3))`
-/

namespace A376318.P1375206210059114800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348747 (n + 1) + A341994 (A001429 (n + 3)).toNat

end

end A376318.P1375206210059114800

/-! ## A376318.P4485084401313885045

`A000523(A337204(n+1)+A000523(n+4))`
-/

namespace A376318.P4485084401313885045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A337204 (n + 1) + A000523 (n + 4)).toNat

end

end A376318.P4485084401313885045

/-!
# A376319: A Catalan-like sequence formed by summing the truncation of the terms of the fourth convolution of the Catalan Triangle where the number of row terms are truncated to ceiling((n+4)*log(3)/log(2)) - (n+4).

The programs for A376319, there is no canonical definition to state claims against.
-/

/-! ## A376319.P4849249021100643077

`A070107(A104677(n))`
-/

namespace A376319.P4849249021100643077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070107 (A104677 n).toNat

end

end A376319.P4849249021100643077

/-!
# A376322: (1/4) times obverse convolution (2)**(2^n + 1); see Comments.

The programs for A376322, the canonical program `A376322.P15000761500640788639` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376322 has offset 0).

The definition of A376322 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376322.P15000761500640788639

`a(n-1)*A062709(n)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376322

/-- `a(n-1)*A062709(n)` -/
def P15000761500640788639.Spec : Prop :=
  ∀ n, P15000761500640788639.a n = A376322 n

theorem P15000761500640788639.correct : P15000761500640788639.Spec := by
  intro n
  simp only [A376322]

end A376322

/-! ## A376322.P15805242433737695915

`∏[2^n+3]/4`
-/

namespace A376322.P15805242433737695915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 4

end

end A376322.P15805242433737695915

namespace A376322

/-- `∏[2^n+3]/4` -/
def P15805242433737695915.Spec : Prop :=
  ∀ n, P15805242433737695915.a n = (A376322 n : ℚ)

end A376322

/-! ## A376322.P16789002088238354070

`∏[2*a(n-1)-3]` with `a(0)=1, a(1)=5`
-/

namespace A376322.P16789002088238354070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  2 * f1 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A376322.P16789002088238354070

namespace A376322

/-- `∏[2*a(n-1)-3]` -/
def P16789002088238354070.Spec : Prop :=
  ∀ n, P16789002088238354070.a n = A376322 n

end A376322

/-! ## A376322.P3899975181776448887

`(2^n+3)*a(n-1)` with `a(0)=1`
-/

namespace A376322.P3899975181776448887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n + 3) * a (n - 1)

end

end A376322.P3899975181776448887

namespace A376322

/-- `(2^n+3)*a(n-1)` -/
def P3899975181776448887.Spec : Prop :=
  ∀ n, (P3899975181776448887.a n : ℤ) = A376322 n

end A376322

/-! ## A376322.P7220795173755949654

`∏[a(n-1)+2^(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A376322.P7220795173755949654
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A376322.P7220795173755949654

namespace A376322

/-- `∏[a(n-1)+2^(n-1)]` -/
def P7220795173755949654.Spec : Prop :=
  ∀ n, P7220795173755949654.a n = (A376322 n : ℚ)

end A376322

/-!
# A376323: (1/5) times obverse convolution (3)**(2^n + 1); see Comments.

The programs for A376323, the canonical program `A376323.P14265089320724040884` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376323 has offset 0).

The definition of A376323 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376323.P14265089320724040884

`2*a(n-1)*A052548(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376323

/-- `2*a(n-1)*A052548(n-1)` -/
def P14265089320724040884.Spec : Prop :=
  ∀ n, P14265089320724040884.a n = A376323 n

theorem P14265089320724040884.correct : P14265089320724040884.Spec := by
  intro n
  simp only [A376323]

end A376323

/-! ## A376323.P13884269842414567289

`∏[2^n+4]/5`
-/

namespace A376323.P13884269842414567289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n + 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 5

end

end A376323.P13884269842414567289

namespace A376323

/-- `∏[2^n+4]/5` -/
def P13884269842414567289.Spec : Prop :=
  ∀ n, P13884269842414567289.a n = (A376323 n : ℚ)

end A376323

/-! ## A376323.P6789543640694091079

`(2^n+4)*a(n-1)` with `a(0)=1`
-/

namespace A376323.P6789543640694091079
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n + 4) * a (n - 1)

end

end A376323.P6789543640694091079

namespace A376323

/-- `(2^n+4)*a(n-1)` -/
def P6789543640694091079.Spec : Prop :=
  ∀ n, (P6789543640694091079.a n : ℤ) = A376323 n

end A376323

/-! ## A376323.P857307192042437625

`2^n*A139486(n)`
-/

namespace A376323.P857307192042437625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A139486 n

end

end A376323.P857307192042437625

namespace A376323

/-- `2^n*A139486(n)` -/
def P857307192042437625.Spec : Prop :=
  ∀ n, P857307192042437625.a n = A376323 n

end A376323

/-! ## A376323.P1111783197995655310

`a(n-1)*A140504(n)` with `a(0)=1`
-/

namespace A376323.P1111783197995655310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A140504 n

end

end A376323.P1111783197995655310

namespace A376323

/-- `a(n-1)*A140504(n)` -/
def P1111783197995655310.Spec : Prop :=
  ∀ n, P1111783197995655310.a n = A376323 n

end A376323

/-!
# A376324: (1/6) times obverse convolution (4)**(2^n + 1); see Comments.

The programs for A376324, the canonical program `A376324.P6294847534775206759` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376324 has offset 0).

The definition of A376324 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A376324.P6294847534775206759

`a(n-1)*A168614(n)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376324

/-- `a(n-1)*A168614(n)` -/
def P6294847534775206759.Spec : Prop :=
  ∀ n, P6294847534775206759.a n = A376324 n

theorem P6294847534775206759.correct : P6294847534775206759.Spec := by
  intro n
  simp only [A376324]

end A376324

/-! ## A376324.P8236149232878266484

`∏[2^n+5]/6`
-/

namespace A376324.P8236149232878266484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n + 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 6

end

end A376324.P8236149232878266484

namespace A376324

/-- `∏[2^n+5]/6` -/
def P8236149232878266484.Spec : Prop :=
  ∀ n, P8236149232878266484.a n = (A376324 n : ℚ)

end A376324

/-! ## A376324.P14299417819971016910

`(2^n+5)*a(n-1)` with `a(0)=1`
-/

namespace A376324.P14299417819971016910
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n + 5) * a (n - 1)

end

end A376324.P14299417819971016910

namespace A376324

/-- `(2^n+5)*a(n-1)` -/
def P14299417819971016910.Spec : Prop :=
  ∀ n, (P14299417819971016910.a n : ℤ) = A376324 n

end A376324

/-! ## A376324.P8140664586992212045

`∏[a(n-1)+2^(n-1)]` with `a(0)=1, a(1)=7`
-/

namespace A376324.P8140664586992212045
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  f1 (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A376324.P8140664586992212045

namespace A376324

/-- `∏[a(n-1)+2^(n-1)]` -/
def P8140664586992212045.Spec : Prop :=
  ∀ n, P8140664586992212045.a n = (A376324 n : ℚ)

end A376324

/-!
# A376325: A Catalan-like sequence formed by summing the truncation of the terms of a Catalan Triangle A009766 where the number of row terms are truncated to ceiling((n+3)*log(3)/log(2)) - (n+4).

The programs for A376325, there is no canonical definition to state claims against.
-/

/-! ## A376325.P14380075975203609127

`A197879(A000949(n))+A026522(n+2)`
-/

namespace A376325.P14380075975203609127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197879 (A000949 n).toNat + A026522 (n + 2)

end

end A376325.P14380075975203609127

/-! ## A376325.P6826178876486672680

`A169672(A107264(n))+A026522(n+2)`
-/

namespace A376325.P6826178876486672680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169672 (A107264 n).toNat + A026522 (n + 2)

end

end A376325.P6826178876486672680

/-! ## A376325.P12205860167585772223

`A066247(A336713(n))+A026522(n+2)`
-/

namespace A376325.P12205860167585772223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (A336713 n).toNat + A026522 (n + 2)

end

end A376325.P12205860167585772223

/-!
# A376327: Expansion of e.g.f. -LambertW(-x/(1-x^2)).

The programs for A376327, there is no canonical definition to state claims against.
-/

/-! ## A376327.P163387112269249251

`A266341(A002110(n))-A080791(n)`
-/

namespace A376327.P163387112269249251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266341 (A002110 n).toNat - A080791 n

end

end A376327.P163387112269249251

/-!
# A376328: G.f. satisfies A(x) = (1 + x*A(x)*(1 + x*A(x)))^5.

The programs for A376328, there is no canonical definition to state claims against.
-/

/-! ## A376328.P2756221223995472404

`A304360(A187116(n+2))-A097110(2*n)`
-/

namespace A376328.P2756221223995472404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304360 (A187116 (n + 2)).toNat - A097110 (2 * n)

end

end A376328.P2756221223995472404

/-!
# A376332: a(n) is the least k such that k - i! is a semiprime for all i from 1 to n.

The programs for A376332, there is no canonical definition to state claims against.
-/

/-! ## A376332.P6884476924725818016

`A248355(A154131(n+1)+A022096(n))`
-/

namespace A376332.P6884476924725818016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248355 (A154131 (n + 1) + A022096 n).toNat

end

end A376332.P6884476924725818016

/-!
# A376333: Numbers m whose symmetric representation of sigma(m), SRS(m), consists of widths 0, 1, and 2.

The programs for A376333, there is no canonical definition to state claims against.
-/

/-! ## A376333.P4261313135646174500

`∩[A238524(n+1), A375611(n+1)]`
-/

namespace A376333.P4261313135646174500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375611 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376333.P4261313135646174500

/-!
# A376335: Irregular triangle read by rows: T(n,k) = A008949(n-1,k) if 0 <= k <= n - 2 otherwise A008949(n-1,2*n-4-k) if n - 2 <= k <= 2*n - 4.

The programs for A376335, there is no canonical definition to state claims against.
-/

/-! ## A376335.P17223744690671045510

`A179390(A297193(n))`
-/

namespace A376335.P17223744690671045510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179390 (A297193 n).toNat

end

end A376335.P17223744690671045510

/-!
# A376337: Numbers k such that phi(k)/2 + 1 = phi(k + 1) where phi = A000010.

The programs for A376337, there is no canonical definition to state claims against.
-/

/-! ## A376337.P14618009138057452287

`or(1, A191611(n+1))`
-/

namespace A376337.P14618009138057452287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A191611 (n + 1))

end

end A376337.P14618009138057452287

/-! ## A376337.P17950138799006126655

`record[A332212(2*n+3)]`
-/

namespace A376337.P17950138799006126655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332212 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376337.P17950138799006126655

/-! ## A376337.P16080321297323365610

`record[or(1, A152057(n+2))]`
-/

namespace A376337.P16080321297323365610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A152057 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376337.P16080321297323365610

/-! ## A376337.P17699987517634661429

`record[A212953(A051377(n+2))]`
-/

namespace A376337.P17699987517634661429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212953 (A051377 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376337.P17699987517634661429

/-! ## A376337.P3552093527331971747

`∩[A070763(n+1), A209492(n)]`
-/

namespace A376337.P3552093527331971747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070763 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209492 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376337.P3552093527331971747

/-!
# A376338: Numbers k such that phi(k)/2 - 1 = phi(k + 1) where phi = A000010.

The programs for A376338, the canonical program `A376338.P14158611569122198179` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376338 has offset 1).

The definition of A376338 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 219 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376338.P14158611569122198179

`eq[A000010(2*(n+2))+2, A000010(n+1)]+1`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A376338

/-- `eq[A000010(2*(n+2))+2, A000010(n+1)]+1` -/
def P14158611569122198179.Spec : Prop :=
  ∀ n, (P14158611569122198179.a n : ℤ) = A376338 (n + 1)

theorem P14158611569122198179.correct : P14158611569122198179.Spec := by
  intro n
  simp only [A376338, Nat.add_sub_cancel]

end A376338

/-! ## A376338.P7258767965574408380

`eq[A062830(n)+2, A176095(n+1)]`
-/

namespace A376338.P7258767965574408380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062830 n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176095 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376338.P7258767965574408380

namespace A376338

/-- `eq[A062830(n)+2, A176095(n+1)]` -/
def P7258767965574408380.Spec : Prop :=
  ∀ n, (P7258767965574408380.a n : ℤ) = A376338 (n + 1)

end A376338

/-! ## A376338.P11869445832393834935

`eq[A039649(2*(n+2)), A109606(n+1)]+1`
-/

namespace A376338.P11869445832393834935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109606 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A376338.P11869445832393834935

namespace A376338

/-- `eq[A039649(2*(n+2)), A109606(n+1)]+1` -/
def P11869445832393834935.Spec : Prop :=
  ∀ n, (P11869445832393834935.a n : ℤ) = A376338 (n + 1)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P11869445832393834935.correct : P11869445832393834935.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A376338] [A376338.P11869445832393834935.f1, A376338.P11869445832393834935.f2, A376338.P11869445832393834935.a, A376338.P14158611569122198179.f1, A376338.P14158611569122198179.f2, A376338.P14158611569122198179.a] [A000010, A000010.P4673923239450215316.a, A039649, A039649.P16717312505280968063.a, A109606, A109606.P2415810041766612210.a, A003557, A003557.P6364735403900941810.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a]

end A376338

/-! ## A376338.P13171325196864512567

`eq[A023022(A233583(n+1)), A039649(n+1)]`
-/

namespace A376338.P13171325196864512567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023022 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039649 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376338.P13171325196864512567

namespace A376338

/-- `eq[A023022(A233583(n+1)), A039649(n+1)]` -/
def P13171325196864512567.Spec : Prop :=
  ∀ n, (P13171325196864512567.a n : ℤ) = A376338 (n + 1)

end A376338

/-! ## A376338.P7500280351605689173

`eq[A088432(n+1), A326843(n)]`
-/

namespace A376338.P7500280351605689173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326843 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376338.P7500280351605689173

namespace A376338

/-- `eq[A088432(n+1), A326843(n)]` -/
def P7500280351605689173.Spec : Prop :=
  ∀ n, (P7500280351605689173.a n : ℤ) = A376338 (n + 1)

end A376338

/-!
# A376341: Position of first appearance of n in A057820, the sequence of first differences of prime-powers, or 0 if n does not appear.

The programs for A376341, there is no canonical definition to state claims against.
-/

/-! ## A376341.P14957871258226856523

`fo[A057820(n+1)-1]+1`
-/

namespace A376341.P14957871258226856523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057820 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A376341.P14957871258226856523

/-! ## A376341.P7334927753500112223

`A025528(A290515(n+1))+1`
-/

namespace A376341.P7334927753500112223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025528 (A290515 (n + 1)).toNat + 1

end

end A376341.P7334927753500112223

/-!
# A376342: Positions of 1's in the run-compression (A376305) of the first differences (A076259) of the squarefree numbers (A005117).

The programs for A376342, the canonical program `A376342.P17631639209137319919` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376342 has offset 1).

The definition of A376342 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3939 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376342.P17631639209137319919

`eq[1, A376305(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A376342

/-- `eq[1, A376305(n+1)]+1` -/
def P17631639209137319919.Spec : Prop :=
  ∀ n, (P17631639209137319919.a n : ℤ) = A376342 (n + 1)

theorem P17631639209137319919.correct : P17631639209137319919.Spec := by
  intro n
  simp only [A376342, Nat.add_sub_cancel]

end A376342

/-! ## A376342.P3359757511283680052

`lt[A376305(A023443(n+2)), 2]+1`
-/

namespace A376342.P3359757511283680052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376305 (A023443 (n + 2)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A376342.P3359757511283680052

namespace A376342

/-- `lt[A376305(A023443(n+2)), 2]+1` -/
def P3359757511283680052.Spec : Prop :=
  ∀ n, (P3359757511283680052.a n : ℤ) = A376342 (n + 1)

end A376342

/-! ## A376342.P18391061720689598685

`record[A023443(n+2)/A376305(n+1)]`
-/

namespace A376342.P18391061720689598685
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023443 (n + 2) : ℚ) / (A376305 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376342.P18391061720689598685

namespace A376342

/-- `record[A023443(n+2)/A376305(n+1)]` -/
def P18391061720689598685.Spec : Prop :=
  ∀ n, P18391061720689598685.a n = (A376342 (n + 1) : ℚ)

end A376342

/-! ## A376342.P10762102152695262008

`record[A008619(2*n)/A376305(n+1)]`
-/

namespace A376342.P10762102152695262008
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008619 (2 * n) : ℚ) / (A376305 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376342.P10762102152695262008

namespace A376342

/-- `record[A008619(2*n)/A376305(n+1)]` -/
def P10762102152695262008.Spec : Prop :=
  ∀ n, P10762102152695262008.a n = (A376342 (n + 1) : ℚ)

end A376342

/-! ## A376342.P17238703410115903984

`A316843(A299264(n))`
-/

namespace A376342.P17238703410115903984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316843 (A299264 n).toNat

end

end A376342.P17238703410115903984

namespace A376342

/-- `A316843(A299264(n))` -/
def P17238703410115903984.Spec : Prop :=
  ∀ n, P17238703410115903984.a n = A376342 (n + 1)

end A376342

/-!
# A376343: Positions of twos in the run-compressed (A037201) first differences (A001223) of the primes (A000040).

The programs for A376343, there is no canonical definition to state claims against.
-/

/-! ## A376343.P8815706332262952562

`eq[2, A037201(1+n)]+1`
-/

namespace A376343.P8815706332262952562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037201 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A376343.P8815706332262952562

/-! ## A376343.P5189100745084069002

`eq[1, A373947(n+1)]+2`
-/

namespace A376343.P5189100745084069002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373947 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A376343.P5189100745084069002

/-! ## A376343.P10343945973004364034

`eq[2, A037201(A028310(n))]`
-/

namespace A376343.P10343945973004364034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037201 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376343.P10343945973004364034

/-! ## A376343.P11259252990286486213

`A020725(eq[2, A037201(1+n)])`
-/

namespace A376343.P11259252990286486213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037201 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A376343.P11259252990286486213

/-! ## A376343.P16448666347551734967

`eq[2, A001223(A333214(n+1))]+1`
-/

namespace A376343.P16448666347551734967
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (A333214 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A376343.P16448666347551734967

/-! ## A376343.P6385243996113481787

`eq[2, A075526(∑[A333254(n+1)])]+1`
-/

namespace A376343.P6385243996113481787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333254 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 (∑ j ∈ Finset.range (n + 1), f3 j).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A376343.P6385243996113481787

/-! ## A376343.P11283175396309586180

`record[A000027(2*(n+1))/A037201(n+1)]`
-/

namespace A376343.P11283175396309586180
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (2 * (n + 1)) : ℚ) / (A037201 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376343.P11283175396309586180

/-!
# A376344: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 + x*log(1-x^2)) ).

The programs for A376344, there is no canonical definition to state claims against.
-/

/-! ## A376344.P8847068666014049728

`A300410(A004110(n))*A375832(n)`
-/

namespace A376344.P8847068666014049728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300410 (A004110 n).toNat * A375832 n

end

end A376344.P8847068666014049728

/-! ## A376344.P17352644954637896605

`A153094(A213058(n))*A376345(n)`
-/

namespace A376344.P17352644954637896605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153094 (A213058 n).toNat * A376345 n

end

end A376344.P17352644954637896605

/-! ## A376344.P7834854745803701842

`A368330(A006389(n))*A376345(n)`
-/

namespace A376344.P7834854745803701842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368330 (A006389 n).toNat * A376345 n

end

end A376344.P7834854745803701842

/-! ## A376344.P12235840023067469360

`A376345(n)*A389761(A002212(n))`
-/

namespace A376344.P12235840023067469360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376345 n * A389761 (A002212 n).toNat

end

end A376344.P12235840023067469360

/-!
# A376345: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 - x*(exp(x^2) - 1)) ).

The programs for A376345, there is no canonical definition to state claims against.
-/

/-! ## A376345.P12455900692334713720

`A300410(A004110(n))*A375833(n)`
-/

namespace A376345.P12455900692334713720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300410 (A004110 n).toNat * A375833 n

end

end A376345.P12455900692334713720

/-! ## A376345.P12869944584351016697

`A376344(n)/A228525(A122736(n))`
-/

namespace A376345.P12869944584351016697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376344 n : ℚ) / (A228525 (A122736 n).toNat : ℚ)

end

end A376345.P12869944584351016697

/-! ## A376345.P11384014068068000699

`A376344(n)/A210961(A335436(n))`
-/

namespace A376345.P11384014068068000699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376344 n : ℚ) / (A210961 (A335436 n).toNat : ℚ)

end

end A376345.P11384014068068000699

/-! ## A376345.P2838778121866916555

`gcd(A026741(A392993(n)), A376344(n))`
-/

namespace A376345.P2838778121866916555
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A026741 (A392993 n).toNat) (A376344 n)

end

end A376345.P2838778121866916555

/-!
# A376346: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 + x*log(1-x^3)) ).

The programs for A376346, there is no canonical definition to state claims against.
-/

/-! ## A376346.P16540310853048844025

`A066099(A236002(n))*A376347(n)`
-/

namespace A376346.P16540310853048844025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (A236002 n).toNat * A376347 n

end

end A376346.P16540310853048844025

/-! ## A376346.P13261134042075306952

`A236000(A057562(n+1))*A376347(n)`
-/

namespace A376346.P13261134042075306952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236000 (A057562 (n + 1)).toNat * A376347 n

end

end A376346.P13261134042075306952

/-! ## A376346.P6234249273758767377

`A325625(A240433(n+1))*A376347(n)`
-/

namespace A376346.P6234249273758767377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325625 (A240433 (n + 1)).toNat * A376347 n

end

end A376346.P6234249273758767377

/-! ## A376346.P2852228298173711671

`A335452(A006720(n))*A376347(n)`
-/

namespace A376346.P2852228298173711671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335452 (A006720 n).toNat * A376347 n

end

end A376346.P2852228298173711671

/-!
# A376347: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 - x*(exp(x^3) - 1)) ).

The programs for A376347, there is no canonical definition to state claims against.
-/

/-! ## A376347.P17181246657222492709

`A376346(n)/A288120(A137390(n+1))`
-/

namespace A376347.P17181246657222492709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376346 n : ℚ) / (A288120 (A137390 (n + 1)).toNat : ℚ)

end

end A376347.P17181246657222492709

/-! ## A376347.P8715348426974518120

`A376346(n)/A236000(A057562(n+1))`
-/

namespace A376347.P8715348426974518120
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376346 n : ℚ) / (A236000 (A057562 (n + 1)).toNat : ℚ)

end

end A376347.P8715348426974518120

/-! ## A376347.P6543138688641042392

`A376346(n)/A288120(A180334(n+1))`
-/

namespace A376347.P6543138688641042392
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376346 n : ℚ) / (A288120 (A180334 (n + 1)).toNat : ℚ)

end

end A376347.P6543138688641042392

/-! ## A376347.P5336980380531801148

`A376346(n)/A382890(A279684(n))`
-/

namespace A376347.P5336980380531801148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376346 n : ℚ) / (A382890 (A279684 n).toNat : ℚ)

end

end A376347.P5336980380531801148

/-! ## A376347.P11512484858349828585

`A376346(n)/A066099(A177464(n+2))`
-/

namespace A376347.P11512484858349828585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376346 n : ℚ) / (A066099 (A177464 (n + 2)).toNat : ℚ)

end

end A376347.P11512484858349828585

/-!
# A376348: a(n) is the number of multisets with n primes with which an n-gon with perimeter prime(n) can be formed.

The programs for A376348, there is no canonical definition to state claims against.
-/

/-! ## A376348.P3135130792617683022

`A057427(A323433(n))*A259254(n+3)`
-/

namespace A376348.P3135130792617683022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (A323433 n).toNat * A259254 (n + 3)

end

end A376348.P3135130792617683022

/-! ## A376348.P13829450898451743004

`A259254(n+3)%A210423(A088314(n))`
-/

namespace A376348.P13829450898451743004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A259254 (n + 3)) (A210423 (A088314 n).toNat)

end

end A376348.P13829450898451743004

/-! ## A376348.P7858337989424134380

`A259254(n+3)+A088126(A320701(n+1))`
-/

namespace A376348.P7858337989424134380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259254 (n + 3) + A088126 (A320701 (n + 1)).toNat

end

end A376348.P7858337989424134380

/-! ## A376348.P14122610345475469842

`A001221(A318751(n+1))*A259254(n+3)`
-/

namespace A376348.P14122610345475469842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A318751 (n + 1)).toNat * A259254 (n + 3)

end

end A376348.P14122610345475469842

/-! ## A376348.P7678480134730485855

`A266342(A029974(n+4))+A259254(n+3)`
-/

namespace A376348.P7678480134730485855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266342 (A029974 (n + 4)).toNat + A259254 (n + 3)

end

end A376348.P7678480134730485855

/-!
# A376349: Number of isomorphism classes k of groups G of order p*2^n when G contains a unique Sylow p subgroup and the maximal 2^m dividing p-1 is such that 2^m >= 2^n.

The programs for A376349, there is no canonical definition to state claims against.
-/

/-! ## A376349.P8005570311847891903

`∑[A065515(A120732(n))]`
-/

namespace A376349.P8005570311847891903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065515 (A120732 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376349.P8005570311847891903

/-! ## A376349.P7415723746574407073

`∑[A255938(A213100(n))]`
-/

namespace A376349.P7415723746574407073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255938 (A213100 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376349.P7415723746574407073

/-!
# A376350: E.g.f. satisfies A(x) = 1/(1 - x^2*A(x)^2)^(x*A(x)).

The programs for A376350, there is no canonical definition to state claims against.
-/

/-! ## A376350.P12004433894419371536

`A072911(A376319(n+1))*A376351(n)`
-/

namespace A376350.P12004433894419371536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072911 (A376319 (n + 1)).toNat * A376351 n

end

end A376350.P12004433894419371536

/-! ## A376350.P18177165844769829313

`A308186(A275756(n+1))*A376351(n)`
-/

namespace A376350.P18177165844769829313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308186 (A275756 (n + 1)).toNat * A376351 n

end

end A376350.P18177165844769829313

/-! ## A376350.P11456934462426680007

`A025480(A392934(n)+A375832(n))`
-/

namespace A376350.P11456934462426680007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A392934 n + A375832 n).toNat

end

end A376350.P11456934462426680007

/-!
# A376351: E.g.f. satisfies A(x) = exp( x*A(x)*(exp(x^2*A(x)^2) - 1) ).

The programs for A376351, there is no canonical definition to state claims against.
-/

/-! ## A376351.P2721749350260811329

`A376350(n)/A353248(A101268(n))`
-/

namespace A376351.P2721749350260811329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376350 n : ℚ) / (A353248 (A101268 n).toNat : ℚ)

end

end A376351.P2721749350260811329

/-! ## A376351.P14783656070223539970

`A376350(n)/A072911(A376319(n+1))`
-/

namespace A376351.P14783656070223539970
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376350 n : ℚ) / (A072911 (A376319 (n + 1)).toNat : ℚ)

end

end A376351.P14783656070223539970

/-! ## A376351.P10931284043351004073

`A376350(n)/A308186(A275756(n+1))`
-/

namespace A376351.P10931284043351004073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A376350 n : ℚ) / (A308186 (A275756 (n + 1)).toNat : ℚ)

end

end A376351.P10931284043351004073

/-!
# A376354: Numbers that end in 0 when written in base of triangular numbers (cf. A000462).

The programs for A376354, the canonical program `A376354.P17229352524354522338` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376354 has offset 1).

The definition of A376354 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376354.P17229352524354522338

`lt[2, a(col(n))²]` with `a(0)=2, a(1)=1`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A376354

/-- `lt[2, a(col(n))²]` -/
def P17229352524354522338.Spec : Prop :=
  ∀ n, (P17229352524354522338.a n : ℤ) = A376354 (n + 1)

theorem P17229352524354522338.correct : P17229352524354522338.Spec := by
  intro n
  simp only [A376354, Nat.add_sub_cancel]

end A376354

/-! ## A376354.P4143570557684820380

`eq[1, a(col(n))²]` with `a(0)=-1, a(1)=0`
-/

namespace A376354.P4143570557684820380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f2 =>
  f2 (SequenceMachineLib.triCol n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376354.P4143570557684820380

namespace A376354

/-- `eq[1, a(col(n))²]` -/
def P4143570557684820380.Spec : Prop :=
  ∀ n, (P4143570557684820380.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P16623192621119809720

`eq[1, abs(a(col(n)))]` with `a(0)=-1, a(1)=2`
-/

namespace A376354.P16623192621119809720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 2] fun n f2 =>
  |f2 (SequenceMachineLib.triCol n)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376354.P16623192621119809720

namespace A376354

/-- `eq[1, abs(a(col(n)))]` -/
def P16623192621119809720.Spec : Prop :=
  ∀ n, (P16623192621119809720.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P8125987751478375975

`eq[1, dr(a(col(n)))]` with `a(0)=-1, a(1)=0`
-/

namespace A376354.P8125987751478375975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f2 =>
  (SequenceMachineLib.digitalRoot (f2 (SequenceMachineLib.triCol n)) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376354.P8125987751478375975

namespace A376354

/-- `eq[1, dr(a(col(n)))]` -/
def P8125987751478375975.Spec : Prop :=
  ∀ n, (P8125987751478375975.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P9809106718420111310

`lt[1, 2*a(col(n))]` with `a(0)=1, a(1)=0`
-/

namespace A376354.P9809106718420111310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  2 * f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376354.P9809106718420111310

namespace A376354

/-- `lt[1, 2*a(col(n))]` -/
def P9809106718420111310.Spec : Prop :=
  ∀ n, (P9809106718420111310.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P9685288261904391589

`lt[10, a(col(n))+1]` with `a(0)=10, a(1)=1`
-/

namespace A376354.P9685288261904391589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℕ := SequenceMachineLib.rec [10, 1] fun n f2 =>
  f2 (SequenceMachineLib.triCol n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376354.P9685288261904391589

namespace A376354

/-- `lt[10, a(col(n))+1]` -/
def P9685288261904391589.Spec : Prop :=
  ∀ n, (P9685288261904391589.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P14175395715991777537

`eq[0, a(col(n))%2]` with `a(0)=10, a(1)=1`
-/

namespace A376354.P14175395715991777537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [10, 1] fun n f2 =>
  f2 (SequenceMachineLib.triCol n) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376354.P14175395715991777537

namespace A376354

/-- `eq[0, a(col(n))%2]` -/
def P14175395715991777537.Spec : Prop :=
  ∀ n, (P14175395715991777537.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P16814080128935369191

`lt[0, dr(a(col(n)))]` with `a(0)=-2, a(1)=0, a(2)=0`
-/

namespace A376354.P16814080128935369191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2, 0, 0] fun n f2 =>
  (SequenceMachineLib.digitalRoot (f2 (SequenceMachineLib.triCol n)) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376354.P16814080128935369191

namespace A376354

/-- `lt[0, dr(a(col(n)))]` -/
def P16814080128935369191.Spec : Prop :=
  ∀ n, (P16814080128935369191.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P7676999858997501592

`lt[12, gcd(16, a(col(n)))]` with `a(0)=0, a(1)=4, a(2)=1`
-/

namespace A376354.P7676999858997501592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 4, 1] fun n f2 =>
  Nat.gcd 16 (f2 (SequenceMachineLib.triCol n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376354.P7676999858997501592

namespace A376354

/-- `lt[12, gcd(16, a(col(n)))]` -/
def P7676999858997501592.Spec : Prop :=
  ∀ n, (P7676999858997501592.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P6265748760604203240

`eq[0, col(n)*a(col(n))]` with `a(0)=13, a(1)=1`
-/

namespace A376354.P6265748760604203240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [13, 1] fun n f2 =>
  SequenceMachineLib.triCol n * f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376354.P6265748760604203240

namespace A376354

/-- `eq[0, col(n)*a(col(n))]` -/
def P6265748760604203240.Spec : Prop :=
  ∀ n, (P6265748760604203240.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P15061455684885879462

`eq[2, A001227(a(col(n))+1)]` with `a(0)=6, a(1)=1`
-/

namespace A376354.P15061455684885879462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [6, 1] fun n f2 =>
  A001227 (f2 (SequenceMachineLib.triCol n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376354.P15061455684885879462

namespace A376354

/-- `eq[2, A001227(a(col(n))+1)]` -/
def P15061455684885879462.Spec : Prop :=
  ∀ n, (P15061455684885879462.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P18229745816785603977

`lt[2, or(2, a(A002260(n+1)-1))]` with `a(0)=1, a(1)=2, a(2)=-2`
-/

namespace A376354.P18229745816785603977
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, -2] fun n f2 =>
  Int.lor 2 (f2 (A002260 (n + 1) - 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376354.P18229745816785603977

namespace A376354

/-- `lt[2, or(2, a(A002260(n+1)-1))]` -/
def P18229745816785603977.Spec : Prop :=
  ∀ n, (P18229745816785603977.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P4326219544626485418

`∑[runs[n-A057945(n)]]`
-/

namespace A376354.P4326219544626485418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A057945 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376354.P4326219544626485418

namespace A376354

/-- `∑[runs[n-A057945(n)]]` -/
def P4326219544626485418.Spec : Prop :=
  ∀ n, (P4326219544626485418.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P17123618145656120539

`eq[3, and(3, a(A002262(n)))]` with `a(0)=-1, a(1)=-3`
-/

namespace A376354.P17123618145656120539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, -3] fun n f2 =>
  Int.land 3 (f2 (A002262 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376354.P17123618145656120539

namespace A376354

/-- `eq[3, and(3, a(A002262(n)))]` -/
def P17123618145656120539.Spec : Prop :=
  ∀ n, (P17123618145656120539.a n : ℤ) = A376354 (n + 1)

end A376354

/-! ## A376354.P12980567162790389447

`lt[2, A256910(n)]`
-/

namespace A376354.P12980567162790389447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256910 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376354.P12980567162790389447

namespace A376354

/-- `lt[2, A256910(n)]` -/
def P12980567162790389447.Spec : Prop :=
  ∀ n, (P12980567162790389447.a n : ℤ) = A376354 (n + 1)

end A376354

/-!
# A376355: Numbers that end in 1 when written in base of triangular numbers (cf. A000462).

The programs for A376355, the canonical program `A376355.P18036185456840318862` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376355 has offset 1).

The definition of A376355 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376355.P18036185456840318862

`eq[1, a(col(n))²]` with `a(0)=0, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A376355

/-- `eq[1, a(col(n))²]` -/
def P18036185456840318862.Spec : Prop :=
  ∀ n, (P18036185456840318862.a n : ℤ) = A376355 (n + 1)

theorem P18036185456840318862.correct : P18036185456840318862.Spec := by
  intro n
  simp only [A376355, Nat.add_sub_cancel]

end A376355

/-! ## A376355.P15320561614357006340

`eq[1, sqrt(a(col(n)))]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A376355.P15320561614357006340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0, 1, 0] fun n f2 =>
  Real.sqrt (f2 (SequenceMachineLib.triCol n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A376355.P15320561614357006340

namespace A376355

/-- `eq[1, sqrt(a(col(n)))]` -/
def P15320561614357006340.Spec : Prop :=
  ∀ n, (P15320561614357006340.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P12360085056952693887

`eq[1, floor(a(col(n)))]` with `a(0)=0, a(1)=1, a(2)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A376355.P12360085056952693887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f2 =>
  f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376355.P12360085056952693887

namespace A376355

/-- `eq[1, floor(a(col(n)))]` -/
def P12360085056952693887.Spec : Prop :=
  ∀ n, (P12360085056952693887.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P16287327344966874009

`eq[0, round(a(col(n)))]` with `a(0)=1, a(1)=0, a(2)=5`

`round` is left out, it is the identity on integers.
-/

namespace A376355.P16287327344966874009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 5] fun n f2 =>
  f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376355.P16287327344966874009

namespace A376355

/-- `eq[0, round(a(col(n)))]` -/
def P16287327344966874009.Spec : Prop :=
  ∀ n, (P16287327344966874009.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P8611932036557344313

`eq[0, abs(a(col(n)))]` with `a(0)=1, a(1)=0, a(2)=-5`
-/

namespace A376355.P8611932036557344313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, -5] fun n f2 =>
  |f2 (SequenceMachineLib.triCol n)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376355.P8611932036557344313

namespace A376355

/-- `eq[0, abs(a(col(n)))]` -/
def P8611932036557344313.Spec : Prop :=
  ∀ n, (P8611932036557344313.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P1159450206248636771

`eq[0, -a(col(n))]` with `a(0)=-4, a(1)=0, a(2)=2`
-/

namespace A376355.P1159450206248636771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-4, 0, 2] fun n f2 =>
  -f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376355.P1159450206248636771

namespace A376355

/-- `eq[0, -a(col(n))]` -/
def P1159450206248636771.Spec : Prop :=
  ∀ n, (P1159450206248636771.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P12972185335151652405

`eq[0, 2*a(col(n))]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A376355.P12972185335151652405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 2] fun n f2 =>
  2 * f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376355.P12972185335151652405

namespace A376355

/-- `eq[0, 2*a(col(n))]` -/
def P12972185335151652405.Spec : Prop :=
  ∀ n, (P12972185335151652405.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P6623223404584247642

`lt[n*a(col(n)), n]` with `a(0)=1, a(1)=0, a(2)=5`
-/

namespace A376355.P6623223404584247642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 5] fun n f1 =>
  n * f1 (SequenceMachineLib.triCol n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376355.P6623223404584247642

namespace A376355

/-- `lt[n*a(col(n)), n]` -/
def P6623223404584247642.Spec : Prop :=
  ∀ n, (P6623223404584247642.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P14925490766235504023

`lt[a(col(n))+1, 1]` with `a(0)=1, a(1)=-5, a(2)=1`
-/

namespace A376355.P14925490766235504023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -5, 1] fun n f1 =>
  f1 (SequenceMachineLib.triCol n) + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A376355.P14925490766235504023

namespace A376355

/-- `lt[a(col(n))+1, 1]` -/
def P14925490766235504023.Spec : Prop :=
  ∀ n, (P14925490766235504023.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P2712356482108543732

`eq[1, a(col(n))%2]` with `a(0)=-2, a(1)=1, a(2)=-3`
-/

namespace A376355.P2712356482108543732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2, 1, -3] fun n f2 =>
  Int.tmod (f2 (SequenceMachineLib.triCol n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376355.P2712356482108543732

namespace A376355

/-- `eq[1, a(col(n))%2]` -/
def P2712356482108543732.Spec : Prop :=
  ∀ n, (P2712356482108543732.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P2945372078281441161

`eq[1, 2-a(col(n))]` with `a(0)=4, a(1)=1, a(2)=-1, a(3)=-1`
-/

namespace A376355.P2945372078281441161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, 1, -1, -1] fun n f2 =>
  2 - f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376355.P2945372078281441161

namespace A376355

/-- `eq[1, 2-a(col(n))]` -/
def P2945372078281441161.Spec : Prop :=
  ∀ n, (P2945372078281441161.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P7755162109576139838

`eq[2, a(A002262(n))!]` with `a(0)=1, a(1)=2, a(2)=1`
-/

namespace A376355.P7755162109576139838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 1] fun n f2 =>
  Nat.factorial (f2 (A002262 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376355.P7755162109576139838

namespace A376355

/-- `eq[2, a(A002262(n))!]` -/
def P7755162109576139838.Spec : Prop :=
  ∀ n, (P7755162109576139838.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P2578581140263082962

`eq[1, A256910(n)]`
-/

namespace A376355.P2578581140263082962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256910 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376355.P2578581140263082962

namespace A376355

/-- `eq[1, A256910(n)]` -/
def P2578581140263082962.Spec : Prop :=
  ∀ n, (P2578581140263082962.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P7019204468890356251

`lt[A256910(n+1), 2]+1`
-/

namespace A376355.P7019204468890356251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256910 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A376355.P7019204468890356251

namespace A376355

/-- `lt[A256910(n+1), 2]+1` -/
def P7019204468890356251.Spec : Prop :=
  ∀ n, (P7019204468890356251.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P12299810823843517808

`lt[A163355(A256910(n)+2), 3]`
-/

namespace A376355.P12299810823843517808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163355 (A256910 n + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A376355.P12299810823843517808

namespace A376355

/-- `lt[A163355(A256910(n)+2), 3]` -/
def P12299810823843517808.Spec : Prop :=
  ∀ n, (P12299810823843517808.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P76163322021744281

`lt[A023443(n)*A256910(n), n]`
-/

namespace A376355.P76163322021744281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 n * A256910 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A376355.P76163322021744281

namespace A376355

/-- `lt[A023443(n)*A256910(n), n]` -/
def P76163322021744281.Spec : Prop :=
  ∀ n, (P76163322021744281.a n : ℤ) = A376355 (n + 1)

end A376355

/-! ## A376355.P2813009901478992471

`record[A000027(n+1)-A256910(n)]`
-/

namespace A376355.P2813009901478992471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1) - A256910 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376355.P2813009901478992471

namespace A376355

/-- `record[A000027(n+1)-A256910(n)]` -/
def P2813009901478992471.Spec : Prop :=
  ∀ n, P2813009901478992471.a n = A376355 (n + 1)

end A376355

/-!
# A376356: Positions of numbers in A000462 that end in 2.

The programs for A376356, the canonical program `A376356.P10473655275390381755` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376356 has offset 1).

The definition of A376356 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376356.P10556278358168891503

`eq[1, sqrt(a(col(n)))]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A376356.P10556278358168891503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℝ := SequenceMachineLib.rec [0, 0, 1] fun n f2 =>
  Real.sqrt (f2 (SequenceMachineLib.triCol n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) = f2 j) n

end

end A376356.P10556278358168891503

namespace A376356

/-- `eq[1, sqrt(a(col(n)))]` -/
def P10556278358168891503.Spec : Prop :=
  ∀ n, (P10556278358168891503.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P10473655275390381755

`eq[2, abs(a(col(n)))]` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A376356

/-- `eq[2, abs(a(col(n)))]` -/
def P10473655275390381755.Spec : Prop :=
  ∀ n, (P10473655275390381755.a n : ℤ) = A376356 (n + 1)

theorem P10473655275390381755.correct : P10473655275390381755.Spec := by
  intro n
  simp only [A376356, Nat.add_sub_cancel]

end A376356

/-! ## A376356.P15241869648968952262

`eq[1, a(col(n))²]` with `a(0)=2, a(1)=2, a(2)=1`
-/

namespace A376356.P15241869648968952262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 1] fun n f2 =>
  f2 (SequenceMachineLib.triCol n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376356.P15241869648968952262

namespace A376356

/-- `eq[1, a(col(n))²]` -/
def P15241869648968952262.Spec : Prop :=
  ∀ n, (P15241869648968952262.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P1874398714626715244

`eq[0, -a(col(n))]` with `a(0)=13, a(1)=1, a(2)=0`
-/

namespace A376356.P1874398714626715244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [13, 1, 0] fun n f2 =>
  -f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376356.P1874398714626715244

namespace A376356

/-- `eq[0, -a(col(n))]` -/
def P1874398714626715244.Spec : Prop :=
  ∀ n, (P1874398714626715244.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P2282248058511511005

`eq[2, dr(a(col(n)))]` with `a(0)=0, a(1)=0, a(2)=2`
-/

namespace A376356.P2282248058511511005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 2] fun n f2 =>
  SequenceMachineLib.digitalRoot (f2 (SequenceMachineLib.triCol n) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376356.P2282248058511511005

namespace A376356

/-- `eq[2, dr(a(col(n)))]` -/
def P2282248058511511005.Spec : Prop :=
  ∀ n, (P2282248058511511005.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P5393408393741718926

`eq[0, floor(a(col(n)))]` with `a(0)=7, a(1)=1, a(2)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A376356.P5393408393741718926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [7, 1, 0] fun n f2 =>
  f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376356.P5393408393741718926

namespace A376356

/-- `eq[0, floor(a(col(n)))]` -/
def P5393408393741718926.Spec : Prop :=
  ∀ n, (P5393408393741718926.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P14366750891519005426

`eq[0, 2*a(col(n))]` with `a(0)=4, a(1)=4, a(2)=0`
-/

namespace A376356.P14366750891519005426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [4, 4, 0] fun n f2 =>
  2 * f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376356.P14366750891519005426

namespace A376356

/-- `eq[0, 2*a(col(n))]` -/
def P14366750891519005426.Spec : Prop :=
  ∀ n, (P14366750891519005426.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P17261983041762545721

`lt[0, n*a(col(n))]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A376356.P17261983041762545721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n f2 =>
  n * f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376356.P17261983041762545721

namespace A376356

/-- `lt[0, n*a(col(n))]` -/
def P17261983041762545721.Spec : Prop :=
  ∀ n, (P17261983041762545721.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P1968337316534871077

`lt[26, floor(a(col(n)))]` with `a(0)=6, a(1)=5, a(2)=30, a(3)=25`

`floor` is left out, it is the identity on integers.
-/

namespace A376356.P1968337316534871077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  26

def f2 : ℕ → ℕ := SequenceMachineLib.rec [6, 5, 30, 25] fun n f2 =>
  f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376356.P1968337316534871077

namespace A376356

/-- `lt[26, floor(a(col(n)))]` -/
def P1968337316534871077.Spec : Prop :=
  ∀ n, (P1968337316534871077.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P10966193263709782876

`eq[0, C(2, n)-a(col(n))]` with `a(0)=1`
-/

namespace A376356.P10966193263709782876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  (Nat.choose 2 n : ℤ) - f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376356.P10966193263709782876

namespace A376356

/-- `eq[0, C(2, n)-a(col(n))]` -/
def P10966193263709782876.Spec : Prop :=
  ∀ n, (P10966193263709782876.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P11970078562073632513

`eq[1, 2-a(col(n))]` with `a(0)=-2, a(1)=0, a(2)=1`
-/

namespace A376356.P11970078562073632513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-2, 0, 1] fun n f2 =>
  2 - f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376356.P11970078562073632513

namespace A376356

/-- `eq[1, 2-a(col(n))]` -/
def P11970078562073632513.Spec : Prop :=
  ∀ n, (P11970078562073632513.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P531486947217438197

`eq[0, a(col(n))%3]` with `a(0)=-1, a(1)=1, a(2)=0`
-/

namespace A376356.P531486947217438197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 1, 0] fun n f2 =>
  Int.tmod (f2 (SequenceMachineLib.triCol n)) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376356.P531486947217438197

namespace A376356

/-- `eq[0, a(col(n))%3]` -/
def P531486947217438197.Spec : Prop :=
  ∀ n, (P531486947217438197.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P18211889834059810891

`lt[11/a(col(n)), 1]` with `a(0)=3, a(1)=1, a(2)=-12`
-/

namespace A376356.P18211889834059810891
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [3, 1, -12] fun n f1 =>
  11 / f1 (SequenceMachineLib.triCol n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A376356.P18211889834059810891

namespace A376356

/-- `lt[11/a(col(n)), 1]` -/
def P18211889834059810891.Spec : Prop :=
  ∀ n, (P18211889834059810891.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P3653915016534933165

`lt[7, 2+a(col(n))]` with `a(0)=-5, a(1)=-6, a(2)=11`
-/

namespace A376356.P3653915016534933165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-5, -6, 11] fun n f2 =>
  2 + f2 (SequenceMachineLib.triCol n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376356.P3653915016534933165

namespace A376356

/-- `lt[7, 2+a(col(n))]` -/
def P3653915016534933165.Spec : Prop :=
  ∀ n, (P3653915016534933165.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P15472553259588583438

`lt[-1, a(col(n))-1]` with `a(0)=-12, a(1)=-6, a(2)=15`
-/

namespace A376356.P15472553259588583438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-12, -6, 15] fun n f2 =>
  f2 (SequenceMachineLib.triCol n) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376356.P15472553259588583438

namespace A376356

/-- `lt[-1, a(col(n))-1]` -/
def P15472553259588583438.Spec : Prop :=
  ∀ n, (P15472553259588583438.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P11169668892201949100

`eq[0, lcm(2, a(col(n)))/2]` with `a(0)=2, a(1)=1, a(2)=0, a(3)=2`
-/

namespace A376356.P11169668892201949100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℚ := SequenceMachineLib.rec [2, 1, 0, 2] fun n f2 =>
  (Int.lcm 2 (SequenceMachineLib.roundAway (f2 (SequenceMachineLib.triCol n))) : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A376356.P11169668892201949100

namespace A376356

/-- `eq[0, lcm(2, a(col(n)))/2]` -/
def P11169668892201949100.Spec : Prop :=
  ∀ n, (P11169668892201949100.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P16702360701782173205

`eq[1, 2-a(A002262(n))]` with `a(0)=2, a(1)=4, a(2)=1`
-/

namespace A376356.P16702360701782173205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 1] fun n f2 =>
  2 - f2 (A002262 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376356.P16702360701782173205

namespace A376356

/-- `eq[1, 2-a(A002262(n))]` -/
def P16702360701782173205.Spec : Prop :=
  ∀ n, (P16702360701782173205.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P2045058596781896834

`eq[A054977(n), A242284(n+2)]+2`
-/

namespace A376356.P2045058596781896834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242284 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A376356.P2045058596781896834

namespace A376356

/-- `eq[A054977(n), A242284(n+2)]+2` -/
def P2045058596781896834.Spec : Prop :=
  ∀ n, (P2045058596781896834.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P8337162236099478301

`eq[2, A256910(n)]`
-/

namespace A376356.P8337162236099478301
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256910 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376356.P8337162236099478301

namespace A376356

/-- `eq[2, A256910(n)]` -/
def P8337162236099478301.Spec : Prop :=
  ∀ n, (P8337162236099478301.a n : ℤ) = A376356 (n + 1)

end A376356

/-! ## A376356.P12287493131502694611

`lt[A256911(n), A057945(n)]`
-/

namespace A376356.P12287493131502694611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256911 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057945 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376356.P12287493131502694611

namespace A376356

/-- `lt[A256911(n), A057945(n)]` -/
def P12287493131502694611.Spec : Prop :=
  ∀ n, (P12287493131502694611.a n : ℤ) = A376356 (n + 1)

end A376356

/-!
# A376357: Positions of numbers in A007961 that end in 0.

The programs for A376357, the canonical program `A376357.P3907646275008136479` is in `Seq.B000.C051`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376357 has offset 1).

The definition of A376357 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376357.P3907646275008136479

`lt[1, a(n-floor(sqrt(n))²)*(n-1)]` with `a(0)=1, a(1)=-1, a(2)=-3, a(3)=-3`

The canonical program, it is in `Seq.B000.C051`.
-/

namespace A376357

/-- `lt[1, a(n-floor(sqrt(n))²)*(n-1)]` -/
def P3907646275008136479.Spec : Prop :=
  ∀ n, (P3907646275008136479.a n : ℤ) = A376357 (n + 1)

theorem P3907646275008136479.correct : P3907646275008136479.Spec := by
  intro n
  simp only [A376357, Nat.add_sub_cancel]

end A376357

/-! ## A376357.P18349531017101264929

`∑[runs[A260740(n)]]`
-/

namespace A376357.P18349531017101264929
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260740 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376357.P18349531017101264929

namespace A376357

/-- `∑[runs[A260740(n)]]` -/
def P18349531017101264929.Spec : Prop :=
  ∀ n, (P18349531017101264929.a n : ℤ) = A376357 (n + 1)

end A376357

/-! ## A376357.P14563241004503550050

`eq[1, a(A053186(n))²]` with `a(0)=-1, a(1)=0`
-/

namespace A376357.P14563241004503550050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f2 =>
  f2 (A053186 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376357.P14563241004503550050

namespace A376357

/-- `eq[1, a(A053186(n))²]` -/
def P14563241004503550050.Spec : Prop :=
  ∀ n, (P14563241004503550050.a n : ℤ) = A376357 (n + 1)

end A376357

/-! ## A376357.P4952928782068230235

`lt[4, (n-1)*a(n-A000196(n)²)]` with `a(0)=2`
-/

namespace A376357.P4952928782068230235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  ((n : ℤ) - 1) * f2 ((n : ℤ) - A000196 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376357.P4952928782068230235

namespace A376357

/-- `lt[4, (n-1)*a(n-A000196(n)²)]` -/
def P4952928782068230235.Spec : Prop :=
  ∀ n, (P4952928782068230235.a n : ℤ) = A376357 (n + 1)

end A376357

/-! ## A376357.P629316437612129767

`∑[runs[a((n+1)%2)+n-A053610(n)]]` with `a(0)=0`
-/

namespace A376357.P629316437612129767
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 ((n + 1) % 2) + ((n : ℤ) - A053610 n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376357.P629316437612129767

namespace A376357

/-- `∑[runs[a((n+1)%2)+n-A053610(n)]]` -/
def P629316437612129767.Spec : Prop :=
  ∀ n, (P629316437612129767.a n : ℤ) = A376357 (n + 1)

end A376357

/-! ## A376357.P7390455271657053310

`eq[1, A062108(a(A053186(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A376357.P7390455271657053310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A062108 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376357.P7390455271657053310

namespace A376357

/-- `eq[1, A062108(a(A053186(n)))]` -/
def P7390455271657053310.Spec : Prop :=
  ∀ n, (P7390455271657053310.a n : ℤ) = A376357 (n + 1)

end A376357

/-! ## A376357.P12009008344126072846

`eq[1, A110654(a(A053186(n)))]` with `a(0)=2, a(1)=0`
-/

namespace A376357.P12009008344126072846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  A110654 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376357.P12009008344126072846

namespace A376357

/-- `eq[1, A110654(a(A053186(n)))]` -/
def P12009008344126072846.Spec : Prop :=
  ∀ n, (P12009008344126072846.a n : ℤ) = A376357 (n + 1)

end A376357

/-! ## A376357.P1843325334910008413

`lt[2, a(A071797(n+1)-1)²]` with `a(0)=-7, a(1)=0, a(2)=-1`
-/

namespace A376357.P1843325334910008413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-7, 0, -1] fun n f2 =>
  f2 (A071797 (n + 1) - 1).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376357.P1843325334910008413

namespace A376357

/-- `lt[2, a(A071797(n+1)-1)²]` -/
def P1843325334910008413.Spec : Prop :=
  ∀ n, (P1843325334910008413.a n : ℤ) = A376357 (n + 1)

end A376357

/-!
# A376358: Positions of numbers in A007961 that end in 1.

The programs for A376358, the canonical program `A376358.P14573369327161220260` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376358 has offset 1).

The definition of A376358 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2490 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376358.P13283150534891334417

`∩[A257046(n+1), A380175(n+1)]`
-/

namespace A376358.P13283150534891334417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257046 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380175 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376358.P13283150534891334417

namespace A376358

/-- `∩[A257046(n+1), A380175(n+1)]` -/
def P13283150534891334417.Spec : Prop :=
  ∀ n, (P13283150534891334417.a n : ℤ) = A376358 (n + 1)

end A376358

/-! ## A376358.P3413442863771625487

`eq[0, floor(a(A053186(n)))]` with `a(0)=1, a(1)=0, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A376358.P3413442863771625487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  f2 (A053186 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376358.P3413442863771625487

namespace A376358

/-- `eq[0, floor(a(A053186(n)))]` -/
def P3413442863771625487.Spec : Prop :=
  ∀ n, (P3413442863771625487.a n : ℤ) = A376358 (n + 1)

end A376358

/-! ## A376358.P10130623576465319966

`eq[0, a(n%A048760(n))²]` with `a(0)=1, a(1)=0`
-/

namespace A376358.P10130623576465319966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f2 =>
  f2 (Int.tmod (n : ℤ) (A048760 n)).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376358.P10130623576465319966

namespace A376358

/-- `eq[0, a(n%A048760(n))²]` -/
def P10130623576465319966.Spec : Prop :=
  ∀ n, (P10130623576465319966.a n : ℤ) = A376358 (n + 1)

end A376358

/-! ## A376358.P1072112602388722102

`lt[4, (n-1)*a(n-A000196(n)²)]` with `a(0)=-1, a(1)=6, a(2)=-1`
-/

namespace A376358.P1072112602388722102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-1, 6, -1] fun n f2 =>
  ((n : ℤ) - 1) * f2 ((n : ℤ) - A000196 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376358.P1072112602388722102

namespace A376358

/-- `lt[4, (n-1)*a(n-A000196(n)²)]` -/
def P1072112602388722102.Spec : Prop :=
  ∀ n, (P1072112602388722102.a n : ℤ) = A376358 (n + 1)

end A376358

/-! ## A376358.P14573369327161220260

`eq[1, A062108(a(A053186(n)))]` with `a(0)=0, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A376358

/-- `eq[1, A062108(a(A053186(n)))]` -/
def P14573369327161220260.Spec : Prop :=
  ∀ n, (P14573369327161220260.a n : ℤ) = A376358 (n + 1)

theorem P14573369327161220260.correct : P14573369327161220260.Spec := by
  intro n
  simp only [A376358, Nat.add_sub_cancel]

end A376358

/-! ## A376358.P5790268424377929786

`eq[1, A110654(a(A053186(n)))]` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A376358.P5790268424377929786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n f2 =>
  A110654 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376358.P5790268424377929786

namespace A376358

/-- `eq[1, A110654(a(A053186(n)))]` -/
def P5790268424377929786.Spec : Prop :=
  ∀ n, (P5790268424377929786.a n : ℤ) = A376358 (n + 1)

end A376358

/-! ## A376358.P17183801054944066160

`eq[2, A008619(a(A053186(n)))]` with `a(0)=0, a(1)=2, a(2)=0`
-/

namespace A376358.P17183801054944066160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 0] fun n f2 =>
  A008619 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376358.P17183801054944066160

namespace A376358

/-- `eq[2, A008619(a(A053186(n)))]` -/
def P17183801054944066160.Spec : Prop :=
  ∀ n, (P17183801054944066160.a n : ℤ) = A376358 (n + 1)

end A376358

/-! ## A376358.P2619747811319010729

`eq[1, A256750(a(A053186(n)))]` with `a(0)=2, a(1)=1, a(2)=0`
-/

namespace A376358.P2619747811319010729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 0] fun n f2 =>
  A256750 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376358.P2619747811319010729

namespace A376358

/-- `eq[1, A256750(a(A053186(n)))]` -/
def P2619747811319010729.Spec : Prop :=
  ∀ n, (P2619747811319010729.a n : ℤ) = A376358 (n + 1)

end A376358

/-! ## A376358.P5801034276086257352

`eq[1, A225407(a(A053186(n)))]` with `a(0)=2, a(1)=1, a(2)=2`
-/

namespace A376358.P5801034276086257352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2] fun n f2 =>
  A225407 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376358.P5801034276086257352

namespace A376358

/-- `eq[1, A225407(a(A053186(n)))]` -/
def P5801034276086257352.Spec : Prop :=
  ∀ n, (P5801034276086257352.a n : ℤ) = A376358 (n + 1)

end A376358

/-!
# A376359: Positions of numbers in A007961 that end in 2.

The programs for A376359, the canonical program `A376359.P14643456842463236531` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376359 has offset 1).

The definition of A376359 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2314 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376359.P13112919923379884848

`eq[1, A111755(1+n)]+1`
-/

namespace A376359.P13112919923379884848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111755 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A376359.P13112919923379884848

namespace A376359

/-- `eq[1, A111755(1+n)]+1` -/
def P13112919923379884848.Spec : Prop :=
  ∀ n, (P13112919923379884848.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P12960604627164938571

`lt[1, floor(a(A053186(n)))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A376359.P12960604627164938571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 1] fun n f2 =>
  f2 (A053186 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A376359.P12960604627164938571

namespace A376359

/-- `lt[1, floor(a(A053186(n)))]` -/
def P12960604627164938571.Spec : Prop :=
  ∀ n, (P12960604627164938571.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P2735102233581579628

`eq[8, ceil(a(n%A048760(n)))]` with `a(0)=5, a(1)=7, a(2)=8, a(3)=4`

`ceil` is left out, it is the identity on integers.
-/

namespace A376359.P2735102233581579628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5, 7, 8, 4] fun n f2 =>
  f2 (Int.tmod (n : ℤ) (A048760 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A376359.P2735102233581579628

namespace A376359

/-- `eq[8, ceil(a(n%A048760(n)))]` -/
def P2735102233581579628.Spec : Prop :=
  ∀ n, (P2735102233581579628.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P16219586957777078381

`eq[0, (n+1)*a(n-A000196(n)²)]` with `a(0)=2, a(1)=-1, a(2)=0, a(3)=1, a(4)=2, a(5)=-1`
-/

namespace A376359.P16219586957777078381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, -1, 0, 1, 2, -1] fun n f2 =>
  (n + 1 : ℤ) * f2 ((n : ℤ) - A000196 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P16219586957777078381

namespace A376359

/-- `eq[0, (n+1)*a(n-A000196(n)²)]` -/
def P16219586957777078381.Spec : Prop :=
  ∀ n, (P16219586957777078381.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P10922306251369398272

`eq[1, A111755(A028310(n))]`
-/

namespace A376359.P10922306251369398272
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111755 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P10922306251369398272

namespace A376359

/-- `eq[1, A111755(A028310(n))]` -/
def P10922306251369398272.Spec : Prop :=
  ∀ n, (P10922306251369398272.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P15230965159866742306

`eq[1, A111755(n+A000007(n))]`
-/

namespace A376359.P15230965159866742306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111755 ((n : ℤ) + A000007 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P15230965159866742306

namespace A376359

/-- `eq[1, A111755(n+A000007(n))]` -/
def P15230965159866742306.Spec : Prop :=
  ∀ n, (P15230965159866742306.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P18353655411134205097

`eq[1, A256750(a(A053186(n)))]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0`
-/

namespace A376359.P18353655411134205097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 0] fun n f2 =>
  A256750 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P18353655411134205097

namespace A376359

/-- `eq[1, A256750(a(A053186(n)))]` -/
def P18353655411134205097.Spec : Prop :=
  ∀ n, (P18353655411134205097.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P9162360779867575340

`eq[1, A225407(a(A053186(n)))]` with `a(0)=2, a(1)=2, a(2)=1, a(3)=2`
-/

namespace A376359.P9162360779867575340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 1, 2] fun n f2 =>
  A225407 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P9162360779867575340

namespace A376359

/-- `eq[1, A225407(a(A053186(n)))]` -/
def P9162360779867575340.Spec : Prop :=
  ∀ n, (P9162360779867575340.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P14643456842463236531

`eq[1, A062108(a(A053186(n)))]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=25`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A376359

/-- `eq[1, A062108(a(A053186(n)))]` -/
def P14643456842463236531.Spec : Prop :=
  ∀ n, (P14643456842463236531.a n : ℤ) = A376359 (n + 1)

theorem P14643456842463236531.correct : P14643456842463236531.Spec := by
  intro n
  simp only [A376359, Nat.add_sub_cancel]

end A376359

/-! ## A376359.P1054348359313900769

`eq[1, A110654(a(A053186(n)))]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=25`
-/

namespace A376359.P1054348359313900769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 25] fun n f2 =>
  A110654 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P1054348359313900769

namespace A376359

/-- `eq[1, A110654(a(A053186(n)))]` -/
def P1054348359313900769.Spec : Prop :=
  ∀ n, (P1054348359313900769.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P6384515988683328393

`eq[2, A008619(a(A053186(n)))]` with `a(0)=0, a(1)=0, a(2)=2, a(3)=29`
-/

namespace A376359.P6384515988683328393
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 29] fun n f2 =>
  A008619 (f2 (A053186 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P6384515988683328393

namespace A376359

/-- `eq[2, A008619(a(A053186(n)))]` -/
def P6384515988683328393.Spec : Prop :=
  ∀ n, (P6384515988683328393.a n : ℤ) = A376359 (n + 1)

end A376359

/-! ## A376359.P18148227692525146358

`eq[2, A256914(n)]`
-/

namespace A376359.P18148227692525146358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256914 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376359.P18148227692525146358

namespace A376359

/-- `eq[2, A256914(n)]` -/
def P18148227692525146358.Spec : Prop :=
  ∀ n, (P18148227692525146358.a n : ℤ) = A376359 (n + 1)

end A376359

/-!
# A376360: Positions of numbers in A007961 that end in 3.

The programs for A376360, the canonical program `A376360.P17607441378898775448` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376360 has offset 1).

The definition of A376360 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1911 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376360.P4114013522895443700

`eq[2, A111755(n+1)]+1`
-/

namespace A376360.P4114013522895443700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111755 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A376360.P4114013522895443700

namespace A376360

/-- `eq[2, A111755(n+1)]+1` -/
def P4114013522895443700.Spec : Prop :=
  ∀ n, (P4114013522895443700.a n : ℤ) = A376360 (n + 1)

end A376360

/-! ## A376360.P17607441378898775448

`lt[1, floor(a(A053186(n)))]` with `a(0)=-1, a(1)=1, a(2)=1, a(3)=7`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A376360

/-- `lt[1, floor(a(A053186(n)))]` -/
def P17607441378898775448.Spec : Prop :=
  ∀ n, (P17607441378898775448.a n : ℤ) = A376360 (n + 1)

theorem P17607441378898775448.correct : P17607441378898775448.Spec := by
  intro n
  simp only [A376360, Nat.add_sub_cancel]

end A376360

/-! ## A376360.P6948632527761613142

`eq[2, A111755(A028310(n))]`
-/

namespace A376360.P6948632527761613142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111755 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376360.P6948632527761613142

namespace A376360

/-- `eq[2, A111755(A028310(n))]` -/
def P6948632527761613142.Spec : Prop :=
  ∀ n, (P6948632527761613142.a n : ℤ) = A376360 (n + 1)

end A376360

/-! ## A376360.P9974246253769496208

`eq[0, a(A053186(n))%A048760(n)]` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A376360.P9974246253769496208
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n f2 =>
  Int.tmod (f2 (A053186 n).toNat) (A048760 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376360.P9974246253769496208

namespace A376360

/-- `eq[0, a(A053186(n))%A048760(n)]` -/
def P9974246253769496208.Spec : Prop :=
  ∀ n, (P9974246253769496208.a n : ℤ) = A376360 (n + 1)

end A376360

/-! ## A376360.P12571717181985875023

`eq[3, A256914(n)]`
-/

namespace A376360.P12571717181985875023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256914 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376360.P12571717181985875023

namespace A376360

/-- `eq[3, A256914(n)]` -/
def P12571717181985875023.Spec : Prop :=
  ∀ n, (P12571717181985875023.a n : ℤ) = A376360 (n + 1)

end A376360

/-!
# A376361: The number of distinct prime factors of the powerful numbers.

The programs for A376361, there is no canonical definition to state claims against.
-/

/-! ## A376361.P6569248609433614372

`A001221(A001694(n+1))`
-/

namespace A376361.P6569248609433614372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A001694 (n + 1)).toNat

end

end A376361.P6569248609433614372

/-! ## A376361.P519016137389899425

`∑{e}[A084371(1+n), #]`
-/

namespace A376361.P519016137389899425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084371 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A376361.P519016137389899425

/-! ## A376361.P17462938816566848988

`∑{e}[∏{p}[A369429(1+n), #], #]`
-/

namespace A376361.P17462938816566848988
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369429 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A376361.P17462938816566848988

/-! ## A376361.P13108368571524370705

`∑{e}[∏{p}[A369430(n+1), #], #]`
-/

namespace A376361.P13108368571524370705
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369430 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A376361.P13108368571524370705

/-! ## A376361.P6613905776630020758

`A001222(A084371(n+1))`
-/

namespace A376361.P6613905776630020758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A084371 (n + 1)).toNat

end

end A376361.P6613905776630020758

/-! ## A376361.P15255176933715592886

`∑{e}[A001694(n+1), C(#, #)]`
-/

namespace A376361.P15255176933715592886
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose (Nat.factorization (f1 n).natAbs p) (Nat.factorization (f1 n).natAbs p)

end

end A376361.P15255176933715592886

/-! ## A376361.P5184682553515747997

`A056170(A007947(A001694(n+1))²)`
-/

namespace A376361.P5184682553515747997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A007947 (A001694 (n + 1)).toNat ^ 2).toNat

end

end A376361.P5184682553515747997

/-! ## A376361.P9550095809322763878

`A383160(A034444(A001694(n+1))²)`
-/

namespace A376361.P9550095809322763878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383160 (A034444 (A001694 (n + 1)).toNat ^ 2).toNat

end

end A376361.P9550095809322763878

/-! ## A376361.P17188780882692762020

`A056170(2*A001694(n+1))`
-/

namespace A376361.P17188780882692762020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (2 * A001694 (n + 1)).toNat

end

end A376361.P17188780882692762020

/-!
# A376362: The number of unitary divisors that are squares of primes applied to the powerful numbers.

The programs for A376362, there is no canonical definition to state claims against.
-/

/-! ## A376362.P9015527979240270224

`A369427(A001694(n+1))`
-/

namespace A376362.P9015527979240270224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369427 (A001694 (n + 1)).toNat

end

end A376362.P9015527979240270224

/-! ## A376362.P83289798931073161

`A056169(A369430(n+1))`
-/

namespace A376362.P83289798931073161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056169 (A369430 (n + 1)).toNat

end

end A376362.P83289798931073161

/-! ## A376362.P14050900031870184842

`∑{e}[A001694(n+1), C(2, #)]`
-/

namespace A376362.P14050900031870184842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.choose 2 (Nat.factorization (f1 n).natAbs p)

end

end A376362.P14050900031870184842

/-! ## A376362.P6207720297697869884

`∑{e}[A001694(1+n), A019590(#)]`
-/

namespace A376362.P6207720297697869884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A019590 (Nat.factorization (f1 n).natAbs p)

end

end A376362.P6207720297697869884

/-! ## A376362.P11546117684917062778

`∑{e}[A001694(n+1), A084928(#)]`
-/

namespace A376362.P11546117684917062778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A084928 (Nat.factorization (f1 n).natAbs p)

end

end A376362.P11546117684917062778

/-! ## A376362.P10308097802222106038

`∑{e}[A001694(n+1), A240465(#)]`
-/

namespace A376362.P10308097802222106038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A240465 (Nat.factorization (f1 n).natAbs p)

end

end A376362.P10308097802222106038

/-! ## A376362.P17759291185028403742

`A056169(A306458(n+1))`
-/

namespace A376362.P17759291185028403742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056169 (A306458 (n + 1)).toNat

end

end A376362.P17759291185028403742

/-! ## A376362.P7262765480103964390

`A366078(A001694(n+1))`
-/

namespace A376362.P7262765480103964390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366078 (A001694 (n + 1)).toNat

end

end A376362.P7262765480103964390

/-!
# A376363: The number of distinct prime factors of the cubefull numbers.

The programs for A376363, there is no canonical definition to state claims against.
-/

/-! ## A376363.P15743535660946002912

`A001221(A036966(n+1))`
-/

namespace A376363.P15743535660946002912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A036966 (n + 1)).toNat

end

end A376363.P15743535660946002912

/-! ## A376363.P4438691169382786327

`∑{e}[A362972(n+1), #]`
-/

namespace A376363.P4438691169382786327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A376363.P4438691169382786327

/-! ## A376363.P2797235313886867255

`A376361(A371185(n+1))`
-/

namespace A376363.P2797235313886867255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376361 (A371185 (n + 1)).toNat

end

end A376363.P2797235313886867255

/-! ## A376363.P10159951036248285182

`∑{p}[A036966(n+1), A000688(#)]`
-/

namespace A376363.P10159951036248285182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000688 p

end

end A376363.P10159951036248285182

/-! ## A376363.P13962676878130565943

`∑{p}[A036966(n+1), A001065(#)]`
-/

namespace A376363.P13962676878130565943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A001065 p

end

end A376363.P13962676878130565943

/-! ## A376363.P1069962190059354128

`∑{p}[A036966(n+1), A003415(#)]`
-/

namespace A376363.P1069962190059354128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A003415 p

end

end A376363.P1069962190059354128

/-! ## A376363.P4523809225713370440

`∑{p}[A036966(n+1), A362611(#)]`
-/

namespace A376363.P4523809225713370440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036966 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A362611 p

end

end A376363.P4523809225713370440

/-! ## A376363.P10606385883824039306

`A295659(2*A036966(n+1))`
-/

namespace A376363.P10606385883824039306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (2 * A036966 (n + 1)).toNat

end

end A376363.P10606385883824039306

/-!
# A376364: The number of unitary divisors that are cubes of primes applied to the cubefull numbers.

The programs for A376364, there is no canonical definition to state claims against.
-/

/-! ## A376364.P1581007122558793981

`A295883(A036966(n+1))`
-/

namespace A376364.P1581007122558793981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295883 (A036966 (n + 1)).toNat

end

end A376364.P1581007122558793981

/-! ## A376364.P9305611001090312655

`A366078(A036966(n+1)/A362972(n+1))`
-/

namespace A376364.P9305611001090312655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366078 (SequenceMachineLib.roundAway ((A036966 (n + 1) : ℚ) / (A362972 (n + 1) : ℚ))).toNat

end

end A376364.P9305611001090312655

/-! ## A376364.P4177638593678704919

`A268374(A121537(3*n+5)+n)`
-/

namespace A376364.P4177638593678704919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268374 (A121537 (3 * n + 5) + (n : ℤ)).toNat

end

end A376364.P4177638593678704919

/-! ## A376364.P2128031462251033330

`A396865(A142845(n+2))`
-/

namespace A376364.P2128031462251033330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396865 (A142845 (n + 2)).toNat

end

end A376364.P2128031462251033330

/-! ## A376364.P7847684843681912799

`A348213(A339484(n+2))`
-/

namespace A376364.P7847684843681912799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348213 (A339484 (n + 2)).toNat

end

end A376364.P7847684843681912799

/-!
# A376365: The number of distinct prime factors of the cubefree numbers.

The programs for A376365, the canonical program `A376365.P17778813821740377865` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376365 has offset 1).

The definition of A376365 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004709, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A376365.P17778813821740377865

`A001221(A004709(n+1))`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A376365

/-- `A001221(A004709(n+1))` -/
def P17778813821740377865.Spec : Prop :=
  ∀ n, P17778813821740377865.a n = A376365 (n + 1)

theorem P17778813821740377865.correct : P17778813821740377865.Spec := by
  intro n
  simp only [A376365, Nat.add_sub_cancel]

end A376365

/-! ## A376365.P15596410173163845328

`log2(A366536(1+n))`
-/

namespace A376365.P15596410173163845328
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A366536 (1 + n) : ℝ)

end

end A376365.P15596410173163845328

namespace A376365

/-- `log2(A366536(1+n))` -/
def P15596410173163845328.Spec : Prop :=
  ∀ n, P15596410173163845328.a n = (A376365 (n + 1) : ℝ)

end A376365

/-! ## A376365.P7525638918507166987

`∑{e}[A358040(1+n), #]`
-/

namespace A376365.P7525638918507166987
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358040 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A376365.P7525638918507166987

namespace A376365

/-- `∑{e}[A358040(1+n), #]` -/
def P7525638918507166987.Spec : Prop :=
  ∀ n, (P7525638918507166987.a n : ℤ) = A376365 (n + 1)

end A376365

/-! ## A376365.P11128923248365178256

`∑{e}[A382888(n+1), #]`
-/

namespace A376365.P11128923248365178256
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382888 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A376365.P11128923248365178256

namespace A376365

/-- `∑{e}[A382888(n+1), #]` -/
def P11128923248365178256.Spec : Prop :=
  ∀ n, (P11128923248365178256.a n : ℤ) = A376365 (n + 1)

end A376365

/-! ## A376365.P18101105817201203689

`∑{e}[A004709(n+1), row(#)]`
-/

namespace A376365.P18101105817201203689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, SequenceMachineLib.triRow (Nat.factorization (f1 n).natAbs p)

end

end A376365.P18101105817201203689

namespace A376365

/-- `∑{e}[A004709(n+1), row(#)]` -/
def P18101105817201203689.Spec : Prop :=
  ∀ n, (P18101105817201203689.a n : ℤ) = A376365 (n + 1)

end A376365

/-! ## A376365.P3416142892398304532

`A064547(A277803(n+1))`
-/

namespace A376365.P3416142892398304532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (A277803 (n + 1)).toNat

end

end A376365.P3416142892398304532

namespace A376365

/-- `A064547(A277803(n+1))` -/
def P3416142892398304532.Spec : Prop :=
  ∀ n, P3416142892398304532.a n = A376365 (n + 1)

end A376365

/-! ## A376365.P634982619889331694

`A001222(A358040(n+1))`
-/

namespace A376365.P634982619889331694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A358040 (n + 1)).toNat

end

end A376365.P634982619889331694

namespace A376365

/-- `A001222(A358040(n+1))` -/
def P634982619889331694.Spec : Prop :=
  ∀ n, P634982619889331694.a n = A376365 (n + 1)

end A376365

/-! ## A376365.P17585802610136114239

`A000523(A366536(n+1))`
-/

namespace A376365.P17585802610136114239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A366536 (n + 1)).toNat

end

end A376365.P17585802610136114239

namespace A376365

/-- `A000523(A366536(n+1))` -/
def P17585802610136114239.Spec : Prop :=
  ∀ n, P17585802610136114239.a n = A376365 (n + 1)

end A376365

/-! ## A376365.P17790264257230995826

`A368779(n+1)-A376366(n+1)`
-/

namespace A376365.P17790264257230995826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368779 (n + 1) - A376366 (n + 1)

end

end A376365.P17790264257230995826

namespace A376365

/-- `A368779(n+1)-A376366(n+1)` -/
def P17790264257230995826.Spec : Prop :=
  ∀ n, P17790264257230995826.a n = A376365 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17790264257230995826.correct : P17790264257230995826.Spec := by
  sequence_tactic Tactics.unfold_references [A376365] [A376365.P17790264257230995826.a, A376365.P17778813821740377865.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A004709, A004709.P11605199300458361357.f1, A004709.P11605199300458361357.f2, A004709.P11605199300458361357.a, A368779, A368779.P11180727498613056618.a, A376366, A376366.P16346461924270472844.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A113061, A113061.P5862643051568124337.f1, A113061.P5862643051568124337.a, A010057, A010057.P3441922768549040012.a] {features := []}

end A376365

/-! ## A376365.P548156613234478993

`A001222(A004709(n+1))-A376366(n+1)`
-/

namespace A376365.P548156613234478993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A004709 (n + 1)).toNat - A376366 (n + 1)

end

end A376365.P548156613234478993

namespace A376365

/-- `A001222(A004709(n+1))-A376366(n+1)` -/
def P548156613234478993.Spec : Prop :=
  ∀ n, P548156613234478993.a n = A376365 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P548156613234478993.correct : P548156613234478993.Spec := by
  sequence_tactic Tactics.unfold_references [A376365] [A376365.P548156613234478993.a, A376365.P17778813821740377865.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A004709, A004709.P11605199300458361357.f1, A004709.P11605199300458361357.f2, A004709.P11605199300458361357.a, A376366, A376366.P16346461924270472844.a, A113061, A113061.P5862643051568124337.f1, A113061.P5862643051568124337.a, A368779, A368779.P11180727498613056618.a, A010057, A010057.P3441922768549040012.a] {features := []}

end A376365

/-! ## A376365.P11749541049758404479

`A008476(A382888(n+1))`
-/

namespace A376365.P11749541049758404479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008476 (A382888 (n + 1)).toNat

end

end A376365.P11749541049758404479

namespace A376365

/-- `A008476(A382888(n+1))` -/
def P11749541049758404479.Spec : Prop :=
  ∀ n, P11749541049758404479.a n = A376365 (n + 1)

end A376365

/-! ## A376365.P16644000133852670855

`A366078(A004709(2*n+1-n))`
-/

namespace A376365.P16644000133852670855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366078 (A004709 (2 * n + 1 - n)).toNat

end

end A376365.P16644000133852670855

namespace A376365

/-- `A366078(A004709(2*n+1-n))` -/
def P16644000133852670855.Spec : Prop :=
  ∀ n, P16644000133852670855.a n = A376365 (n + 1)

end A376365

/-! ## A376365.P12027243967345265424

`A144095(A004709(n+1)²)`
-/

namespace A376365.P12027243967345265424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144095 (A004709 (n + 1) ^ 2).toNat

end

end A376365.P12027243967345265424

namespace A376365

/-- `A144095(A004709(n+1)²)` -/
def P12027243967345265424.Spec : Prop :=
  ∀ n, P12027243967345265424.a n = A376365 (n + 1)

end A376365

/-! ## A376365.P1810432746047701385

`A293439(A004709(n+1)²)`
-/

namespace A376365.P1810432746047701385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293439 (A004709 (n + 1) ^ 2).toNat

end

end A376365.P1810432746047701385

namespace A376365

/-- `A293439(A004709(n+1)²)` -/
def P1810432746047701385.Spec : Prop :=
  ∀ n, P1810432746047701385.a n = A376365 (n + 1)

end A376365

/-!
# A376366: The number of non-unitary prime divisors of the cubefree numbers.

The programs for A376366, the canonical program `A376366.P16346461924270472844` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376366 has offset 1).

The definition of A376366 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A368779, A376365, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A376366.P3131325830412744588

`log2(A382419(n+1))`
-/

namespace A376366.P3131325830412744588
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A382419 (n + 1) : ℝ)

end

end A376366.P3131325830412744588

namespace A376366

/-- `log2(A382419(n+1))` -/
def P3131325830412744588.Spec : Prop :=
  ∀ n, P3131325830412744588.a n = (A376366 (n + 1) : ℝ)

end A376366

/-! ## A376366.P16346461924270472844

`A368779(n+1)-A376365(n+1)`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376366

/-- `A368779(n+1)-A376365(n+1)` -/
def P16346461924270472844.Spec : Prop :=
  ∀ n, P16346461924270472844.a n = A376366 (n + 1)

theorem P16346461924270472844.correct : P16346461924270472844.Spec := by
  intro n
  simp only [A376366, Nat.add_sub_cancel]

end A376366

/-! ## A376366.P9582369197462471312

`A046660(A004709(n+1))`
-/

namespace A376366.P9582369197462471312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046660 (A004709 (n + 1)).toNat

end

end A376366.P9582369197462471312

namespace A376366

/-- `A046660(A004709(n+1))` -/
def P9582369197462471312.Spec : Prop :=
  ∀ n, P9582369197462471312.a n = A376366 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9582369197462471312.correct : P9582369197462471312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A376366] [A376366.P9582369197462471312.a, A376366.P16346461924270472844.a] [A004709, A004709.P11605199300458361357.f1, A004709.P11605199300458361357.f2, A004709.P11605199300458361357.a, A046660, A046660.P3614759855976580945.a, A368779, A368779.P11180727498613056618.a, A376365, A376365.P17778813821740377865.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A113061, A113061.P5862643051568124337.f1, A113061.P5862643051568124337.a, A010057, A010057.P3441922768549040012.a]

end A376366

/-! ## A376366.P7192530390766904526

`A056170(A004709(n+1))`
-/

namespace A376366.P7192530390766904526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A004709 (n + 1)).toNat

end

end A376366.P7192530390766904526

namespace A376366

/-- `A056170(A004709(n+1))` -/
def P7192530390766904526.Spec : Prop :=
  ∀ n, P7192530390766904526.a n = A376366 (n + 1)

end A376366

/-! ## A376366.P17756977304210319503

`A369427(A004709(n+1))`
-/

namespace A376366.P17756977304210319503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369427 (A004709 (n + 1)).toNat

end

end A376366.P17756977304210319503

namespace A376366

/-- `A369427(A004709(n+1))` -/
def P17756977304210319503.Spec : Prop :=
  ∀ n, P17756977304210319503.a n = A376366 (n + 1)

end A376366

/-! ## A376366.P5427348703467491447

`val(A358040(n+1), 3)`
-/

namespace A376366.P5427348703467491447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A358040 (n + 1)).toNat 3

end

end A376366.P5427348703467491447

namespace A376366

/-- `val(A358040(n+1), 3)` -/
def P5427348703467491447.Spec : Prop :=
  ∀ n, (P5427348703467491447.a n : ℤ) = A376366 (n + 1)

end A376366

/-! ## A376366.P16820979338272795881

`∑{e}[A382890(n+1), #]`
-/

namespace A376366.P16820979338272795881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382890 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A376366.P16820979338272795881

namespace A376366

/-- `∑{e}[A382890(n+1), #]` -/
def P16820979338272795881.Spec : Prop :=
  ∀ n, (P16820979338272795881.a n : ℤ) = A376366 (n + 1)

end A376366

/-! ## A376366.P14996557414087650212

`A007949(A358040(n+1))`
-/

namespace A376366.P14996557414087650212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A358040 (n + 1)).toNat

end

end A376366.P14996557414087650212

namespace A376366

/-- `A007949(A358040(n+1))` -/
def P14996557414087650212.Spec : Prop :=
  ∀ n, P14996557414087650212.a n = A376366 (n + 1)

end A376366

/-! ## A376366.P15715540483919742396

`A001221(A382889(n+1))`
-/

namespace A376366.P15715540483919742396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A382889 (n + 1)).toNat

end

end A376366.P15715540483919742396

namespace A376366

/-- `A001221(A382889(n+1))` -/
def P15715540483919742396.Spec : Prop :=
  ∀ n, P15715540483919742396.a n = A376366 (n + 1)

end A376366

/-! ## A376366.P14510505656304100123

`A362412(A382890(n+1)²)`
-/

namespace A376366.P14510505656304100123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362412 (A382890 (n + 1) ^ 2).toNat

end

end A376366.P14510505656304100123

namespace A376366

/-- `A362412(A382890(n+1)²)` -/
def P14510505656304100123.Spec : Prop :=
  ∀ n, P14510505656304100123.a n = A376366 (n + 1)

end A376366

/-! ## A376366.P17327577274151971300

`A295659(A004709(n+1)²)`
-/

namespace A376366.P17327577274151971300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (A004709 (n + 1) ^ 2).toNat

end

end A376366.P17327577274151971300

namespace A376366

/-- `A295659(A004709(n+1)²)` -/
def P17327577274151971300.Spec : Prop :=
  ∀ n, P17327577274151971300.a n = A376366 (n + 1)

end A376366

/-! ## A376366.P1483574825606207681

`A366078(A295657(A004709(n+1)²))`
-/

namespace A376366.P1483574825606207681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366078 (A295657 (A004709 (n + 1) ^ 2).toNat).toNat

end

end A376366.P1483574825606207681

namespace A376366

/-- `A366078(A295657(A004709(n+1)²))` -/
def P1483574825606207681.Spec : Prop :=
  ∀ n, P1483574825606207681.a n = A376366 (n + 1)

end A376366

/-!
# A376367: Sorted multinomial coefficients greater than 1, including duplicates.

The programs for A376367, there is no canonical definition to state claims against.
-/

/-! ## A376367.P3290539779258379007

`A318762(A376379(n+1))`
-/

namespace A376367.P3290539779258379007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A376379 (n + 1)).toNat

end

end A376367.P3290539779258379007

/-! ## A376367.P5930607549959700578

`∑[char[∑[A376369(2+n)]]]+2`
-/

namespace A376367.P5930607549959700578
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376369 (2 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A376367.P5930607549959700578

/-! ## A376367.P5091319950270549416

`A318808(2*A376379(1+n))`
-/

namespace A376367.P5091319950270549416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318808 (2 * A376379 (1 + n)).toNat

end

end A376367.P5091319950270549416

/-! ## A376367.P2997204301690980931

`A318810(2*A376379(n+1))`
-/

namespace A376367.P2997204301690980931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318810 (2 * A376379 (n + 1)).toNat

end

end A376367.P2997204301690980931

/-!
# A376368: Least number k with a partition k = x_1 + ... + x_j such that the multinomial coefficient k!/(x_1! * ... * x_j!) is equal to n.

The programs for A376368, there is no canonical definition to state claims against.
-/

/-! ## A376368.P988149039404839412

`A376664(n+1)%A004410(n)`
-/

namespace A376368.P988149039404839412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376664 (n + 1)) (A004410 n)

end

end A376368.P988149039404839412

/-! ## A376368.P12316383485007531375

`A376664(n+1)%A001875(n)`
-/

namespace A376368.P12316383485007531375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376664 (n + 1)) (A001875 n)

end

end A376368.P12316383485007531375

/-! ## A376368.P3028041712837043121

`and(A118883(n+1), A376664(n+1))`
-/

namespace A376368.P3028041712837043121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A118883 (n + 1)) (A376664 (n + 1))

end

end A376368.P3028041712837043121

/-! ## A376368.P18369187388686896308

`A376664(n+1)%A001792(n)`
-/

namespace A376368.P18369187388686896308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376664 (n + 1)) (A001792 n)

end

end A376368.P18369187388686896308

/-! ## A376368.P13871690612108796124

`and(A087522(n), A376664(n+1))`
-/

namespace A376368.P13871690612108796124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A087522 n) (A376664 (n + 1))

end

end A376368.P13871690612108796124

/-! ## A376368.P16851566432732900068

`and(A127581(n), A376664(n+1))`
-/

namespace A376368.P16851566432732900068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127581 n) (A376664 (n + 1))

end

end A376368.P16851566432732900068

/-! ## A376368.P16039012571771208533

`and(A127582(n), A376664(n+1))`
-/

namespace A376368.P16039012571771208533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A127582 n) (A376664 (n + 1))

end

end A376368.P16039012571771208533

/-! ## A376368.P8437269364157683245

`and(A375155(n+1), A376664(n+1))`
-/

namespace A376368.P8437269364157683245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A375155 (n + 1)) (A376664 (n + 1))

end

end A376368.P8437269364157683245

/-! ## A376368.P6864851746415987386

`and(A087323(n), A376664(n+1))`
-/

namespace A376368.P6864851746415987386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A087323 n) (A376664 (n + 1))

end

end A376368.P6864851746415987386

/-! ## A376368.P5866286496800748702

`and(A003261(n+1), A376664(n+1))`
-/

namespace A376368.P5866286496800748702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003261 (n + 1)) (A376664 (n + 1))

end

end A376368.P5866286496800748702

/-! ## A376368.P8716628707143973301

`and(A163383(n+1), A376664(n+1))`
-/

namespace A376368.P8716628707143973301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A163383 (n + 1)) (A376664 (n + 1))

end

end A376368.P8716628707143973301

/-! ## A376368.P8951253502901869850

`and(A055580(n), A376664(n+1))`
-/

namespace A376368.P8951253502901869850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A055580 n) (A376664 (n + 1))

end

end A376368.P8951253502901869850

/-! ## A376368.P13697022964915551989

`and(A107392(n), A376664(n+1))`
-/

namespace A376368.P13697022964915551989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107392 n) (A376664 (n + 1))

end

end A376368.P13697022964915551989

/-! ## A376368.P17949030849206563306

`and(A107464(n), A376664(n+1))`
-/

namespace A376368.P17949030849206563306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107464 n) (A376664 (n + 1))

end

end A376368.P17949030849206563306

/-! ## A376368.P17853899924568502476

`and(A107953(n), A376664(n+1))`
-/

namespace A376368.P17853899924568502476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107953 n) (A376664 (n + 1))

end

end A376368.P17853899924568502476

/-! ## A376368.P18396951567849014145

`and(A063398(n), A376664(n+1))`
-/

namespace A376368.P18396951567849014145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A063398 n) (A376664 (n + 1))

end

end A376368.P18396951567849014145

/-! ## A376368.P5993244602244005

`and(A211386(n), A376664(n+1))`
-/

namespace A376368.P5993244602244005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A211386 n) (A376664 (n + 1))

end

end A376368.P5993244602244005

/-! ## A376368.P1459341701846016960

`and(A107954(n), A376664(n+1))`
-/

namespace A376368.P1459341701846016960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107954 n) (A376664 (n + 1))

end

end A376368.P1459341701846016960

/-! ## A376368.P151108039931006680

`and(A107955(n), A376664(n+1))`
-/

namespace A376368.P151108039931006680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A107955 n) (A376664 (n + 1))

end

end A376368.P151108039931006680

/-! ## A376368.P16579397906195634279

`A376664(n+1)%A000227(n)`
-/

namespace A376368.P16579397906195634279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A376664 (n + 1)) (A000227 n)

end

end A376368.P16579397906195634279

/-!
# A376369: Number of nondecreasing tuples (x_1, ..., x_k) of positive integers (or integer partitions) such that the multinomial coefficient (x_1 + ... + x_k)!/(x_1! * ... * x_k!) equals n.

The programs for A376369, there is no canonical definition to state claims against.
-/

/-! ## A376369.P3726749090450222473

`runs[A376367(1+n)]`
-/

namespace A376369.P3726749090450222473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376367 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376369.P3726749090450222473

/-! ## A376369.P3481621109088017306

`runs[A318762(A376379(1+n))]`
-/

namespace A376369.P3481621109088017306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318762 (A376379 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A376369.P3481621109088017306

/-! ## A376369.P16403804284393333600

`A124010(A166136(∑[n]+7)+1)`
-/

namespace A376369.P16403804284393333600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A166136 (∑ j ∈ Finset.range (n + 1), f1 j + 7) + 1).toNat

end

end A376369.P16403804284393333600

/-! ## A376369.P6457030401316205717

`A250068(or(A102176(n+4), A299701(2*(n+1))))`
-/

namespace A376369.P6457030401316205717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250068 (Int.lor (A102176 (n + 4)) (A299701 (2 * (n + 1)))).toNat

end

end A376369.P6457030401316205717

/-! ## A376369.P5524907721761946295

`A386406(A313522(n+1))`
-/

namespace A376369.P5524907721761946295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386406 (A313522 (n + 1)).toNat

end

end A376369.P5524907721761946295

/-!
# A376371: Numbers that occur exactly once in A036038, i.e., numbers m such that the multinomial coefficient (x_1 + ... + x_k)!/(x_1! * ... * x_k!), with 1 <= x_1 <= ... <= x_k, is equal to m only when (x_1, ..., x_k) = (1, m-1).

The programs for A376371, there is no canonical definition to state claims against.
-/

/-! ## A376371.P14458635973663835519

`record[A376368(2+n)]`
-/

namespace A376371.P14458635973663835519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376368 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376371.P14458635973663835519

/-! ## A376371.P3643421095286990875

`record[A376664(2+n)]`
-/

namespace A376371.P3643421095286990875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376664 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376371.P3643421095286990875

/-! ## A376371.P6415002189931076638

`eq[1, A376369(2+n)]+2`
-/

namespace A376371.P6415002189931076638
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376369 (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A376371.P6415002189931076638

/-! ## A376371.P5860141515946700121

`lt[A376369(n+2), 2]+2`
-/

namespace A376371.P5860141515946700121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376369 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A376371.P5860141515946700121

/-! ## A376371.P4234646399996422716

`lt[n, A376368(n+1)]+1`
-/

namespace A376371.P4234646399996422716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376368 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A376371.P4234646399996422716

/-! ## A376371.P7442343829244631758

`lt[n, A376664(n+1)]+1`
-/

namespace A376371.P7442343829244631758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376664 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A376371.P7442343829244631758

/-! ## A376371.P6520471927490428619

`record[A000027(n+2)/A376369(n+2)]`
-/

namespace A376371.P6520471927490428619
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000027 (n + 2) : ℚ) / (A376369 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376371.P6520471927490428619

/-!
# A376372: Numbers that occur exactly twice in A036038, i.e., numbers m such that the multinomial coefficient (x_1 + ... + x_k)!/(x_1! * ... * x_k!) is equal to m for exactly 2 integer partitions (x_1, ..., x_k).

The programs for A376372, there is no canonical definition to state claims against.
-/

/-! ## A376372.P5328498732024310986

`eq[2, A376369(n+2)]+2`
-/

namespace A376372.P5328498732024310986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376369 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A376372.P5328498732024310986

/-! ## A376372.P12029784921632413645

`eq[2, A376369(A233583(n+1))]`
-/

namespace A376372.P12029784921632413645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376369 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A376372.P12029784921632413645

/-! ## A376372.P16405139306900486133

`A376370(∑[n+1]+2)`
-/

namespace A376372.P16405139306900486133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376370 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A376372.P16405139306900486133

/-! ## A376372.P17891794463771299736

`record[A376370(record[A085177(n+3)])]`
-/

namespace A376372.P17891794463771299736
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085177 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376370 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A376372.P17891794463771299736

/-!
# A376373: Numbers that occur exactly 3 times in A036038, i.e., numbers m such that the multinomial coefficient (x_1 + ... + x_k)!/(x_1! * ... * x_k!) is equal to m for exactly 3 integer partitions (x_1, ..., x_k).

The programs for A376373, there is no canonical definition to state claims against.
-/

/-! ## A376373.P9971679278663960342

`A376370(A167614(n+1))`
-/

namespace A376373.P9971679278663960342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376370 (A167614 (n + 1)).toNat

end

end A376373.P9971679278663960342

/-! ## A376373.P1396941266633438217

`eq[3, A376369(n+2)]+2`
-/

namespace A376373.P1396941266633438217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376369 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2

end

end A376373.P1396941266633438217

/-! ## A376373.P5867671306406066252

`∩[A325593(n+1), A396184(n)]`
-/

namespace A376373.P5867671306406066252
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325593 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396184 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376373.P5867671306406066252

/-!
# A376374: Numbers that occur exactly 4 times in A036038, i.e., numbers m such that the multinomial coefficient (x_1 + ... + x_k)!/(x_1! * ... * x_k!) is equal to m for exactly 4 integer partitions (x_1, ..., x_k).

The programs for A376374, there is no canonical definition to state claims against.
-/

/-! ## A376374.P6933261177585789227

`A376370(A055999(n)+10)`
-/

namespace A376374.P6933261177585789227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376370 (A055999 n + 10).toNat

end

end A376374.P6933261177585789227

/-!
# A376375: Numbers that occur exactly 5 times in A036038, i.e., numbers m such that the multinomial coefficient (x_1 + ... + x_k)!/(x_1! * ... * x_k!) is equal to m for exactly 5 integer partitions (x_1, ..., x_k).

The programs for A376375, there is no canonical definition to state claims against.
-/

/-! ## A376375.P8294580884542025089

`A376370(A167499(n+3))`
-/

namespace A376375.P8294580884542025089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376370 (A167499 (n + 3)).toNat

end

end A376375.P8294580884542025089

/-!
# A376376: Least number that can be written as a multinomial coefficient in exactly n ways, or 0 if no such number exists.

The programs for A376376, there is no canonical definition to state claims against.
-/

/-! ## A376376.P13257463074397105985

`A376370(∑[n+1])`
-/

namespace A376376.P13257463074397105985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376370 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376376.P13257463074397105985

/-!
# A376378: Indices of records in A376369.

The programs for A376378, there is no canonical definition to state claims against.
-/

/-! ## A376378.P2811739792874510002

`A376376(A376377(n+1))`
-/

namespace A376378.P2811739792874510002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376376 (A376377 (n + 1)).toNat

end

end A376378.P2811739792874510002

/-!
# A376380: Products of 5 distinct primes that are sandwiched between twin prime numbers.

The programs for A376380, there is no canonical definition to state claims against.
-/

/-! ## A376380.P761397682105943409

`∩[A070195(n+1), A136154(n+1)]`
-/

namespace A376380.P761397682105943409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070195 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136154 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P761397682105943409

/-! ## A376380.P4355791856779001277

`∩[A014574(n+1), A046387(n+1)]`
-/

namespace A376380.P4355791856779001277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P4355791856779001277

/-! ## A376380.P16605466870440626436

`∩[A046387(n+1), A070195(n+1)]`
-/

namespace A376380.P16605466870440626436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P16605466870440626436

/-! ## A376380.P3920911643829421948

`∩[A046387(n+1), A120432(n+1)]`
-/

namespace A376380.P3920911643829421948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120432 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P3920911643829421948

/-! ## A376380.P12255429273107519743

`∩[A046387(n+1), A129297(n+1)]`
-/

namespace A376380.P12255429273107519743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129297 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P12255429273107519743

/-! ## A376380.P5332255034067553880

`∩[A046387(n+1), A217259(n+1)]`
-/

namespace A376380.P5332255034067553880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217259 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P5332255034067553880

/-! ## A376380.P2604197341643328356

`∩[A046387(n+1), A223138(n+1)]`
-/

namespace A376380.P2604197341643328356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P2604197341643328356

/-! ## A376380.P7699344480477890815

`∩[A046387(n+1), A306298(n+1)]`
-/

namespace A376380.P7699344480477890815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306298 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P7699344480477890815

/-! ## A376380.P5337720491913483200

`∩[A051270(n+1), A070195(n+1)]`
-/

namespace A376380.P5337720491913483200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051270 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P5337720491913483200

/-! ## A376380.P14479022139047726330

`∩[A070195(n+1), A175742(n+1)]`
-/

namespace A376380.P14479022139047726330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070195 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175742 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P14479022139047726330

/-! ## A376380.P8274559694243389633

`∩[2*A046386(n+1), A070195(n+1)]`
-/

namespace A376380.P8274559694243389633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A046386 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070195 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A376380.P8274559694243389633

/-!
# A376381: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 - x*(exp(x) - 1))^2 ).

The programs for A376381, there is no canonical definition to state claims against.
-/

/-! ## A376381.P13565098641311815941

`A241416(n+1)+A025480(A255518(n))`
-/

namespace A376381.P13565098641311815941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241416 (n + 1) + A025480 (A255518 n).toNat

end

end A376381.P13565098641311815941

/-!
# A376382: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 - x*(exp(x) - 1))^3 ).

The programs for A376382, there is no canonical definition to state claims against.
-/

/-! ## A376382.P14357860931275725519

`A240162(A367678(n+1)+1)`
-/

namespace A376382.P14357860931275725519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240162 (A367678 (n + 1) + 1).toNat

end

end A376382.P14357860931275725519

/-!
# A376383: Expansion of e.g.f. ( (1/x) * Series_Reversion( x*(1 - x*(exp(x) - 1))^3 ) )^(2/3).

The programs for A376383, there is no canonical definition to state claims against.
-/

/-! ## A376383.P2718873881310899315

`A240245(a(n-1))` with `a(0)=1, a(1)=0, a(2)=4, a(3)=6`
-/

namespace A376383.P2718873881310899315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 4, 6] fun n a =>
  A240245 (a (n - 1)).toNat

end

end A376383.P2718873881310899315

/-!
# A376384: Numbers k such that there exists at least two m <= k such that both rad(m) | k and m is neither squarefree nor a prime power, i.e., m is in A126706, where rad = A007947.

The programs for A376384, the canonical program `A376384.P9934841520496107516` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376384 has offset 1).

The definition of A376384 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376384.P9934841520496107516

`∪[A000977(n+1), A393201(n+1)]`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A376384

/-- `∪[A000977(n+1), A393201(n+1)]` -/
def P9934841520496107516.Spec : Prop :=
  ∀ n, (P9934841520496107516.a n : ℤ) = A376384 (n + 1)

theorem P9934841520496107516.correct : P9934841520496107516.Spec := by
  intro n
  simp only [A376384, Nat.add_sub_cancel]

end A376384

/-! ## A376384.P17543086792453167257

`∪[A349794(n+1), A393201(n+1)]`
-/

namespace A376384.P17543086792453167257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349794 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A376384.P17543086792453167257

namespace A376384

/-- `∪[A349794(n+1), A393201(n+1)]` -/
def P17543086792453167257.Spec : Prop :=
  ∀ n, (P17543086792453167257.a n : ℤ) = A376384 (n + 1)

end A376384

/-! ## A376384.P8415367168077667852

`lt[2, A074971(A071364(n+1))]+1`
-/

namespace A376384.P8415367168077667852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074971 (A071364 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A376384.P8415367168077667852

namespace A376384

/-- `lt[2, A074971(A071364(n+1))]+1` -/
def P8415367168077667852.Spec : Prop :=
  ∀ n, (P8415367168077667852.a n : ℤ) = A376384 (n + 1)

end A376384

/-! ## A376384.P13877725967821207386

`lt[1, A376505(n+1)]+1`
-/

namespace A376384.P13877725967821207386
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376505 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A376384.P13877725967821207386

namespace A376384

/-- `lt[1, A376505(n+1)]+1` -/
def P13877725967821207386.Spec : Prop :=
  ∀ n, (P13877725967821207386.a n : ℤ) = A376384 (n + 1)

end A376384

/-! ## A376384.P4515883308813684974

`lt[1, A376505(A028310(n))]`
-/

namespace A376384.P4515883308813684974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376505 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A376384.P4515883308813684974

namespace A376384

/-- `lt[1, A376505(A028310(n))]` -/
def P4515883308813684974.Spec : Prop :=
  ∀ n, (P4515883308813684974.a n : ℤ) = A376384 (n + 1)

end A376384

/-! ## A376384.P9525238661571924891

`∪[A357874(n+1), A393201(n+1)]`
-/

namespace A376384.P9525238661571924891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357874 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A376384.P9525238661571924891

namespace A376384

/-- `∪[A357874(n+1), A393201(n+1)]` -/
def P9525238661571924891.Spec : Prop :=
  ∀ n, (P9525238661571924891.a n : ℤ) = A376384 (n + 1)

end A376384

/-! ## A376384.P17571640172237742565

`∪[A350353(n+1), A393201(n+1)]`
-/

namespace A376384.P17571640172237742565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350353 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A376384.P17571640172237742565

namespace A376384

/-- `∪[A350353(n+1), A393201(n+1)]` -/
def P17571640172237742565.Spec : Prop :=
  ∀ n, (P17571640172237742565.a n : ℤ) = A376384 (n + 1)

end A376384

/-!
# A376385: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 + x*log(1-x))^2 ).

The programs for A376385, there is no canonical definition to state claims against.
-/

/-! ## A376385.P17910525890414507520

`A370993(n)+A002264(A376386(n))`
-/

namespace A376385.P17910525890414507520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370993 n + A002264 (A376386 n).toNat

end

end A376385.P17910525890414507520

/-! ## A376385.P4802096626224397046

`A007895(A334162(n))*A371140(n)`
-/

namespace A376385.P4802096626224397046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (A334162 n).toNat * A371140 n

end

end A376385.P4802096626224397046

/-!
# A376386: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 + x*log(1-x))^3 ).

The programs for A376386, there is no canonical definition to state claims against.
-/

/-! ## A376386.P722458808699990465

`A398022(A081669(n))`
-/

namespace A376386.P722458808699990465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398022 (A081669 n).toNat

end

end A376386.P722458808699990465

/-!
# A376387: Expansion of e.g.f. ( (1/x) * Series_Reversion( x*(1 + x*log(1-x))^3 ) )^(2/3).

The programs for A376387, there is no canonical definition to state claims against.
-/

/-! ## A376387.P11832574582022779797

`A371232(n)+A002264(A376386(n))`
-/

namespace A376387.P11832574582022779797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371232 n + A002264 (A376386 n).toNat

end

end A376387.P11832574582022779797

/-!
# A376388: a(n) = P(n+1, n+1) where P(n, m) = P(n, m-1) + P(n-1, m + f(m-n)) for n < m with P(n, m) = P(n-1, m) for 0 <= m <= n and P(0, m) = 1 for m >= 0 where f(n) = [(n mod 5) > 0].

The programs for A376388, there is no canonical definition to state claims against.
-/

/-! ## A376388.P17618165305381515892

`A023816(n*a(n-1)*n)` with `a(0)=1, a(1)=2`
-/

namespace A376388.P17618165305381515892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A023816 ((n : ℤ) * a (n - 1) * (n : ℤ)).toNat

end

end A376388.P17618165305381515892

/-! ## A376388.P13688968075223256089

`A192419(A193038(n+1))`
-/

namespace A376388.P13688968075223256089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192419 (A193038 (n + 1)).toNat

end

end A376388.P13688968075223256089

/-!
# A376389: Expansion of e.g.f. (1/x) * Series_Reversion( x*(2 - exp(x))^2 ).

The programs for A376389, there is no canonical definition to state claims against.
-/

/-! ## A376389.P15297948638658617908

`A390105(n)+A326545(A041807(n))`
-/

namespace A376389.P15297948638658617908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390105 n + A326545 (A041807 n).toNat

end

end A376389.P15297948638658617908

/-!
# A376390: Expansion of e.g.f. (1/x) * Series_Reversion( x*(2 - exp(x))^3 ).

The programs for A376390, there is no canonical definition to state claims against.
-/

/-! ## A376390.P14170742572837586142

`A390106(n)+A236419(A052873(n))`
-/

namespace A376390.P14170742572837586142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390106 n + A236419 (A052873 n).toNat

end

end A376390.P14170742572837586142

/-!
# A376393: Expansion of e.g.f. (1/x) * Series_Reversion( x*(1 + log(1-x))^3 ).

The programs for A376393, there is no canonical definition to state claims against.
-/

/-! ## A376393.P12871766111038719237

`A380666(n)-A097203(A376400(n))`
-/

namespace A376393.P12871766111038719237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380666 n - A097203 (A376400 n).toNat

end

end A376393.P12871766111038719237

/-!
# A376395: a(n) = P(n+1, n+1) where P(n, m) = P(n, m-1) + P(n-1, m + f(m-n)) for n < m with P(n, m) = P(n-1, m) for 0 <= m <= n and P(0, m) = 1 for m >= 0 and where f(n) = [(n mod 6) > 0].

The programs for A376395, there is no canonical definition to state claims against.
-/

/-! ## A376395.P12632237571032122516

`A120346(n+1)-A376364(A279310(n))`
-/

namespace A376395.P12632237571032122516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120346 (n + 1) - A376364 (A279310 n).toNat

end

end A376395.P12632237571032122516

/-!
# A376396: Triangle read by rows: the n-th row gives the least sequence of n consecutive primes all of the form 4*m + 1.

The programs for A376396, there is no canonical definition to state claims against.
-/

/-! ## A376396.P11225687888700359429

`filter[A400416(n+1), A266982(#)]`
-/

namespace A376396.P11225687888700359429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400416 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A266982 (f1 j).toNat = 1) n)

end

end A376396.P11225687888700359429

/-! ## A376396.P11827648277528343815

`A111055(∑[A376203(n+1)!])`
-/

namespace A376396.P11827648277528343815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A376203 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111055 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A376396.P11827648277528343815

/-!
# A376397: a(n) = A276075(n!), where A276075 is the factorial base log-function.

The programs for A376397, the canonical program `A376397.P17216428278803912418` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376397 has offset 1).

The definition of A376397 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 348 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376397.P17216428278803912418

`∑[A276075(1+n)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376397

/-- `∑[A276075(1+n)]` -/
def P17216428278803912418.Spec : Prop :=
  ∀ n, P17216428278803912418.a n = A376397 (n + 1)

theorem P17216428278803912418.correct : P17216428278803912418.Spec := by
  intro n
  simp only [A376397, Nat.add_sub_cancel]

end A376397

/-! ## A376397.P14136283700944384845

`A276075(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A376397.P14136283700944384845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A276075 (n + 1) + a (n - 1)

end

end A376397.P14136283700944384845

namespace A376397

/-- `A276075(n+1)+a(n-1)` -/
def P14136283700944384845.Spec : Prop :=
  ∀ n, P14136283700944384845.a n = A376397 (n + 1)

end A376397

/-! ## A376397.P4053194616030010388

`∑[∑{e}[A181821(n+1), #!]]`
-/

namespace A376397.P4053194616030010388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorial (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376397.P4053194616030010388

namespace A376397

/-- `∑[∑{e}[A181821(n+1), #!]]` -/
def P4053194616030010388.Spec : Prop :=
  ∀ n, (P4053194616030010388.a n : ℤ) = A376397 (n + 1)

end A376397

/-! ## A376397.P2289856329147587577

`∑[∑{e}[A181821(1+n), A000142(#)]]`
-/

namespace A376397.P2289856329147587577
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181821 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, A000142 (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376397.P2289856329147587577

namespace A376397

/-- `∑[∑{e}[A181821(1+n), A000142(#)]]` -/
def P2289856329147587577.Spec : Prop :=
  ∀ n, P2289856329147587577.a n = A376397 (n + 1)

end A376397

/-! ## A376397.P2344086081837233588

`∑[∑{e}[A304660(n+1), A000142(#)]]`
-/

namespace A376397.P2344086081837233588
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304660 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, A000142 (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376397.P2344086081837233588

namespace A376397

/-- `∑[∑{e}[A304660(n+1), A000142(#)]]` -/
def P2344086081837233588.Spec : Prop :=
  ∀ n, P2344086081837233588.a n = A376397 (n + 1)

end A376397

/-!
# A376398: a(n) = A276085(n!), where A276085 is the primorial base log-function.

The programs for A376398, the canonical program `A376398.P11062521250475746961` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376398 has offset 1).

The definition of A376398 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 256 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A376398.P11062521250475746961

`∑[A276085(1+n)]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A376398

/-- `∑[A276085(1+n)]` -/
def P11062521250475746961.Spec : Prop :=
  ∀ n, P11062521250475746961.a n = A376398 (n + 1)

theorem P11062521250475746961.correct : P11062521250475746961.Spec := by
  intro n
  simp only [A376398, Nat.add_sub_cancel]

end A376398

/-! ## A376398.P8255472064346444356

`A276085(n+1)+a(n-1)` with `a(0)=0`
-/

namespace A376398.P8255472064346444356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A276085 (n + 1) + a (n - 1)

end

end A376398.P8255472064346444356

namespace A376398

/-- `A276085(n+1)+a(n-1)` -/
def P8255472064346444356.Spec : Prop :=
  ∀ n, P8255472064346444356.a n = A376398 (n + 1)

end A376398

/-! ## A376398.P17862314343801145760

`∑[A376413(A372575(1+n))]`
-/

namespace A376398.P17862314343801145760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376413 (A372575 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376398.P17862314343801145760

namespace A376398

/-- `∑[A376413(A372575(1+n))]` -/
def P17862314343801145760.Spec : Prop :=
  ∀ n, P17862314343801145760.a n = A376398 (n + 1)

end A376398

/-! ## A376398.P856147715397143940

`∑[∑{d}[n+1, A328768(A014963(#))]]`
-/

namespace A376398.P856147715397143940
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A328768 (A014963 d).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376398.P856147715397143940

namespace A376398

/-- `∑[∑{d}[n+1, A328768(A014963(#))]]` -/
def P856147715397143940.Spec : Prop :=
  ∀ n, P856147715397143940.a n = A376398 (n + 1)

end A376398

/-! ## A376398.P503522514373420366

`∑[A328769(n+1)/(n+1)]`
-/

namespace A376398.P503522514373420366
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A328769 (n + 1) : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A376398.P503522514373420366

namespace A376398

/-- `∑[A328769(n+1)/(n+1)]` -/
def P503522514373420366.Spec : Prop :=
  ∀ n, P503522514373420366.a n = (A376398 (n + 1) : ℚ)

/-- Found by the tactic `unfold_grind_references`. -/
theorem P503522514373420366.correct : P503522514373420366.Spec := by
  sequence_tactic Tactics.unfold_grind_references [A376398] [A376398.P503522514373420366.f1, A376398.P503522514373420366.a, A376398.P11062521250475746961.f1, A376398.P11062521250475746961.a] [A276085, A276085.P15454204715786806768.a, A328769, A328769.P14301784127166988855.a, A002110, A002110.P13704446489392701398.a, A028234, A028234.P14857795114050463851.f1, A028234.P14857795114050463851.a, A055396, A055396.P17826085050628259744.a, A067029, A067029.P8935409760018782162.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A049084, A049084.P10934933317972537770.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A376398

/-!
# A376399: a(0) = 1, and for n > 0, a(n) is the least k such that A276075(k) = a(n-1) + A276075(a(n-1)), where A276075 is the factorial base log-function.

The programs for A376399, the canonical program `A376399.P5776130386909780975` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A376399 has offset 0).

The definition of A376399 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A276076, A376403, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A376399.P5776130386909780975

`A276076(A376403(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A376399

/-- `A276076(A376403(n))` -/
def P5776130386909780975.Spec : Prop :=
  ∀ n, P5776130386909780975.a n = A376399 n

theorem P5776130386909780975.correct : P5776130386909780975.Spec := by
  intro n
  simp only [A376399]

end A376399

/-! ## A376399.P8178293004747868133

`Δ[A376403(n)]`
-/

namespace A376399.P8178293004747868133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376403 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A376399.P8178293004747868133

namespace A376399

/-- `Δ[A376403(n)]` -/
def P8178293004747868133.Spec : Prop :=
  ∀ n, P8178293004747868133.a n = A376399 n

end A376399

/-! ## A376399.P818073730701051050

`A376403(n+1)-A376403(n)`
-/

namespace A376399.P818073730701051050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376403 (n + 1) - A376403 n

end

end A376399.P818073730701051050

namespace A376399

/-- `A376403(n+1)-A376403(n)` -/
def P818073730701051050.Spec : Prop :=
  ∀ n, P818073730701051050.a n = A376399 n

end A376399

