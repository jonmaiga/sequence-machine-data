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
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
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
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A368400: Irregular triangle read by rows: T(n,k) is the position of k within the Christmas tree pattern (A367562) of order n, with n >= 1 and k >= 0.

The programs for A368400, there is no canonical definition to state claims against.
-/

/-! ## A368400.P7613850523213081744

`A062050(A368428(2+n))`
-/

namespace A368400.P7613850523213081744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062050 (A368428 (2 + n)).toNat

end

end A368400.P7613850523213081744

/-!
# A368402: Numbers k such that k and k+1 are both in A268375.

The programs for A368402, the canonical program `A368402.P12196050188781490392` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368402 has offset 1).

The definition of A368402 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1227 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A368402.P12196050188781490392

`∩[A268375(n+1)-1, A268375(n+1)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A368402

/-- `∩[A268375(n+1)-1, A268375(n+1)]` -/
def P12196050188781490392.Spec : Prop :=
  ∀ n, (P12196050188781490392.a n : ℤ) = A368402 (n + 1)

theorem P12196050188781490392.correct : P12196050188781490392.Spec := by
  intro n
  simp only [A368402, Nat.add_sub_cancel]

end A368402

/-! ## A368402.P16475942550699200522

`∩[A023443(A268375(n+1)), A268375(n+1)]`
-/

namespace A368402.P16475942550699200522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A268375 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368402.P16475942550699200522

namespace A368402

/-- `∩[A023443(A268375(n+1)), A268375(n+1)]` -/
def P16475942550699200522.Spec : Prop :=
  ∀ n, (P16475942550699200522.a n : ℤ) = A368402 (n + 1)

end A368402

/-!
# A368403: Starts of runs of 3 consecutive integers in A268375.

The programs for A368403, the canonical program `A368403.P10694540058155907726` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368403 has offset 1).

The definition of A368403 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 558 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A368403.P10694540058155907726

`∩[A368402(n+1)-1, A368402(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A368403

/-- `∩[A368402(n+1)-1, A368402(n+1)]` -/
def P10694540058155907726.Spec : Prop :=
  ∀ n, (P10694540058155907726.a n : ℤ) = A368403 (n + 1)

theorem P10694540058155907726.correct : P10694540058155907726.Spec := by
  intro n
  simp only [A368403, Nat.add_sub_cancel]

end A368403

/-! ## A368403.P12535719483877906704

`∩[A368402(n+1)-1, A268375(n+1)]`
-/

namespace A368403.P12535719483877906704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368402 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368403.P12535719483877906704

namespace A368403

/-- `∩[A368402(n+1)-1, A268375(n+1)]` -/
def P12535719483877906704.Spec : Prop :=
  ∀ n, (P12535719483877906704.a n : ℤ) = A368403 (n + 1)

end A368403

/-! ## A368403.P41011633679356241

`∩[A023443(A368402(n+1)), A268375(n+1)]`
-/

namespace A368403.P41011633679356241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A368402 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268375 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368403.P41011633679356241

namespace A368403

/-- `∩[A023443(A368402(n+1)), A268375(n+1)]` -/
def P41011633679356241.Spec : Prop :=
  ∀ n, (P41011633679356241.a n : ℤ) = A368403 (n + 1)

end A368403

/-! ## A368403.P9902476915139318864

`∩[A023443(A368402(n+2)), A368402(n+1)]`
-/

namespace A368403.P9902476915139318864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A368402 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368403.P9902476915139318864

namespace A368403

/-- `∩[A023443(A368402(n+2)), A368402(n+1)]` -/
def P9902476915139318864.Spec : Prop :=
  ∀ n, (P9902476915139318864.a n : ℤ) = A368403 (n + 1)

end A368403

/-! ## A368403.P4273693555023990353

`∩[A113191(n+1), A342029(n+1)]`
-/

namespace A368403.P4273693555023990353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342029 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368403.P4273693555023990353

namespace A368403

/-- `∩[A113191(n+1), A342029(n+1)]` -/
def P4273693555023990353.Spec : Prop :=
  ∀ n, (P4273693555023990353.a n : ℤ) = A368403 (n + 1)

end A368403

/-!
# A368404: Starts of runs of 4 consecutive integers in A268375.

The programs for A368404, there is no canonical definition to state claims against.
-/

/-! ## A368404.P12940782600709187596

`∩[A342030(n+1), A368403(n+1)]`
-/

namespace A368404.P12940782600709187596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342030 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368403 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368404.P12940782600709187596

/-! ## A368404.P9676513959500125773

`∩[A368403(n+1)-1, A368402(n+1)]`
-/

namespace A368404.P9676513959500125773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368403 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368404.P9676513959500125773

/-! ## A368404.P10369840759423218572

`∩[A130091(n+1)-3, A368403(n+1)]`
-/

namespace A368404.P10369840759423218572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130091 (n + 1) - 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368403 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368404.P10369840759423218572

/-! ## A368404.P18084660653269913109

`∩[A023443(A368403(n+1)), A368402(n+1)]`
-/

namespace A368404.P18084660653269913109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A368403 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368404.P18084660653269913109

/-!
# A368405: Infinitary version of Mertens's function: a(n) = Sum_{k=1..n} A064179(k).

The programs for A368405, the canonical program `A368405.P11135542014781809674` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368405 has offset 1).

The definition of A368405 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A368405.P18242477140952639557

`∑[(-1)^∑{e}[n+1, val((2*#)!, 2)]]`
-/

namespace A368405.P18242477140952639557
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation (Nat.factorial (2 * Nat.factorization (f2 n) p)) 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368405.P18242477140952639557

namespace A368405

/-- `∑[(-1)^∑{e}[n+1, val((2*#)!, 2)]]` -/
def P18242477140952639557.Spec : Prop :=
  ∀ n, P18242477140952639557.a n = A368405 (n + 1)

end A368405

/-! ## A368405.P13193258014508799513

`∑[(-1)^∑{e}[n+1, #-val(#!, 2)]]`
-/

namespace A368405.P13193258014508799513
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (∑ p ∈ Nat.primeFactors (f2 n), ((Nat.factorization (f2 n) p : ℤ) - (SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f2 n) p)) 2 : ℤ)) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368405.P13193258014508799513

namespace A368405

/-- `∑[(-1)^∑{e}[n+1, #-val(#!, 2)]]` -/
def P13193258014508799513.Spec : Prop :=
  ∀ n, P13193258014508799513.a n = (A368405 (n + 1) : ℚ)

end A368405

/-! ## A368405.P4222226153718432582

`∑[A064179(1+n)]`
-/

namespace A368405.P4222226153718432582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064179 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368405.P4222226153718432582

namespace A368405

/-- `∑[A064179(1+n)]` -/
def P4222226153718432582.Spec : Prop :=
  ∀ n, P4222226153718432582.a n = A368405 (n + 1)

end A368405

/-! ## A368405.P11135542014781809674

`∑[∏{e}[n+1, A106400(#)]]`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A368405

/-- `∑[∏{e}[n+1, A106400(#)]]` -/
def P11135542014781809674.Spec : Prop :=
  ∀ n, P11135542014781809674.a n = A368405 (n + 1)

theorem P11135542014781809674.correct : P11135542014781809674.Spec := by
  intro n
  simp only [A368405, Nat.add_sub_cancel]

end A368405

/-! ## A368405.P469603602251843319

`∑[(-1)^A046645(n+1)]`
-/

namespace A368405.P469603602251843319
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A046645 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368405.P469603602251843319

namespace A368405

/-- `∑[(-1)^A046645(n+1)]` -/
def P469603602251843319.Spec : Prop :=
  ∀ n, P469603602251843319.a n = (A368405 (n + 1) : ℚ)

end A368405

/-! ## A368405.P11063803235624890169

`∑[(-1)^A064547(n+1)]`
-/

namespace A368405.P11063803235624890169
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A064547 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368405.P11063803235624890169

namespace A368405

/-- `∑[(-1)^A064547(n+1)]` -/
def P11063803235624890169.Spec : Prop :=
  ∀ n, P11063803235624890169.a n = (A368405 (n + 1) : ℚ)

end A368405

/-! ## A368405.P6705272663830372717

`A064179((n+1)²)+a(n-1)` with `a(0)=1`
-/

namespace A368405.P6705272663830372717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A064179 ((n + 1) ^ 2) + a (n - 1)

end

end A368405.P6705272663830372717

namespace A368405

/-- `A064179((n+1)²)+a(n-1)` -/
def P6705272663830372717.Spec : Prop :=
  ∀ n, P6705272663830372717.a n = A368405 (n + 1)

end A368405

/-! ## A368405.P1121063328648357122

`∑[A004718(A046644(n+1))]`
-/

namespace A368405.P1121063328648357122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (A046644 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368405.P1121063328648357122

namespace A368405

/-- `∑[A004718(A046644(n+1))]` -/
def P1121063328648357122.Spec : Prop :=
  ∀ n, P1121063328648357122.a n = A368405 (n + 1)

end A368405

/-!
# A368406: Numbers k such that A368405(k) = 0.

The programs for A368406, the canonical program `A368406.P237978820823627177` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368406 has offset 1).

The definition of A368406 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 780 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A368406.P237978820823627177

`eq[5, a(n-1)+A064179(n)]` with `a(0)=-4, a(1)=6`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A368406

/-- `eq[5, a(n-1)+A064179(n)]` -/
def P237978820823627177.Spec : Prop :=
  ∀ n, (P237978820823627177.a n : ℤ) = A368406 (n + 1)

theorem P237978820823627177.correct : P237978820823627177.Spec := by
  intro n
  simp only [A368406, Nat.add_sub_cancel]

end A368406

/-! ## A368406.P5127132677149014118

`eq[0, A368405(n+1)]+1`
-/

namespace A368406.P5127132677149014118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368405 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A368406.P5127132677149014118

namespace A368406

/-- `eq[0, A368405(n+1)]+1` -/
def P5127132677149014118.Spec : Prop :=
  ∀ n, (P5127132677149014118.a n : ℤ) = A368406 (n + 1)

end A368406

/-! ## A368406.P18059640855081380859

`eq[0, A368405(A028310(n))]`
-/

namespace A368406.P18059640855081380859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368405 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A368406.P18059640855081380859

namespace A368406

/-- `eq[0, A368405(A028310(n))]` -/
def P18059640855081380859.Spec : Prop :=
  ∀ n, (P18059640855081380859.a n : ℤ) = A368406 (n + 1)

end A368406

/-!
# A368409: Number of non-isomorphic connected set-systems of weight n contradicting a strict version of the axiom of choice.

The programs for A368409, there is no canonical definition to state claims against.
-/

/-! ## A368409.P8745518660530695907

`A096815(A324751(3*n+2))-1`
-/

namespace A368409.P8745518660530695907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096815 (A324751 (3 * n + 2)).toNat - 1

end

end A368409.P8745518660530695907

/-! ## A368409.P6626715576042320764

`A355734(A058187(n))%A000055(n)`
-/

namespace A368409.P6626715576042320764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A355734 (A058187 n).toNat) (A000055 n)

end

end A368409.P6626715576042320764

/-! ## A368409.P16965697073579552703

`A011842(A099962(n+4))%A099962(n)`
-/

namespace A368409.P16965697073579552703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011842 (A099962 (n + 4)).toNat) (A099962 n)

end

end A368409.P16965697073579552703

/-! ## A368409.P3542872213982048905

`A007547(A032302(2*(n+1)))%A000055(n)`
-/

namespace A368409.P3542872213982048905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007547 (A032302 (2 * (n + 1))).toNat) (A000055 n)

end

end A368409.P3542872213982048905

/-!
# A368410: Number of non-isomorphic connected set-systems of weight n satisfying a strict version of the axiom of choice.

The programs for A368410, there is no canonical definition to state claims against.
-/

/-! ## A368410.P1056494874103171764

`A135665(∑[A179040(n)+2])`
-/

namespace A368410.P1056494874103171764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179040 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135665 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A368410.P1056494874103171764

/-!
# A368413: Number of factorizations of n into positive integers > 1 such that it is not possible to choose a different prime factor of each factor.

The programs for A368413, there is no canonical definition to state claims against.
-/

/-! ## A368413.P16021812914352666471

`A001055(n+1)-A368414(n+1)`
-/

namespace A368413.P16021812914352666471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1) - A368414 (n + 1)

end

end A368413.P16021812914352666471

/-! ## A368413.P14674496516992957496

`A001055(n+1)-A379046(∏{e}[n+1, #+1]-∑{e}[n+1, #])`
-/

namespace A368413.P14674496516992957496
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1) - A379046 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) - ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A368413.P14674496516992957496

/-! ## A368413.P2002385053756081460

`A050322(A101296(n+1))-A368414(n+1)`
-/

namespace A368413.P2002385053756081460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050322 (A101296 (n + 1)).toNat - A368414 (n + 1)

end

end A368413.P2002385053756081460

/-! ## A368413.P13940892530719448168

`A033273(n+1)+A167688(n+1)-A368414(n+1)`
-/

namespace A368413.P13940892530719448168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (n + 1) + (A167688 (n + 1) - A368414 (n + 1))

end

end A368413.P13940892530719448168

/-! ## A368413.P11298344826534539255

`A001055(n+1)-A357082(A000005(n+1)-∑{e}[n+1, #])`
-/

namespace A368413.P11298344826534539255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1) - A357082 (A000005 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)).toNat

end

end A368413.P11298344826534539255

/-! ## A368413.P121864962545777881

`A001055(n+1)-A266638(A000005(n+1)-A001222(n+1))`
-/

namespace A368413.P121864962545777881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1) - A266638 (A000005 (n + 1) - A001222 (n + 1)).toNat

end

end A368413.P121864962545777881

/-!
# A368414: Number of factorizations of n into positive integers > 1 such that it is possible to choose a different prime factor of each factor.

The programs for A368414, there is no canonical definition to state claims against.
-/

/-! ## A368414.P13318427578419866545

`A001055(n+1)-A368413(n+1)`
-/

namespace A368414.P13318427578419866545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001055 (n + 1) - A368413 (n + 1)

end

end A368414.P13318427578419866545

/-! ## A368414.P13030268247398847097

`A379046(∏{e}[n+1, #+1]-∑{e}[n+1, #])`
-/

namespace A368414.P13030268247398847097
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379046 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) - ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)

end

end A368414.P13030268247398847097

/-! ## A368414.P1905706095361792617

`A091334(A285572(1+n))`
-/

namespace A368414.P1905706095361792617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091334 (A285572 (1 + n)).toNat

end

end A368414.P1905706095361792617

/-! ## A368414.P12738844246951177778

`A391713(n+1)+A050320(n+1)`
-/

namespace A368414.P12738844246951177778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391713 (n + 1) + A050320 (n + 1)

end

end A368414.P12738844246951177778

/-! ## A368414.P6793976337409515570

`A391713(n+1)+A381078(n+1)`
-/

namespace A368414.P6793976337409515570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391713 (n + 1) + A381078 (n + 1)

end

end A368414.P6793976337409515570

/-! ## A368414.P10368608467923025014

`A232639(A000005(n+1)-∑{e}[n+1, #])`
-/

namespace A368414.P10368608467923025014
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232639 (A000005 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)).toNat

end

end A368414.P10368608467923025014

/-! ## A368414.P2950161263896217819

`A256231(A000005(n+1)-∑{e}[n+1, #])`
-/

namespace A368414.P2950161263896217819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256231 (A000005 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)).toNat

end

end A368414.P2950161263896217819

/-! ## A368414.P4142462997033615189

`A283192(A000005(n+1)-∑{e}[n+1, #])`
-/

namespace A368414.P4142462997033615189
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283192 (A000005 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)).toNat

end

end A368414.P4142462997033615189

/-! ## A368414.P16353556831544512889

`A357082(A000005(n+1)-∑{e}[n+1, #])`
-/

namespace A368414.P16353556831544512889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357082 (A000005 (n + 1) - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ)).toNat

end

end A368414.P16353556831544512889

/-! ## A368414.P9986994724508109439

`A005940(A065515(∏{e}[n+1, #+1]-∑{e}[n+1, #]))`
-/

namespace A368414.P9986994724508109439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005940 (A065515 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) - ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)).toNat

end

end A368414.P9986994724508109439

/-!
# A368416: Numbers k whose decimal expansion can be split into two parts s and t with k = s^2 + t^2.

The programs for A368416, there is no canonical definition to state claims against.
-/

/-! ## A368416.P14810806798525085733

`A178530(4+n)`
-/

namespace A368416.P14810806798525085733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178530 (4 + n)

end

end A368416.P14810806798525085733

/-! ## A368416.P2241361968702939228

`A101311(n+1)+A087702(3*(n+1))²`
-/

namespace A368416.P2241361968702939228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101311 (n + 1) + A087702 (3 * (n + 1)) ^ 2

end

end A368416.P2241361968702939228

/-! ## A368416.P13476565250009389338

`A285648(A000010(2*n+3))+A101311(n+1)`
-/

namespace A368416.P13476565250009389338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285648 (A000010 (2 * n + 3)).toNat + A101311 (n + 1)

end

end A368416.P13476565250009389338

/-!
# A368421: Number of non-isomorphic set multipartitions of weight n contradicting a strict version of the axiom of choice.

The programs for A368421, there is no canonical definition to state claims against.
-/

/-! ## A368421.P11597777270564172134

`∑[floor(A245893(n+1)/A106365(n+1))]`
-/

namespace A368421.P11597777270564172134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A245893 (n + 1) : ℚ) / (A106365 (n + 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368421.P11597777270564172134

/-! ## A368421.P8328252601096230548

`A004481(A006154(n)-A103300(n))`
-/

namespace A368421.P8328252601096230548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004481 (A006154 n - A103300 n).toNat

end

end A368421.P8328252601096230548

/-! ## A368421.P17601827060100727012

`A001006(n)-A039644(A103620(n))`
-/

namespace A368421.P17601827060100727012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001006 n - A039644 (A103620 n).toNat

end

end A368421.P17601827060100727012

/-! ## A368421.P5498053927742097381

`A033107(A114396(n+1)+A110156(n))`
-/

namespace A368421.P5498053927742097381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033107 (A114396 (n + 1) + A110156 n).toNat

end

end A368421.P5498053927742097381

/-!
# A368422: Number of non-isomorphic set multipartitions of weight n satisfying a strict version of the axiom of choice.

The programs for A368422, there is no canonical definition to state claims against.
-/

/-! ## A368422.P8033040385489732379

`A057365(A319768(n)+A098859(n))`
-/

namespace A368422.P8033040385489732379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057365 (A319768 n + A098859 n).toNat

end

end A368422.P8033040385489732379

/-!
# A368423: The least number of applications of functions in the Wainer hierarchy to reach n, starting from 0.

The programs for A368423, there is no canonical definition to state claims against.
-/

/-! ## A368423.P4614769091290295074

`A004216(A002496(n+1))+A000120(n)`
-/

namespace A368423.P4614769091290295074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (A002496 (n + 1)).toNat + A000120 n

end

end A368423.P4614769091290295074

/-! ## A368423.P9051997720883060891

`A333525(A169802(n+1))+A000120(n)`
-/

namespace A368423.P9051997720883060891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333525 (A169802 (n + 1)).toNat + A000120 n

end

end A368423.P9051997720883060891

/-! ## A368423.P10702588170666032632

`A357186((2*∑[and(n, -n)²]+n)/3)`
-/

namespace A368423.P10702588170666032632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357186 (SequenceMachineLib.roundAway (((2 * (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ) : ℤ) : ℚ) / 3)).toNat

end

end A368423.P10702588170666032632

/-! ## A368423.P13463968148884715223

`A284248(A116640(n))`
-/

namespace A368423.P13463968148884715223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284248 (A116640 n).toNat

end

end A368423.P13463968148884715223

/-!
# A368426: Centered 10-gonal numbers which are sphenic numbers.

The programs for A368426, there is no canonical definition to state claims against.
-/

/-! ## A368426.P8372883659007207617

`filter[5*n*(n+1)+1, A354926(#)]`
-/

namespace A368426.P8372883659007207617
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n * (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354926 (f1 j) = 1) n)

end

end A368426.P8372883659007207617

/-!
# A368427: A permutation related to the Christmas tree pattern map (A367508): a(1) = 1, and for any n > 1, a(n) = A053644(n) + A367562(n-1).

The programs for A368427, there is no canonical definition to state claims against.
-/

/-! ## A368427.P13682745233339700722

`fo[A368428(n+1)-1]+1`
-/

namespace A368427.P13682745233339700722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368428 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A368427.P13682745233339700722

/-!
# A368428: Inverse permutation to A368427.

The programs for A368428, there is no canonical definition to state claims against.
-/

/-! ## A368428.P2922336118141186551

`fo[A368427(n+1)-1]+1`
-/

namespace A368428.P2922336118141186551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368427 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A368428.P2922336118141186551

/-!
# A368429: Main diagonal of A357914.

The programs for A368429, there is no canonical definition to state claims against.
-/

/-! ## A368429.P4533411344693158098

`A357914(C(n+1+n+1-1, 2)+n+1)`
-/

namespace A368429.P4533411344693158098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357914 (Nat.choose ((n + 1 + (n + 1) : ℤ) - 1).toNat 2 + (n + 1))

end

end A368429.P4533411344693158098

/-! ## A368429.P8811873580870356392

`A357914(1+∑[4*n])`
-/

namespace A368429.P8811873580870356392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357914 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A368429.P8811873580870356392

/-!
# A368430: Number of binary words of length n not containing the substrings 0000, 0001, 0011, 0111.

The programs for A368430, the canonical program `A368430.P10998706655070685880` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368430 has offset 0).

The definition of A368430 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A368430.P6115585976506981785

`ogf((1+x+x^2+x^3)/(1-x-x^2-x^3+2x^4))`
-/

namespace A368430.P6115585976506981785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1] [1, -1, -1, -1, 2] n

end

end A368430.P6115585976506981785

namespace A368430

/-- `ogf((1+x+x^2+x^3)/(1-x-x^2-x^3+2x^4))` -/
def P6115585976506981785.Spec : Prop :=
  ∀ n, P6115585976506981785.a n = A368430 n

/-- Found by the tactic `generating_function`. -/
theorem P6115585976506981785.correct : P6115585976506981785.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A368430, Nat.add_sub_cancel, A368430.P6115585976506981785.a, A368430.P10998706655070685880.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A368430

/-! ## A368430.P10998706655070685880

`a(n-1)+a(n-2)+a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368430

/-- `a(n-1)+a(n-2)+a(n-3)-2*a(n-4)` -/
def P10998706655070685880.Spec : Prop :=
  ∀ n, P10998706655070685880.a n = A368430 n

theorem P10998706655070685880.correct : P10998706655070685880.Spec := by
  intro n
  simp only [A368430]

end A368430

/-! ## A368430.P3728122937885883698

`∑[ogf((1+x+x^2+x^3)/(1-x^2-2x^3))]`
-/

namespace A368430.P3728122937885883698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1] [1, 0, -1, -2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A368430.P3728122937885883698

namespace A368430

/-- `∑[ogf((1+x+x^2+x^3)/(1-x^2-2x^3))]` -/
def P3728122937885883698.Spec : Prop :=
  ∀ n, P3728122937885883698.a n = A368430 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3728122937885883698.correct : P3728122937885883698.Spec := by
  sequence_tactic Tactics.keepers_merged [A368430] [A368430.P3728122937885883698.f1, A368430.P3728122937885883698.a, A368430.P10998706655070685880.a] []

end A368430

/-! ## A368430.P5953704481594315256

`a(n-2)+2*(a(n-3)+2)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A368430.P5953704481594315256
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 2) + 2 * (a (n - 3) + 2)

end

end A368430.P5953704481594315256

namespace A368430

/-- `a(n-2)+2*(a(n-3)+2)` -/
def P5953704481594315256.Spec : Prop :=
  ∀ n, (P5953704481594315256.a n : ℤ) = A368430 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5953704481594315256.correct : P5953704481594315256.Spec := by
  sequence_tactic Tactics.keepers_merged [A368430] [A368430.P5953704481594315256.a, A368430.P10998706655070685880.a] []

end A368430

/-! ## A368430.P10202857597476233022

`4+a(n-3)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A368430.P10202857597476233022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  4 + (a (n - 3) + a (n - 2)) + a (n - 3)

end

end A368430.P10202857597476233022

namespace A368430

/-- `4+a(n-3)+a(n-2)+a(n-3)` -/
def P10202857597476233022.Spec : Prop :=
  ∀ n, (P10202857597476233022.a n : ℤ) = A368430 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10202857597476233022.correct : P10202857597476233022.Spec := by
  sequence_tactic Tactics.keepers_merged [A368430] [A368430.P10202857597476233022.a, A368430.P10998706655070685880.a] []

end A368430

/-! ## A368430.P5368276875059160365

`A052947(n)+A288668(n)-2`
-/

namespace A368430.P5368276875059160365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052947 n + (A288668 n - 2)

end

end A368430.P5368276875059160365

namespace A368430

/-- `A052947(n)+A288668(n)-2` -/
def P5368276875059160365.Spec : Prop :=
  ∀ n, P5368276875059160365.a n = A368430 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5368276875059160365.correct : P5368276875059160365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A368430] [A368430.P5368276875059160365.a, A368430.P10998706655070685880.a] [A052947, A052947.P463279837859997399.a, A288668, A288668.P16825343268764099599.a]

end A368430

/-!
# A368431: Distinct values of A367562, in order of appearance and with offset 0.

The programs for A368431, there is no canonical definition to state claims against.
-/

/-! ## A368431.P12659976707215370624

`fo[A368432(n)]`
-/

namespace A368431.P12659976707215370624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368432 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A368431.P12659976707215370624

/-!
# A368432: Inverse permutation to A368431.

The programs for A368432, there is no canonical definition to state claims against.
-/

/-! ## A368432.P4811422505040385363

`fo[A368431(n)]`
-/

namespace A368432.P4811422505040385363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368431 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A368432.P4811422505040385363

/-!
# A368433: a(n) is the number of reduced instances in the stable marriage problem of order n that generate the maximum possible number of stable matchings.

The programs for A368433, there is no canonical definition to state claims against.
-/

/-! ## A368433.P1122441899067350705

`A344669(n+1)/A010790(n)`
-/

namespace A368433.P1122441899067350705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A344669 (n + 1) : ℚ) / (A010790 n : ℚ)

end

end A368433.P1122441899067350705

/-!
# A368434: Irregular triangular array T, read by rows: T(n,k) = number of sums |x-y|+|y-z| = k, where x,y,z are in {1,...,n}.

The programs for A368434, there is no canonical definition to state claims against.
-/

/-! ## A368434.P12702885930809539540

`A368435(A020703(1+n))`
-/

namespace A368434.P12702885930809539540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368435 (A020703 (1 + n)).toNat

end

end A368434.P12702885930809539540

/-!
# A368435: Irregular triangular array T, read by rows: T(n,k) = number of sums |x-y|+|y-z| = 2n-2-k, where x,y,z are in {1,...,n}.

The programs for A368435, there is no canonical definition to state claims against.
-/

/-! ## A368435.P874383399724591376

`A368434(A020703(1+n))`
-/

namespace A368435.P874383399724591376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368434 (A020703 (1 + n)).toNat

end

end A368435.P874383399724591376

/-!
# A368436: Irregular triangular array T, read by rows: T(n,k) = number of sums |x-y|+|y-z| = k, where (x,y,z) is a permutation of three distinct numbers x,y,z taken from {0,1,...,n}, for n >= 2, k >= 2.

The programs for A368436, there is no canonical definition to state claims against.
-/

/-! ## A368436.P1874444217289126012

`A368437(A137575(3*n+2)-n)`
-/

namespace A368436.P1874444217289126012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368437 (A137575 (3 * n + 2) - (n : ℤ)).toNat

end

end A368436.P1874444217289126012

/-!
# A368438: Expansion of e.g.f. exp(x) / (3 - 2*exp(2*x)).

The programs for A368438, there is no canonical definition to state claims against.
-/

/-! ## A368438.P12956264474423674089

`A047273(A368442(n)+1)`
-/

namespace A368438.P12956264474423674089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047273 (A368442 n + 1).toNat

end

end A368438.P12956264474423674089

/-!
# A368442: Expansion of e.g.f. exp(-x) / (3 - 2*exp(2*x)).

The programs for A368442, there is no canonical definition to state claims against.
-/

/-! ## A368442.P11231163753409866520

`2*floor(A368438(n)/3)+1`
-/

namespace A368442.P11231163753409866520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊(A368438 n : ℚ) / 3⌋ + 1

end

end A368442.P11231163753409866520

/-!
# A368444: Expansion of e.g.f. exp(x) / (1 + log(1 - 2*x)).

The programs for A368444, there is no canonical definition to state claims against.
-/

/-! ## A368444.P10439407848821243146

`A070087(A370259(n+1))-2`
-/

namespace A368444.P10439407848821243146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070087 (A370259 (n + 1)).toNat - 2

end

end A368444.P10439407848821243146

/-!
# A368446: Expansion of e.g.f. exp(-x) / (1 + log(1 - 2*x)).

The programs for A368446, there is no canonical definition to state claims against.
-/

/-! ## A368446.P13124567808720922507

`A109613(n^(1+n))`
-/

namespace A368446.P13124567808720922507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (n ^ (1 + n))

end

end A368446.P13124567808720922507

/-!
# A368448: Positive integers k such that there is no m different from k where both s(k) = s(m) and s(k+1) = s(m+1), where s(k) is the prime signature of k.

The programs for A368448, there is no canonical definition to state claims against.
-/

/-! ## A368448.P6904155141785431978

`lt[A237665(A007947(n+1)), A037234(n)]`
-/

namespace A368448.P6904155141785431978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237665 (A007947 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037234 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368448.P6904155141785431978

/-! ## A368448.P6299166013658944545

`lt[A097614(A213924(n+1)), A330972(n+1)]`
-/

namespace A368448.P6299166013658944545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097614 (A213924 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368448.P6299166013658944545

/-!
# A368449: Expansion of e.g.f. exp(x) / (1 + log(1 - 2*x)/2).

The programs for A368449, there is no canonical definition to state claims against.
-/

/-! ## A368449.P2322465820972806674

`A330557(∑[A006717(n)])`
-/

namespace A368449.P2322465820972806674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006717 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330557 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A368449.P2322465820972806674

/-!
# A368450: Expansion of e.g.f. exp(x) / (1 + log(1 - 3*x)/3).

The programs for A368450, there is no canonical definition to state claims against.
-/

/-! ## A368450.P11232560947336532037

`A122797(3*n*a(n-1))` with `a(0)=1`
-/

namespace A368450.P11232560947336532037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A122797 ((3 * n : ℤ) * a (n - 1)).toNat

end

end A368450.P11232560947336532037

/-!
# A368451: Expansion of e.g.f. exp(-x) / (1 + log(1 - 2*x)/2).

The programs for A368451, there is no canonical definition to state claims against.
-/

/-! ## A368451.P10809354118904932537

`xor(A014306(3*n+4), A052382(A246527(n)))`
-/

namespace A368451.P10809354118904932537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A014306 (3 * n + 4)) (A052382 (A246527 n).toNat)

end

end A368451.P10809354118904932537

/-!
# A368452: Expansion of e.g.f. exp(-x) / (1 + log(1 - 3*x)/3).

The programs for A368452, there is no canonical definition to state claims against.
-/

/-! ## A368452.P13229329877593056541

`A105515(xor(6, A031971(n+1)))`
-/

namespace A368452.P13229329877593056541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105515 (Int.xor 6 (A031971 (n + 1))).toNat

end

end A368452.P13229329877593056541

/-!
# A368453: Expansion of e.g.f. 3*exp(x) / (4 - exp(3*x)).

The programs for A368453, there is no canonical definition to state claims against.
-/

/-! ## A368453.P14944876154217323606

`A173643(A123203(n+1))`
-/

namespace A368453.P14944876154217323606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173643 (A123203 (n + 1)).toNat

end

end A368453.P14944876154217323606

/-!
# A368454: Expansion of e.g.f. 2*exp(-x) / (3 - exp(2*x)).

The programs for A368454, there is no canonical definition to state claims against.
-/

/-! ## A368454.P18284564213838938551

`A189919(n)-a(n-1)` with `a(0)=1`
-/

namespace A368454.P18284564213838938551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A189919 n - a (n - 1)

end

end A368454.P18284564213838938551

/-!
# A368455: Expansion of e.g.f. 3*exp(-x) / (4 - exp(3*x)).

The programs for A368455, there is no canonical definition to state claims against.
-/

/-! ## A368455.P14628395965736916658

`A005649(n)-A269725(A000079(n))`
-/

namespace A368455.P14628395965736916658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005649 n - A269725 (A000079 n).toNat

end

end A368455.P14628395965736916658

/-!
# A368457: a(n) = 2*(Bacher(n) - sigma(n)) + n + 1 = 2*(A368207(n) - A000203(n)) + n + 1.

The programs for A368457, there is no canonical definition to state claims against.
-/

/-! ## A368457.P8093192119559156259

`2*(A368207(n+1)-A000203(n+1))+n+1+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A368457.P8093192119559156259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A368207 (n + 1) - A000203 (n + 1)) + (n + 1 : ℤ) + 1

end

end A368457.P8093192119559156259

/-! ## A368457.P9026969252428041864

`2*(A368207(n+1)-A000203(n+1))+n+2`
-/

namespace A368457.P9026969252428041864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A368207 (n + 1) - A000203 (n + 1)) + (n + 2 : ℤ)

end

end A368457.P9026969252428041864

/-!
# A368458: Numbers k such that 2*(Bacher(k) - sigma(k)) + k + 1 > 0.

The programs for A368458, there is no canonical definition to state claims against.
-/

/-! ## A368458.P9782639586457538177

`lt[1, A368457(n+1)+1]+1`
-/

namespace A368458.P9782639586457538177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368457 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A368458.P9782639586457538177

/-! ## A368458.P5697079416915993068

`∩[A076271(n+1), A331913(n+1)]`
-/

namespace A368458.P5697079416915993068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076271 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331913 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A368458.P5697079416915993068

/-! ## A368458.P9546713673317863931

`A094548(a(n-1))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A368458.P9546713673317863931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  A094548 (a (n - 1)).toNat

end

end A368458.P9546713673317863931

/-!
# A368459: Numbers k such that 2*(Bacher(k) - sigma(k)) + k + 1 < 0.

The programs for A368459, there is no canonical definition to state claims against.
-/

/-! ## A368459.P16338348012811121650

`lt[or(1, n+2)²/8, A152061(n)+1]`
-/

namespace A368459.P16338348012811121650
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 2) ^ 2 : ℚ) / 8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152061 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℚ)) n

end

end A368459.P16338348012811121650

/-! ## A368459.P9696463959450324261

`lt[A151664(n), A018783(n)]`
-/

namespace A368459.P9696463959450324261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151664 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P9696463959450324261

/-! ## A368459.P1255194974437205029

`lt[A219032(n), A078898(n)]`
-/

namespace A368459.P1255194974437205029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219032 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P1255194974437205029

/-! ## A368459.P10747622804722523319

`lt[A081607(n), A331885(n)]`
-/

namespace A368459.P10747622804722523319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081607 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331885 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P10747622804722523319

/-! ## A368459.P292720964308820034

`lt[A001400(n), A018783(n)²]`
-/

namespace A368459.P292720964308820034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P292720964308820034

/-! ## A368459.P8488205086214664034

`lt[A048300(n), A018783(n)²]`
-/

namespace A368459.P8488205086214664034
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048300 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018783 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P8488205086214664034

/-! ## A368459.P10810221156085696899

`lt[A074458(n), A078898(n)²]`
-/

namespace A368459.P10810221156085696899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074458 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P10810221156085696899

/-! ## A368459.P2745916060770993212

`lt[A007413(n+1), A078898(n)]`
-/

namespace A368459.P2745916060770993212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P2745916060770993212

/-! ## A368459.P6195334732610917564

`lt[A006446(n+1), A103314(n)]`
-/

namespace A368459.P6195334732610917564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006446 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103314 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P6195334732610917564

/-! ## A368459.P1403323336438516833

`lt[A006446(n+1), A152061(n)]`
-/

namespace A368459.P1403323336438516833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006446 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152061 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A368459.P1403323336438516833

/-!
# A368461: a(n) is the number of unlabeled planar modular lattices on n nodes.

The programs for A368461, there is no canonical definition to state claims against.
-/

/-! ## A368461.P12671570981327439786

`floor(root((n+1)*A369834(n), 3))`
-/

namespace A368461.P12671570981327439786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 1 : ℤ) * A369834 n : ℝ) ^ (1 / (3 : ℝ))⌋

end

end A368461.P12671570981327439786

/-! ## A368461.P14906145528111238438

`A082447(A287892(n))`
-/

namespace A368461.P14906145528111238438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082447 (A287892 n).toNat

end

end A368461.P14906145528111238438

/-! ## A368461.P6617853001452703573

`A400220(A289599(n))`
-/

namespace A368461.P6617853001452703573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400220 (A289599 n).toNat

end

end A368461.P6617853001452703573

/-! ## A368461.P7790263551849946297

`A055086(∑[A119611(n)]-n)`
-/

namespace A368461.P7790263551849946297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)).toNat

end

end A368461.P7790263551849946297

/-! ## A368461.P15799044231203438624

`A046155(A400313(n)+A000085(n))`
-/

namespace A368461.P15799044231203438624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046155 (A400313 n + A000085 n).toNat

end

end A368461.P15799044231203438624

/-!
# A368463: Parity of the iterates of the Christmas tree pattern map (A367508), read by rows.

The programs for A368463, there is no canonical definition to state claims against.
-/

/-! ## A368463.P13502135824456457107

`A367508(n+1)%2`
-/

namespace A368463.P13502135824456457107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367508 (n + 1)) 2

end

end A368463.P13502135824456457107

/-! ## A368463.P12789194721078975530

`A367562(1+n)%2`
-/

namespace A368463.P12789194721078975530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A367562 (1 + n)) 2

end

end A368463.P12789194721078975530

/-! ## A368463.P4275692017597434849

`A368427(2+n)%2`
-/

namespace A368463.P4275692017597434849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A368427 (2 + n)) 2

end

end A368463.P4275692017597434849

/-! ## A368463.P14012916417635830257

`A000035(A367562(n+1))`
-/

namespace A368463.P14012916417635830257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A367562 (n + 1)).toNat

end

end A368463.P14012916417635830257

/-! ## A368463.P12943984015994669764

`and(A054977(n), A367508(n+1))`
-/

namespace A368463.P12943984015994669764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054977 n) (A367508 (n + 1))

end

end A368463.P12943984015994669764

/-! ## A368463.P1021806879434852964

`and(A054977(n), A367562(n+1))`
-/

namespace A368463.P1021806879434852964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A054977 n) (A367562 (n + 1))

end

end A368463.P1021806879434852964

/-! ## A368463.P3568173426103946860

`and(A057427(n), A367508(n+1))`
-/

namespace A368463.P3568173426103946860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057427 n) (A367508 (n + 1))

end

end A368463.P3568173426103946860

/-! ## A368463.P9625021574330835509

`and(A057427(n), A367562(n+1))`
-/

namespace A368463.P9625021574330835509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A057427 n) (A367562 (n + 1))

end

end A368463.P9625021574330835509

/-! ## A368463.P6243219956004055078

`and(A077860(n), A367562(n+1))`
-/

namespace A368463.P6243219956004055078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A077860 n) (A367562 (n + 1))

end

end A368463.P6243219956004055078

/-! ## A368463.P645399303827490286

`and(A000051(n), A367562(n+1))`
-/

namespace A368463.P645399303827490286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000051 n) (A367562 (n + 1))

end

end A368463.P645399303827490286

/-! ## A368463.P8220385578806453143

`and(A082605(n), A367562(n+1))`
-/

namespace A368463.P8220385578806453143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082605 n) (A367562 (n + 1))

end

end A368463.P8220385578806453143

/-! ## A368463.P6203664437804854014

`and(A083318(n), A367562(n+1))`
-/

namespace A368463.P6203664437804854014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083318 n) (A367562 (n + 1))

end

end A368463.P6203664437804854014

/-! ## A368463.P1767189520634624815

`and(A048578(n), A367562(n+1))`
-/

namespace A368463.P1767189520634624815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A048578 n) (A367562 (n + 1))

end

end A368463.P1767189520634624815

/-! ## A368463.P6201117593179001793

`and(A020737(n), A367508(n+1))`
-/

namespace A368463.P6201117593179001793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020737 n) (A367508 (n + 1))

end

end A368463.P6201117593179001793

/-! ## A368463.P2698441997433629987

`and(A020737(n), A367562(n+1))`
-/

namespace A368463.P2698441997433629987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A020737 n) (A367562 (n + 1))

end

end A368463.P2698441997433629987

/-! ## A368463.P13737900995610669800

`and(A083575(n), A367562(n+1))`
-/

namespace A368463.P13737900995610669800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083575 n) (A367562 (n + 1))

end

end A368463.P13737900995610669800

/-! ## A368463.P16175226544853625735

`and(A083686(n), A367562(n+1))`
-/

namespace A368463.P16175226544853625735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083686 n) (A367562 (n + 1))

end

end A368463.P16175226544853625735

/-! ## A368463.P15155781985382191316

`and(A083683(n), A367562(n+1))`
-/

namespace A368463.P15155781985382191316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083683 n) (A367562 (n + 1))

end

end A368463.P15155781985382191316

/-! ## A368463.P2041068483274291744

`and(A035089(n), A367562(n+1))`
-/

namespace A368463.P2041068483274291744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A035089 n) (A367562 (n + 1))

end

end A368463.P2041068483274291744

/-! ## A368463.P3394143882655524295

`and(A195744(n), A367562(n+1))`
-/

namespace A368463.P3394143882655524295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A195744 n) (A367562 (n + 1))

end

end A368463.P3394143882655524295

/-!
# A368464: Number of odd terms in each row of the iterates of the Christmas tree pattern map (A367508).

The programs for A368464, there is no canonical definition to state claims against.
-/

/-! ## A368464.P10755657234611754574

`A363718(n+1)-A368465(n+1)`
-/

namespace A368464.P10755657234611754574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363718 (n + 1) - A368465 (n + 1)

end

end A368464.P10755657234611754574

/-! ## A368464.P17627883701791484479

`and(A053610(n+1), A152773(A296245(n)))`
-/

namespace A368464.P17627883701791484479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053610 (n + 1)) (A152773 (A296245 n).toNat)

end

end A368464.P17627883701791484479

/-! ## A368464.P18078195347022658271

`xor(A103516(A000129(n)), A132747(n+1))`
-/

namespace A368464.P18078195347022658271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A103516 (A000129 n).toNat) (A132747 (n + 1))

end

end A368464.P18078195347022658271

/-! ## A368464.P9129913666303215559

`and(A053610(n+1), A090387(A002805(n+1)))`
-/

namespace A368464.P9129913666303215559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053610 (n + 1)) (A090387 (A002805 (n + 1)).toNat)

end

end A368464.P9129913666303215559

/-! ## A368464.P13887517808064713444

`and(A190704(A356603(2*(n+2))), A279825(n))`
-/

namespace A368464.P13887517808064713444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A190704 (A356603 (2 * (n + 2))).toNat) (A279825 n)

end

end A368464.P13887517808064713444

/-!
# A368465: Number of even terms in each row of the iterates of the Christmas tree pattern map (A367508).

The programs for A368465, there is no canonical definition to state claims against.
-/

/-! ## A368465.P11386029907497652529

`A363718(1+n)-A368464(n+1)`
-/

namespace A368465.P11386029907497652529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363718 (1 + n) - A368464 (n + 1)

end

end A368465.P11386029907497652529

/-! ## A368465.P5959592888193668809

`A124010(A256718(n)+12)`
-/

namespace A368465.P5959592888193668809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124010 (A256718 n + 12).toNat

end

end A368465.P5959592888193668809

/-! ## A368465.P5577185964631597892

`gcd(A016897(A288039(n)), A193924(n))`
-/

namespace A368465.P5577185964631597892
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016897 (A288039 n).toNat) (A193924 n)

end

end A368465.P5577185964631597892

/-! ## A368465.P8029075515282758585

`A053797(A029910(n+1)+A000032(n))`
-/

namespace A368465.P8029075515282758585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053797 (A029910 (n + 1) + A000032 n).toNat

end

end A368465.P8029075515282758585

/-! ## A368465.P3125708503909708017

`A381440(A226874(n)+A131110(n+1))`
-/

namespace A368465.P3125708503909708017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381440 (A226874 n + A131110 (n + 1)).toNat

end

end A368465.P3125708503909708017

/-!
# A368466: a(n) = Sum_{k=0..n} 2^k * k^n.

The programs for A368466, the canonical program `A368466.P2700755334903473494` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368466 has offset 0).

The definition of A368466 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, 2^#*#^n]` (program `A368466.P2700755334903473494`, by `A368466.P2700755334903473494.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A368466.P2700755334903473494

`∑{#}[n, 2^#*#^n]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368466

/-- `∑{#}[n, 2^#*#^n]` -/
def P2700755334903473494.Spec : Prop :=
  ∀ n, (P2700755334903473494.a n : ℤ) = A368466 n

theorem P2700755334903473494.correct : P2700755334903473494.Spec := by
  intro n
  simp only [A368466]

end A368466

/-!
# A368467: a(n) = Sum_{k=0..n} (-1)^k * binomial(2*n,k) * binomial(4*n,n-k).

The programs for A368467, the canonical program `A368467.P5889075464539034552` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368467 has offset 0).

The definition of A368467 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(2*n, #)*C(4*n, n-#)]` (program `A368467.P5889075464539034552`, by `A368467.P5889075464539034552.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A368467.P5889075464539034552

`∑{#}[n, (-1)^#*C(2*n, #)*C(4*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368467

/-- `∑{#}[n, (-1)^#*C(2*n, #)*C(4*n, n-#)]` -/
def P5889075464539034552.Spec : Prop :=
  ∀ n, P5889075464539034552.a n = A368467 n

theorem P5889075464539034552.correct : P5889075464539034552.Spec := by
  intro n
  simp only [A368467]

end A368467

/-!
# A368468: a(n) is the number of exponentially odd divisors of the n-th exponentially odd number.

The programs for A368468, the canonical program `A368468.P2584022470948144189` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368468 has offset 1).

The definition of A368468 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A268335, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A368468.P2584022470948144189

`A322483(A268335(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A368468

/-- `A322483(A268335(n+1))` -/
def P2584022470948144189.Spec : Prop :=
  ∀ n, P2584022470948144189.a n = A368468 (n + 1)

theorem P2584022470948144189.correct : P2584022470948144189.Spec := by
  intro n
  simp only [A368468, Nat.add_sub_cancel]

end A368468

/-! ## A368468.P7445834833012049095

`∏{e}[A367407(1+n), #+1]`
-/

namespace A368468.P7445834833012049095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367407 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A368468.P7445834833012049095

namespace A368468

/-- `∏{e}[A367407(1+n), #+1]` -/
def P7445834833012049095.Spec : Prop :=
  ∀ n, (P7445834833012049095.a n : ℤ) = A368468 (n + 1)

end A368468

/-! ## A368468.P11717273190051150068

`A000005(A367407(1+n))`
-/

namespace A368468.P11717273190051150068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A367407 (1 + n)).toNat

end

end A368468.P11717273190051150068

namespace A368468

/-- `A000005(A367407(1+n))` -/
def P11717273190051150068.Spec : Prop :=
  ∀ n, P11717273190051150068.a n = A368468 (n + 1)

end A368468

/-! ## A368468.P13322955328165759643

`A368470(A268335(1+n))`
-/

namespace A368468.P13322955328165759643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368470 (A268335 (1 + n)).toNat

end

end A368468.P13322955328165759643

namespace A368468

/-- `A368470(A268335(1+n))` -/
def P13322955328165759643.Spec : Prop :=
  ∀ n, P13322955328165759643.a n = A368468 (n + 1)

end A368468

/-! ## A368468.P17182658701418915431

`A366901(sqrt(A374458(1+n)))`
-/

namespace A368468.P17182658701418915431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366901 (SequenceMachineLib.roundAway (Real.sqrt (A374458 (1 + n) : ℝ))).toNat

end

end A368468.P17182658701418915431

namespace A368468

/-- `A366901(sqrt(A374458(1+n)))` -/
def P17182658701418915431.Spec : Prop :=
  ∀ n, P17182658701418915431.a n = A368468 (n + 1)

end A368468

/-! ## A368468.P1760709844540524271

`A368977(record[A350389(n+1)])`
-/

namespace A368468.P1760709844540524271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368977 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A368468.P1760709844540524271

namespace A368468

/-- `A368977(record[A350389(n+1)])` -/
def P1760709844540524271.Spec : Prop :=
  ∀ n, P1760709844540524271.a n = A368468 (n + 1)

end A368468

/-! ## A368468.P8306856435772419973

`A365551(A268335(2*n+1-n))`
-/

namespace A368468.P8306856435772419973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365551 (A268335 (2 * n + 1 - n)).toNat

end

end A368468.P8306856435772419973

namespace A368468

/-- `A365551(A268335(2*n+1-n))` -/
def P8306856435772419973.Spec : Prop :=
  ∀ n, P8306856435772419973.a n = A368468 (n + 1)

end A368468

/-! ## A368468.P4147474686707808695

`A046951(A367406(n+1))`
-/

namespace A368468.P4147474686707808695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A367406 (n + 1)).toNat

end

end A368468.P4147474686707808695

namespace A368468

/-- `A046951(A367406(n+1))` -/
def P4147474686707808695.Spec : Prop :=
  ∀ n, P4147474686707808695.a n = A368468 (n + 1)

end A368468

/-! ## A368468.P13784077075117729696

`A365491(A374458(n+1))`
-/

namespace A368468.P13784077075117729696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365491 (A374458 (n + 1)).toNat

end

end A368468.P13784077075117729696

namespace A368468

/-- `A365491(A374458(n+1))` -/
def P13784077075117729696.Spec : Prop :=
  ∀ n, P13784077075117729696.a n = A368468 (n + 1)

end A368468

/-! ## A368468.P5529766467560194705

`A372380(A268335(n+1)²)`
-/

namespace A368468.P5529766467560194705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372380 (A268335 (n + 1) ^ 2).toNat

end

end A368468.P5529766467560194705

namespace A368468

/-- `A372380(A268335(n+1)²)` -/
def P5529766467560194705.Spec : Prop :=
  ∀ n, P5529766467560194705.a n = A368468 (n + 1)

end A368468

/-!
# A368469: a(n) is the sum of exponentially odd divisors of the n-th exponentially odd number.

The programs for A368469, the canonical program `A368469.P12995681979237792953` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368469 has offset 1).

The definition of A368469 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A268335, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A368469.P12995681979237792953

`A033634(A268335(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A368469

/-- `A033634(A268335(n+1))` -/
def P12995681979237792953.Spec : Prop :=
  ∀ n, P12995681979237792953.a n = A368469 (n + 1)

theorem P12995681979237792953.correct : P12995681979237792953.Spec := by
  intro n
  simp only [A368469, Nat.add_sub_cancel]

end A368469

/-! ## A368469.P8845302473994753563

`A380322(A367407(n+1))`
-/

namespace A368469.P8845302473994753563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380322 (A367407 (n + 1)).toNat

end

end A368469.P8845302473994753563

namespace A368469

/-- `A380322(A367407(n+1))` -/
def P8845302473994753563.Spec : Prop :=
  ∀ n, P8845302473994753563.a n = A368469 (n + 1)

end A368469

/-! ## A368469.P5736112640753126680

`A368471(A268335(2*n+1-n))`
-/

namespace A368469.P5736112640753126680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368471 (A268335 (2 * n + 1 - n)).toNat

end

end A368469.P5736112640753126680

namespace A368469

/-- `A368471(A268335(2*n+1-n))` -/
def P5736112640753126680.Spec : Prop :=
  ∀ n, P5736112640753126680.a n = A368469 (n + 1)

end A368469

/-! ## A368469.P9726482065322677871

`A390372(A331737(A268335(n+1)²))`
-/

namespace A368469.P9726482065322677871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390372 (A331737 (A268335 (n + 1) ^ 2).toNat).toNat

end

end A368469.P9726482065322677871

namespace A368469

/-- `A390372(A331737(A268335(n+1)²))` -/
def P9726482065322677871.Spec : Prop :=
  ∀ n, P9726482065322677871.a n = A368469 (n + 1)

end A368469

/-! ## A368469.P13696459762671899409

`A365334(A367406(n+1))`
-/

namespace A368469.P13696459762671899409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365334 (A367406 (n + 1)).toNat

end

end A368469.P13696459762671899409

namespace A368469

/-- `A365334(A367406(n+1))` -/
def P13696459762671899409.Spec : Prop :=
  ∀ n, P13696459762671899409.a n = A368469 (n + 1)

end A368469

/-! ## A368469.P4014669934977051913

`A365336(A374458(n+1))`
-/

namespace A368469.P4014669934977051913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365336 (A374458 (n + 1)).toNat

end

end A368469.P4014669934977051913

namespace A368469

/-- `A365336(A374458(n+1))` -/
def P4014669934977051913.Spec : Prop :=
  ∀ n, P4014669934977051913.a n = A368469 (n + 1)

end A368469

/-!
# A368470: a(n) is the number of exponentially odd divisors of the largest unitary divisor of n that is an exponentially odd number (A268335).

The programs for A368470, the canonical program `A368470.P5926755419945979817` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368470 has offset 1).

The definition of A368470 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A368470.P12597230386499803295

`∏{e}[A071975(1+n), #+1]`
-/

namespace A368470.P12597230386499803295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A368470.P12597230386499803295

namespace A368470

/-- `∏{e}[A071975(1+n), #+1]` -/
def P12597230386499803295.Spec : Prop :=
  ∀ n, (P12597230386499803295.a n : ℤ) = A368470 (n + 1)

end A368470

/-! ## A368470.P5666487853629119976

`∏{e}[n+1, ceil(#/2)+1]/A367987(n+1)`
-/

namespace A368470.P5666487853629119976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), (⌈(Nat.factorization (f1 n) p : ℚ) / 2⌉ + 1) : ℤ) : ℚ) / (A367987 (n + 1) : ℚ)

end

end A368470.P5666487853629119976

namespace A368470

/-- `∏{e}[n+1, ceil(#/2)+1]/A367987(n+1)` -/
def P5666487853629119976.Spec : Prop :=
  ∀ n, P5666487853629119976.a n = (A368470 (n + 1) : ℚ)

end A368470

/-! ## A368470.P9105446496379455256

`A000005(A071975(1+n))`
-/

namespace A368470.P9105446496379455256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A071975 (1 + n)).toNat

end

end A368470.P9105446496379455256

namespace A368470

/-- `A000005(A071975(1+n))` -/
def P9105446496379455256.Spec : Prop :=
  ∀ n, P9105446496379455256.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P6374143343512975893

`A322483(A350389(1+n))`
-/

namespace A368470.P6374143343512975893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 (A350389 (1 + n)).toNat

end

end A368470.P6374143343512975893

namespace A368470

/-- `A322483(A350389(1+n))` -/
def P6374143343512975893.Spec : Prop :=
  ∀ n, P6374143343512975893.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P2215381467781795703

`A368977(A350389(n+1))`
-/

namespace A368470.P2215381467781795703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368977 (A350389 (n + 1)).toNat

end

end A368470.P2215381467781795703

namespace A368470

/-- `A368977(A350389(n+1))` -/
def P2215381467781795703.Spec : Prop :=
  ∀ n, P2215381467781795703.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P13411250624565266763

`A032741(A071975(n+1))+1`
-/

namespace A368470.P13411250624565266763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032741 (A071975 (n + 1)).toNat + 1

end

end A368470.P13411250624565266763

namespace A368470

/-- `A032741(A071975(n+1))+1` -/
def P13411250624565266763.Spec : Prop :=
  ∀ n, P13411250624565266763.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P12431145848218158251

`∑{d}[A350389(n+1), A295316(#)]`
-/

namespace A368470.P12431145848218158251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A295316 d

end

end A368470.P12431145848218158251

namespace A368470

/-- `∑{d}[A350389(n+1), A295316(#)]` -/
def P12431145848218158251.Spec : Prop :=
  ∀ n, P12431145848218158251.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P5926755419945979817

`A322483(n+1)/A367987(n+1)`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A368470

/-- `A322483(n+1)/A367987(n+1)` -/
def P5926755419945979817.Spec : Prop :=
  ∀ n, P5926755419945979817.a n = (A368470 (n + 1) : ℚ)

end A368470

/-! ## A368470.P17614965405031848016

`A366901((n+1)/A350388(n+1))`
-/

namespace A368470.P17614965405031848016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366901 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A350388 (n + 1) : ℚ))).toNat

end

end A368470.P17614965405031848016

namespace A368470

/-- `A366901((n+1)/A350388(n+1))` -/
def P17614965405031848016.Spec : Prop :=
  ∀ n, P17614965405031848016.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P10382566828942630213

`A183063(2*A071975(n+1))`
-/

namespace A368470.P10382566828942630213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183063 (2 * A071975 (n + 1)).toNat

end

end A368470.P10382566828942630213

namespace A368470

/-- `A183063(2*A071975(n+1))` -/
def P10382566828942630213.Spec : Prop :=
  ∀ n, P10382566828942630213.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P17259216502273736647

`A367987(A011262(n+1))`
-/

namespace A368470.P17259216502273736647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367987 (A011262 (n + 1)).toNat

end

end A368470.P17259216502273736647

namespace A368470

/-- `A367987(A011262(n+1))` -/
def P17259216502273736647.Spec : Prop :=
  ∀ n, P17259216502273736647.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P6438437484605135805

`∑{d}[A071975(n+1), A071975(#²)]`
-/

namespace A368470.P6438437484605135805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A071975 (d ^ 2)

end

end A368470.P6438437484605135805

namespace A368470

/-- `∑{d}[A071975(n+1), A071975(#²)]` -/
def P6438437484605135805.Spec : Prop :=
  ∀ n, P6438437484605135805.a n = A368470 (n + 1)

end A368470

/-! ## A368470.P8167389166578009627

`A392628(A372379(A350389(n+1)²))`
-/

namespace A368470.P8167389166578009627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392628 (A372379 (A350389 (n + 1) ^ 2).toNat).toNat

end

end A368470.P8167389166578009627

namespace A368470

/-- `A392628(A372379(A350389(n+1)²))` -/
def P8167389166578009627.Spec : Prop :=
  ∀ n, P8167389166578009627.a n = A368470 (n + 1)

end A368470

/-!
# A368471: a(n) is the sum of exponentially odd divisors of the largest unitary divisor of n that is an exponentially odd number (A268335).

The programs for A368471, the canonical program `A368471.P8379948987742590772` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368471 has offset 1).

The definition of A368471 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A350389, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A368471.P8379948987742590772

`A033634(A350389(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A368471

/-- `A033634(A350389(n+1))` -/
def P8379948987742590772.Spec : Prop :=
  ∀ n, P8379948987742590772.a n = A368471 (n + 1)

theorem P8379948987742590772.correct : P8379948987742590772.Spec := by
  intro n
  simp only [A368471, Nat.add_sub_cancel]

end A368471

/-! ## A368471.P1024036667365422785

`A380322(A071975(1+n))`
-/

namespace A368471.P1024036667365422785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380322 (A071975 (1 + n)).toNat

end

end A368471.P1024036667365422785

namespace A368471

/-- `A380322(A071975(1+n))` -/
def P1024036667365422785.Spec : Prop :=
  ∀ n, P1024036667365422785.a n = A368471 (n + 1)

end A368471

/-! ## A368471.P17445571320475305217

`∑{d}[A071975(n+1), A102631(#)]`
-/

namespace A368471.P17445571320475305217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A102631 d

end

end A368471.P17445571320475305217

namespace A368471

/-- `∑{d}[A071975(n+1), A102631(#)]` -/
def P17445571320475305217.Spec : Prop :=
  ∀ n, P17445571320475305217.a n = A368471 (n + 1)

end A368471

/-! ## A368471.P15187419635690828479

`A390372(A350389(2*n+1-n))`
-/

namespace A368471.P15187419635690828479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390372 (A350389 (2 * n + 1 - n)).toNat

end

end A368471.P15187419635690828479

namespace A368471

/-- `A390372(A350389(2*n+1-n))` -/
def P15187419635690828479.Spec : Prop :=
  ∀ n, P15187419635690828479.a n = A368471 (n + 1)

end A368471

/-! ## A368471.P6774238524283077447

`A033634(n+1)/A033634(A350388(n+1))`
-/

namespace A368471.P6774238524283077447
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033634 (n + 1) : ℚ) / (A033634 (A350388 (n + 1)).toNat : ℚ)

end

end A368471.P6774238524283077447

namespace A368471

/-- `A033634(n+1)/A033634(A350388(n+1))` -/
def P6774238524283077447.Spec : Prop :=
  ∀ n, P6774238524283077447.a n = (A368471 (n + 1) : ℚ)

end A368471

/-! ## A368471.P7477579756177127580

`gcd(A033634((n+1)*∏{p}[n+1, #]), A033634(n+1))`
-/

namespace A368471.P7477579756177127580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A033634 ((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p))) (A033634 (n + 1))

end

end A368471.P7477579756177127580

namespace A368471

/-- `gcd(A033634((n+1)*∏{p}[n+1, #]), A033634(n+1))` -/
def P7477579756177127580.Spec : Prop :=
  ∀ n, (P7477579756177127580.a n : ℤ) = A368471 (n + 1)

end A368471

/-! ## A368471.P9764518285154601676

`∑{d}[A071975(n+1), A350390(#²)]`
-/

namespace A368471.P9764518285154601676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A350390 (d ^ 2)

end

end A368471.P9764518285154601676

namespace A368471

/-- `∑{d}[A071975(n+1), A350390(#²)]` -/
def P9764518285154601676.Spec : Prop :=
  ∀ n, P9764518285154601676.a n = A368471 (n + 1)

end A368471

/-!
# A368472: Product of exponents of prime factorization of the exponentially odd numbers.

The programs for A368472, the canonical program `A368472.P18282956041258009745` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368472 has offset 1).

The definition of A368472 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A268335, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A368472.P18282956041258009745

`A005361(A268335(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A368472

/-- `A005361(A268335(n+1))` -/
def P18282956041258009745.Spec : Prop :=
  ∀ n, P18282956041258009745.a n = A368472 (n + 1)

theorem P18282956041258009745.correct : P18282956041258009745.Spec := by
  intro n
  simp only [A368472, Nat.add_sub_cancel]

end A368472

/-! ## A368472.P15857763002932294796

`∏{e}[A268335(1+n), #]`
-/

namespace A368472.P15857763002932294796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268335 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368472.P15857763002932294796

namespace A368472

/-- `∏{e}[A268335(1+n), #]` -/
def P15857763002932294796.Spec : Prop :=
  ∀ n, (P15857763002932294796.a n : ℤ) = A368472 (n + 1)

end A368472

/-! ## A368472.P159302835251344589

`∏{e}[sqrt(A374458(1+n)), #]`
-/

namespace A368472.P159302835251344589
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A374458 (1 + n) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A368472.P159302835251344589

namespace A368472

/-- `∏{e}[sqrt(A374458(1+n)), #]` -/
def P159302835251344589.Spec : Prop :=
  ∀ n, (P159302835251344589.a n : ℤ) = A368472 (n + 1)

end A368472

/-! ## A368472.P1597097517860040296

`∏{e}[record[A331737(1+n)], #]`
-/

namespace A368472.P1597097517860040296
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331737 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368472.P1597097517860040296

namespace A368472

/-- `∏{e}[record[A331737(1+n)], #]` -/
def P1597097517860040296.Spec : Prop :=
  ∀ n, (P1597097517860040296.a n : ℤ) = A368472 (n + 1)

end A368472

/-! ## A368472.P5600668780826325659

`A000005(A367418(n+1))`
-/

namespace A368472.P5600668780826325659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A367418 (n + 1)).toNat

end

end A368472.P5600668780826325659

namespace A368472

/-- `A000005(A367418(n+1))` -/
def P5600668780826325659.Spec : Prop :=
  ∀ n, P5600668780826325659.a n = A368472 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5600668780826325659.correct : P5600668780826325659.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A368472] [A368472.P5600668780826325659.a, A368472.P18282956041258009745.a] [A000005, A000005.P16091521709108585461.a, A005361, A005361.P7238185687981551187.a, A268335, A268335.P4274380777141590488.f1, A268335.P4274380777141590488.f2, A268335.P4274380777141590488.a, A367418, A367418.P8234545043169317715.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A295316, A295316.P1217032388411146580.a, A367417, A367417.P18277504886847390025.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a]

end A368472

/-! ## A368472.P15195748115031910832

`filter[A005361(n+1), A000035(#)]`
-/

namespace A368472.P15195748115031910832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A368472.P15195748115031910832

namespace A368472

/-- `filter[A005361(n+1), A000035(#)]` -/
def P15195748115031910832.Spec : Prop :=
  ∀ n, P15195748115031910832.a n = A368472 (n + 1)

end A368472

/-! ## A368472.P13312398541936460240

`∏{e}[record[A350389(n+1)], #]`
-/

namespace A368472.P13312398541936460240
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350389 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368472.P13312398541936460240

namespace A368472

/-- `∏{e}[record[A350389(n+1)], #]` -/
def P13312398541936460240.Spec : Prop :=
  ∀ n, (P13312398541936460240.a n : ℤ) = A368472 (n + 1)

end A368472

/-! ## A368472.P342911441332506155

`∏{e}[record[A350390(n+1)], #]`
-/

namespace A368472.P342911441332506155
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350390 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368472.P342911441332506155

namespace A368472

/-- `∏{e}[record[A350390(n+1)], #]` -/
def P342911441332506155.Spec : Prop :=
  ∀ n, (P342911441332506155.a n : ℤ) = A368472 (n + 1)

end A368472

/-! ## A368472.P10209210432209003087

`A370079(A268335(2*n+1-n))`
-/

namespace A368472.P10209210432209003087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370079 (A268335 (2 * n + 1 - n)).toNat

end

end A368472.P10209210432209003087

namespace A368472

/-- `A370079(A268335(2*n+1-n))` -/
def P10209210432209003087.Spec : Prop :=
  ∀ n, P10209210432209003087.a n = A368472 (n + 1)

end A368472

/-! ## A368472.P13389157697338229183

`∏{e}[A367406(n+1), #-1]`
-/

namespace A368472.P13389157697338229183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - 1)

end

end A368472.P13389157697338229183

namespace A368472

/-- `∏{e}[A367406(n+1), #-1]` -/
def P13389157697338229183.Spec : Prop :=
  ∀ n, P13389157697338229183.a n = A368472 (n + 1)

end A368472

/-!
# A368473: Product of exponents of prime factorization of the exponentially 2^n-numbers (A138302).

The programs for A368473, the canonical program `A368473.P11836645701216829903` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368473 has offset 1).

The definition of A368473 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A138302, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A368473.P11836645701216829903

`A005361(A138302(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A368473

/-- `A005361(A138302(n+1))` -/
def P11836645701216829903.Spec : Prop :=
  ∀ n, P11836645701216829903.a n = A368473 (n + 1)

theorem P11836645701216829903.correct : P11836645701216829903.Spec := by
  intro n
  simp only [A368473, Nat.add_sub_cancel]

end A368473

/-! ## A368473.P2066405879546688982

`2^A372505(1+n)`
-/

namespace A368473.P2066405879546688982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A372505 (1 + n) : ℤ)

end

end A368473.P2066405879546688982

namespace A368473

/-- `2^A372505(1+n)` -/
def P2066405879546688982.Spec : Prop :=
  ∀ n, P2066405879546688982.a n = (A368473 (n + 1) : ℚ)

end A368473

/-! ## A368473.P9818609150570146542

`∏{e}[A138302(1+n), #]`
-/

namespace A368473.P9818609150570146542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138302 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368473.P9818609150570146542

namespace A368473

/-- `∏{e}[A138302(1+n), #]` -/
def P9818609150570146542.Spec : Prop :=
  ∀ n, (P9818609150570146542.a n : ℤ) = A368473 (n + 1)

end A368473

/-! ## A368473.P17633451742963449622

`∏{e}[sqrt(A369567(n+1)), #]`
-/

namespace A368473.P17633451742963449622
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A369567 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A368473.P17633451742963449622

namespace A368473

/-- `∏{e}[sqrt(A369567(n+1)), #]` -/
def P17633451742963449622.Spec : Prop :=
  ∀ n, (P17633451742963449622.a n : ℤ) = A368473 (n + 1)

end A368473

/-! ## A368473.P2177835348637482860

`∏{e}[record[A270418(n+1)], #]`
-/

namespace A368473.P2177835348637482860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270418 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368473.P2177835348637482860

namespace A368473

/-- `∏{e}[record[A270418(n+1)], #]` -/
def P2177835348637482860.Spec : Prop :=
  ∀ n, (P2177835348637482860.a n : ℤ) = A368473 (n + 1)

end A368473

/-! ## A368473.P10974665011977958635

`filter[A005361(n+1), A000120(#)]`
-/

namespace A368473.P10974665011977958635
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000120 (f1 j).toNat = 1) n)

end

end A368473.P10974665011977958635

namespace A368473

/-- `filter[A005361(n+1), A000120(#)]` -/
def P10974665011977958635.Spec : Prop :=
  ∀ n, P10974665011977958635.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P10457475350092727011

`filter[A005361(n+1), A000265(#)]`
-/

namespace A368473.P10457475350092727011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000265 (f1 j).toNat = 1) n)

end

end A368473.P10457475350092727011

namespace A368473

/-- `filter[A005361(n+1), A000265(#)]` -/
def P10457475350092727011.Spec : Prop :=
  ∀ n, P10457475350092727011.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P4060628216433396763

`filter[A005361(n+1), A076141(#)]`
-/

namespace A368473.P4060628216433396763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A076141 (f1 j).toNat = 1) n)

end

end A368473.P4060628216433396763

namespace A368473

/-- `filter[A005361(n+1), A076141(#)]` -/
def P4060628216433396763.Spec : Prop :=
  ∀ n, P4060628216433396763.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P85100096202244981

`filter[A382787(n+1), A010055(#)]`
-/

namespace A368473.P85100096202244981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382787 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010055 (f1 j).toNat = 1) n)

end

end A368473.P85100096202244981

namespace A368473

/-- `filter[A382787(n+1), A010055(#)]` -/
def P85100096202244981.Spec : Prop :=
  ∀ n, P85100096202244981.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P4842012299441542163

`filter[A382787(n+1), A010060(#)]`
-/

namespace A368473.P4842012299441542163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382787 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010060 (f1 j).toNat = 1) n)

end

end A368473.P4842012299441542163

namespace A368473

/-- `filter[A382787(n+1), A010060(#)]` -/
def P4842012299441542163.Spec : Prop :=
  ∀ n, P4842012299441542163.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P766932384353218516

`filter[A382787(n+1), A011751(#)]`
-/

namespace A368473.P766932384353218516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382787 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011751 (f1 j).toNat = 1) n)

end

end A368473.P766932384353218516

namespace A368473

/-- `filter[A382787(n+1), A011751(#)]` -/
def P766932384353218516.Spec : Prop :=
  ∀ n, P766932384353218516.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P15769798094617035971

`filter[A382787(n+1), A053866(#)]`
-/

namespace A368473.P15769798094617035971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382787 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A053866 (f1 j).toNat = 1) n)

end

end A368473.P15769798094617035971

namespace A368473

/-- `filter[A382787(n+1), A053866(#)]` -/
def P15769798094617035971.Spec : Prop :=
  ∀ n, P15769798094617035971.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P8951447488738816388

`∏{e}[record[A367168(n+1)], #]`
-/

namespace A368473.P8951447488738816388
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367168 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368473.P8951447488738816388

namespace A368473

/-- `∏{e}[record[A367168(n+1)], #]` -/
def P8951447488738816388.Spec : Prop :=
  ∀ n, (P8951447488738816388.a n : ℤ) = A368473 (n + 1)

end A368473

/-! ## A368473.P6138626111674022466

`A368104(A138302(2*n+1-n))`
-/

namespace A368473.P6138626111674022466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368104 (A138302 (2 * n + 1 - n)).toNat

end

end A368473.P6138626111674022466

namespace A368473

/-- `A368104(A138302(2*n+1-n))` -/
def P6138626111674022466.Spec : Prop :=
  ∀ n, P6138626111674022466.a n = A368473 (n + 1)

end A368473

/-! ## A368473.P17524430439728798726

`A372331(lcm(2, A138302(n+1)))`
-/

namespace A368473.P17524430439728798726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372331 (Int.lcm 2 (A138302 (n + 1)))

end

end A368473.P17524430439728798726

namespace A368473

/-- `A372331(lcm(2, A138302(n+1)))` -/
def P17524430439728798726.Spec : Prop :=
  ∀ n, P17524430439728798726.a n = A368473 (n + 1)

end A368473

/-!
# A368474: Product of exponents of prime factorization of the numbers whose exponents in their prime power factorization are squares (A197680).

The programs for A368474, the canonical program `A368474.P7622636264866400950` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368474 has offset 1).

The definition of A368474 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A197680, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A368474.P7622636264866400950

`A005361(A197680(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A368474

/-- `A005361(A197680(n+1))` -/
def P7622636264866400950.Spec : Prop :=
  ∀ n, P7622636264866400950.a n = A368474 (n + 1)

theorem P7622636264866400950.correct : P7622636264866400950.Spec := by
  intro n
  simp only [A368474, Nat.add_sub_cancel]

end A368474

/-! ## A368474.P6750668405124982484

`∏{e}[A197680(1+n), #]`
-/

namespace A368474.P6750668405124982484
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197680 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368474.P6750668405124982484

namespace A368474

/-- `∏{e}[A197680(1+n), #]` -/
def P6750668405124982484.Spec : Prop :=
  ∀ n, (P6750668405124982484.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P2956305235154777787

`∏{e}[record[A386469(n+1)], #]`
-/

namespace A368474.P2956305235154777787
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386469 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368474.P2956305235154777787

namespace A368474

/-- `∏{e}[record[A386469(n+1)], #]` -/
def P2956305235154777787.Spec : Prop :=
  ∀ n, (P2956305235154777787.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P11389181432795403671

`∏{e}[eq[1, A049419(n+1)%2]+1, #]`
-/

namespace A368474.P11389181432795403671
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049419 (n + 1)) 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A368474.P11389181432795403671

namespace A368474

/-- `∏{e}[eq[1, A049419(n+1)%2]+1, #]` -/
def P11389181432795403671.Spec : Prop :=
  ∀ n, (P11389181432795403671.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P2266429737898227243

`∏{e}[record[A197774(n+1)²*(n+1)], #]`
-/

namespace A368474.P2266429737898227243
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197774 (n + 1) ^ 2 * (n + 1 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A368474.P2266429737898227243

namespace A368474

/-- `∏{e}[record[A197774(n+1)²*(n+1)], #]` -/
def P2266429737898227243.Spec : Prop :=
  ∀ n, (P2266429737898227243.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P4798880182377517902

`∏{e}[eq[1, A360112(A049419(n+1)+2)]+1, #]`
-/

namespace A368474.P4798880182377517902
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360112 (A049419 (n + 1) + 2).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A368474.P4798880182377517902

namespace A368474

/-- `∏{e}[eq[1, A360112(A049419(n+1)+2)]+1, #]` -/
def P4798880182377517902.Spec : Prop :=
  ∀ n, (P4798880182377517902.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P581657319349541457

`gcd(A018203(n), A369935(n+1))`
-/

namespace A368474.P581657319349541457
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A018203 n) (A369935 (n + 1))

end

end A368474.P581657319349541457

namespace A368474

/-- `gcd(A018203(n), A369935(n+1))` -/
def P581657319349541457.Spec : Prop :=
  ∀ n, (P581657319349541457.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P14100590181697579083

`gcd(A001792(n), A369935(n+1))`
-/

namespace A368474.P14100590181697579083
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001792 n) (A369935 (n + 1))

end

end A368474.P14100590181697579083

namespace A368474

/-- `gcd(A001792(n), A369935(n+1))` -/
def P14100590181697579083.Spec : Prop :=
  ∀ n, (P14100590181697579083.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P11134489432190267505

`C(A369935(n+1), A369935(A059268(n)))`
-/

namespace A368474.P11134489432190267505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A369935 (n + 1)).toNat (A369935 (A059268 n).toNat).toNat

end

end A368474.P11134489432190267505

namespace A368474

/-- `C(A369935(n+1), A369935(A059268(n)))` -/
def P11134489432190267505.Spec : Prop :=
  ∀ n, (P11134489432190267505.a n : ℤ) = A368474 (n + 1)

end A368474

/-! ## A368474.P15646437987692633471

`gcd(A001411(n), A369935(n+1))`
-/

namespace A368474.P15646437987692633471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001411 n) (A369935 (n + 1))

end

end A368474.P15646437987692633471

namespace A368474

/-- `gcd(A001411(n), A369935(n+1))` -/
def P15646437987692633471.Spec : Prop :=
  ∀ n, (P15646437987692633471.a n : ℤ) = A368474 (n + 1)

end A368474

/-!
# A368475: Expansion of o.g.f. (1-x)^5/((1-x)^5 - x^4).

The programs for A368475, the canonical program `A368475.P5535560034156191215` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368475 has offset 0).

The definition of A368475 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-5x+10x^2-10x^3+5x^4-x^5)/(1-5x+10x^2-10x^3+4x^4-x^5))` (program `A368475.P5535560034156191215`, by `A368475.P5535560034156191215.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A368475.P5535560034156191215

`ogf((1-5x+10x^2-10x^3+5x^4-x^5)/(1-5x+10x^2-10x^3+4x^4-x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368475

/-- `ogf((1-5x+10x^2-10x^3+5x^4-x^5)/(1-5x+10x^2-10x^3+4x^4-x^5))` -/
def P5535560034156191215.Spec : Prop :=
  ∀ n, P5535560034156191215.a n = A368475 n

theorem P5535560034156191215.correct : P5535560034156191215.Spec := by
  intro n
  simp only [A368475]

end A368475

/-! ## A368475.P8384433415462777700

`5*a(n-1)-10*a(n-2)+10*a(n-3)-4*a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=1, a(5)=5`
-/

namespace A368475.P8384433415462777700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 1, 5] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 4 * a (n - 4) + a (n - 5)

end

end A368475.P8384433415462777700

namespace A368475

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-4*a(n-4)+a(n-5)` -/
def P8384433415462777700.Spec : Prop :=
  ∀ n, P8384433415462777700.a n = A368475 n

/-- Found by the tactic `generating_function`. -/
theorem P8384433415462777700.correct : P8384433415462777700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A368475, Nat.add_sub_cancel, A368475.P8384433415462777700.a, A368475.P5535560034156191215.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A368475

/-! ## A368475.P15444886591528093567

`A038503(n)-A064911(A127519(n+1))`
-/

namespace A368475.P15444886591528093567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038503 n - A064911 (A127519 (n + 1)).toNat

end

end A368475.P15444886591528093567

namespace A368475

/-- `A038503(n)-A064911(A127519(n+1))` -/
def P15444886591528093567.Spec : Prop :=
  ∀ n, P15444886591528093567.a n = A368475 n

end A368475

/-! ## A368475.P5996197557028848314

`char[A392000(n+1)]+C(n, 4)`
-/

namespace A368475.P5996197557028848314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392000 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + Nat.choose n 4

end

end A368475.P5996197557028848314

namespace A368475

/-- `char[A392000(n+1)]+C(n, 4)` -/
def P5996197557028848314.Spec : Prop :=
  ∀ n, (P5996197557028848314.a n : ℤ) = A368475 n

end A368475

/-!
# A368476: Decimal expansion of 109/65, being the highest possible win/loss points ratio in a completed 3-set tennis match, with 10-point final tie-break, which the player loses.

The programs for A368476, the canonical program `A368476.P7714039165775419952` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368476 has offset 1).

The definition of A368476 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A368476.P7714039165775419952

`9-a(n-3)` with `a(0)=1, a(1)=6, a(2)=7, a(3)=6, a(4)=9`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368476

/-- `9-a(n-3)` -/
def P7714039165775419952.Spec : Prop :=
  ∀ n, P7714039165775419952.a n = A368476 (n + 1)

theorem P7714039165775419952.correct : P7714039165775419952.Spec := by
  intro n
  simp only [A368476, Nat.add_sub_cancel]

end A368476

/-!
# A368477: a(n) is the number of integer tuples (b_1, b_2, ..., b_(k+1)) where 0 <= b_i <= 9, such that |b_i - b_(i+1)| = d_i for all i, where (d_1, d_2, ..., d_k) is the decimal expansion of n.

The programs for A368477, there is no canonical definition to state claims against.
-/

/-! ## A368477.P1445922033973451202

`A284761(A271645(2*n+3))+A271641(n)`
-/

namespace A368477.P1445922033973451202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284761 (A271645 (2 * n + 3)).toNat + A271641 n

end

end A368477.P1445922033973451202

/-!
# A368479: Square array T(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where T(n,k) = Sum_{j=0..n} 2^j * j^k.

The programs for A368479, there is no canonical definition to state claims against.
-/

/-! ## A368479.P14041136692946341880

`A209566(n+1)-A321312(A209566(n+2))`
-/

namespace A368479.P14041136692946341880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209566 (n + 1) - A321312 (A209566 (n + 2)).toNat

end

end A368479.P14041136692946341880

/-!
# A368481: The degree of polynomials related to Somos-5 sequences. Also for n > 4 the degree of the (n-4)-th involution in a family of involutions in the Cremona group of rank 4 defined by a Somos-5 sequence.

The programs for A368481, the canonical program `A368481.P5462624917108197879` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368481 has offset 0).

The definition of A368481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A368481.P5462624917108197879

`ogf((2x^5+x^6-x^7+x^8+2x^9)/(1-x-x^2+x^3-x^7+x^8+x^9-x^10))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368481

/-- `ogf((2x^5+x^6-x^7+x^8+2x^9)/(1-x-x^2+x^3-x^7+x^8+x^9-x^10))` -/
def P5462624917108197879.Spec : Prop :=
  ∀ n, P5462624917108197879.a n = A368481 n

theorem P5462624917108197879.correct : P5462624917108197879.Spec := by
  intro n
  simp only [A368481]

end A368481

/-!
# A368482: The degree of polynomials related to Somos-6 sequences. Also for n > 4 the degree of the (n-5)-th involution in a family of involutions in the Cremona group of rank 5 defined by a Somos-6 sequence.

The programs for A368482, the canonical program `A368482.P10906940502199863394` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368482 has offset 0).

The definition of A368482 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A368482.P10906940502199863394

`ogf((2x^6-x^7+2x^8)/(1-2x+2x^2-2x^3+x^4-x^5+2x^6-2x^7+2x^8-x^9))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368482

/-- `ogf((2x^6-x^7+2x^8)/(1-2x+2x^2-2x^3+x^4-x^5+2x^6-2x^7+2x^8-x^9))` -/
def P10906940502199863394.Spec : Prop :=
  ∀ n, P10906940502199863394.a n = A368482 n

theorem P10906940502199863394.correct : P10906940502199863394.Spec := by
  intro n
  simp only [A368482]

end A368482

/-! ## A368482.P6402120966291890

`A054925(n)-A249013(n+1)`
-/

namespace A368482.P6402120966291890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 n - A249013 (n + 1)

end

end A368482.P6402120966291890

namespace A368482

/-- `A054925(n)-A249013(n+1)` -/
def P6402120966291890.Spec : Prop :=
  ∀ n, P6402120966291890.a n = A368482 n

end A368482

/-! ## A368482.P9551627940210268788

`A008616(A001318(1+2*n))-n`
-/

namespace A368482.P9551627940210268788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A001318 (1 + 2 * n)).toNat - (n : ℤ)

end

end A368482.P9551627940210268788

namespace A368482

/-- `A008616(A001318(1+2*n))-n` -/
def P9551627940210268788.Spec : Prop :=
  ∀ n, P9551627940210268788.a n = A368482 n

end A368482

/-! ## A368482.P11535160945359846323

`A008651(A166136(3*n+1))-n`
-/

namespace A368482.P11535160945359846323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A166136 (3 * n + 1)).toNat - (n : ℤ)

end

end A368482.P11535160945359846323

namespace A368482

/-- `A008651(A166136(3*n+1))-n` -/
def P11535160945359846323.Spec : Prop :=
  ∀ n, P11535160945359846323.a n = A368482 n

end A368482

/-! ## A368482.P16707578845583566365

`A008651(A186783(3*(n+1)))-n`
-/

namespace A368482.P16707578845583566365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A186783 (3 * (n + 1))).toNat - (n : ℤ)

end

end A368482.P16707578845583566365

namespace A368482

/-- `A008651(A186783(3*(n+1)))-n` -/
def P16707578845583566365.Spec : Prop :=
  ∀ n, P16707578845583566365.a n = A368482 n

end A368482

/-!
# A368483: The degree of polynomials related to Somos-7 sequences. Also for n > 6 the degree of the (n-6)-th involution in a family of involutions in the Cremona group of rank 6 defined by a Somos-7 sequence.

The programs for A368483, the canonical program `A368483.P3053337779951314801` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368483 has offset 0).

The definition of A368483 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A368483.P17261425537441518273

`ogf((2x^7+3x^8+2x^9)/(1-x^2-x^3+x^7+x^8-x^10))`
-/

namespace A368483.P17261425537441518273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 0, 2, 3, 2] [1, 0, -1, -1, 0, 0, 0, 1, 1, 0, -1] n

end

end A368483.P17261425537441518273

namespace A368483

/-- `ogf((2x^7+3x^8+2x^9)/(1-x^2-x^3+x^7+x^8-x^10))` -/
def P17261425537441518273.Spec : Prop :=
  ∀ n, P17261425537441518273.a n = A368483 n

/-- Found by the tactic `generating_function`. -/
theorem P17261425537441518273.correct : P17261425537441518273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A368483, Nat.add_sub_cancel, A368483.P17261425537441518273.a, A368483.P3053337779951314801.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 10 - 10 = m by omega, show m < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A368483

/-! ## A368483.P3053337779951314801

`a(n-2)+a(n-3)-a(n-7)-a(n-8)+a(n-10)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=0, a(6)=0, a(7)=2, a(8)=3, a(9)=4`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368483

/-- `a(n-2)+a(n-3)-a(n-7)-a(n-8)+a(n-10)` -/
def P3053337779951314801.Spec : Prop :=
  ∀ n, P3053337779951314801.a n = A368483 n

theorem P3053337779951314801.correct : P3053337779951314801.Spec := by
  intro n
  simp only [A368483]

end A368483

/-! ## A368483.P17144166183688452339

`A001414(A078495(n))`
-/

namespace A368483.P17144166183688452339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (A078495 n).toNat

end

end A368483.P17144166183688452339

namespace A368483

/-- `A001414(A078495(n))` -/
def P17144166183688452339.Spec : Prop :=
  ∀ n, P17144166183688452339.a n = A368483 n

end A368483

/-!
# A368484: Number of compositions (ordered partitions) of n into parts not greater than n/2.

The programs for A368484, the canonical program `A368484.P9336341799365914126` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368484 has offset 0).

The definition of A368484 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A368484.P9336341799365914126

`ogf((1-2x-3x^2+7x^3+3x^4-6x^5)/(1-2x-4x^2+8x^3+4x^4-8x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368484

/-- `ogf((1-2x-3x^2+7x^3+3x^4-6x^5)/(1-2x-4x^2+8x^3+4x^4-8x^5))` -/
def P9336341799365914126.Spec : Prop :=
  ∀ n, P9336341799365914126.a n = A368484 n

theorem P9336341799365914126.correct : P9336341799365914126.Spec := by
  intro n
  simp only [A368484]

end A368484

/-! ## A368484.P5685286157168044271

`A349055(n)-Δ[A016116(n)]`
-/

namespace A368484.P5685286157168044271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349055 n - (f1 (n + 1) - f1 n)

end

end A368484.P5685286157168044271

namespace A368484

/-- `A349055(n)-Δ[A016116(n)]` -/
def P5685286157168044271.Spec : Prop :=
  ∀ n, P5685286157168044271.a n = A368484 n

end A368484

/-! ## A368484.P3126133409046344858

`A011782(n)-A336102(n+1)`
-/

namespace A368484.P3126133409046344858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A336102 (n + 1)

end

end A368484.P3126133409046344858

namespace A368484

/-- `A011782(n)-A336102(n+1)` -/
def P3126133409046344858.Spec : Prop :=
  ∀ n, P3126133409046344858.a n = A368484 n

end A368484

/-! ## A368484.P4109446314599451312

`A336102(n)+A336103(n)-A336102(n+1)`
-/

namespace A368484.P4109446314599451312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336102 n + (A336103 n - A336102 (n + 1))

end

end A368484.P4109446314599451312

namespace A368484

/-- `A336102(n)+A336103(n)-A336102(n+1)` -/
def P4109446314599451312.Spec : Prop :=
  ∀ n, P4109446314599451312.a n = A368484 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4109446314599451312.correct : P4109446314599451312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A368484, Nat.add_sub_cancel, A368484.P4109446314599451312.a, A368484.P9336341799365914126.a, A336102, A336102.P21603712807904741.a, A336103, A336103.P12278538320397854384.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -2, -3, 7, 3, -6] [1, -2, -4, 8, 4, -8] [1] [1, -2, -4, 8, 4, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -1, -5, 5, 7, -5, -2] [1, -2, -4, 8, 4, -8] [1] [1, -2, -4, 8, 4, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A368484

/-! ## A368484.P12346232078765247543

`A336103(n+1)-A131577(n)`
-/

namespace A368484.P12346232078765247543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336103 (n + 1) - A131577 n

end

end A368484.P12346232078765247543

namespace A368484

/-- `A336103(n+1)-A131577(n)` -/
def P12346232078765247543.Spec : Prop :=
  ∀ n, P12346232078765247543.a n = A368484 n

end A368484

/-! ## A368484.P4242274134134042900

`and(A083329(n), A336103(n+1))`
-/

namespace A368484.P4242274134134042900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083329 n) (A336103 (n + 1))

end

end A368484.P4242274134134042900

namespace A368484

/-- `and(A083329(n), A336103(n+1))` -/
def P4242274134134042900.Spec : Prop :=
  ∀ n, P4242274134134042900.a n = A368484 n

end A368484

/-!
# A368485: Lexicographically earliest infinite sequence of positive integers such that for n > 1, a(n - a(n)) is distinct for all indices n with the same a(n) value.

The programs for A368485, there is no canonical definition to state claims against.
-/

/-! ## A368485.P802763409154371786

`col(A057077(A030476(3*n+4))-A110656(n)+n)+1`
-/

namespace A368485.P802763409154371786
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A057077 (A030476 (3 * n + 4)).toNat - A110656 n + (n : ℤ)).toNat + 1

end

end A368485.P802763409154371786

/-! ## A368485.P5939563643434983043

`col(A070939(A261049(n)))+1`
-/

namespace A368485.P5939563643434983043
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A070939 (A261049 n).toNat).toNat + 1

end

end A368485.P5939563643434983043

/-! ## A368485.P8625443865736523354

`A186437(A036038(n+1)+2)`
-/

namespace A368485.P8625443865736523354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186437 (A036038 (n + 1) + 2).toNat

end

end A368485.P8625443865736523354

/-! ## A368485.P2341069397107005134

`A127322(A184856(n+1))`
-/

namespace A368485.P2341069397107005134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127322 (A184856 (n + 1)).toNat

end

end A368485.P2341069397107005134

/-!
# A368486: Square array T(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where T(n,k) = Sum_{j=0..n} k^j * j^k.

The programs for A368486, there is no canonical definition to state claims against.
-/

/-! ## A368486.P7040939343434230914

`A089843(A352067(n+1)%A139452(n+1))`
-/

namespace A368486.P7040939343434230914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089843 (Int.tmod (A352067 (n + 1)) (A139452 (n + 1))).toNat

end

end A368486.P7040939343434230914

/-! ## A368486.P5737629956857013508

`A089843(∑{d}[A211183(n), A050142(#)])`
-/

namespace A368486.P5737629956857013508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211183 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089843 (∑ d ∈ Nat.divisors (f1 n).natAbs, A050142 d).toNat

end

end A368486.P5737629956857013508

/-! ## A368486.P13633536310654981595

`A090181(n)*A334541(A143543(n+1))`
-/

namespace A368486.P13633536310654981595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090181 n * A334541 (A143543 (n + 1)).toNat

end

end A368486.P13633536310654981595

/-! ## A368486.P12498193270643738041

`A346415(n)+A036593(A036600(n))`
-/

namespace A368486.P12498193270643738041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346415 n + A036593 (A036600 n).toNat

end

end A368486.P12498193270643738041

/-!
# A368487: Square array T(n,k), n >= 0, k >= 0, read by antidiagonals downwards, where T(n,k) = Sum_{j=0..n} k^j * binomial(j+k-1,j).

The programs for A368487, there is no canonical definition to state claims against.
-/

/-! ## A368487.P14563585509339808572

`A367147(A117396(n))`
-/

namespace A368487.P14563585509339808572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367147 (A117396 n).toNat

end

end A368487.P14563585509339808572

/-! ## A368487.P14392626558323637996

`A334618(A185814(n))`
-/

namespace A368487.P14392626558323637996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334618 (A185814 n).toNat

end

end A368487.P14392626558323637996

/-! ## A368487.P1741654380130436655

`A048720(n)^A204929(2*n+3)+1`
-/

namespace A368487.P1741654380130436655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048720 n : ℚ) ^ (A204929 (2 * n + 3) : ℤ) + 1

end

end A368487.P1741654380130436655

/-! ## A368487.P10524720054439597459

`A032559(A125800(n))%A001175(n+3)`
-/

namespace A368487.P10524720054439597459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032559 (A125800 n).toNat) (A001175 (n + 3))

end

end A368487.P10524720054439597459

/-! ## A368487.P909287430022616555

`A000005(A000005(2*n+3)^A363436(n))`
-/

namespace A368487.P909287430022616555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A000005 (2 * n + 3) : ℚ) ^ (A363436 n : ℤ))).toNat

end

end A368487.P909287430022616555

/-!
# A368488: a(n) = Sum_{k=0..n} n^k * binomial(k+n-1,k).

The programs for A368488, there is no canonical definition to state claims against.
-/

/-! ## A368488.P15049844219319002547

`A368487(∑[4*n])`
-/

namespace A368488.P15049844219319002547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368487 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A368488.P15049844219319002547

/-! ## A368488.P10975764878564175574

`record[A368487(gcd(n, A008482(n)))]`
-/

namespace A368488.P10975764878564175574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368487 (Int.gcd (n : ℤ) (A008482 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A368488.P10975764878564175574

/-!
# A368489: a(n) = Sum_{k=0..n} n^k * binomial(k+n,k).

The programs for A368489, the canonical program `A368489.P6249520464688764384` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368489 has offset 0).

The definition of A368489 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, n^#*C(#+n, #)]` (program `A368489.P6249520464688764384`, by `A368489.P6249520464688764384.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A368489.P6249520464688764384

`∑{#}[n, n^#*C(#+n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368489

/-- `∑{#}[n, n^#*C(#+n, #)]` -/
def P6249520464688764384.Spec : Prop :=
  ∀ n, (P6249520464688764384.a n : ℤ) = A368489 n

theorem P6249520464688764384.correct : P6249520464688764384.Spec := by
  intro n
  simp only [A368489]

end A368489

/-! ## A368489.P16203854701876214417

`∑{#}[n, C(n+#, n)*n^#]`
-/

namespace A368489.P16203854701876214417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + k) n * n ^ k

end

end A368489.P16203854701876214417

namespace A368489

/-- `∑{#}[n, C(n+#, n)*n^#]` -/
def P16203854701876214417.Spec : Prop :=
  ∀ n, (P16203854701876214417.a n : ℤ) = A368489 n

end A368489

/-!
# A368491: a(n) is the integer whose bits designate the possible subset sums of the first n prime numbers.

The programs for A368491, the canonical program `A368491.P2621368034991529602` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368491 has offset 0).

The definition of A368491 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A368491.P2621368034991529602

`or(a(n-1), a(n-1)*2^A000040(n))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A368491

/-- `or(a(n-1), a(n-1)*2^A000040(n))` -/
def P2621368034991529602.Spec : Prop :=
  ∀ n, P2621368034991529602.a n = A368491 n

theorem P2621368034991529602.correct : P2621368034991529602.Spec := by
  intro n
  simp only [A368491]

end A368491

/-!
# A368492: a(n) = Sum_{k=0..n} k^(n+k).

The programs for A368492, the canonical program `A368492.P3047580364038217997` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A368492 has offset 0).

The definition of A368492 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, #^(n+#)]` (program `A368492.P3047580364038217997`, by `A368492.P3047580364038217997.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A368492.P3047580364038217997

`∑{#}[n, #^(n+#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A368492

/-- `∑{#}[n, #^(n+#)]` -/
def P3047580364038217997.Spec : Prop :=
  ∀ n, (P3047580364038217997.a n : ℤ) = A368492 n

theorem P3047580364038217997.correct : P3047580364038217997.Spec := by
  intro n
  simp only [A368492]

end A368492

/-!
# A368496: Squarefree numbers k such that A368207(k^2) <> k+(sigma(k^2)-1)/2.

The programs for A368496, there is no canonical definition to state claims against.
-/

/-! ## A368496.P6065965057322111423

`record[A329607(A337934(n+1))]`
-/

namespace A368496.P6065965057322111423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329607 (A337934 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A368496.P6065965057322111423

/-!
# A368498: a(n) is the smallest number that can be written in exactly n ways as the sum of positive integer powers of its distinct prime factors, or -1 if no such number exists.

The programs for A368498, there is no canonical definition to state claims against.
-/

/-! ## A368498.P1625342596905788483

`A000005(A067404(n))*A001147(n)`
-/

namespace A368498.P1625342596905788483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A067404 n).toNat * A001147 n

end

end A368498.P1625342596905788483

