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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A097700: Numbers not of form x^2 + 2y^2.

The programs for A097700, the canonical program `A097700.P16427070202235837695` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097700 has offset 1).

The definition of A097700 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097700.P10089772986680169537

`comp[A002479(n+1)]`
-/

namespace A097700.P10089772986680169537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002479 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A097700.P10089772986680169537

namespace A097700

/-- `comp[A002479(n+1)]` -/
def P10089772986680169537.Spec : Prop :=
  ∀ n, (P10089772986680169537.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P16427070202235837695

`lt[A216282(n+1), 1]+1`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A097700

/-- `lt[A216282(n+1), 1]+1` -/
def P16427070202235837695.Spec : Prop :=
  ∀ n, (P16427070202235837695.a n : ℤ) = A097700 (n + 1)

theorem P16427070202235837695.correct : P16427070202235837695.Spec := by
  intro n
  simp only [A097700, Nat.add_sub_cancel]

end A097700

/-! ## A097700.P5729517968752465685

`eq[0, A033715(n)]`
-/

namespace A097700.P5729517968752465685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033715 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P5729517968752465685

namespace A097700

/-- `eq[0, A033715(n)]` -/
def P5729517968752465685.Spec : Prop :=
  ∀ n, (P5729517968752465685.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P3324862907134789509

`eq[0, A082564(n)]`
-/

namespace A097700.P3324862907134789509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082564 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P3324862907134789509

namespace A097700

/-- `eq[0, A082564(n)]` -/
def P3324862907134789509.Spec : Prop :=
  ∀ n, (P3324862907134789509.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P3446813755018111024

`eq[0, A124452(n)]`
-/

namespace A097700.P3446813755018111024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P3446813755018111024

namespace A097700

/-- `eq[0, A124452(n)]` -/
def P3446813755018111024.Spec : Prop :=
  ∀ n, (P3446813755018111024.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P16637454784132806943

`eq[0, A133692(n)]`
-/

namespace A097700.P16637454784132806943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133692 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P16637454784132806943

namespace A097700

/-- `eq[0, A133692(n)]` -/
def P16637454784132806943.Spec : Prop :=
  ∀ n, (P16637454784132806943.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P12293074782708260803

`eq[0, A139093(n)]`
-/

namespace A097700.P12293074782708260803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139093 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P12293074782708260803

namespace A097700

/-- `eq[0, A139093(n)]` -/
def P12293074782708260803.Spec : Prop :=
  ∀ n, (P12293074782708260803.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P2641361675467527678

`eq[0, A245572(n)]`
-/

namespace A097700.P2641361675467527678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245572 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P2641361675467527678

namespace A097700

/-- `eq[0, A245572(n)]` -/
def P2641361675467527678.Spec : Prop :=
  ∀ n, (P2641361675467527678.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P15343643678542623676

`eq[0, A391183(n)]`
-/

namespace A097700.P15343643678542623676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391183 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P15343643678542623676

namespace A097700

/-- `eq[0, A391183(n)]` -/
def P15343643678542623676.Spec : Prop :=
  ∀ n, (P15343643678542623676.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P2627484191373255389

`lt[A002325(n+1), 1]+1`
-/

namespace A097700.P2627484191373255389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002325 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A097700.P2627484191373255389

namespace A097700

/-- `lt[A002325(n+1), 1]+1` -/
def P2627484191373255389.Spec : Prop :=
  ∀ n, (P2627484191373255389.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P4412548876887424594

`lt[A352564(n+1), 1]+1`
-/

namespace A097700.P4412548876887424594
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352564 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A097700.P4412548876887424594

namespace A097700

/-- `lt[A352564(n+1), 1]+1` -/
def P4412548876887424594.Spec : Prop :=
  ∀ n, (P4412548876887424594.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P16196291421434229596

`lt[A133693(n+1)², 1]+1`
-/

namespace A097700.P16196291421434229596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133693 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A097700.P16196291421434229596

namespace A097700

/-- `lt[A133693(n+1)², 1]+1` -/
def P16196291421434229596.Spec : Prop :=
  ∀ n, (P16196291421434229596.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P15740405547717774889

`eq[A000164(n), A025436(n)]`
-/

namespace A097700.P15740405547717774889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000164 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097700.P15740405547717774889

namespace A097700

/-- `eq[A000164(n), A025436(n)]` -/
def P15740405547717774889.Spec : Prop :=
  ∀ n, (P15740405547717774889.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P15036604839499905487

`lt[A216282(A022144(n)), 1]`
-/

namespace A097700.P15036604839499905487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216282 (A022144 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A097700.P15036604839499905487

namespace A097700

/-- `lt[A216282(A022144(n)), 1]` -/
def P15036604839499905487.Spec : Prop :=
  ∀ n, (P15036604839499905487.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P1619685209769412938

`lt[A133692(2*n), 1]`
-/

namespace A097700.P1619685209769412938
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133692 (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A097700.P1619685209769412938

namespace A097700

/-- `lt[A133692(2*n), 1]` -/
def P1619685209769412938.Spec : Prop :=
  ∀ n, (P1619685209769412938.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P9673692112189280821

`lt[A082564(2*n)², 1]`
-/

namespace A097700.P9673692112189280821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082564 (2 * n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A097700.P9673692112189280821

namespace A097700

/-- `lt[A082564(2*n)², 1]` -/
def P9673692112189280821.Spec : Prop :=
  ∀ n, (P9673692112189280821.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P10273742707991454864

`lt[A139093(2*n)², 1]`
-/

namespace A097700.P10273742707991454864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139093 (2 * n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A097700.P10273742707991454864

namespace A097700

/-- `lt[A139093(2*n)², 1]` -/
def P10273742707991454864.Spec : Prop :=
  ∀ n, (P10273742707991454864.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P4762826046668435298

`lt[A129134(n+1)², 1]+1`
-/

namespace A097700.P4762826046668435298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129134 (n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A097700.P4762826046668435298

namespace A097700

/-- `lt[A129134(n+1)², 1]+1` -/
def P4762826046668435298.Spec : Prop :=
  ∀ n, (P4762826046668435298.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P7679955760948538147

`eq[0, A028572(4*n)]`
-/

namespace A097700.P7679955760948538147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028572 (4 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P7679955760948538147

namespace A097700

/-- `eq[0, A028572(4*n)]` -/
def P7679955760948538147.Spec : Prop :=
  ∀ n, (P7679955760948538147.a n : ℤ) = A097700 (n + 1)

end A097700

/-! ## A097700.P18359023127507338608

`eq[0, A008586(A129438(n))-A129438(A008586(n))]`
-/

namespace A097700.P18359023127507338608
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (A129438 n).toNat - A129438 (A008586 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097700.P18359023127507338608

namespace A097700

/-- `eq[0, A008586(A129438(n))-A129438(A008586(n))]` -/
def P18359023127507338608.Spec : Prop :=
  ∀ n, (P18359023127507338608.a n : ℤ) = A097700 (n + 1)

end A097700

/-!
# A097701: Expansion of 1/((1-x)^2*(1-x^2)^2*(1-x^3)).

The programs for A097701, the canonical program `A097701.P14415916281379211129` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097701 has offset 0).

The definition of A097701 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))` (program `A097701.P14415916281379211129`, by `A097701.P14415916281379211129.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097701.P14415916281379211129

`ogf(1/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097701

/-- `ogf(1/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))` -/
def P14415916281379211129.Spec : Prop :=
  ∀ n, P14415916281379211129.a n = A097701 n

theorem P14415916281379211129.correct : P14415916281379211129.Spec := by
  intro n
  simp only [A097701]

end A097701

/-! ## A097701.P16622886852286743589

`round((n+1)*(9*(-1)^n+n^3+17*n²+95*n+184)/288)`
-/

namespace A097701.P16622886852286743589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n + 1 : ℤ) * (9 * (-1) ^ n + (n ^ 3 : ℤ) + (17 * n ^ 2 : ℤ) + (95 * n : ℤ) + 184) : ℚ) / 288)

end

end A097701.P16622886852286743589

namespace A097701

/-- `round((n+1)*(9*(-1)^n+n^3+17*n²+95*n+184)/288)` -/
def P16622886852286743589.Spec : Prop :=
  ∀ n, P16622886852286743589.a n = A097701 n

end A097701

/-! ## A097701.P4749608212443293775

`∑[∑[round((n+3)²/12)-a(n-1)]]` with `a(0)=1`
-/

namespace A097701.P4749608212443293775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  SequenceMachineLib.roundAway (((n + 3) ^ 2 : ℚ) / 12) - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P4749608212443293775

namespace A097701

/-- `∑[∑[round((n+3)²/12)-a(n-1)]]` -/
def P4749608212443293775.Spec : Prop :=
  ∀ n, P4749608212443293775.a n = A097701 n

end A097701

/-! ## A097701.P931050560667301617

`round(((n+2)*(n+6)/12)²)-a(n-1)` with `a(0)=1`
-/

namespace A097701.P931050560667301617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (((n + 2 : ℚ) * ((n + 6 : ℚ) / 12)) ^ 2) - a (n - 1)

end

end A097701.P931050560667301617

namespace A097701

/-- `round(((n+2)*(n+6)/12)²)-a(n-1)` -/
def P931050560667301617.Spec : Prop :=
  ∀ n, P931050560667301617.a n = A097701 n

end A097701

/-! ## A097701.P14329690779804769633

`∑[A266769(n)]`
-/

namespace A097701.P14329690779804769633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266769 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P14329690779804769633

namespace A097701

/-- `∑[A266769(n)]` -/
def P14329690779804769633.Spec : Prop :=
  ∀ n, P14329690779804769633.a n = A097701 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14329690779804769633.correct : P14329690779804769633.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097701, Nat.add_sub_cancel, A097701.P14329690779804769633.f1, A097701.P14329690779804769633.a, A097701.P14415916281379211129.a, A266769, A266769.P10332270993305587785.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -2, -1, 3, 1, -1, -3, 1, 2, -1] [1] [1, -2, -1, 3, 1, -1, -3, 1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -1, -2, 1, 2, 1, -2, -1, 1] [1] [1, -1, -2, 1, 2, 1, -2, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097701

/-! ## A097701.P3573665650749562315

`∑[∑[A008731(n)]]`
-/

namespace A097701.P3573665650749562315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008731 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P3573665650749562315

namespace A097701

/-- `∑[∑[A008731(n)]]` -/
def P3573665650749562315.Spec : Prop :=
  ∀ n, P3573665650749562315.a n = A097701 n

end A097701

/-! ## A097701.P5373393016612852404

`∑[A000601(n)-a(n-1)]` with `a(0)=1`
-/

namespace A097701.P5373393016612852404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A000601 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P5373393016612852404

namespace A097701

/-- `∑[A000601(n)-a(n-1)]` -/
def P5373393016612852404.Spec : Prop :=
  ∀ n, P5373393016612852404.a n = A097701 n

end A097701

/-! ## A097701.P16455536317568231271

`∑[∑[A001840(A028242(n))]]`
-/

namespace A097701.P16455536317568231271
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 (A028242 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P16455536317568231271

namespace A097701

/-- `∑[∑[A001840(A028242(n))]]` -/
def P16455536317568231271.Spec : Prop :=
  ∀ n, P16455536317568231271.a n = A097701 n

end A097701

/-! ## A097701.P2732617110642471421

`∑[A008769(n)+A001971(n)]`
-/

namespace A097701.P2732617110642471421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008769 n + A001971 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P2732617110642471421

namespace A097701

/-- `∑[A008769(n)+A001971(n)]` -/
def P2732617110642471421.Spec : Prop :=
  ∀ n, P2732617110642471421.a n = A097701 n

end A097701

/-! ## A097701.P12783946909577996397

`∑[A014126(n)-A006918(n)]`
-/

namespace A097701.P12783946909577996397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014126 n - A006918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P12783946909577996397

namespace A097701

/-- `∑[A014126(n)-A006918(n)]` -/
def P12783946909577996397.Spec : Prop :=
  ∀ n, P12783946909577996397.a n = A097701 n

end A097701

/-! ## A097701.P15873566350303899553

`∑[∑[A130518(A052938(n+1))]]`
-/

namespace A097701.P15873566350303899553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A052938 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P15873566350303899553

namespace A097701

/-- `∑[∑[A130518(A052938(n+1))]]` -/
def P15873566350303899553.Spec : Prop :=
  ∀ n, P15873566350303899553.a n = A097701 n

end A097701

/-! ## A097701.P13868023426135763266

`∑[∑[A130518(A028242(n)+2)]]`
-/

namespace A097701.P13868023426135763266
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A028242 n + 2).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P13868023426135763266

namespace A097701

/-- `∑[∑[A130518(A028242(n)+2)]]` -/
def P13868023426135763266.Spec : Prop :=
  ∀ n, P13868023426135763266.a n = A097701 n

end A097701

/-! ## A097701.P12610707773456313539

`∑[A008627(n)+∑[A008615(n)]]`
-/

namespace A097701.P12610707773456313539
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008627 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P12610707773456313539

namespace A097701

/-- `∑[A008627(n)+∑[A008615(n)]]` -/
def P12610707773456313539.Spec : Prop :=
  ∀ n, P12610707773456313539.a n = A097701 n

end A097701

/-! ## A097701.P15741426651014986496

`∑[∑[A008733(n)]-A026810(n)]`
-/

namespace A097701.P15741426651014986496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008733 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A026810 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P15741426651014986496

namespace A097701

/-- `∑[∑[A008733(n)]-A026810(n)]` -/
def P15741426651014986496.Spec : Prop :=
  ∀ n, P15741426651014986496.a n = A097701 n

end A097701

/-! ## A097701.P14275747078659098356

`∑[2*A165188(n+1)]-A165188(n+1)`
-/

namespace A097701.P14275747078659098356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A165188 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A165188 (n + 1)

end

end A097701.P14275747078659098356

namespace A097701

/-- `∑[2*A165188(n+1)]-A165188(n+1)` -/
def P14275747078659098356.Spec : Prop :=
  ∀ n, P14275747078659098356.a n = A097701 n

end A097701

/-! ## A097701.P1186325133608855746

`∑[∑[A114209(n+2)]]`
-/

namespace A097701.P1186325133608855746
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114209 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P1186325133608855746

namespace A097701

/-- `∑[∑[A114209(n+2)]]` -/
def P1186325133608855746.Spec : Prop :=
  ∀ n, P1186325133608855746.a n = A097701 n

end A097701

/-! ## A097701.P2306319495026252592

`∑[A026810(n+2)+A001400(n)]`
-/

namespace A097701.P2306319495026252592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026810 (n + 2) + A001400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P2306319495026252592

namespace A097701

/-- `∑[A026810(n+2)+A001400(n)]` -/
def P2306319495026252592.Spec : Prop :=
  ∀ n, P2306319495026252592.a n = A097701 n

end A097701

/-! ## A097701.P7395007216018515883

`A002624(n+2)-A057524(n+2)`
-/

namespace A097701.P7395007216018515883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002624 (n + 2) - A057524 (n + 2)

end

end A097701.P7395007216018515883

namespace A097701

/-- `A002624(n+2)-A057524(n+2)` -/
def P7395007216018515883.Spec : Prop :=
  ∀ n, P7395007216018515883.a n = A097701 n

end A097701

/-! ## A097701.P8917181745858470858

`∑[∑[A008799(A165754(n+1))]]`
-/

namespace A097701.P8917181745858470858
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008799 (A165754 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P8917181745858470858

namespace A097701

/-- `∑[∑[A008799(A165754(n+1))]]` -/
def P8917181745858470858.Spec : Prop :=
  ∀ n, P8917181745858470858.a n = A097701 n

end A097701

/-! ## A097701.P6078049408770064956

`∑[A008763(n+4)]`
-/

namespace A097701.P6078049408770064956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008763 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097701.P6078049408770064956

namespace A097701

/-- `∑[A008763(n+4)]` -/
def P6078049408770064956.Spec : Prop :=
  ∀ n, P6078049408770064956.a n = A097701 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6078049408770064956.correct : P6078049408770064956.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097701, Nat.add_sub_cancel, A097701.P6078049408770064956.f1, A097701.P6078049408770064956.a, A097701.P14415916281379211129.a, A008763, A008763.P10949200286734320920.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -2, -1, 3, 1, -1, -3, 1, 2, -1] [1] [1, -2, -1, 3, 1, -1, -3, 1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [0, 0, 0, 0, 1] [1, -1, -2, 1, 2, 1, -2, -1, 1] [1] [1, -1, -2, 1, 2, 1, -2, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097701

/-!
# A097702: a(n) = (A063880(n) - 108)/216.

The programs for A097702, the canonical program `A097702.P334235475160007035` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097702 has offset 1).

The definition of A097702 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A063880, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A097702.P334235475160007035

`(A063880(n+1)-108)/216`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097702

/-- `(A063880(n+1)-108)/216` -/
def P334235475160007035.Spec : Prop :=
  ∀ n, P334235475160007035.a n = (A097702 (n + 1) : ℚ)

end A097702

/-! ## A097702.P13460387909817963000

`comp[A097703(1+n)]`
-/

namespace A097702.P13460387909817963000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097703 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A097702.P13460387909817963000

namespace A097702

/-- `comp[A097703(1+n)]` -/
def P13460387909817963000.Spec : Prop :=
  ∀ n, (P13460387909817963000.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P6506468880135631371

`floor(A276378(n+1)/2)`
-/

namespace A097702.P6506468880135631371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A276378 (n + 1) : ℚ) / 2⌋

end

end A097702.P6506468880135631371

namespace A097702

/-- `floor(A276378(n+1)/2)` -/
def P6506468880135631371.Spec : Prop :=
  ∀ n, P6506468880135631371.a n = A097702 (n + 1)

end A097702

/-! ## A097702.P10900045037532782193

`eq[1, A359377(2*n+1)]`
-/

namespace A097702.P10900045037532782193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359377 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P10900045037532782193

namespace A097702

/-- `eq[1, A359377(2*n+1)]` -/
def P10900045037532782193.Spec : Prop :=
  ∀ n, (P10900045037532782193.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P341063159648484710

`eq[1, A364250(2*n+1)]`
-/

namespace A097702.P341063159648484710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364250 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P341063159648484710

namespace A097702

/-- `eq[1, A364250(2*n+1)]` -/
def P341063159648484710.Spec : Prop :=
  ∀ n, (P341063159648484710.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P13349749971578722131

`eq[1, A373154(2*n+1)]`
-/

namespace A097702.P13349749971578722131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373154 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P13349749971578722131

namespace A097702

/-- `eq[1, A373154(2*n+1)]` -/
def P13349749971578722131.Spec : Prop :=
  ∀ n, (P13349749971578722131.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P13926820833151273369

`eq[1, A373154(n+1)]/2`
-/

namespace A097702.P13926820833151273369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373154 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A097702.P13926820833151273369

namespace A097702

/-- `eq[1, A373154(n+1)]/2` -/
def P13926820833151273369.Spec : Prop :=
  ∀ n, P13926820833151273369.a n = (A097702 (n + 1) : ℚ)

end A097702

/-! ## A097702.P17109554012715111758

`eq[1, A085097(2*n+1)²]`
-/

namespace A097702.P17109554012715111758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085097 (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P17109554012715111758

namespace A097702

/-- `eq[1, A085097(2*n+1)²]` -/
def P17109554012715111758.Spec : Prop :=
  ∀ n, (P17109554012715111758.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P8268666601399121875

`eq[1, A085906(2*n+1)²]`
-/

namespace A097702.P8268666601399121875
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085906 (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P8268666601399121875

namespace A097702

/-- `eq[1, A085906(2*n+1)²]` -/
def P8268666601399121875.Spec : Prop :=
  ∀ n, (P8268666601399121875.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P13623662047414090578

`eq[1, A156277(2*n+1)²]`
-/

namespace A097702.P13623662047414090578
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156277 (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P13623662047414090578

namespace A097702

/-- `eq[1, A156277(2*n+1)²]` -/
def P13623662047414090578.Spec : Prop :=
  ∀ n, (P13623662047414090578.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P9190937448043896508

`eq[1, A355688(2*n+1)²]`
-/

namespace A097702.P9190937448043896508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355688 (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P9190937448043896508

namespace A097702

/-- `eq[1, A355688(2*n+1)²]` -/
def P9190937448043896508.Spec : Prop :=
  ∀ n, (P9190937448043896508.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P13082515919441276052

`eq[1, A359422(2*n+1)²]`
-/

namespace A097702.P13082515919441276052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359422 (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P13082515919441276052

namespace A097702

/-- `eq[1, A359422(2*n+1)²]` -/
def P13082515919441276052.Spec : Prop :=
  ∀ n, (P13082515919441276052.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P3258501081302106950

`eq[1, A365428(2*n+1)²]`
-/

namespace A097702.P3258501081302106950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365428 (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097702.P3258501081302106950

namespace A097702

/-- `eq[1, A365428(2*n+1)²]` -/
def P3258501081302106950.Spec : Prop :=
  ∀ n, (P3258501081302106950.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P5020478639419393838

`eq[1, A355688(n+1)²]/2`
-/

namespace A097702.P5020478639419393838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355688 (n + 1) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A097702.P5020478639419393838

namespace A097702

/-- `eq[1, A355688(n+1)²]/2` -/
def P5020478639419393838.Spec : Prop :=
  ∀ n, P5020478639419393838.a n = (A097702 (n + 1) : ℚ)

end A097702

/-! ## A097702.P9252434125958250780

`lt[0, A008683(6*n+3)²]`
-/

namespace A097702.P9252434125958250780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (6 * n + 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A097702.P9252434125958250780

namespace A097702

/-- `lt[0, A008683(6*n+3)²]` -/
def P9252434125958250780.Spec : Prop :=
  ∀ n, (P9252434125958250780.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P5846328763919885407

`eq[A008683(2*n+1)², gcd(n+2, n-1)]`
-/

namespace A097702.P5846328763919885407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (2 * n + 1) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n

end

end A097702.P5846328763919885407

namespace A097702

/-- `eq[A008683(2*n+1)², gcd(n+2, n-1)]` -/
def P5846328763919885407.Spec : Prop :=
  ∀ n, (P5846328763919885407.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P8705500244362428175

`∩[A264387(n+1), A007494(n)]`
-/

namespace A097702.P8705500244362428175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097702.P8705500244362428175

namespace A097702

/-- `∩[A264387(n+1), A007494(n)]` -/
def P8705500244362428175.Spec : Prop :=
  ∀ n, (P8705500244362428175.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P3555016694444993358

`eq[1, ∏{e}[6*n+3, #]]`
-/

namespace A097702.P3555016694444993358
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097702.P3555016694444993358

namespace A097702

/-- `eq[1, ∏{e}[6*n+3, #]]` -/
def P3555016694444993358.Spec : Prop :=
  ∀ n, (P3555016694444993358.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P14526748568102111331

`lt[∏{e}[6*n+3, #], 2]`
-/

namespace A097702.P14526748568102111331
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A097702.P14526748568102111331

namespace A097702

/-- `lt[∏{e}[6*n+3, #], 2]` -/
def P14526748568102111331.Spec : Prop :=
  ∀ n, (P14526748568102111331.a n : ℤ) = A097702 (n + 1)

end A097702

/-! ## A097702.P14645042296314513989

`lt[2*n+1, ∏{p}[6*n+3, #]]`
-/

namespace A097702.P14645042296314513989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A097702.P14645042296314513989

namespace A097702

/-- `lt[2*n+1, ∏{p}[6*n+3, #]]` -/
def P14645042296314513989.Spec : Prop :=
  ∀ n, (P14645042296314513989.a n : ℤ) = A097702 (n + 1)

end A097702

/-!
# A097703: Numbers j such that m = 216*j + 108 satisfies sigma(m) != 2*usigma(m).

The programs for A097703, the canonical program `A097703.P2355678231752813967` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097703 has offset 1).

The definition of A097703 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097703.P2355678231752813967

`eq[0, A156277(2*n+1)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097703

/-- `eq[0, A156277(2*n+1)]` -/
def P2355678231752813967.Spec : Prop :=
  ∀ n, (P2355678231752813967.a n : ℤ) = A097703 (n + 1)

theorem P2355678231752813967.correct : P2355678231752813967.Spec := by
  intro n
  simp only [A097703, Nat.add_sub_cancel]

end A097703

/-! ## A097703.P6179286559447100664

`eq[0, A355688(2*n+1)]`
-/

namespace A097703.P6179286559447100664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355688 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P6179286559447100664

namespace A097703

/-- `eq[0, A355688(2*n+1)]` -/
def P6179286559447100664.Spec : Prop :=
  ∀ n, (P6179286559447100664.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P7795430004490957690

`eq[0, A359377(2*n+1)]`
-/

namespace A097703.P7795430004490957690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359377 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P7795430004490957690

namespace A097703

/-- `eq[0, A359377(2*n+1)]` -/
def P7795430004490957690.Spec : Prop :=
  ∀ n, (P7795430004490957690.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P363128067232110013

`eq[0, A359422(2*n+1)]`
-/

namespace A097703.P363128067232110013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359422 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P363128067232110013

namespace A097703

/-- `eq[0, A359422(2*n+1)]` -/
def P363128067232110013.Spec : Prop :=
  ∀ n, (P363128067232110013.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P11081911734546786248

`eq[0, A364250(2*n+1)]`
-/

namespace A097703.P11081911734546786248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364250 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P11081911734546786248

namespace A097703

/-- `eq[0, A364250(2*n+1)]` -/
def P11081911734546786248.Spec : Prop :=
  ∀ n, (P11081911734546786248.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P1136770282576388622

`eq[0, A365428(2*n+1)]`
-/

namespace A097703.P1136770282576388622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365428 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P1136770282576388622

namespace A097703

/-- `eq[0, A365428(2*n+1)]` -/
def P1136770282576388622.Spec : Prop :=
  ∀ n, (P1136770282576388622.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P14634018253799070211

`eq[0, A373154(2*n+1)]`
-/

namespace A097703.P14634018253799070211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373154 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P14634018253799070211

namespace A097703

/-- `eq[0, A373154(2*n+1)]` -/
def P14634018253799070211.Spec : Prop :=
  ∀ n, (P14634018253799070211.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P12816818935100320129

`∪[A097704(n+1), A016777(n)]`
-/

namespace A097703.P12816818935100320129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A097703.P12816818935100320129

namespace A097703

/-- `∪[A097704(n+1), A016777(n)]` -/
def P12816818935100320129.Spec : Prop :=
  ∀ n, (P12816818935100320129.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P4413161674967007767

`comp[A097702(n+1)]`
-/

namespace A097703.P4413161674967007767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A097703.P4413161674967007767

namespace A097703

/-- `comp[A097702(n+1)]` -/
def P4413161674967007767.Spec : Prop :=
  ∀ n, (P4413161674967007767.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P1786478841323916615

`lt[1, ∏{e}[6*n+3, #]]`
-/

namespace A097703.P1786478841323916615
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A097703.P1786478841323916615

namespace A097703

/-- `lt[1, ∏{e}[6*n+3, #]]` -/
def P1786478841323916615.Spec : Prop :=
  ∀ n, (P1786478841323916615.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P2596878752892807360

`lt[∏{p}[12*n+6, #], 12*n+6]`
-/

namespace A097703.P2596878752892807360
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n + 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A097703.P2596878752892807360

namespace A097703

/-- `lt[∏{p}[12*n+6, #], 12*n+6]` -/
def P2596878752892807360.Spec : Prop :=
  ∀ n, (P2596878752892807360.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P12881735060374007047

`eq[0, A364249(2*n+1)]`
-/

namespace A097703.P12881735060374007047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364249 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P12881735060374007047

namespace A097703

/-- `eq[0, A364249(2*n+1)]` -/
def P12881735060374007047.Spec : Prop :=
  ∀ n, (P12881735060374007047.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P5793961909924064275

`eq[0, A319448(2*n+1)]`
-/

namespace A097703.P5793961909924064275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319448 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097703.P5793961909924064275

namespace A097703

/-- `eq[0, A319448(2*n+1)]` -/
def P5793961909924064275.Spec : Prop :=
  ∀ n, (P5793961909924064275.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P2855038615467754525

`eq[A008486(2*n+1), A105570(A008486(2*n+1))]`
-/

namespace A097703.P2855038615467754525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105570 (A008486 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097703.P2855038615467754525

namespace A097703

/-- `eq[A008486(2*n+1), A105570(A008486(2*n+1))]` -/
def P2855038615467754525.Spec : Prop :=
  ∀ n, (P2855038615467754525.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P1424591424685604031

`eq[A079978(2*n+1), A079978(A105570(2*n+1))]`
-/

namespace A097703.P1424591424685604031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A105570 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097703.P1424591424685604031

namespace A097703

/-- `eq[A079978(2*n+1), A079978(A105570(2*n+1))]` -/
def P1424591424685604031.Spec : Prop :=
  ∀ n, (P1424591424685604031.a n : ℤ) = A097703 (n + 1)

end A097703

/-! ## A097703.P1463213412876990291

`lt[1, A249739(A016945(n))]`
-/

namespace A097703.P1463213412876990291
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249739 (A016945 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A097703.P1463213412876990291

namespace A097703

/-- `lt[1, A249739(A016945(n))]` -/
def P1463213412876990291.Spec : Prop :=
  ∀ n, (P1463213412876990291.a n : ℤ) = A097703 (n + 1)

end A097703

/-!
# A097704: Terms of A097703 that are not of the form 3*k + 1.

The programs for A097704, the canonical program `A097704.P2139242256301224581` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097704 has offset 1).

The definition of A097704 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2935 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097704.P2139242256301224581

`eq[-a(n-3), A008683(2*n+1)]` with `a(0)=0, a(1)=2, a(2)=0`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097704

/-- `eq[-a(n-3), A008683(2*n+1)]` -/
def P2139242256301224581.Spec : Prop :=
  ∀ n, (P2139242256301224581.a n : ℤ) = A097704 (n + 1)

theorem P2139242256301224581.correct : P2139242256301224581.Spec := by
  intro n
  simp only [A097704, Nat.add_sub_cancel]

end A097704

/-! ## A097704.P12612759650514440357

`∩[A097703(n+1), A007494(n)]`
-/

namespace A097704.P12612759650514440357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097704.P12612759650514440357

namespace A097704

/-- `∩[A097703(n+1), A007494(n)]` -/
def P12612759650514440357.Spec : Prop :=
  ∀ n, (P12612759650514440357.a n : ℤ) = A097704 (n + 1)

end A097704

/-! ## A097704.P2792964540786861065

`∩[A097703(n+1), A049636(n)]`
-/

namespace A097704.P2792964540786861065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097703 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049636 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097704.P2792964540786861065

namespace A097704

/-- `∩[A097703(n+1), A049636(n)]` -/
def P2792964540786861065.Spec : Prop :=
  ∀ n, (P2792964540786861065.a n : ℤ) = A097704 (n + 1)

end A097704

/-! ## A097704.P11951433317850979553

`eq[1, A323884(2*n+1)]`
-/

namespace A097704.P11951433317850979553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323884 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097704.P11951433317850979553

namespace A097704

/-- `eq[1, A323884(2*n+1)]` -/
def P11951433317850979553.Spec : Prop :=
  ∀ n, (P11951433317850979553.a n : ℤ) = A097704 (n + 1)

end A097704

/-! ## A097704.P8965164220262252881

`eq[1, A323884(n+1)]/2`
-/

namespace A097704.P8965164220262252881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323884 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A097704.P8965164220262252881

namespace A097704

/-- `eq[1, A323884(n+1)]/2` -/
def P8965164220262252881.Spec : Prop :=
  ∀ n, P8965164220262252881.a n = (A097704 (n + 1) : ℚ)

end A097704

/-! ## A097704.P12584851891192775882

`eq[0, A349348(A064216(n+1))]`
-/

namespace A097704.P12584851891192775882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349348 (A064216 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097704.P12584851891192775882

namespace A097704

/-- `eq[0, A349348(A064216(n+1))]` -/
def P12584851891192775882.Spec : Prop :=
  ∀ n, (P12584851891192775882.a n : ℤ) = A097704 (n + 1)

end A097704

/-! ## A097704.P516632520449731852

`filter[A097703(n+1), A204418(#)]`
-/

namespace A097704.P516632520449731852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A204418 (f1 j).toNat = 1) n)

end

end A097704.P516632520449731852

namespace A097704

/-- `filter[A097703(n+1), A204418(#)]` -/
def P516632520449731852.Spec : Prop :=
  ∀ n, P516632520449731852.a n = A097704 (n + 1)

end A097704

/-! ## A097704.P9738182973660490361

`filter[A097703(n+2), A329682(#)]`
-/

namespace A097704.P9738182973660490361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097703 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A329682 (f1 j).toNat = 1) n)

end

end A097704.P9738182973660490361

namespace A097704

/-- `filter[A097703(n+2), A329682(#)]` -/
def P9738182973660490361.Spec : Prop :=
  ∀ n, P9738182973660490361.a n = A097704 (n + 1)

end A097704

/-! ## A097704.P10125443486402821741

`eq[A099990(n), A154037(n+3)]`
-/

namespace A097704.P10125443486402821741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099990 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154037 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097704.P10125443486402821741

namespace A097704

/-- `eq[A099990(n), A154037(n+3)]` -/
def P10125443486402821741.Spec : Prop :=
  ∀ n, (P10125443486402821741.a n : ℤ) = A097704 (n + 1)

end A097704

/-! ## A097704.P5366185531137334254

`eq[A099990(n), A154043(n+3)]`
-/

namespace A097704.P5366185531137334254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099990 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154043 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097704.P5366185531137334254

namespace A097704

/-- `eq[A099990(n), A154043(n+3)]` -/
def P5366185531137334254.Spec : Prop :=
  ∀ n, (P5366185531137334254.a n : ℤ) = A097704 (n + 1)

end A097704

/-! ## A097704.P1561910066132779025

`eq[2, A010140(2*n+1)+A008683(2*n+1)]`
-/

namespace A097704.P1561910066132779025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010140 (2 * n + 1) + A008683 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097704.P1561910066132779025

namespace A097704

/-- `eq[2, A010140(2*n+1)+A008683(2*n+1)]` -/
def P1561910066132779025.Spec : Prop :=
  ∀ n, (P1561910066132779025.a n : ℤ) = A097704 (n + 1)

end A097704

/-! ## A097704.P14377871539579982663

`eq[2, A348039(A073762(n+1))]`
-/

namespace A097704.P14377871539579982663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348039 (A073762 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097704.P14377871539579982663

namespace A097704

/-- `eq[2, A348039(A073762(n+1))]` -/
def P14377871539579982663.Spec : Prop :=
  ∀ n, (P14377871539579982663.a n : ℤ) = A097704 (n + 1)

end A097704

/-!
# A097705: a(n) = 4*a(n-1) + 17*a(n-2), a(1)=1, a(2)=4.

The programs for A097705, the canonical program `A097705.P14195827055806222561` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097705 has offset 1).

The definition of A097705 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+17*a(n-2)` (program `A097705.P14195827055806222561`, by `A097705.P14195827055806222561.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097705.P18329955938076674331

`ogf(1/(1-4x-17x^2))`
-/

namespace A097705.P18329955938076674331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, -17] n

end

end A097705.P18329955938076674331

namespace A097705

/-- `ogf(1/(1-4x-17x^2))` -/
def P18329955938076674331.Spec : Prop :=
  ∀ n, P18329955938076674331.a n = A097705 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18329955938076674331.correct : P18329955938076674331.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097705, Nat.add_sub_cancel, A097705.P18329955938076674331.a, A097705.P14195827055806222561.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097705

/-! ## A097705.P14195827055806222561

`4*a(n-1)+17*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097705

/-- `4*a(n-1)+17*a(n-2)` -/
def P14195827055806222561.Spec : Prop :=
  ∀ n, (P14195827055806222561.a n : ℤ) = A097705 (n + 1)

theorem P14195827055806222561.correct : P14195827055806222561.Spec := by
  intro n
  simp only [A097705, Nat.add_sub_cancel]

end A097705

/-! ## A097705.P4879172366907447432

`A231280(2+n)/2`
-/

namespace A097705.P4879172366907447432
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A231280 (2 + n) : ℚ) / 2

end

end A097705.P4879172366907447432

namespace A097705

/-- `A231280(2+n)/2` -/
def P4879172366907447432.Spec : Prop :=
  ∀ n, P4879172366907447432.a n = (A097705 (n + 1) : ℚ)

end A097705

/-!
# A097706: Part of n composed of prime factors of form 4k+3.

The programs for A097706, the canonical program `A097706.P6722181687817241685` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097706 has offset 1).

The definition of A097706 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A072436, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A097706.P6722181687817241685

`(n+1)/A072436(n+1)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A097706

/-- `(n+1)/A072436(n+1)` -/
def P6722181687817241685.Spec : Prop :=
  ∀ n, P6722181687817241685.a n = (A097706 (n + 1) : ℚ)

end A097706

/-! ## A097706.P4720233579985216099

`A000265(n+1)/A170818(n+1)`
-/

namespace A097706.P4720233579985216099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) : ℚ) / (A170818 (n + 1) : ℚ)

end

end A097706.P4720233579985216099

namespace A097706

/-- `A000265(n+1)/A170818(n+1)` -/
def P4720233579985216099.Spec : Prop :=
  ∀ n, P4720233579985216099.a n = (A097706 (n + 1) : ℚ)

end A097706

/-! ## A097706.P9633468710195769328

`gcd(n+1, A170819(n+1)^8)`
-/

namespace A097706.P9633468710195769328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A170819 (n + 1) ^ 8)

end

end A097706.P9633468710195769328

namespace A097706

/-- `gcd(n+1, A170819(n+1)^8)` -/
def P9633468710195769328.Spec : Prop :=
  ∀ n, (P9633468710195769328.a n : ℤ) = A097706 (n + 1)

end A097706

/-! ## A097706.P9420166545858293515

`A072438(n+1)/2^val(n+1, 2)`
-/

namespace A097706.P9420166545858293515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072438 (n + 1) : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)

end

end A097706.P9420166545858293515

namespace A097706

/-- `A072438(n+1)/2^val(n+1, 2)` -/
def P9420166545858293515.Spec : Prop :=
  ∀ n, P9420166545858293515.a n = (A097706 (n + 1) : ℚ)

end A097706

/-! ## A097706.P9263544255159443080

`A072438((n+1)/and(n+1, -(n+1)))`
-/

namespace A097706.P9263544255159443080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat

end

end A097706.P9263544255159443080

namespace A097706

/-- `A072438((n+1)/and(n+1, -(n+1)))` -/
def P9263544255159443080.Spec : Prop :=
  ∀ n, P9263544255159443080.a n = A097706 (n + 1)

end A097706

/-! ## A097706.P13060894332934384569

`floor((n+1)/2^val(n+1, 2))/A170818(n+1)`
-/

namespace A097706.P13060894332934384569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌋ : ℚ) / (A170818 (n + 1) : ℚ)

end

end A097706.P13060894332934384569

namespace A097706

/-- `floor((n+1)/2^val(n+1, 2))/A170818(n+1)` -/
def P13060894332934384569.Spec : Prop :=
  ∀ n, P13060894332934384569.a n = (A097706 (n + 1) : ℚ)

end A097706

/-! ## A097706.P4965877434822410851

`A132740(A072438(n+1))`
-/

namespace A097706.P4965877434822410851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132740 (A072438 (n + 1)).toNat

end

end A097706.P4965877434822410851

namespace A097706

/-- `A132740(A072438(n+1))` -/
def P4965877434822410851.Spec : Prop :=
  ∀ n, P4965877434822410851.a n = A097706 (n + 1)

end A097706

/-! ## A097706.P13524782999796251259

`A072438(n+1)/A006519(n+1)`
-/

namespace A097706.P13524782999796251259
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072438 (n + 1) : ℚ) / (A006519 (n + 1) : ℚ)

end

end A097706.P13524782999796251259

namespace A097706

/-- `A072438(n+1)/A006519(n+1)` -/
def P13524782999796251259.Spec : Prop :=
  ∀ n, P13524782999796251259.a n = (A097706 (n + 1) : ℚ)

end A097706

/-! ## A097706.P3069081550606350286

`A000265((n+1)/A170818(n+1))`
-/

namespace A097706.P3069081550606350286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (A170818 (n + 1) : ℚ))).toNat

end

end A097706.P3069081550606350286

namespace A097706

/-- `A000265((n+1)/A170818(n+1))` -/
def P3069081550606350286.Spec : Prop :=
  ∀ n, P3069081550606350286.a n = A097706 (n + 1)

end A097706

/-! ## A097706.P12180515621153317043

`A028234(2*(n+1))/A170818(n+1)`
-/

namespace A097706.P12180515621153317043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028234 (2 * (n + 1)) : ℚ) / (A170818 (n + 1) : ℚ)

end

end A097706.P12180515621153317043

namespace A097706

/-- `A028234(2*(n+1))/A170818(n+1)` -/
def P12180515621153317043.Spec : Prop :=
  ∀ n, P12180515621153317043.a n = (A097706 (n + 1) : ℚ)

end A097706

/-! ## A097706.P5568277662354978618

`A072438(2*(n+1))/A028233(2*(n+1))`
-/

namespace A097706.P5568277662354978618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072438 (2 * (n + 1)) : ℚ) / (A028233 (2 * (n + 1)) : ℚ)

end

end A097706.P5568277662354978618

namespace A097706

/-- `A072438(2*(n+1))/A028233(2*(n+1))` -/
def P5568277662354978618.Spec : Prop :=
  ∀ n, P5568277662354978618.a n = (A097706 (n + 1) : ℚ)

end A097706

/-! ## A097706.P4363374648045569530

`A267099(A170818(A267099(n+1)))`
-/

namespace A097706.P4363374648045569530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267099 (A170818 (A267099 (n + 1)).toNat).toNat

end

end A097706.P4363374648045569530

namespace A097706

/-- `A267099(A170818(A267099(n+1)))` -/
def P4363374648045569530.Spec : Prop :=
  ∀ n, P4363374648045569530.a n = A097706 (n + 1)

end A097706

/-! ## A097706.P12888562956806414288

`gcd(A072438(n+1), A396748(n))`
-/

namespace A097706.P12888562956806414288
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072438 (n + 1)) (A396748 n)

end

end A097706.P12888562956806414288

namespace A097706

/-- `gcd(A072438(n+1), A396748(n))` -/
def P12888562956806414288.Spec : Prop :=
  ∀ n, (P12888562956806414288.a n : ℤ) = A097706 (n + 1)

end A097706

/-! ## A097706.P14108962827228551721

`gcd(A072438(n+1), A261274(n))`
-/

namespace A097706.P14108962827228551721
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072438 (n + 1)) (A261274 n)

end

end A097706.P14108962827228551721

namespace A097706

/-- `gcd(A072438(n+1), A261274(n))` -/
def P14108962827228551721.Spec : Prop :=
  ∀ n, (P14108962827228551721.a n : ℤ) = A097706 (n + 1)

end A097706

/-! ## A097706.P5411652839809763323

`gcd(A072438(n+1), A161200(n))`
-/

namespace A097706.P5411652839809763323
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072438 (n + 1)) (A161200 n)

end

end A097706.P5411652839809763323

namespace A097706

/-- `gcd(A072438(n+1), A161200(n))` -/
def P5411652839809763323.Spec : Prop :=
  ∀ n, (P5411652839809763323.a n : ℤ) = A097706 (n + 1)

end A097706

/-! ## A097706.P7614368263043634942

`gcd(A001790(n), A072438(n+1))`
-/

namespace A097706.P7614368263043634942
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001790 n) (A072438 (n + 1))

end

end A097706.P7614368263043634942

namespace A097706

/-- `gcd(A001790(n), A072438(n+1))` -/
def P7614368263043634942.Spec : Prop :=
  ∀ n, (P7614368263043634942.a n : ℤ) = A097706 (n + 1)

end A097706

/-! ## A097706.P14806373809656185786

`gcd(n+1, A326313(2*n+1))`
-/

namespace A097706.P14806373809656185786
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A326313 (2 * n + 1))

end

end A097706.P14806373809656185786

namespace A097706

/-- `gcd(n+1, A326313(2*n+1))` -/
def P14806373809656185786.Spec : Prop :=
  ∀ n, (P14806373809656185786.a n : ℤ) = A097706 (n + 1)

end A097706

/-!
# A097707: Part of n! composed of prime factors of form 4k+3.

The programs for A097707, there is no canonical definition to state claims against.
-/

/-! ## A097707.P9229864949421922834

`∏[A097706(1+n)]`
-/

namespace A097707.P9229864949421922834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097706 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097707.P9229864949421922834

/-! ## A097707.P5080825142276305958

`∏[(n+1)/A072436(n+1)]`
-/

namespace A097707.P5080825142276305958
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A072436 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097707.P5080825142276305958

/-! ## A097707.P7736301116736437842

`∏[gcd(n+1, A102074(n+1))]`
-/

namespace A097707.P7736301116736437842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A102074 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097707.P7736301116736437842

/-! ## A097707.P9295263729011080216

`∏[gcd(xor(n, -1), A326313(n+1))]`
-/

namespace A097707.P9295263729011080216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.xor (n : ℤ) (-1)) (A326313 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A097707.P9295263729011080216

/-! ## A097707.P15887143199281694784

`A097706(n+1)*a(n-1)` with `a(0)=1`
-/

namespace A097707.P15887143199281694784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097706 (n + 1) * a (n - 1)

end

end A097707.P15887143199281694784

/-!
# A097708: Sum of prime-length repunits: Sum_{k=1..n} r(prime(k)), where r()=A002275.

The programs for A097708, there is no canonical definition to state claims against.
-/

/-! ## A097708.P1895989611550901334

`∑[record[A063671(n)]]-10`
-/

namespace A097708.P1895989611550901334
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063671 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 10

end

end A097708.P1895989611550901334

/-! ## A097708.P14512334518026853311

`∑[record[A063672(n+1)]]-1`
-/

namespace A097708.P14512334518026853311
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063672 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097708.P14512334518026853311

/-! ## A097708.P4124013053280464797

`∑[record[A019328(n+1)]]-9`
-/

namespace A097708.P4124013053280464797
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019328 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 9

end

end A097708.P4124013053280464797

/-! ## A097708.P14351915556421526196

`∑[A002275(record[∑{p}[1+n, #]])]`
-/

namespace A097708.P14351915556421526196
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097708.P14351915556421526196

/-! ## A097708.P7915782674793172277

`∑[A002275(record[A047814(n)])]`
-/

namespace A097708.P7915782674793172277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047814 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097708.P7915782674793172277

/-!
# A097710: Lower triangular matrix T, read by rows, such that row (n) is formed from the sums of adjacent terms in row (n-1) of the matrix square T^2, with T(0,0)=1.

The programs for A097710, there is no canonical definition to state claims against.
-/

/-! ## A097710.P13176170826205313820

`A227394(A096294(n)+1)`
-/

namespace A097710.P13176170826205313820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227394 (A096294 n + 1).toNat

end

end A097710.P13176170826205313820

/-! ## A097710.P6252087072117473761

`A325400(round(A380119(n)/A005117(n+1)))`
-/

namespace A097710.P6252087072117473761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325400 (SequenceMachineLib.roundAway ((A380119 n : ℚ) / (A005117 (n + 1) : ℚ))).toNat

end

end A097710.P6252087072117473761

/-!
# A097711: Column 1 of triangle A097710, in which row (n) is formed from the sums of the adjacent terms in row (n-1) of the matrix square of A097710.

The programs for A097711, there is no canonical definition to state claims against.
-/

/-! ## A097711.P5016321390264539609

`A097710(∑[1+n]+1)`
-/

namespace A097711.P5016321390264539609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097710 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A097711.P5016321390264539609

/-! ## A097711.P12598410438235057121

`record[A097710(A286235(n+1))]`
-/

namespace A097711.P12598410438235057121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097710 (A286235 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097711.P12598410438235057121

/-! ## A097711.P12805687306033436307

`record[A097710(gcd(n, A098825(n)))]`
-/

namespace A097711.P12805687306033436307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097710 (Int.gcd (n : ℤ) (A098825 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097711.P12805687306033436307

/-! ## A097711.P841037080239889880

`record[A097710(n+1)/A336574(n)]`
-/

namespace A097711.P841037080239889880
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097710 (n + 1) : ℚ) / (A336574 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097711.P841037080239889880

/-! ## A097711.P2363025625713639861

`record[gcd(A097710(n), A298645(n+1))]`
-/

namespace A097711.P2363025625713639861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A097710 n) (A298645 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097711.P2363025625713639861

/-!
# A097712: Lower triangular matrix T, read by rows, such that T(n,0) = 1 and T(n,k) = T(n-1,k) + T^2(n-1,k-1) for k>0, where T^2 is the matrix square of T.

The programs for A097712, there is no canonical definition to state claims against.
-/

/-! ## A097712.P8252878757631954042

`A229300(A036537(col(n+1)*T(n-1,k)+T(n-1,k-1)))` with `a(0)=1`
-/

namespace A097712.P8252878757631954042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A229300 (A036537 ((SequenceMachineLib.triCol (n + 1) : ℤ) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n).toNat).toNat

end

end A097712.P8252878757631954042

/-!
# A097713: Column 1 of triangle A097712.

The programs for A097713, there is no canonical definition to state claims against.
-/

/-! ## A097713.P7008040294402011716

`∑[A016121(n)]`
-/

namespace A097713.P7008040294402011716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016121 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097713.P7008040294402011716

/-! ## A097713.P7233076175178290785

`record[ratio[A097712(n)]]`
-/

namespace A097713.P7233076175178290785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097712 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097713.P7233076175178290785

/-! ## A097713.P1420492339656369668

`A097712(∑[n+1]+1)`
-/

namespace A097713.P1420492339656369668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097712 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A097713.P1420492339656369668

/-! ## A097713.P10338661850210469123

`∑[∑{#}[n, C(n, #)*A008934(#)]]`
-/

namespace A097713.P10338661850210469123
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (Nat.choose n k : ℤ) * A008934 k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097713.P10338661850210469123

/-! ## A097713.P6748157221722095694

`a(n-1)+A016121(A000007(n)+n)` with `a(0)=1`
-/

namespace A097713.P6748157221722095694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A016121 (A000007 n + (n : ℤ)).toNat

end

end A097713.P6748157221722095694

/-!
# A097714: Repeatedly convert from sexagesimal to centesimal, starting with 60.

The programs for A097714, the canonical program `A097714.P15878728032069178247` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097714 has offset 1).

The definition of A097714 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097714.P15878728032069178247

`100*floor(a(n-1)/60)+a(n-1)%60` with `a(0)=60`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097714

/-- `100*floor(a(n-1)/60)+a(n-1)%60` -/
def P15878728032069178247.Spec : Prop :=
  ∀ n, P15878728032069178247.a n = A097714 (n + 1)

theorem P15878728032069178247.correct : P15878728032069178247.Spec := by
  intro n
  simp only [A097714, Nat.add_sub_cancel]

end A097714

/-! ## A097714.P5995595785865683964

`20*A309424(A283587(n))`
-/

namespace A097714.P5995595785865683964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  20 * A309424 (A283587 n).toNat

end

end A097714.P5995595785865683964

namespace A097714

/-- `20*A309424(A283587(n))` -/
def P5995595785865683964.Spec : Prop :=
  ∀ n, P5995595785865683964.a n = A097714 (n + 1)

end A097714

/-!
# A097716: Left-hand edge of triangle in A097474.

The programs for A097716, there is no canonical definition to state claims against.
-/

/-! ## A097716.P7740331540294925214

`A097474(∑[n])`
-/

namespace A097716.P7740331540294925214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097474 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A097716.P7740331540294925214

/-!
# A097718: E.g.f. A(x) satisfies A(x) = exp(x(A(x)-2)).

The programs for A097718, the canonical program `A097718.P7245005005051685321` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097718 has offset 0).

The definition of A097718 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097718.P7245005005051685321

`∑{#}[n, C(n, #)*(#+1)^(n-1)*2^(n-#)*(-1)^(n+#)]`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097718

/-- `∑{#}[n, C(n, #)*(#+1)^(n-1)*2^(n-#)*(-1)^(n+#)]` -/
def P7245005005051685321.Spec : Prop :=
  ∀ n, P7245005005051685321.a n = (A097718 n : ℚ)

end A097718

/-!
# A097722: Greatest prime that differs from prime(n) in decimal representation by exactly one editing operation: deletion, insertion, or substitution.

The programs for A097722, there is no canonical definition to state claims against.
-/

/-! ## A097722.P11919931097299528407

`A389720(Δ[A007504(n)])`
-/

namespace A097722.P11919931097299528407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389720 (f1 (n + 1) - f1 n).toNat

end

end A097722.P11919931097299528407

/-!
# A097723: One fourth of sum of divisors of 4n+3.

The programs for A097723, the canonical program `A097723.P13563129184217168417` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097723 has offset 0).

The definition of A097723 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097723.P13563129184217168417

`A000203(4*n+3)/4`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097723

/-- `A000203(4*n+3)/4` -/
def P13563129184217168417.Spec : Prop :=
  ∀ n, P13563129184217168417.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P14154103663218156466

`∑{d}[3+4*n, #/4]`
-/

namespace A097723.P14154103663218156466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + 4 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) / 4

end

end A097723.P14154103663218156466

namespace A097723

/-- `∑{d}[3+4*n, #/4]` -/
def P14154103663218156466.Spec : Prop :=
  ∀ n, P14154103663218156466.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P10860896917856863551

`∑{d}[record[xor(3, 2*n)], #]/4`
-/

namespace A097723.P10860896917856863551
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 4

end

end A097723.P10860896917856863551

namespace A097723

/-- `∑{d}[record[xor(3, 2*n)], #]/4` -/
def P10860896917856863551.Spec : Prop :=
  ∀ n, P10860896917856863551.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P10155450247991150840

`∑{d}[4+a(n-1), #]/4` with `a(0)=3`
-/

namespace A097723.P10155450247991150840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  4 + f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / 4

end

end A097723.P10155450247991150840

namespace A097723

/-- `∑{d}[4+a(n-1), #]/4` -/
def P10155450247991150840.Spec : Prop :=
  ∀ n, P10155450247991150840.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P9823123786799700516

`∑{d}[Δ[C(n+1+n, 2)], #]/4`
-/

namespace A097723.P9823123786799700516
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1 + n) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℚ) / 4

end

end A097723.P9823123786799700516

namespace A097723

/-- `∑{d}[Δ[C(n+1+n, 2)], #]/4` -/
def P9823123786799700516.Spec : Prop :=
  ∀ n, P9823123786799700516.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P5189871461558952495

`A239053(1+n)/4`
-/

namespace A097723.P5189871461558952495
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239053 (1 + n) : ℚ) / 4

end

end A097723.P5189871461558952495

namespace A097723

/-- `A239053(1+n)/4` -/
def P5189871461558952495.Spec : Prop :=
  ∀ n, P5189871461558952495.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P9244759505164322477

`A008438(Δ[n²])/4`
-/

namespace A097723.P9244759505164322477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008438 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 4

end

end A097723.P9244759505164322477

namespace A097723

/-- `A008438(Δ[n²])/4` -/
def P9244759505164322477.Spec : Prop :=
  ∀ n, P9244759505164322477.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P17910272737337790951

`∑{d}[A004767(n), #]/4`
-/

namespace A097723.P17910272737337790951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004767 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n).natAbs, d : ℕ) : ℚ) / 4

end

end A097723.P17910272737337790951

namespace A097723

/-- `∑{d}[A004767(n), #]/4` -/
def P17910272737337790951.Spec : Prop :=
  ∀ n, P17910272737337790951.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P10228340633925438679

`A000203(record[xor(3, n)])/4`
-/

namespace A097723.P10228340633925438679
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) : ℚ) / 4

end

end A097723.P10228340633925438679

namespace A097723

/-- `A000203(record[xor(3, n)])/4` -/
def P10228340633925438679.Spec : Prop :=
  ∀ n, P10228340633925438679.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P12237694044999919389

`A364082(n+1)+A364085(n+1)-A078703(n+1)`
-/

namespace A097723.P12237694044999919389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364082 (n + 1) + (A364085 (n + 1) - A078703 (n + 1))

end

end A097723.P12237694044999919389

namespace A097723

/-- `A364082(n+1)+A364085(n+1)-A078703(n+1)` -/
def P12237694044999919389.Spec : Prop :=
  ∀ n, P12237694044999919389.a n = A097723 n

end A097723

/-! ## A097723.P5944938895833977227

`A005880(2*n+1)/8`
-/

namespace A097723.P5944938895833977227
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005880 (2 * n + 1) : ℚ) / 8

end

end A097723.P5944938895833977227

namespace A097723

/-- `A005880(2*n+1)/8` -/
def P5944938895833977227.Spec : Prop :=
  ∀ n, P5944938895833977227.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P5426774673724392979

`A005879(2*n+1)/32`
-/

namespace A097723.P5426774673724392979
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005879 (2 * n + 1) : ℚ) / 32

end

end A097723.P5426774673724392979

namespace A097723

/-- `A005879(2*n+1)/32` -/
def P5426774673724392979.Spec : Prop :=
  ∀ n, P5426774673724392979.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P12083586367377595166

`A025480(A008438(2*n+1)/2)`
-/

namespace A097723.P12083586367377595166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (SequenceMachineLib.roundAway ((A008438 (2 * n + 1) : ℚ) / 2)).toNat

end

end A097723.P12083586367377595166

namespace A097723

/-- `A025480(A008438(2*n+1)/2)` -/
def P12083586367377595166.Spec : Prop :=
  ∀ n, P12083586367377595166.a n = A097723 n

end A097723

/-! ## A097723.P16489308960280218297

`A026741(A008438(2*n+1)/2)`
-/

namespace A097723.P16489308960280218297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (SequenceMachineLib.roundAway ((A008438 (2 * n + 1) : ℚ) / 2)).toNat

end

end A097723.P16489308960280218297

namespace A097723

/-- `A026741(A008438(2*n+1)/2)` -/
def P16489308960280218297.Spec : Prop :=
  ∀ n, P16489308960280218297.a n = A097723 n

end A097723

/-! ## A097723.P11953983405417221904

`A400616(3*(n+1)+n)`
-/

namespace A097723.P11953983405417221904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400616 (3 * (n + 1) + n)

end

end A097723.P11953983405417221904

namespace A097723

/-- `A400616(3*(n+1)+n)` -/
def P11953983405417221904.Spec : Prop :=
  ∀ n, P11953983405417221904.a n = A097723 n

end A097723

/-! ## A097723.P13795299011466392761

`A132882(3*n+n+3)/4`
-/

namespace A097723.P13795299011466392761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132882 (3 * n + (n + 3)) : ℚ) / 4

end

end A097723.P13795299011466392761

namespace A097723

/-- `A132882(3*n+n+3)/4` -/
def P13795299011466392761.Spec : Prop :=
  ∀ n, P13795299011466392761.a n = (A097723 n : ℚ)

end A097723

/-! ## A097723.P18410602786259714962

`A002265(A239053(n+1))`
-/

namespace A097723.P18410602786259714962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (A239053 (n + 1)).toNat

end

end A097723.P18410602786259714962

namespace A097723

/-- `A002265(A239053(n+1))` -/
def P18410602786259714962.Spec : Prop :=
  ∀ n, P18410602786259714962.a n = A097723 n

end A097723

/-! ## A097723.P16328217405582631090

`A316631(A008438(2*n+1))`
-/

namespace A097723.P16328217405582631090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316631 (A008438 (2 * n + 1)).toNat

end

end A097723.P16328217405582631090

namespace A097723

/-- `A316631(A008438(2*n+1))` -/
def P16328217405582631090.Spec : Prop :=
  ∀ n, P16328217405582631090.a n = A097723 n

end A097723

/-! ## A097723.P11916048085450315086

`∑{#}[n, A033761(#)*A033761(n-#)]`
-/

namespace A097723.P11916048085450315086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A033761 k * A033761 (n - k)

end

end A097723.P11916048085450315086

namespace A097723

/-- `∑{#}[n, A033761(#)*A033761(n-#)]` -/
def P11916048085450315086.Spec : Prop :=
  ∀ n, P11916048085450315086.a n = A097723 n

end A097723

/-!
# A097724: Triangle read by rows: T(n,k) is the number of left factors of Motzkin paths without peaks, having length n and endpoint height k.

The programs for A097724, the canonical program `A097724.P9576383947117640617` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097724 has offset 0).

The definition of A097724 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097724.P9576383947117640617

`T(n-1,k)+T(n-1,k+1)+T(n-1,k-1)-T(n-2,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097724

/-- `T(n-1,k)+T(n-1,k+1)+T(n-1,k-1)-T(n-2,k)` -/
def P9576383947117640617.Spec : Prop :=
  ∀ n, P9576383947117640617.a n = A097724 n

theorem P9576383947117640617.correct : P9576383947117640617.Spec := by
  intro n
  simp only [A097724]

end A097724

/-! ## A097724.P7614311405568669053

`T(n-1,k-1)+T(n-1,k)+T(n-1,k+1)-T(row(n)-2, col(n))` with `a(0)=1`
-/

namespace A097724.P7614311405568669053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n : ℤ)

end

end A097724.P7614311405568669053

namespace A097724

/-- `T(n-1,k-1)+T(n-1,k)+T(n-1,k+1)-T(row(n)-2, col(n))` -/
def P7614311405568669053.Spec : Prop :=
  ∀ n, P7614311405568669053.a n = A097724 n

end A097724

/-! ## A097724.P12790254755674594285

`A191579(1+n)`
-/

namespace A097724.P12790254755674594285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191579 (1 + n)

end

end A097724.P12790254755674594285

namespace A097724

/-- `A191579(1+n)` -/
def P12790254755674594285.Spec : Prop :=
  ∀ n, P12790254755674594285.a n = A097724 n

end A097724

/-! ## A097724.P15484067096103010920

`A098086(A056537(n+1))`
-/

namespace A097724.P15484067096103010920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098086 (A056537 (n + 1)).toNat

end

end A097724.P15484067096103010920

namespace A097724

/-- `A098086(A056537(n+1))` -/
def P15484067096103010920.Spec : Prop :=
  ∀ n, P15484067096103010920.a n = A097724 n

end A097724

/-! ## A097724.P10496442675181357885

`A230501(A136467(n))`
-/

namespace A097724.P10496442675181357885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230501 (A136467 n).toNat

end

end A097724.P10496442675181357885

namespace A097724

/-- `A230501(A136467(n))` -/
def P10496442675181357885.Spec : Prop :=
  ∀ n, P10496442675181357885.a n = A097724 n

end A097724

/-!
# A097725: Chebyshev U(n,x) polynomial evaluated at x=51.

The programs for A097725, the canonical program `A097725.P11119606442903150929` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097725 has offset 0).

The definition of A097725 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097725.P17272662442299486901

`ogf(1/(1-102x+x^2))`
-/

namespace A097725.P17272662442299486901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -102, 1] n

end

end A097725.P17272662442299486901

namespace A097725

/-- `ogf(1/(1-102x+x^2))` -/
def P17272662442299486901.Spec : Prop :=
  ∀ n, P17272662442299486901.a n = A097725 n

/-- Found by the tactic `generating_function`. -/
theorem P17272662442299486901.correct : P17272662442299486901.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097725, Nat.add_sub_cancel, A097725.P17272662442299486901.a, A097725.P11119606442903150929.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097725

/-! ## A097725.P11119606442903150929

`102*a(n-1)-a(n-2)` with `a(0)=1, a(1)=102`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097725

/-- `102*a(n-1)-a(n-2)` -/
def P11119606442903150929.Spec : Prop :=
  ∀ n, P11119606442903150929.a n = A097725 n

theorem P11119606442903150929.correct : P11119606442903150929.Spec := by
  intro n
  simp only [A097725]

end A097725

/-! ## A097725.P4575640310604555479

`((51+10*sqrt(26))^(n+1)-(51-10*sqrt(26))^(n+1))/(20*sqrt(26))`
-/

namespace A097725.P4575640310604555479
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((51 + 10 * Real.sqrt (26 : ℝ)) ^ (n + 1) - (51 - 10 * Real.sqrt (26 : ℝ)) ^ (n + 1)) / (20 * Real.sqrt (26 : ℝ))

end

end A097725.P4575640310604555479

namespace A097725

/-- `((51+10*sqrt(26))^(n+1)-(51-10*sqrt(26))^(n+1))/(20*sqrt(26))` -/
def P4575640310604555479.Spec : Prop :=
  ∀ n, P4575640310604555479.a n = (A097725 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4575640310604555479.correct : P4575640310604555479.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097725, Nat.add_sub_cancel, A097725.P4575640310604555479.a, A097725.P11119606442903150929.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097725, Nat.add_sub_cancel, A097725.P4575640310604555479.a, A097725.P11119606442903150929.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A097725

/-! ## A097725.P2167821485139996745

`∑[A097727(n)]`
-/

namespace A097725.P2167821485139996745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097725.P2167821485139996745

namespace A097725

/-- `∑[A097727(n)]` -/
def P2167821485139996745.Spec : Prop :=
  ∀ n, P2167821485139996745.a n = A097725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2167821485139996745.correct : P2167821485139996745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097725] [A097725.P2167821485139996745.f1, A097725.P2167821485139996745.a, A097725.P11119606442903150929.a] [A097727, A097727.P11759565097320254249.a]

end A097725

/-! ## A097725.P9235385159415494505

`∑[A041041(2*n)]`
-/

namespace A097725.P9235385159415494505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041041 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097725.P9235385159415494505

namespace A097725

/-- `∑[A041041(2*n)]` -/
def P9235385159415494505.Spec : Prop :=
  ∀ n, P9235385159415494505.a n = A097725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9235385159415494505.correct : P9235385159415494505.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097725] [A097725.P9235385159415494505.f1, A097725.P9235385159415494505.a, A097725.P11119606442903150929.a] [A041041, A041041.P520631316830593483.a]

end A097725

/-! ## A097725.P16181890098870854792

`∑[A041187(2*n)]`
-/

namespace A097725.P16181890098870854792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041187 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097725.P16181890098870854792

namespace A097725

/-- `∑[A041187(2*n)]` -/
def P16181890098870854792.Spec : Prop :=
  ∀ n, P16181890098870854792.a n = A097725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16181890098870854792.correct : P16181890098870854792.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097725] [A097725.P16181890098870854792.f1, A097725.P16181890098870854792.a, A097725.P11119606442903150929.a] [A041187, A041187.P9437160457134202649.a]

end A097725

/-! ## A097725.P12322518688207816447

`∑[A042249(2*n)]`
-/

namespace A097725.P12322518688207816447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042249 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097725.P12322518688207816447

namespace A097725

/-- `∑[A042249(2*n)]` -/
def P12322518688207816447.Spec : Prop :=
  ∀ n, P12322518688207816447.a n = A097725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12322518688207816447.correct : P12322518688207816447.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097725] [A097725.P12322518688207816447.f1, A097725.P12322518688207816447.a, A097725.P11119606442903150929.a] [A042249, A042249.P11205344450646246908.a]

end A097725

/-! ## A097725.P136920232732318814

`A162671(2*(n+1))`
-/

namespace A097725.P136920232732318814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162671 (2 * (n + 1))

end

end A097725.P136920232732318814

namespace A097725

/-- `A162671(2*(n+1))` -/
def P136920232732318814.Spec : Prop :=
  ∀ n, P136920232732318814.a n = A097725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P136920232732318814.correct : P136920232732318814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097725] [A097725.P136920232732318814.a, A097725.P11119606442903150929.a] [A162671, A162671.P8811262995495568872.a]

end A097725

/-! ## A097725.P7114504410287186743

`∑[A109107(2*n)/2]`
-/

namespace A097725.P7114504410287186743
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109107 (2 * n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097725.P7114504410287186743

namespace A097725

/-- `∑[A109107(2*n)/2]` -/
def P7114504410287186743.Spec : Prop :=
  ∀ n, P7114504410287186743.a n = (A097725 n : ℚ)

end A097725

/-! ## A097725.P11046756468878994786

`A097726(n)-a(n-1)` with `a(0)=1`
-/

namespace A097725.P11046756468878994786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097726 n - a (n - 1)

end

end A097725.P11046756468878994786

namespace A097725

/-- `A097726(n)-a(n-1)` -/
def P11046756468878994786.Spec : Prop :=
  ∀ n, P11046756468878994786.a n = A097725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11046756468878994786.correct : P11046756468878994786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097725] [A097725.P11046756468878994786.a, A097725.P11119606442903150929.a] [A097726, A097726.P12214426166626198805.a]

end A097725

/-!
# A097726: Pell equation solutions (5*a(n))^2 - 26*b(n)^2 = -1 with b(n):=A097727(n), n >= 0.

The programs for A097726, the canonical program `A097726.P12214426166626198805` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097726 has offset 0).

The definition of A097726 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097726.P876850197055532248

`ogf((1+x)/(1-102x+x^2))`
-/

namespace A097726.P876850197055532248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -102, 1] n

end

end A097726.P876850197055532248

namespace A097726

/-- `ogf((1+x)/(1-102x+x^2))` -/
def P876850197055532248.Spec : Prop :=
  ∀ n, P876850197055532248.a n = A097726 n

/-- Found by the tactic `generating_function`. -/
theorem P876850197055532248.correct : P876850197055532248.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097726, Nat.add_sub_cancel, A097726.P876850197055532248.a, A097726.P12214426166626198805.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097726

/-! ## A097726.P12214426166626198805

`102*a(n-1)-a(n-2)` with `a(0)=1, a(1)=103`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097726

/-- `102*a(n-1)-a(n-2)` -/
def P12214426166626198805.Spec : Prop :=
  ∀ n, P12214426166626198805.a n = A097726 n

theorem P12214426166626198805.correct : P12214426166626198805.Spec := by
  intro n
  simp only [A097726]

end A097726

/-! ## A097726.P4925857120970227220

`A041040(2*n)/5`
-/

namespace A097726.P4925857120970227220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041040 (2 * n) : ℚ) / 5

end

end A097726.P4925857120970227220

namespace A097726

/-- `A041040(2*n)/5` -/
def P4925857120970227220.Spec : Prop :=
  ∀ n, P4925857120970227220.a n = (A097726 n : ℚ)

end A097726

/-! ## A097726.P8233429447344118863

`∑[A086927(2*n)]-1`
-/

namespace A097726.P8233429447344118863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086927 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097726.P8233429447344118863

namespace A097726

/-- `∑[A086927(2*n)]-1` -/
def P8233429447344118863.Spec : Prop :=
  ∀ n, P8233429447344118863.a n = A097726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8233429447344118863.correct : P8233429447344118863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097726] [A097726.P8233429447344118863.f1, A097726.P8233429447344118863.a, A097726.P12214426166626198805.a] [A086927, A086927.P15227786678038446849.a]

end A097726

/-! ## A097726.P18048493329440139395

`A088320(2*n+1)/5`
-/

namespace A097726.P18048493329440139395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088320 (2 * n + 1) : ℚ) / 5

end

end A097726.P18048493329440139395

namespace A097726

/-- `A088320(2*n+1)/5` -/
def P18048493329440139395.Spec : Prop :=
  ∀ n, P18048493329440139395.a n = (A097726 n : ℚ)

end A097726

/-! ## A097726.P16225380122650760771

`round(A174509(3*n+1)/10)`
-/

namespace A097726.P16225380122650760771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A174509 (3 * n + 1) : ℚ) / 10)

end

end A097726.P16225380122650760771

namespace A097726

/-- `round(A174509(3*n+1)/10)` -/
def P16225380122650760771.Spec : Prop :=
  ∀ n, P16225380122650760771.a n = A097726 n

end A097726

/-! ## A097726.P12339201452381043749

`2*A097725(n)-A097727(n)`
-/

namespace A097726.P12339201452381043749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097725 n - A097727 n

end

end A097726.P12339201452381043749

namespace A097726

/-- `2*A097725(n)-A097727(n)` -/
def P12339201452381043749.Spec : Prop :=
  ∀ n, P12339201452381043749.a n = A097726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12339201452381043749.correct : P12339201452381043749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097726] [A097726.P12339201452381043749.a, A097726.P12214426166626198805.a] [A097725, A097725.P11119606442903150929.a, A097727, A097727.P11759565097320254249.a]

end A097726

/-! ## A097726.P8628324491297867363

`A042249(2*n+1)-A042249(2*n)`
-/

namespace A097726.P8628324491297867363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042249 (2 * n + 1) - A042249 (2 * n)

end

end A097726.P8628324491297867363

namespace A097726

/-- `A042249(2*n+1)-A042249(2*n)` -/
def P8628324491297867363.Spec : Prop :=
  ∀ n, P8628324491297867363.a n = A097726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8628324491297867363.correct : P8628324491297867363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097726] [A097726.P8628324491297867363.a, A097726.P12214426166626198805.a] [A042249, A042249.P11205344450646246908.a]

end A097726

/-!
# A097727: Pell equation solutions (5*b(n))^2 - 26*a(n)^2 = -1 with b(n) = A097726(n), n >= 0.

The programs for A097727, the canonical program `A097727.P11759565097320254249` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097727 has offset 0).

The definition of A097727 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097727.P2171127344147255946

`ogf((1-x)/(1-102x+x^2))`
-/

namespace A097727.P2171127344147255946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -102, 1] n

end

end A097727.P2171127344147255946

namespace A097727

/-- `ogf((1-x)/(1-102x+x^2))` -/
def P2171127344147255946.Spec : Prop :=
  ∀ n, P2171127344147255946.a n = A097727 n

/-- Found by the tactic `generating_function`. -/
theorem P2171127344147255946.correct : P2171127344147255946.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097727, Nat.add_sub_cancel, A097727.P2171127344147255946.a, A097727.P11759565097320254249.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097727

/-! ## A097727.P11759565097320254249

`102*a(n-1)-a(n-2)` with `a(0)=1, a(1)=101`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097727

/-- `102*a(n-1)-a(n-2)` -/
def P11759565097320254249.Spec : Prop :=
  ∀ n, P11759565097320254249.a n = A097727 n

theorem P11759565097320254249.correct : P11759565097320254249.Spec := by
  intro n
  simp only [A097727]

end A097727

/-! ## A097727.P4217397001457388177

`A041041(2*n)`
-/

namespace A097727.P4217397001457388177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041041 (2 * n)

end

end A097727.P4217397001457388177

namespace A097727

/-- `A041041(2*n)` -/
def P4217397001457388177.Spec : Prop :=
  ∀ n, P4217397001457388177.a n = A097727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4217397001457388177.correct : P4217397001457388177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097727] [A097727.P4217397001457388177.a, A097727.P11759565097320254249.a] [A041041, A041041.P520631316830593483.a]

end A097727

/-! ## A097727.P13099770820333895041

`A041187(2*n)`
-/

namespace A097727.P13099770820333895041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041187 (2 * n)

end

end A097727.P13099770820333895041

namespace A097727

/-- `A041187(2*n)` -/
def P13099770820333895041.Spec : Prop :=
  ∀ n, P13099770820333895041.a n = A097727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13099770820333895041.correct : P13099770820333895041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097727] [A097727.P13099770820333895041.a, A097727.P11759565097320254249.a] [A041187, A041187.P9437160457134202649.a]

end A097727

/-! ## A097727.P14629737270843624043

`A042249(2*n)`
-/

namespace A097727.P14629737270843624043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042249 (2 * n)

end

end A097727.P14629737270843624043

namespace A097727

/-- `A042249(2*n)` -/
def P14629737270843624043.Spec : Prop :=
  ∀ n, P14629737270843624043.a n = A097727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14629737270843624043.correct : P14629737270843624043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097727] [A097727.P14629737270843624043.a, A097727.P11759565097320254249.a] [A042249, A042249.P11205344450646246908.a]

end A097727

/-! ## A097727.P13199093859903961569

`A162671(Δ[n²])`
-/

namespace A097727.P13199093859903961569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162671 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A097727.P13199093859903961569

namespace A097727

/-- `A162671(Δ[n²])` -/
def P13199093859903961569.Spec : Prop :=
  ∀ n, P13199093859903961569.a n = A097727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13199093859903961569.correct : P13199093859903961569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097727] [A097727.P13199093859903961569.f1, A097727.P13199093859903961569.a, A097727.P11759565097320254249.a] [A162671, A162671.P8811262995495568872.a]

end A097727

/-! ## A097727.P2240393283772704369

`Δ[A162671(2*n)]`
-/

namespace A097727.P2240393283772704369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162671 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097727.P2240393283772704369

namespace A097727

/-- `Δ[A162671(2*n)]` -/
def P2240393283772704369.Spec : Prop :=
  ∀ n, P2240393283772704369.a n = A097727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2240393283772704369.correct : P2240393283772704369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097727] [A097727.P2240393283772704369.f1, A097727.P2240393283772704369.a, A097727.P11759565097320254249.a] [A162671, A162671.P8811262995495568872.a]

end A097727

/-! ## A097727.P7832310853148078078

`A195573(3*n+1)`
-/

namespace A097727.P7832310853148078078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195573 (3 * n + 1)

end

end A097727.P7832310853148078078

namespace A097727

/-- `A195573(3*n+1)` -/
def P7832310853148078078.Spec : Prop :=
  ∀ n, P7832310853148078078.a n = A097727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7832310853148078078.correct : P7832310853148078078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097727] [A097727.P7832310853148078078.a, A097727.P11759565097320254249.a] [A195573, A195573.P14377169453306487536.a]

end A097727

/-! ## A097727.P12676816901608564507

`A109107(2*n)/2`
-/

namespace A097727.P12676816901608564507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109107 (2 * n) : ℚ) / 2

end

end A097727.P12676816901608564507

namespace A097727

/-- `A109107(2*n)/2` -/
def P12676816901608564507.Spec : Prop :=
  ∀ n, P12676816901608564507.a n = (A097727 n : ℚ)

end A097727

/-! ## A097727.P9092786642842567418

`A155199(2*n+1)/9`
-/

namespace A097727.P9092786642842567418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155199 (2 * n + 1) : ℚ) / 9

end

end A097727.P9092786642842567418

namespace A097727

/-- `A155199(2*n+1)/9` -/
def P9092786642842567418.Spec : Prop :=
  ∀ n, P9092786642842567418.a n = (A097727 n : ℚ)

end A097727

/-!
# A097728: Chebyshev U(n,x) polynomial evaluated at x=73 = 2*6^2+1.

The programs for A097728, the canonical program `A097728.P13187707763006519022` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097728 has offset 0).

The definition of A097728 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097728.P737851549812380170

`ogf(1/(1-146x+x^2))`
-/

namespace A097728.P737851549812380170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -146, 1] n

end

end A097728.P737851549812380170

namespace A097728

/-- `ogf(1/(1-146x+x^2))` -/
def P737851549812380170.Spec : Prop :=
  ∀ n, P737851549812380170.a n = A097728 n

/-- Found by the tactic `generating_function`. -/
theorem P737851549812380170.correct : P737851549812380170.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097728, Nat.add_sub_cancel, A097728.P737851549812380170.a, A097728.P13187707763006519022.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097728

/-! ## A097728.P9245491669389556260

`((73+12*sqrt(37))^(n+1)-(73-12*sqrt(37))^(n+1))/(24*sqrt(37))`
-/

namespace A097728.P9245491669389556260
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((73 + 12 * Real.sqrt (37 : ℝ)) ^ (n + 1) - (73 - 12 * Real.sqrt (37 : ℝ)) ^ (n + 1)) / (24 * Real.sqrt (37 : ℝ))

end

end A097728.P9245491669389556260

namespace A097728

/-- `((73+12*sqrt(37))^(n+1)-(73-12*sqrt(37))^(n+1))/(24*sqrt(37))` -/
def P9245491669389556260.Spec : Prop :=
  ∀ n, P9245491669389556260.a n = (A097728 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P9245491669389556260.correct : P9245491669389556260.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097728, Nat.add_sub_cancel, A097728.P9245491669389556260.a, A097728.P13187707763006519022.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097728, Nat.add_sub_cancel, A097728.P9245491669389556260.a, A097728.P13187707763006519022.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A097728

/-! ## A097728.P13187707763006519022

`2*73*a(n-1)-a(n-2)` with `a(0)=1, a(1)=146`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097728

/-- `2*73*a(n-1)-a(n-2)` -/
def P13187707763006519022.Spec : Prop :=
  ∀ n, P13187707763006519022.a n = A097728 n

theorem P13187707763006519022.correct : P13187707763006519022.Spec := by
  intro n
  simp only [A097728]

end A097728

/-! ## A097728.P833745162620999535

`∑[A097730(n)]`
-/

namespace A097728.P833745162620999535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097730 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097728.P833745162620999535

namespace A097728

/-- `∑[A097730(n)]` -/
def P833745162620999535.Spec : Prop :=
  ∀ n, P833745162620999535.a n = A097728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P833745162620999535.correct : P833745162620999535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097728] [A097728.P833745162620999535.f1, A097728.P833745162620999535.a, A097728.P13187707763006519022.a] [A097730, A097730.P5868567193047876682.a]

end A097728

/-! ## A097728.P12209719560157932357

`∑[A041061(2*n)]`
-/

namespace A097728.P12209719560157932357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041061 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097728.P12209719560157932357

namespace A097728

/-- `∑[A041061(2*n)]` -/
def P12209719560157932357.Spec : Prop :=
  ∀ n, P12209719560157932357.a n = A097728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12209719560157932357.correct : P12209719560157932357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097728] [A097728.P12209719560157932357.f1, A097728.P12209719560157932357.a, A097728.P13187707763006519022.a] [A041061, A041061.P6792001639751871967.a]

end A097728

/-!
# A097729: Pell equation solutions (6*a(n))^2 - 37*b(n)^2 = -1 with b(n):=A097730(n), n >= 0.

The programs for A097729, the canonical program `A097729.P18330606790113630625` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097729 has offset 0).

The definition of A097729 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097729.P4302607061437691763

`ogf((1+x)/(1-146x+x^2))`
-/

namespace A097729.P4302607061437691763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -146, 1] n

end

end A097729.P4302607061437691763

namespace A097729

/-- `ogf((1+x)/(1-146x+x^2))` -/
def P4302607061437691763.Spec : Prop :=
  ∀ n, P4302607061437691763.a n = A097729 n

/-- Found by the tactic `generating_function`. -/
theorem P4302607061437691763.correct : P4302607061437691763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097729, Nat.add_sub_cancel, A097729.P4302607061437691763.a, A097729.P18330606790113630625.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097729

/-! ## A097729.P18330606790113630625

`146*a(n-1)-a(n-2)` with `a(0)=1, a(1)=147`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097729

/-- `146*a(n-1)-a(n-2)` -/
def P18330606790113630625.Spec : Prop :=
  ∀ n, P18330606790113630625.a n = A097729 n

theorem P18330606790113630625.correct : P18330606790113630625.Spec := by
  intro n
  simp only [A097729]

end A097729

/-! ## A097729.P6034725947520014719

`∑[A086928(2*n)]-1`
-/

namespace A097729.P6034725947520014719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086928 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097729.P6034725947520014719

namespace A097729

/-- `∑[A086928(2*n)]-1` -/
def P6034725947520014719.Spec : Prop :=
  ∀ n, P6034725947520014719.a n = A097729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6034725947520014719.correct : P6034725947520014719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097729] [A097729.P6034725947520014719.f1, A097729.P6034725947520014719.a, A097729.P18330606790113630625.a] [A086928, A086928.P2240618517302853141.a]

end A097729

/-! ## A097729.P8701970490934213061

`2*A097728(n)-A097730(n)`
-/

namespace A097729.P8701970490934213061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097728 n - A097730 n

end

end A097729.P8701970490934213061

namespace A097729

/-- `2*A097728(n)-A097730(n)` -/
def P8701970490934213061.Spec : Prop :=
  ∀ n, P8701970490934213061.a n = A097729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8701970490934213061.correct : P8701970490934213061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097729] [A097729.P8701970490934213061.a, A097729.P18330606790113630625.a] [A097728, A097728.P13187707763006519022.a, A097730, A097730.P5868567193047876682.a]

end A097729

/-! ## A097729.P17038625960219350529

`A041060(2*n)/6`
-/

namespace A097729.P17038625960219350529
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041060 (2 * n) : ℚ) / 6

end

end A097729.P17038625960219350529

namespace A097729

/-- `A041060(2*n)/6` -/
def P17038625960219350529.Spec : Prop :=
  ∀ n, P17038625960219350529.a n = (A097729 n : ℚ)

end A097729

/-!
# A097730: Pell equation solutions (6*b(n))^2 - 37*a(n)^2 = -1 with b(n) = A097729(n), n >= 0.

The programs for A097730, the canonical program `A097730.P5868567193047876682` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097730 has offset 0).

The definition of A097730 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097730.P6825735456218502409

`ogf((1-x)/(1-146x+x^2))`
-/

namespace A097730.P6825735456218502409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -146, 1] n

end

end A097730.P6825735456218502409

namespace A097730

/-- `ogf((1-x)/(1-146x+x^2))` -/
def P6825735456218502409.Spec : Prop :=
  ∀ n, P6825735456218502409.a n = A097730 n

/-- Found by the tactic `generating_function`. -/
theorem P6825735456218502409.correct : P6825735456218502409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097730, Nat.add_sub_cancel, A097730.P6825735456218502409.a, A097730.P5868567193047876682.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097730

/-! ## A097730.P5868567193047876682

`146*a(n-1)-a(n-2)` with `a(0)=1, a(1)=145`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097730

/-- `146*a(n-1)-a(n-2)` -/
def P5868567193047876682.Spec : Prop :=
  ∀ n, P5868567193047876682.a n = A097730 n

theorem P5868567193047876682.correct : P5868567193047876682.Spec := by
  intro n
  simp only [A097730]

end A097730

/-! ## A097730.P12587453687936154574

`A041061(2*n)`
-/

namespace A097730.P12587453687936154574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041061 (2 * n)

end

end A097730.P12587453687936154574

namespace A097730

/-- `A041061(2*n)` -/
def P12587453687936154574.Spec : Prop :=
  ∀ n, P12587453687936154574.a n = A097730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12587453687936154574.correct : P12587453687936154574.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097730] [A097730.P12587453687936154574.a, A097730.P5868567193047876682.a] [A041061, A041061.P6792001639751871967.a]

end A097730

/-! ## A097730.P9718592078640178718

`A041271(2*n)`
-/

namespace A097730.P9718592078640178718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041271 (2 * n)

end

end A097730.P9718592078640178718

namespace A097730

/-- `A041271(2*n)` -/
def P9718592078640178718.Spec : Prop :=
  ∀ n, P9718592078640178718.a n = A097730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9718592078640178718.correct : P9718592078640178718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097730] [A097730.P9718592078640178718.a, A097730.P5868567193047876682.a] [A041271, A041271.P13733652415608658387.a]

end A097730

/-! ## A097730.P16549451445142801604

`A041629(2*n)`
-/

namespace A097730.P16549451445142801604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041629 (2 * n)

end

end A097730.P16549451445142801604

namespace A097730

/-- `A041629(2*n)` -/
def P16549451445142801604.Spec : Prop :=
  ∀ n, P16549451445142801604.a n = A097730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16549451445142801604.correct : P16549451445142801604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097730] [A097730.P16549451445142801604.a, A097730.P5868567193047876682.a] [A041629, A041629.P5327938912499404061.a]

end A097730

/-!
# A097731: Chebyshev U(n,x) polynomial evaluated at x=99 gives 2*7^2+1.

The programs for A097731, the canonical program `A097731.P11834956430525248854` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097731 has offset 0).

The definition of A097731 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097731.P2420859923896805232

`ogf(1/(1-198x+x^2))`
-/

namespace A097731.P2420859923896805232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -198, 1] n

end

end A097731.P2420859923896805232

namespace A097731

/-- `ogf(1/(1-198x+x^2))` -/
def P2420859923896805232.Spec : Prop :=
  ∀ n, P2420859923896805232.a n = A097731 n

/-- Found by the tactic `generating_function`. -/
theorem P2420859923896805232.correct : P2420859923896805232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097731, Nat.add_sub_cancel, A097731.P2420859923896805232.a, A097731.P11834956430525248854.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097731

/-! ## A097731.P2724338107668955682

`((99+70*sqrt(2))^(n+1)-(99-70*sqrt(2))^(n+1))/(140*sqrt(2))`
-/

namespace A097731.P2724338107668955682
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((99 + 70 * Real.sqrt (2 : ℝ)) ^ (n + 1) - (99 - 70 * Real.sqrt (2 : ℝ)) ^ (n + 1)) / (140 * Real.sqrt (2 : ℝ))

end

end A097731.P2724338107668955682

namespace A097731

/-- `((99+70*sqrt(2))^(n+1)-(99-70*sqrt(2))^(n+1))/(140*sqrt(2))` -/
def P2724338107668955682.Spec : Prop :=
  ∀ n, P2724338107668955682.a n = (A097731 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P2724338107668955682.correct : P2724338107668955682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097731, Nat.add_sub_cancel, A097731.P2724338107668955682.a, A097731.P11834956430525248854.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097731, Nat.add_sub_cancel, A097731.P2724338107668955682.a, A097731.P11834956430525248854.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A097731

/-! ## A097731.P11834956430525248854

`2*99*a(n-1)-a(n-2)` with `a(0)=1, a(1)=198`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097731

/-- `2*99*a(n-1)-a(n-2)` -/
def P11834956430525248854.Spec : Prop :=
  ∀ n, P11834956430525248854.a n = A097731 n

theorem P11834956430525248854.correct : P11834956430525248854.Spec := by
  intro n
  simp only [A097731]

end A097731

/-! ## A097731.P8128441863725097190

`∑[A097733(n)]`
-/

namespace A097731.P8128441863725097190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097733 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097731.P8128441863725097190

namespace A097731

/-- `∑[A097733(n)]` -/
def P8128441863725097190.Spec : Prop :=
  ∀ n, P8128441863725097190.a n = A097731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8128441863725097190.correct : P8128441863725097190.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097731] [A097731.P8128441863725097190.f1, A097731.P8128441863725097190.a, A097731.P11834956430525248854.a] [A097733, A097733.P6831716205488381978.a]

end A097731

/-! ## A097731.P3663130095618342998

`∑[A041085(2*n)]`
-/

namespace A097731.P3663130095618342998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041085 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097731.P3663130095618342998

namespace A097731

/-- `∑[A041085(2*n)]` -/
def P3663130095618342998.Spec : Prop :=
  ∀ n, P3663130095618342998.a n = A097731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3663130095618342998.correct : P3663130095618342998.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097731] [A097731.P3663130095618342998.f1, A097731.P3663130095618342998.a, A097731.P11834956430525248854.a] [A041085, A041085.P15273050580975401867.a]

end A097731

/-!
# A097732: Pell equation solutions (7*a(n))^2 - 2*(5*b(n))^2 = -1 with b(n):=A097733(n), n >= 0. Note that D=50=2*5^2 is not squarefree.

The programs for A097732, the canonical program `A097732.P5095835172382865306` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097732 has offset 0).

The definition of A097732 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097732.P5532179638609407956

`ogf((1+x)/(1-198x+x^2))`
-/

namespace A097732.P5532179638609407956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -198, 1] n

end

end A097732.P5532179638609407956

namespace A097732

/-- `ogf((1+x)/(1-198x+x^2))` -/
def P5532179638609407956.Spec : Prop :=
  ∀ n, P5532179638609407956.a n = A097732 n

/-- Found by the tactic `generating_function`. -/
theorem P5532179638609407956.correct : P5532179638609407956.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097732, Nat.add_sub_cancel, A097732.P5532179638609407956.a, A097732.P5095835172382865306.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097732

/-! ## A097732.P5095835172382865306

`198*a(n-1)-a(n-2)` with `a(0)=1, a(1)=199`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097732

/-- `198*a(n-1)-a(n-2)` -/
def P5095835172382865306.Spec : Prop :=
  ∀ n, P5095835172382865306.a n = A097732 n

theorem P5095835172382865306.correct : P5095835172382865306.Spec := by
  intro n
  simp only [A097732]

end A097732

/-! ## A097732.P17471333417715592474

`∑[A099425(6*n)]`
-/

namespace A097732.P17471333417715592474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099425 (6 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097732.P17471333417715592474

namespace A097732

/-- `∑[A099425(6*n)]` -/
def P17471333417715592474.Spec : Prop :=
  ∀ n, P17471333417715592474.a n = A097732 n

end A097732

/-! ## A097732.P12503495900546836039

`A041177(4*n+1)`
-/

namespace A097732.P12503495900546836039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041177 (4 * n + 1)

end

end A097732.P12503495900546836039

namespace A097732

/-- `A041177(4*n+1)` -/
def P12503495900546836039.Spec : Prop :=
  ∀ n, P12503495900546836039.a n = A097732 n

end A097732

/-! ## A097732.P3223181054024037229

`A041745(4*n+1)`
-/

namespace A097732.P3223181054024037229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041745 (4 * n + 1)

end

end A097732.P3223181054024037229

namespace A097732

/-- `A041745(4*n+1)` -/
def P3223181054024037229.Spec : Prop :=
  ∀ n, P3223181054024037229.a n = A097732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3223181054024037229.correct : P3223181054024037229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097732] [A097732.P3223181054024037229.a, A097732.P5095835172382865306.a] [A041745, A041745.P8095770582301270811.a]

end A097732

/-!
# A097733: Pell equation solutions (7*b(n))^2 - 2*(5*a(n))^2 = -1 with b(n) = A097732(n), n >= 0. Note that D = 50 = 2*5^2 is not squarefree.

The programs for A097733, the canonical program `A097733.P6831716205488381978` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097733 has offset 0).

The definition of A097733 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097733.P5308817953681574947

`ogf((1-x)/(1-198x+x^2))`
-/

namespace A097733.P5308817953681574947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -198, 1] n

end

end A097733.P5308817953681574947

namespace A097733

/-- `ogf((1-x)/(1-198x+x^2))` -/
def P5308817953681574947.Spec : Prop :=
  ∀ n, P5308817953681574947.a n = A097733 n

/-- Found by the tactic `generating_function`. -/
theorem P5308817953681574947.correct : P5308817953681574947.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097733, Nat.add_sub_cancel, A097733.P5308817953681574947.a, A097733.P6831716205488381978.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097733

/-! ## A097733.P6831716205488381978

`198*a(n-1)-a(n-2)` with `a(0)=1, a(1)=197`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097733

/-- `198*a(n-1)-a(n-2)` -/
def P6831716205488381978.Spec : Prop :=
  ∀ n, P6831716205488381978.a n = A097733 n

theorem P6831716205488381978.correct : P6831716205488381978.Spec := by
  intro n
  simp only [A097733]

end A097733

/-! ## A097733.P11875830108429177860

`A003499(3*n)-a(n-1)` with `a(0)=1`
-/

namespace A097733.P11875830108429177860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A003499 (3 * n) - a (n - 1)

end

end A097733.P11875830108429177860

namespace A097733

/-- `A003499(3*n)-a(n-1)` -/
def P11875830108429177860.Spec : Prop :=
  ∀ n, P11875830108429177860.a n = A097733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11875830108429177860.correct : P11875830108429177860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097733] [A097733.P11875830108429177860.a, A097733.P6831716205488381978.a] [A003499, A003499.P14975825228902094244.a]

end A097733

/-! ## A097733.P13733500810655904598

`A041085(2*n)`
-/

namespace A097733.P13733500810655904598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041085 (2 * n)

end

end A097733.P13733500810655904598

namespace A097733

/-- `A041085(2*n)` -/
def P13733500810655904598.Spec : Prop :=
  ∀ n, P13733500810655904598.a n = A097733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13733500810655904598.correct : P13733500810655904598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097733] [A097733.P13733500810655904598.a, A097733.P6831716205488381978.a] [A041085, A041085.P15273050580975401867.a]

end A097733

/-! ## A097733.P11150872833417779548

`A041371(2*n)`
-/

namespace A097733.P11150872833417779548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041371 (2 * n)

end

end A097733.P11150872833417779548

namespace A097733

/-- `A041371(2*n)` -/
def P11150872833417779548.Spec : Prop :=
  ∀ n, P11150872833417779548.a n = A097733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11150872833417779548.correct : P11150872833417779548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097733] [A097733.P11150872833417779548.a, A097733.P6831716205488381978.a] [A041371, A041371.P842842743325150487.a]

end A097733

/-!
# A097734: Chebyshev U(n,x) polynomial evaluated at x=129 = 3*43.

The programs for A097734, the canonical program `A097734.P16360343560500516691` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097734 has offset 0).

The definition of A097734 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097734.P6155578210863011636

`ogf(1/(1-258x+x^2))`
-/

namespace A097734.P6155578210863011636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -258, 1] n

end

end A097734.P6155578210863011636

namespace A097734

/-- `ogf(1/(1-258x+x^2))` -/
def P6155578210863011636.Spec : Prop :=
  ∀ n, P6155578210863011636.a n = A097734 n

/-- Found by the tactic `generating_function`. -/
theorem P6155578210863011636.correct : P6155578210863011636.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097734, Nat.add_sub_cancel, A097734.P6155578210863011636.a, A097734.P16360343560500516691.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097734

/-! ## A097734.P12621331912932687346

`((129+16*sqrt(65))^(n+1)-(129-16*sqrt(65))^(n+1))/(32*sqrt(65))`
-/

namespace A097734.P12621331912932687346
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((129 + 16 * Real.sqrt (65 : ℝ)) ^ (n + 1) - (129 - 16 * Real.sqrt (65 : ℝ)) ^ (n + 1)) / (32 * Real.sqrt (65 : ℝ))

end

end A097734.P12621331912932687346

namespace A097734

/-- `((129+16*sqrt(65))^(n+1)-(129-16*sqrt(65))^(n+1))/(32*sqrt(65))` -/
def P12621331912932687346.Spec : Prop :=
  ∀ n, P12621331912932687346.a n = (A097734 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12621331912932687346.correct : P12621331912932687346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097734, Nat.add_sub_cancel, A097734.P12621331912932687346.a, A097734.P16360343560500516691.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097734, Nat.add_sub_cancel, A097734.P12621331912932687346.a, A097734.P16360343560500516691.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A097734

/-! ## A097734.P16360343560500516691

`2*129*a(n-1)-a(n-2)` with `a(0)=1, a(1)=258`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097734

/-- `2*129*a(n-1)-a(n-2)` -/
def P16360343560500516691.Spec : Prop :=
  ∀ n, P16360343560500516691.a n = A097734 n

theorem P16360343560500516691.correct : P16360343560500516691.Spec := by
  intro n
  simp only [A097734]

end A097734

/-! ## A097734.P12472451508851848809

`∑[A097736(n)]`
-/

namespace A097734.P12472451508851848809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097736 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097734.P12472451508851848809

namespace A097734

/-- `∑[A097736(n)]` -/
def P12472451508851848809.Spec : Prop :=
  ∀ n, P12472451508851848809.a n = A097734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12472451508851848809.correct : P12472451508851848809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097734] [A097734.P12472451508851848809.f1, A097734.P12472451508851848809.a, A097734.P16360343560500516691.a] [A097736, A097736.P1023776133720185312.a]

end A097734

/-! ## A097734.P9851957099789718577

`∑[A041113(2*n)]`
-/

namespace A097734.P9851957099789718577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041113 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097734.P9851957099789718577

namespace A097734

/-- `∑[A041113(2*n)]` -/
def P9851957099789718577.Spec : Prop :=
  ∀ n, P9851957099789718577.a n = A097734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9851957099789718577.correct : P9851957099789718577.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097734] [A097734.P9851957099789718577.f1, A097734.P9851957099789718577.a, A097734.P16360343560500516691.a] [A041113, A041113.P11877642920065015939.a]

end A097734

/-!
# A097735: Pell equation solutions (8*a(n))^2 - 65*b(n)^2 = -1 with b(n):=A097736(n), n >= 0.

The programs for A097735, the canonical program `A097735.P9663649999008401181` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097735 has offset 0).

The definition of A097735 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097735.P15554379449856376925

`ogf((1+x)/(1-258x+x^2))`
-/

namespace A097735.P15554379449856376925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -258, 1] n

end

end A097735.P15554379449856376925

namespace A097735

/-- `ogf((1+x)/(1-258x+x^2))` -/
def P15554379449856376925.Spec : Prop :=
  ∀ n, P15554379449856376925.a n = A097735 n

/-- Found by the tactic `generating_function`. -/
theorem P15554379449856376925.correct : P15554379449856376925.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097735, Nat.add_sub_cancel, A097735.P15554379449856376925.a, A097735.P9663649999008401181.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097735

/-! ## A097735.P9663649999008401181

`258*a(n-1)-a(n-2)` with `a(0)=1, a(1)=259`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097735

/-- `258*a(n-1)-a(n-2)` -/
def P9663649999008401181.Spec : Prop :=
  ∀ n, P9663649999008401181.a n = A097735 n

theorem P9663649999008401181.correct : P9663649999008401181.Spec := by
  intro n
  simp only [A097735]

end A097735

/-! ## A097735.P5033547214384238894

`A041112(2*n)/8`
-/

namespace A097735.P5033547214384238894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041112 (2 * n) : ℚ) / 8

end

end A097735.P5033547214384238894

namespace A097735

/-- `A041112(2*n)/8` -/
def P5033547214384238894.Spec : Prop :=
  ∀ n, P5033547214384238894.a n = (A097735 n : ℚ)

end A097735

/-! ## A097735.P4439543988637213837

`∑[A090305(2*n)]-1`
-/

namespace A097735.P4439543988637213837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090305 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097735.P4439543988637213837

namespace A097735

/-- `∑[A090305(2*n)]-1` -/
def P4439543988637213837.Spec : Prop :=
  ∀ n, P4439543988637213837.a n = A097735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4439543988637213837.correct : P4439543988637213837.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097735] [A097735.P4439543988637213837.f1, A097735.P4439543988637213837.a, A097735.P9663649999008401181.a] [A090305, A090305.P10733376927956433401.a]

end A097735

/-! ## A097735.P2243588381720074609

`2*A097734(n)-A097736(n)`
-/

namespace A097735.P2243588381720074609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097734 n - A097736 n

end

end A097735.P2243588381720074609

namespace A097735

/-- `2*A097734(n)-A097736(n)` -/
def P2243588381720074609.Spec : Prop :=
  ∀ n, P2243588381720074609.a n = A097735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2243588381720074609.correct : P2243588381720074609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097735] [A097735.P2243588381720074609.a, A097735.P9663649999008401181.a] [A097734, A097734.P16360343560500516691.a, A097736, A097736.P1023776133720185312.a]

end A097735

/-!
# A097736: Pell equation solutions (8*b(n))^2 - 65*a(n)^2 = -1 with b(n) = A097735(n), n >= 0.

The programs for A097736, the canonical program `A097736.P1023776133720185312` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097736 has offset 0).

The definition of A097736 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097736.P14816077047370370959

`ogf((1-x)/(1-258x+x^2))`
-/

namespace A097736.P14816077047370370959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -258, 1] n

end

end A097736.P14816077047370370959

namespace A097736

/-- `ogf((1-x)/(1-258x+x^2))` -/
def P14816077047370370959.Spec : Prop :=
  ∀ n, P14816077047370370959.a n = A097736 n

/-- Found by the tactic `generating_function`. -/
theorem P14816077047370370959.correct : P14816077047370370959.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097736, Nat.add_sub_cancel, A097736.P14816077047370370959.a, A097736.P1023776133720185312.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097736

/-! ## A097736.P1023776133720185312

`258*a(n-1)-a(n-2)` with `a(0)=1, a(1)=257`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097736

/-- `258*a(n-1)-a(n-2)` -/
def P1023776133720185312.Spec : Prop :=
  ∀ n, P1023776133720185312.a n = A097736 n

theorem P1023776133720185312.correct : P1023776133720185312.Spec := by
  intro n
  simp only [A097736]

end A097736

/-! ## A097736.P10191297845863856886

`A041113(2*n)`
-/

namespace A097736.P10191297845863856886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041113 (2 * n)

end

end A097736.P10191297845863856886

namespace A097736

/-- `A041113(2*n)` -/
def P10191297845863856886.Spec : Prop :=
  ∀ n, P10191297845863856886.a n = A097736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10191297845863856886.correct : P10191297845863856886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097736] [A097736.P10191297845863856886.a, A097736.P1023776133720185312.a] [A041113, A041113.P11877642920065015939.a]

end A097736

/-! ## A097736.P1054995005858533428

`A041487(2*n)`
-/

namespace A097736.P1054995005858533428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041487 (2 * n)

end

end A097736.P1054995005858533428

namespace A097736

/-- `A041487(2*n)` -/
def P1054995005858533428.Spec : Prop :=
  ∀ n, P1054995005858533428.a n = A097736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1054995005858533428.correct : P1054995005858533428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097736] [A097736.P1054995005858533428.a, A097736.P1023776133720185312.a] [A041487, A041487.P13768263578995308418.a]

end A097736

/-! ## A097736.P10299355648962046323

`filter[A041113(n), #%2]`
-/

namespace A097736.P10299355648962046323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041113 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 2 = 1) n)

end

end A097736.P10299355648962046323

namespace A097736

/-- `filter[A041113(n), #%2]` -/
def P10299355648962046323.Spec : Prop :=
  ∀ n, P10299355648962046323.a n = A097736 n

end A097736

/-!
# A097737: Chebyshev U(n,x) polynomial evaluated at x=163.

The programs for A097737, the canonical program `A097737.P3598999891656047480` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097737 has offset 0).

The definition of A097737 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097737.P15551112173857253303

`ogf(1/(1-326x+x^2))`
-/

namespace A097737.P15551112173857253303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -326, 1] n

end

end A097737.P15551112173857253303

namespace A097737

/-- `ogf(1/(1-326x+x^2))` -/
def P15551112173857253303.Spec : Prop :=
  ∀ n, P15551112173857253303.a n = A097737 n

/-- Found by the tactic `generating_function`. -/
theorem P15551112173857253303.correct : P15551112173857253303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097737, Nat.add_sub_cancel, A097737.P15551112173857253303.a, A097737.P3598999891656047480.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097737

/-! ## A097737.P3078568699673142782

`((163+18*sqrt(82))^(n+1)-(163-18*sqrt(82))^(n+1))/(36*sqrt(82))`
-/

namespace A097737.P3078568699673142782
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((163 + 18 * Real.sqrt (82 : ℝ)) ^ (n + 1) - (163 - 18 * Real.sqrt (82 : ℝ)) ^ (n + 1)) / (36 * Real.sqrt (82 : ℝ))

end

end A097737.P3078568699673142782

namespace A097737

/-- `((163+18*sqrt(82))^(n+1)-(163-18*sqrt(82))^(n+1))/(36*sqrt(82))` -/
def P3078568699673142782.Spec : Prop :=
  ∀ n, P3078568699673142782.a n = (A097737 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P3078568699673142782.correct : P3078568699673142782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097737, Nat.add_sub_cancel, A097737.P3078568699673142782.a, A097737.P3598999891656047480.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097737, Nat.add_sub_cancel, A097737.P3078568699673142782.a, A097737.P3598999891656047480.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A097737

/-! ## A097737.P3598999891656047480

`2*163*a(n-1)-a(n-2)` with `a(0)=1, a(1)=326`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097737

/-- `2*163*a(n-1)-a(n-2)` -/
def P3598999891656047480.Spec : Prop :=
  ∀ n, P3598999891656047480.a n = A097737 n

theorem P3598999891656047480.correct : P3598999891656047480.Spec := by
  intro n
  simp only [A097737]

end A097737

/-! ## A097737.P16665437236419982477

`∑[A097739(n)]`
-/

namespace A097737.P16665437236419982477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097737.P16665437236419982477

namespace A097737

/-- `∑[A097739(n)]` -/
def P16665437236419982477.Spec : Prop :=
  ∀ n, P16665437236419982477.a n = A097737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16665437236419982477.correct : P16665437236419982477.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097737] [A097737.P16665437236419982477.f1, A097737.P16665437236419982477.a, A097737.P3598999891656047480.a] [A097739, A097739.P15598569974325785591.a]

end A097737

/-! ## A097737.P9961236589625962776

`∑[A041145(2*n)]`
-/

namespace A097737.P9961236589625962776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041145 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097737.P9961236589625962776

namespace A097737

/-- `∑[A041145(2*n)]` -/
def P9961236589625962776.Spec : Prop :=
  ∀ n, P9961236589625962776.a n = A097737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9961236589625962776.correct : P9961236589625962776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097737] [A097737.P9961236589625962776.f1, A097737.P9961236589625962776.a, A097737.P3598999891656047480.a] [A041145, A041145.P849536448268898359.a]

end A097737

/-!
# A097738: Pell equation solutions (9*a(n))^2 - 82*b(n)^2 = -1 with b(n):=A097739(n), n >= 0.

The programs for A097738, the canonical program `A097738.P13531765774211978018` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097738 has offset 0).

The definition of A097738 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097738.P12348137341973673903

`ogf((1+x)/(1-326x+x^2))`
-/

namespace A097738.P12348137341973673903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -326, 1] n

end

end A097738.P12348137341973673903

namespace A097738

/-- `ogf((1+x)/(1-326x+x^2))` -/
def P12348137341973673903.Spec : Prop :=
  ∀ n, P12348137341973673903.a n = A097738 n

/-- Found by the tactic `generating_function`. -/
theorem P12348137341973673903.correct : P12348137341973673903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097738, Nat.add_sub_cancel, A097738.P12348137341973673903.a, A097738.P13531765774211978018.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097738

/-! ## A097738.P13531765774211978018

`326*a(n-1)-a(n-2)` with `a(0)=1, a(1)=327`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097738

/-- `326*a(n-1)-a(n-2)` -/
def P13531765774211978018.Spec : Prop :=
  ∀ n, P13531765774211978018.a n = A097738 n

theorem P13531765774211978018.correct : P13531765774211978018.Spec := by
  intro n
  simp only [A097738]

end A097738

/-! ## A097738.P9146603138284000904

`A041144(2*n)/9`
-/

namespace A097738.P9146603138284000904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041144 (2 * n) : ℚ) / 9

end

end A097738.P9146603138284000904

namespace A097738

/-- `A041144(2*n)/9` -/
def P9146603138284000904.Spec : Prop :=
  ∀ n, P9146603138284000904.a n = (A097738 n : ℚ)

end A097738

/-! ## A097738.P7302971911076795390

`∑[A090307(2*n)]-1`
-/

namespace A097738.P7302971911076795390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090307 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097738.P7302971911076795390

namespace A097738

/-- `∑[A090307(2*n)]-1` -/
def P7302971911076795390.Spec : Prop :=
  ∀ n, P7302971911076795390.a n = A097738 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7302971911076795390.correct : P7302971911076795390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097738] [A097738.P7302971911076795390.f1, A097738.P7302971911076795390.a, A097738.P13531765774211978018.a] [A090307, A090307.P6801341768619518071.a]

end A097738

/-! ## A097738.P9092188324484317350

`A090307(A005408(n))/18`
-/

namespace A097738.P9092188324484317350
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090307 (A005408 n).toNat : ℚ) / 18

end

end A097738.P9092188324484317350

namespace A097738

/-- `A090307(A005408(n))/18` -/
def P9092188324484317350.Spec : Prop :=
  ∀ n, P9092188324484317350.a n = (A097738 n : ℚ)

end A097738

/-!
# A097739: Pell equation solutions (9*b(n))^2 - 82*a(n)^2 = -1 with b(n) = A097738(n), n >= 0.

The programs for A097739, the canonical program `A097739.P15598569974325785591` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097739 has offset 0).

The definition of A097739 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097739.P2386622046199995292

`ogf((1-x)/(1-326x+x^2))`
-/

namespace A097739.P2386622046199995292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -326, 1] n

end

end A097739.P2386622046199995292

namespace A097739

/-- `ogf((1-x)/(1-326x+x^2))` -/
def P2386622046199995292.Spec : Prop :=
  ∀ n, P2386622046199995292.a n = A097739 n

/-- Found by the tactic `generating_function`. -/
theorem P2386622046199995292.correct : P2386622046199995292.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097739, Nat.add_sub_cancel, A097739.P2386622046199995292.a, A097739.P15598569974325785591.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097739

/-! ## A097739.P15598569974325785591

`326*a(n-1)-a(n-2)` with `a(0)=1, a(1)=325`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097739

/-- `326*a(n-1)-a(n-2)` -/
def P15598569974325785591.Spec : Prop :=
  ∀ n, P15598569974325785591.a n = A097739 n

theorem P15598569974325785591.correct : P15598569974325785591.Spec := by
  intro n
  simp only [A097739]

end A097739

/-! ## A097739.P15116542361417626570

`A041145(2*n)`
-/

namespace A097739.P15116542361417626570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041145 (2 * n)

end

end A097739.P15116542361417626570

namespace A097739

/-- `A041145(2*n)` -/
def P15116542361417626570.Spec : Prop :=
  ∀ n, P15116542361417626570.a n = A097739 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15116542361417626570.correct : P15116542361417626570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097739] [A097739.P15116542361417626570.a, A097739.P15598569974325785591.a] [A041145, A041145.P849536448268898359.a]

end A097739

/-! ## A097739.P9914661225426453917

`A041619(2*n)`
-/

namespace A097739.P9914661225426453917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041619 (2 * n)

end

end A097739.P9914661225426453917

namespace A097739

/-- `A041619(2*n)` -/
def P9914661225426453917.Spec : Prop :=
  ∀ n, P9914661225426453917.a n = A097739 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9914661225426453917.correct : P9914661225426453917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097739] [A097739.P9914661225426453917.a, A097739.P15598569974325785591.a] [A041619, A041619.P6866599115739835418.a]

end A097739

/-! ## A097739.P11249226016336444470

`A042421(2*n)`
-/

namespace A097739.P11249226016336444470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042421 (2 * n)

end

end A097739.P11249226016336444470

namespace A097739

/-- `A042421(2*n)` -/
def P11249226016336444470.Spec : Prop :=
  ∀ n, P11249226016336444470.a n = A097739 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11249226016336444470.correct : P11249226016336444470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097739] [A097739.P11249226016336444470.a, A097739.P15598569974325785591.a] [A042421, A042421.P1760640046289690139.a]

end A097739

/-!
# A097740: Chebyshev U(n,x) polynomial evaluated at x=201.

The programs for A097740, the canonical program `A097740.P9485778539835199811` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097740 has offset 0).

The definition of A097740 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097740.P7793531560685838657

`ogf(1/(1-402x+x^2))`
-/

namespace A097740.P7793531560685838657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -402, 1] n

end

end A097740.P7793531560685838657

namespace A097740

/-- `ogf(1/(1-402x+x^2))` -/
def P7793531560685838657.Spec : Prop :=
  ∀ n, P7793531560685838657.a n = A097740 n

/-- Found by the tactic `generating_function`. -/
theorem P7793531560685838657.correct : P7793531560685838657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097740, Nat.add_sub_cancel, A097740.P7793531560685838657.a, A097740.P9485778539835199811.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097740

/-! ## A097740.P12186856770766722063

`((201+20*sqrt(101))^(n+1)-(201-20*sqrt(101))^(n+1))/(40*sqrt(101))`
-/

namespace A097740.P12186856770766722063
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((201 + 20 * Real.sqrt (101 : ℝ)) ^ (n + 1) - (201 - 20 * Real.sqrt (101 : ℝ)) ^ (n + 1)) / (40 * Real.sqrt (101 : ℝ))

end

end A097740.P12186856770766722063

namespace A097740

/-- `((201+20*sqrt(101))^(n+1)-(201-20*sqrt(101))^(n+1))/(40*sqrt(101))` -/
def P12186856770766722063.Spec : Prop :=
  ∀ n, P12186856770766722063.a n = (A097740 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P12186856770766722063.correct : P12186856770766722063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A097740, Nat.add_sub_cancel, A097740.P12186856770766722063.a, A097740.P9485778539835199811.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A097740, Nat.add_sub_cancel, A097740.P12186856770766722063.a, A097740.P9485778539835199811.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A097740

/-! ## A097740.P9485778539835199811

`2*201*a(n-1)-a(n-2)` with `a(0)=1, a(1)=402`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097740

/-- `2*201*a(n-1)-a(n-2)` -/
def P9485778539835199811.Spec : Prop :=
  ∀ n, P9485778539835199811.a n = A097740 n

theorem P9485778539835199811.correct : P9485778539835199811.Spec := by
  intro n
  simp only [A097740]

end A097740

/-! ## A097740.P5626147654983646713

`∑[A097742(n)]`
-/

namespace A097740.P5626147654983646713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097742 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097740.P5626147654983646713

namespace A097740

/-- `∑[A097742(n)]` -/
def P5626147654983646713.Spec : Prop :=
  ∀ n, P5626147654983646713.a n = A097740 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5626147654983646713.correct : P5626147654983646713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097740] [A097740.P5626147654983646713.f1, A097740.P5626147654983646713.a, A097740.P9485778539835199811.a] [A097742, A097742.P415954717977772531.a]

end A097740

/-! ## A097740.P12636255926921655658

`∑[A041181(2*n)]`
-/

namespace A097740.P12636255926921655658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041181 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097740.P12636255926921655658

namespace A097740

/-- `∑[A041181(2*n)]` -/
def P12636255926921655658.Spec : Prop :=
  ∀ n, P12636255926921655658.a n = A097740 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12636255926921655658.correct : P12636255926921655658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097740] [A097740.P12636255926921655658.f1, A097740.P12636255926921655658.a, A097740.P9485778539835199811.a] [A041181, A041181.P7418229576895434928.a]

end A097740

/-!
# A097741: Pell equation solutions (10*a(n))^2 - 101*b(n)^2 = -1 with b(n) = A097742(n), n >= 0.

The programs for A097741, the canonical program `A097741.P11054282542357330925` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097741 has offset 0).

The definition of A097741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097741.P11278175223148917920

`ogf((1+x)/(1-402x+x^2))`
-/

namespace A097741.P11278175223148917920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -402, 1] n

end

end A097741.P11278175223148917920

namespace A097741

/-- `ogf((1+x)/(1-402x+x^2))` -/
def P11278175223148917920.Spec : Prop :=
  ∀ n, P11278175223148917920.a n = A097741 n

/-- Found by the tactic `generating_function`. -/
theorem P11278175223148917920.correct : P11278175223148917920.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097741, Nat.add_sub_cancel, A097741.P11278175223148917920.a, A097741.P11054282542357330925.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097741

/-! ## A097741.P11054282542357330925

`402*a(n-1)-a(n-2)` with `a(0)=1, a(1)=403`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097741

/-- `402*a(n-1)-a(n-2)` -/
def P11054282542357330925.Spec : Prop :=
  ∀ n, P11054282542357330925.a n = A097741 n

theorem P11054282542357330925.correct : P11054282542357330925.Spec := by
  intro n
  simp only [A097741]

end A097741

/-! ## A097741.P3671608833523460506

`A041180(2*n)/10`
-/

namespace A097741.P3671608833523460506
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041180 (2 * n) : ℚ) / 10

end

end A097741.P3671608833523460506

namespace A097741

/-- `A041180(2*n)/10` -/
def P3671608833523460506.Spec : Prop :=
  ∀ n, P3671608833523460506.a n = (A097741 n : ℚ)

end A097741

/-! ## A097741.P7317768835128193699

`∑[A090309(2*n)]-1`
-/

namespace A097741.P7317768835128193699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090309 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097741.P7317768835128193699

namespace A097741

/-- `∑[A090309(2*n)]-1` -/
def P7317768835128193699.Spec : Prop :=
  ∀ n, P7317768835128193699.a n = A097741 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7317768835128193699.correct : P7317768835128193699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097741] [A097741.P7317768835128193699.f1, A097741.P7317768835128193699.a, A097741.P11054282542357330925.a] [A090309, A090309.P11567161007435875914.a]

end A097741

/-! ## A097741.P8207479927204518235

`∑[2*A227152(n)]-1`
-/

namespace A097741.P8207479927204518235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A227152 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097741.P8207479927204518235

namespace A097741

/-- `∑[2*A227152(n)]-1` -/
def P8207479927204518235.Spec : Prop :=
  ∀ n, P8207479927204518235.a n = A097741 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8207479927204518235.correct : P8207479927204518235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097741] [A097741.P8207479927204518235.f1, A097741.P8207479927204518235.a, A097741.P11054282542357330925.a] [A227152, A227152.P9336854847163426565.a]

end A097741

/-!
# A097742: Pell equation solutions (10*b(n))^2 - 101*a(n)^2 = -1 with b(n) = A097741(n), n >= 0.

The programs for A097742, the canonical program `A097742.P415954717977772531` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097742 has offset 0).

The definition of A097742 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097742.P6000642872550138111

`ogf((1-x)/(1-402x+x^2))`
-/

namespace A097742.P6000642872550138111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -402, 1] n

end

end A097742.P6000642872550138111

namespace A097742

/-- `ogf((1-x)/(1-402x+x^2))` -/
def P6000642872550138111.Spec : Prop :=
  ∀ n, P6000642872550138111.a n = A097742 n

/-- Found by the tactic `generating_function`. -/
theorem P6000642872550138111.correct : P6000642872550138111.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097742, Nat.add_sub_cancel, A097742.P6000642872550138111.a, A097742.P415954717977772531.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097742

/-! ## A097742.P415954717977772531

`402*a(n-1)-a(n-2)` with `a(0)=1, a(1)=401`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097742

/-- `402*a(n-1)-a(n-2)` -/
def P415954717977772531.Spec : Prop :=
  ∀ n, P415954717977772531.a n = A097742 n

theorem P415954717977772531.correct : P415954717977772531.Spec := by
  intro n
  simp only [A097742]

end A097742

/-! ## A097742.P7642893923503083930

`A041181(2*n)`
-/

namespace A097742.P7642893923503083930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041181 (2 * n)

end

end A097742.P7642893923503083930

namespace A097742

/-- `A041181(2*n)` -/
def P7642893923503083930.Spec : Prop :=
  ∀ n, P7642893923503083930.a n = A097742 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7642893923503083930.correct : P7642893923503083930.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097742] [A097742.P7642893923503083930.a, A097742.P415954717977772531.a] [A041181, A041181.P7418229576895434928.a]

end A097742

/-! ## A097742.P7161785411743798219

`A041767(2*n)`
-/

namespace A097742.P7161785411743798219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041767 (2 * n)

end

end A097742.P7161785411743798219

namespace A097742

/-- `A041767(2*n)` -/
def P7161785411743798219.Spec : Prop :=
  ∀ n, P7161785411743798219.a n = A097742 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7161785411743798219.correct : P7161785411743798219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097742] [A097742.P7161785411743798219.a, A097742.P415954717977772531.a] [A041767, A041767.P621879621765744494.a]

end A097742

/-! ## A097742.P8749515872760231670

`A042757(2*n+n%2+2*n+n%2)`
-/

namespace A097742.P8749515872760231670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042757 (2 * n + n % 2 + (2 * n + n % 2))

end

end A097742.P8749515872760231670

namespace A097742

/-- `A042757(2*n+n%2+2*n+n%2)` -/
def P8749515872760231670.Spec : Prop :=
  ∀ n, P8749515872760231670.a n = A097742 n

end A097742

/-!
# A097743: Numbers of the form 3*2^(p - 1) - 1 where p is prime.

The programs for A097743, the canonical program `A097743.P1935338259299383222` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097743 has offset 1).

The definition of A097743 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097743.P13190969152036761508

`3*2^(A000040(n+1)-1)-1`
-/

namespace A097743.P13190969152036761508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (2 : ℚ) ^ (A000040 (n + 1) - 1 : ℤ) - 1

end

end A097743.P13190969152036761508

namespace A097743

/-- `3*2^(A000040(n+1)-1)-1` -/
def P13190969152036761508.Spec : Prop :=
  ∀ n, P13190969152036761508.a n = (A097743 (n + 1) : ℚ)

end A097743

/-! ## A097743.P1935338259299383222

`A001348(n+1)+A061286(n+1)`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097743

/-- `A001348(n+1)+A061286(n+1)` -/
def P1935338259299383222.Spec : Prop :=
  ∀ n, P1935338259299383222.a n = A097743 (n + 1)

theorem P1935338259299383222.correct : P1935338259299383222.Spec := by
  intro n
  simp only [A097743, Nat.add_sub_cancel]

end A097743

/-! ## A097743.P16911336160522771589

`A290195(p?[comp[n²]])`
-/

namespace A097743.P16911336160522771589
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290195 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A097743.P16911336160522771589

namespace A097743

/-- `A290195(p?[comp[n²]])` -/
def P16911336160522771589.Spec : Prop :=
  ∀ n, P16911336160522771589.a n = A097743 (n + 1)

end A097743

/-! ## A097743.P12101967402695259072

`3*A061286(n+1)-1`
-/

namespace A097743.P12101967402695259072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A061286 (n + 1) - 1

end

end A097743.P12101967402695259072

namespace A097743

/-- `3*A061286(n+1)-1` -/
def P12101967402695259072.Spec : Prop :=
  ∀ n, P12101967402695259072.a n = A097743 (n + 1)

end A097743

/-! ## A097743.P10882831910212982571

`3*A098102(n+1)+2`
-/

namespace A097743.P10882831910212982571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A098102 (n + 1) + 2

end

end A097743.P10882831910212982571

namespace A097743

/-- `3*A098102(n+1)+2` -/
def P10882831910212982571.Spec : Prop :=
  ∀ n, P10882831910212982571.a n = A097743 (n + 1)

end A097743

/-! ## A097743.P3777650494970522365

`3*A278741(n+1)-4`
-/

namespace A097743.P3777650494970522365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A278741 (n + 1) - 4

end

end A097743.P3777650494970522365

namespace A097743

/-- `3*A278741(n+1)-4` -/
def P3777650494970522365.Spec : Prop :=
  ∀ n, P3777650494970522365.a n = A097743 (n + 1)

end A097743

/-! ## A097743.P17232035322051989073

`3*record[2^A000010(n+1)]-1`
-/

namespace A097743.P17232035322051989073
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000010 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1

end

end A097743.P17232035322051989073

namespace A097743

/-- `3*record[2^A000010(n+1)]-1` -/
def P17232035322051989073.Spec : Prop :=
  ∀ n, P17232035322051989073.a n = (A097743 (n + 1) : ℚ)

end A097743

/-! ## A097743.P10754870135039684810

`A003073(A001748(n+1))`
-/

namespace A097743.P10754870135039684810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003073 (A001748 (n + 1)).toNat

end

end A097743.P10754870135039684810

namespace A097743

/-- `A003073(A001748(n+1))` -/
def P10754870135039684810.Spec : Prop :=
  ∀ n, P10754870135039684810.a n = A097743 (n + 1)

end A097743

/-! ## A097743.P4109824898951467623

`A055010(A000040(n+1))`
-/

namespace A097743.P4109824898951467623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055010 (A000040 (n + 1)).toNat

end

end A097743.P4109824898951467623

namespace A097743

/-- `A055010(A000040(n+1))` -/
def P4109824898951467623.Spec : Prop :=
  ∀ n, P4109824898951467623.a n = A097743 (n + 1)

end A097743

/-! ## A097743.P14107612883404216131

`A052940(A006093(n+1))`
-/

namespace A097743.P14107612883404216131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052940 (A006093 (n + 1)).toNat

end

end A097743.P14107612883404216131

namespace A097743

/-- `A052940(A006093(n+1))` -/
def P14107612883404216131.Spec : Prop :=
  ∀ n, P14107612883404216131.a n = A097743 (n + 1)

end A097743

/-!
# A097744: Number of ways n can be written as difference of two distinct partition numbers.

The programs for A097744, there is no canonical definition to state claims against.
-/

/-! ## A097744.P14770007135782594033

`A088569(ceil(2^(n-1)))+∏{p}[n+1, val(#², 2)]`
-/

namespace A097744.P14770007135782594033
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088569 ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉.toNat + ((∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (p ^ 2) 2 : ℕ) : ℤ)

end

end A097744.P14770007135782594033

/-! ## A097744.P16735684286810299044

`A088569(A011782(n))+A069517(n+1)`
-/

namespace A097744.P16735684286810299044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088569 (A011782 n).toNat + A069517 (n + 1)

end

end A097744.P16735684286810299044

/-! ## A097744.P232374374196212610

`gcd(A001222(A068610(n)), A058775(n+1))`
-/

namespace A097744.P232374374196212610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001222 (A068610 n).toNat) (A058775 (n + 1))

end

end A097744.P232374374196212610

/-! ## A097744.P4179688988995886660

`A088569(abs(A123344(n)))+A069517(n+1)`
-/

namespace A097744.P4179688988995886660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088569 |A123344 n|.toNat + A069517 (n + 1)

end

end A097744.P4179688988995886660

/-! ## A097744.P17668147027128131534

`A055874(A336601(n+1)+A055874(n+1))`
-/

namespace A097744.P17668147027128131534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055874 (A336601 (n + 1) + A055874 (n + 1)).toNat

end

end A097744.P17668147027128131534

/-!
# A097745: Differences of two distinct partition numbers.

The programs for A097745, there is no canonical definition to state claims against.
-/

/-! ## A097745.P13619294610599181614

`eq[1, char[A027300(n+2)]]`
-/

namespace A097745.P13619294610599181614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027300 (n + 2)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097745.P13619294610599181614

/-! ## A097745.P15235994957900948267

`comp[comp[A027300(n+1)]-1]+1`
-/

namespace A097745.P15235994957900948267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027300 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A097745.P15235994957900948267

/-! ## A097745.P12118271066427817696

`lt[A000007(n), char[A027300(n+1)]]`
-/

namespace A097745.P12118271066427817696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027300 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A097745.P12118271066427817696

/-! ## A097745.P18159026589240193901

`record[char[A027300(n+1)]*A028310(n)]`
-/

namespace A097745.P18159026589240193901
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027300 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A028310 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097745.P18159026589240193901

/-! ## A097745.P11050222117747490380

`comp[A097746(n+1)-1]+1`
-/

namespace A097745.P11050222117747490380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097746 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A097745.P11050222117747490380

/-! ## A097745.P8760080267244429146

`lt[1, A097744(n+1)+1]+1`
-/

namespace A097745.P8760080267244429146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097744 (n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A097745.P8760080267244429146

/-!
# A097746: Numbers that cannot be written as differences of two distinct partition numbers.

The programs for A097746, there is no canonical definition to state claims against.
-/

/-! ## A097746.P17485774156324167270

`comp[A027300(1+n)]`
-/

namespace A097746.P17485774156324167270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027300 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A097746.P17485774156324167270

/-! ## A097746.P15121661592907123436

`comp[A097745(1+n)-1]+1`
-/

namespace A097746.P15121661592907123436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097745 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A097746.P15121661592907123436

/-! ## A097746.P9192548432670041

`comp[A175788(n)%A140207(n)]`
-/

namespace A097746.P9192548432670041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175788 n) (A140207 n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A097746.P9192548432670041

/-! ## A097746.P17195332859224006297

`comp[A023443(A097745(n+1))]+1`
-/

namespace A097746.P17195332859224006297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A097745 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A097746.P17195332859224006297

/-! ## A097746.P2953737389611541796

`A020725(comp[A097745(n+1)-1])`
-/

namespace A097746.P2953737389611541796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097745 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A097746.P2953737389611541796

/-! ## A097746.P14590199166832756078

`A065475(comp[A097745(n+1)-1])`
-/

namespace A097746.P14590199166832756078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097745 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A097746.P14590199166832756078

/-! ## A097746.P14855998186809282459

`eq[char[A027300(n+2)], A000007(n)]`
-/

namespace A097746.P14855998186809282459
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027300 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A097746.P14855998186809282459

/-! ## A097746.P2810442745134399977

`comp[A000041(A002024(n+1))-A140207(n)]`
-/

namespace A097746.P2810442745134399977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (A002024 (n + 1)).toNat - A140207 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A097746.P2810442745134399977

/-!
# A097747: a(n) = a(n mod a(n-1)) + floor(n/a(n-1)), a(0) = 1.

The programs for A097747, the canonical program `A097747.P11976222153587560967` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097747 has offset 0).

The definition of A097747 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n%a(n-1))+floor(n/a(n-1))` (program `A097747.P11976222153587560967`, by `A097747.P11976222153587560967.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097747.P11976222153587560967

`a(n%a(n-1))+floor(n/a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097747

/-- `a(n%a(n-1))+floor(n/a(n-1))` -/
def P11976222153587560967.Spec : Prop :=
  ∀ n, P11976222153587560967.a n = A097747 n

theorem P11976222153587560967.correct : P11976222153587560967.Spec := by
  intro n
  simp only [A097747]

end A097747

/-! ## A097747.P862697393058188418

`floor(a(n%a(n-1))+n/a(n-1))` with `a(0)=1`
-/

namespace A097747.P862697393058188418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (Int.tmod (n : ℤ) (a (n - 1))).toNat : ℚ) + (n : ℚ) / (a (n - 1) : ℚ)⌋

end

end A097747.P862697393058188418

namespace A097747

/-- `floor(a(n%a(n-1))+n/a(n-1))` -/
def P862697393058188418.Spec : Prop :=
  ∀ n, P862697393058188418.a n = A097747 n

/-- Found by the tactic `unfold_simp`. -/
theorem P862697393058188418.correct : P862697393058188418.Spec := by
  intro n
  simp only [A097747, Nat.add_sub_cancel, A097747.P862697393058188418.a, A097747.P11976222153587560967.a, SequenceMachineLib.memo_apply]
  try simp

end A097747

/-! ## A097747.P3264285527196832094

`A330808(A064424(n+2))`
-/

namespace A097747.P3264285527196832094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330808 (A064424 (n + 2)).toNat

end

end A097747.P3264285527196832094

namespace A097747

/-- `A330808(A064424(n+2))` -/
def P3264285527196832094.Spec : Prop :=
  ∀ n, P3264285527196832094.a n = A097747 n

end A097747

/-! ## A097747.P6604526387927690070

`A276439(A000120(A087581(n+1)))`
-/

namespace A097747.P6604526387927690070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276439 (A000120 (A087581 (n + 1)).toNat).toNat

end

end A097747.P6604526387927690070

namespace A097747

/-- `A276439(A000120(A087581(n+1)))` -/
def P6604526387927690070.Spec : Prop :=
  ∀ n, P6604526387927690070.a n = A097747 n

end A097747

/-!
# A097748: Smallest m such that A097747(m) = n.

The programs for A097748, the canonical program `A097748.P1757150294519427961` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097748 has offset 1).

The definition of A097748 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 121 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097748.P1757150294519427961

`fo[A097747(n)-1]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097748

/-- `fo[A097747(n)-1]` -/
def P1757150294519427961.Spec : Prop :=
  ∀ n, (P1757150294519427961.a n : ℤ) = A097748 (n + 1)

theorem P1757150294519427961.correct : P1757150294519427961.Spec := by
  intro n
  simp only [A097748, Nat.add_sub_cancel]

end A097748

/-!
# A097750: Reversal of the binomial transform of the Whitney triangle A004070 (see A131250), triangle read by rows, T(n,k) for 0 <= k <= n.

The programs for A097750, the canonical program `A097750.P16220770182022592649` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097750 has offset 0).

The definition of A097750 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9871 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097750.P16220770182022592649

`A131250(A002378(n)%A080036(n))`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A097750

/-- `A131250(A002378(n)%A080036(n))` -/
def P16220770182022592649.Spec : Prop :=
  ∀ n, P16220770182022592649.a n = A097750 n

theorem P16220770182022592649.correct : P16220770182022592649.Spec := by
  intro n
  simp only [A097750]

end A097750

/-! ## A097750.P10321407740230479004

`A131250(A061579(n))`
-/

namespace A097750.P10321407740230479004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131250 (A061579 n).toNat

end

end A097750.P10321407740230479004

namespace A097750

/-- `A131250(A061579(n))` -/
def P10321407740230479004.Spec : Prop :=
  ∀ n, P10321407740230479004.a n = A097750 n

end A097750

/-! ## A097750.P2396559023094718518

`A052509(A292564(n))`
-/

namespace A097750.P2396559023094718518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052509 (A292564 n).toNat

end

end A097750.P2396559023094718518

namespace A097750

/-- `A052509(A292564(n))` -/
def P2396559023094718518.Spec : Prop :=
  ∀ n, P2396559023094718518.a n = A097750 n

end A097750

/-! ## A097750.P8604336080336477113

`A054123(A093995(n+1)+A061885(n))`
-/

namespace A097750.P8604336080336477113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054123 (A093995 (n + 1) + A061885 n).toNat

end

end A097750.P8604336080336477113

namespace A097750

/-- `A054123(A093995(n+1)+A061885(n))` -/
def P8604336080336477113.Spec : Prop :=
  ∀ n, P8604336080336477113.a n = A097750 n

end A097750

/-! ## A097750.P3173645551617607451

`A141905(A292564(n))/A062344(n)`
-/

namespace A097750.P3173645551617607451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141905 (A292564 n).toNat : ℚ) / (A062344 n : ℚ)

end

end A097750.P3173645551617607451

namespace A097750

/-- `A141905(A292564(n))/A062344(n)` -/
def P3173645551617607451.Spec : Prop :=
  ∀ n, P3173645551617607451.a n = (A097750 n : ℚ)

end A097750

/-!
# A097751: Least integer with same "mod 4 prime signature" as n.

The programs for A097751, there is no canonical definition to state claims against.
-/

/-! ## A097751.P4942267167907633965

`(n+1)%A205675(A325264(3*n+1))`
-/

namespace A097751.P4942267167907633965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 1 : ℤ) (A205675 (A325264 (3 * n + 1)).toNat)

end

end A097751.P4942267167907633965

/-! ## A097751.P5692569765910244248

`A366742(A259939(n))`
-/

namespace A097751.P5692569765910244248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366742 (A259939 n).toNat

end

end A097751.P5692569765910244248

/-! ## A097751.P4438919192603879111

`∏{e}[A348199(n+1), A260218(#)]`
-/

namespace A097751.P4438919192603879111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348199 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A260218 (Nat.factorization (f1 n).natAbs p)

end

end A097751.P4438919192603879111

/-! ## A097751.P5833905748993374094

`and(n+1, A163617(A325709(n+1)))`
-/

namespace A097751.P5833905748993374094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A163617 (A325709 (n + 1)).toNat)

end

end A097751.P5833905748993374094

/-!
# A097752: Least integer with each "mod 4 prime signature".

The programs for A097752, there is no canonical definition to state claims against.
-/

/-! ## A097752.P3407560080600484495

`record[A097751(n+1)]`
-/

namespace A097752.P3407560080600484495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097751 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097752.P3407560080600484495

/-! ## A097752.P6468586501950740871

`eq[n, A097751(abs(1-n)+1)]`
-/

namespace A097752.P6468586501950740871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097751 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097752.P6468586501950740871

/-! ## A097752.P9283920154105361186

`eq[A000027(n+1), A097751(n+1)]+1`
-/

namespace A097752.P9283920154105361186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097751 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A097752.P9283920154105361186

/-! ## A097752.P12166490989762314625

`filter[A364560(n+1), A242718(#)]`
-/

namespace A097752.P12166490989762314625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364560 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A242718 (f1 j).toNat = 1) n)

end

end A097752.P12166490989762314625

/-!
# A097753: Table read by antidiagonals of least integer "mod 4 prime signatures" k ordered by number of Pythagorean triples with hypotenuse = k.

The programs for A097753, there is no canonical definition to state claims against.
-/

/-! ## A097753.P13299036060444840593

`A191702(A038722(n+1)%A210979(3*n+1))`
-/

namespace A097753.P13299036060444840593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191702 (Int.tmod (A038722 (n + 1)) (A210979 (3 * n + 1))).toNat

end

end A097753.P13299036060444840593

/-! ## A097753.P13833127845331853845

`A191702(A038722(n+1)%A185240(n+1))`
-/

namespace A097753.P13833127845331853845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191702 (Int.tmod (A038722 (n + 1)) (A185240 (n + 1))).toNat

end

end A097753.P13833127845331853845

/-! ## A097753.P9397364356502136551

`A004736(n+1)*A060904(A045172(n+1))`
-/

namespace A097753.P9397364356502136551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1) * A060904 (A045172 (n + 1)).toNat

end

end A097753.P9397364356502136551

/-! ## A097753.P11870975379988243323

`∑{d}[A003593(n+1), A175290(#)]`
-/

namespace A097753.P11870975379988243323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003593 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A175290 d

end

end A097753.P11870975379988243323

/-! ## A097753.P13276268914513347784

`A378193(n+1)+A307459(A301376(2*n+3))`
-/

namespace A097753.P13276268914513347784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378193 (n + 1) + A307459 (A301376 (2 * n + 3)).toNat

end

end A097753.P13276268914513347784

/-!
# A097755: Least integer "mod 4 prime signature" values that are the hypotenuse of no Pythagorean triples.

The programs for A097755, there is no canonical definition to state claims against.
-/

/-! ## A097755.P12634826069389486359

`record[A072438(A097752(1+n))]`
-/

namespace A097755.P12634826069389486359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072438 (A097752 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097755.P12634826069389486359

/-! ## A097755.P9830238908419843975

`filter[A097752(n+1), A011558(#)]`
-/

namespace A097755.P9830238908419843975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A097755.P9830238908419843975

/-! ## A097755.P14989618260581330140

`filter[A097752(n+1), A060904(#)]`
-/

namespace A097755.P14989618260581330140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A060904 (f1 j).toNat = 1) n)

end

end A097755.P14989618260581330140

/-! ## A097755.P12833774915168989097

`∩[A004144(n+1), A097752(n+1)]`
-/

namespace A097755.P12833774915168989097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097755.P12833774915168989097

/-! ## A097755.P6088254234998587407

`∩[A047201(n+1), A097752(n+1)]`
-/

namespace A097755.P6088254234998587407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097755.P6088254234998587407

/-! ## A097755.P8951968439520384863

`∩[A097752(n+1), A200381(n+1)]`
-/

namespace A097755.P8951968439520384863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200381 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097755.P8951968439520384863

/-! ## A097755.P6723906376501586060

`∩[A097752(n+1), A201010(n+1)]`
-/

namespace A097755.P6723906376501586060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201010 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097755.P6723906376501586060

/-! ## A097755.P15484663781665009483

`∩[A097752(n+1), A225496(n+1)]`
-/

namespace A097755.P15484663781665009483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225496 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097755.P15484663781665009483

/-! ## A097755.P14755657178850935571

`∩[A097752(n+1), A236860(n+1)]`
-/

namespace A097755.P14755657178850935571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097752 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236860 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097755.P14755657178850935571

/-!
# A097756: Table read by rows of A054994 ordered by A046080.

The programs for A097756, there is no canonical definition to state claims against.
-/

/-! ## A097756.P18223150421241127777

`A109613(A166652(record[(n+1)/∏{p}[n+1, #]]))`
-/

namespace A097756.P18223150421241127777
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (A166652 (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))).toNat).toNat

end

end A097756.P18223150421241127777

/-! ## A097756.P7998007716287761384

`A347123(A057845(n+1))`
-/

namespace A097756.P7998007716287761384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347123 (A057845 (n + 1)).toNat

end

end A097756.P7998007716287761384

/-!
# A097758: Greatest integer that can be written as a sum of distinct squares in exactly n ways, or -1 if no such number exists.

The programs for A097758, there is no canonical definition to state claims against.
-/

/-! ## A097758.P16975776229424568687

`lt[A328964(A033461(n)), A178334(n)]`
-/

namespace A097758.P16975776229424568687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328964 (A033461 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A097758.P16975776229424568687

/-!
# A097760: Index of zero values in A097759; also index of -1 values in A097563 and A097758.

The programs for A097760, there is no canonical definition to state claims against.
-/

/-! ## A097760.P4781883008634660125

`comp[A033461(n)]`
-/

namespace A097760.P4781883008634660125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033461 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A097760.P4781883008634660125

/-! ## A097760.P9892386982497628951

`lt[A097563(n), 0]`
-/

namespace A097760.P9892386982497628951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097563 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A097760.P9892386982497628951

/-! ## A097760.P389496199025883683

`eq[1, -A097563(1+n)]+1`
-/

namespace A097760.P389496199025883683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A097563 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097760.P389496199025883683

/-! ## A097760.P8515412074603044655

`eq[1, A097563(n+1)²]+1`
-/

namespace A097760.P8515412074603044655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097563 (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097760.P8515412074603044655

/-! ## A097760.P16144525343183669099

`eq[1, -A097563(2*n-n)]`
-/

namespace A097760.P16144525343183669099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A097563 (2 * n - n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A097760.P16144525343183669099

/-! ## A097760.P17611357896931687870

`eq[A057428(n), A097563(n)]`
-/

namespace A097760.P17611357896931687870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097563 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097760.P17611357896931687870

/-! ## A097760.P6790374714979737013

`eq[A060376(n), A097563(n)]`
-/

namespace A097760.P6790374714979737013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060376 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097563 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097760.P6790374714979737013

/-! ## A097760.P11438399397229783135

`eq[A077594(n), A097563(n)]`
-/

namespace A097760.P11438399397229783135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077594 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097563 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097760.P11438399397229783135

/-! ## A097760.P6382140239531429637

`eq[A097563(n), A134824(n)]`
-/

namespace A097760.P6382140239531429637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097563 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097760.P6382140239531429637

/-! ## A097760.P17624986931114725059

`eq[A097563(n), A260196(n)]`
-/

namespace A097760.P17624986931114725059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097563 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A097760.P17624986931114725059

/-!
# A097762: Number of different partitions of the set {1, 2, ..., n} into an odd number of blocks such that each block contains at least 2 elements.

The programs for A097762, there is no canonical definition to state claims against.
-/

/-! ## A097762.P10404084632722974300

`Δ[A160181(n)]-A097763(n+1)`
-/

namespace A097762.P10404084632722974300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160181 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A097763 (n + 1)

end

end A097762.P10404084632722974300

/-! ## A097762.P16033870593163667613

`A000296(n+1)-A097763(n+1)`
-/

namespace A097762.P16033870593163667613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000296 (n + 1) - A097763 (n + 1)

end

end A097762.P16033870593163667613

/-! ## A097762.P18215618675774059329

`A097763(n+1)-A293037(n+1)`
-/

namespace A097762.P18215618675774059329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097763 (n + 1) - A293037 (n + 1)

end

end A097762.P18215618675774059329

/-! ## A097762.P14078006587969573922

`A124323(∑[n+1])-A097763(n+1)`
-/

namespace A097762.P14078006587969573922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124323 (∑ j ∈ Finset.range (n + 1), f1 j) - A097763 (n + 1)

end

end A097762.P14078006587969573922

/-! ## A097762.P7060690838223707546

`A182930(A000217(n+2))-A097763(n+1)`
-/

namespace A097762.P7060690838223707546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A000217 (n + 2)).toNat - A097763 (n + 1)

end

end A097762.P7060690838223707546

/-!
# A097763: Number of different partitions of the set {1, 2, ..., n} into an even number of blocks such that each block contains at least 2 elements.

The programs for A097763, there is no canonical definition to state claims against.
-/

/-! ## A097763.P9783333805435205479

`Δ[A160181(n)]-A097762(n+1)`
-/

namespace A097763.P9783333805435205479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160181 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A097762 (n + 1)

end

end A097763.P9783333805435205479

/-! ## A097763.P4646517608985908415

`A293037(1+n)+A097762(n+1)`
-/

namespace A097763.P4646517608985908415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293037 (1 + n) + A097762 (n + 1)

end

end A097763.P4646517608985908415

/-! ## A097763.P5694648688844111975

`A000296(1+n)-A097762(n+1)`
-/

namespace A097763.P5694648688844111975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000296 (1 + n) - A097762 (n + 1)

end

end A097763.P5694648688844111975

/-! ## A097763.P5849182704742566505

`A182930(A000217(n+2))-A097762(n+1)`
-/

namespace A097763.P5849182704742566505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182930 (A000217 (n + 2)).toNat - A097762 (n + 1)

end

end A097763.P5849182704742566505

/-!
# A097764: Numbers of the form (kp)^p for prime p and k=1,2,3,....

The programs for A097764, there is no canonical definition to state claims against.
-/

/-! ## A097764.P16440616306303094740

`filter[A378253(n+1), A369070(#)]`
-/

namespace A097764.P16440616306303094740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378253 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A369070 (f1 j).toNat = 1) n)

end

end A097764.P16440616306303094740

/-! ## A097764.P18103105604662737553

`∩[A137257(n+1), A378253(n+1)]`
-/

namespace A097764.P18103105604662737553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137257 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097764.P18103105604662737553

/-! ## A097764.P15369318029314187467

`∩[A342090(n+1), A378253(n+1)]`
-/

namespace A097764.P15369318029314187467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097764.P15369318029314187467

/-! ## A097764.P11196881706109488609

`∩[A368715(n+1), A378253(n+1)]`
-/

namespace A097764.P11196881706109488609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368715 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097764.P11196881706109488609

/-! ## A097764.P9291596853272735201

`eq[0, A281141(n+1)]+1`
-/

namespace A097764.P9291596853272735201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281141 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A097764.P9291596853272735201

/-!
# A097765: Chebyshev U(n,x) polynomial evaluated at x=243=2*11^2+1.

The programs for A097765, the canonical program `A097765.P13834148763803078648` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097765 has offset 0).

The definition of A097765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097765.P13834148763803078648

`ogf(1/(1-486x+x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097765

/-- `ogf(1/(1-486x+x^2))` -/
def P13834148763803078648.Spec : Prop :=
  ∀ n, P13834148763803078648.a n = A097765 n

theorem P13834148763803078648.correct : P13834148763803078648.Spec := by
  intro n
  simp only [A097765]

end A097765

/-! ## A097765.P15939223287822877627

`2*243*a(n-1)-a(n-2)` with `a(0)=1, a(1)=486`
-/

namespace A097765.P15939223287822877627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 486] fun n a =>
  2 * (243 * a (n - 1)) - a (n - 2)

end

end A097765.P15939223287822877627

namespace A097765

/-- `2*243*a(n-1)-a(n-2)` -/
def P15939223287822877627.Spec : Prop :=
  ∀ n, P15939223287822877627.a n = A097765 n

/-- Found by the tactic `generating_function`. -/
theorem P15939223287822877627.correct : P15939223287822877627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097765, Nat.add_sub_cancel, A097765.P15939223287822877627.a, A097765.P13834148763803078648.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097765

/-! ## A097765.P15034989104560518851

`∑[A097767(n)]`
-/

namespace A097765.P15034989104560518851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097765.P15034989104560518851

namespace A097765

/-- `∑[A097767(n)]` -/
def P15034989104560518851.Spec : Prop :=
  ∀ n, P15034989104560518851.a n = A097765 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15034989104560518851.correct : P15034989104560518851.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097765, Nat.add_sub_cancel, A097765.P15034989104560518851.f1, A097765.P15034989104560518851.a, A097765.P13834148763803078648.a, A097767, A097767.P12072038196201516734.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -486, 1] [1, -1] [1, -487, 487, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097765

/-! ## A097765.P7840428476072361306

`∑[A041221(2*n)]`
-/

namespace A097765.P7840428476072361306
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041221 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097765.P7840428476072361306

namespace A097765

/-- `∑[A041221(2*n)]` -/
def P7840428476072361306.Spec : Prop :=
  ∀ n, P7840428476072361306.a n = A097765 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7840428476072361306.correct : P7840428476072361306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097765] [A097765.P7840428476072361306.f1, A097765.P7840428476072361306.a, A097765.P13834148763803078648.a] [A041221, A041221.P3510875629754326734.a]

end A097765

/-! ## A097765.P17683925359668129766

`∑[A041931(2*n)]`
-/

namespace A097765.P17683925359668129766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041931 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097765.P17683925359668129766

namespace A097765

/-- `∑[A041931(2*n)]` -/
def P17683925359668129766.Spec : Prop :=
  ∀ n, P17683925359668129766.a n = A097765 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17683925359668129766.correct : P17683925359668129766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097765] [A097765.P17683925359668129766.f1, A097765.P17683925359668129766.a, A097765.P13834148763803078648.a] [A041931, A041931.P14920958433840631375.a]

end A097765

/-!
# A097766: Pell equation solutions (11*a(n))^2 - 122*b(n)^2 = -1 with b(n):=A097767(n), n >= 0.

The programs for A097766, the canonical program `A097766.P1605530055707959289` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097766 has offset 0).

The definition of A097766 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097766.P1605530055707959289

`486*a(n-1)-a(n-2)` with `a(0)=1, a(1)=487`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097766

/-- `486*a(n-1)-a(n-2)` -/
def P1605530055707959289.Spec : Prop :=
  ∀ n, P1605530055707959289.a n = A097766 n

theorem P1605530055707959289.correct : P1605530055707959289.Spec := by
  intro n
  simp only [A097766]

end A097766

/-! ## A097766.P6547608568070066489

`∑[A090313(2*n)]-1`
-/

namespace A097766.P6547608568070066489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090313 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097766.P6547608568070066489

namespace A097766

/-- `∑[A090313(2*n)]-1` -/
def P6547608568070066489.Spec : Prop :=
  ∀ n, P6547608568070066489.a n = A097766 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6547608568070066489.correct : P6547608568070066489.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097766] [A097766.P6547608568070066489.f1, A097766.P6547608568070066489.a, A097766.P1605530055707959289.a] [A090313, A090313.P8971501391275500649.a]

end A097766

/-! ## A097766.P14540442347766584608

`∑[2*A097767(n)]-A097767(n)`
-/

namespace A097766.P14540442347766584608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A097767 n

end

end A097766.P14540442347766584608

namespace A097766

/-- `∑[2*A097767(n)]-A097767(n)` -/
def P14540442347766584608.Spec : Prop :=
  ∀ n, P14540442347766584608.a n = A097766 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14540442347766584608.correct : P14540442347766584608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097766] [A097766.P14540442347766584608.f1, A097766.P14540442347766584608.a, A097766.P1605530055707959289.a] [A097767, A097767.P12072038196201516734.a]

end A097766

/-! ## A097766.P3525908338547036209

`A041220(2*n)/11`
-/

namespace A097766.P3525908338547036209
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041220 (2 * n) : ℚ) / 11

end

end A097766.P3525908338547036209

namespace A097766

/-- `A041220(2*n)/11` -/
def P3525908338547036209.Spec : Prop :=
  ∀ n, P3525908338547036209.a n = (A097766 n : ℚ)

end A097766

/-! ## A097766.P1650622326571330544

`A090313(A005408(n))/22`
-/

namespace A097766.P1650622326571330544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A090313 (A005408 n).toNat : ℚ) / 22

end

end A097766.P1650622326571330544

namespace A097766

/-- `A090313(A005408(n))/22` -/
def P1650622326571330544.Spec : Prop :=
  ∀ n, P1650622326571330544.a n = (A097766 n : ℚ)

end A097766

/-!
# A097767: Pell equation solutions (11*b(n))^2 - 122*a(n)^2 = -1 with b(n) = A097766(n), n >= 0.

The programs for A097767, the canonical program `A097767.P12072038196201516734` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097767 has offset 0).

The definition of A097767 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097767.P12072038196201516734

`486*a(n-1)-a(n-2)` with `a(0)=1, a(1)=485`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097767

/-- `486*a(n-1)-a(n-2)` -/
def P12072038196201516734.Spec : Prop :=
  ∀ n, P12072038196201516734.a n = A097767 n

theorem P12072038196201516734.correct : P12072038196201516734.Spec := by
  intro n
  simp only [A097767]

end A097767

/-! ## A097767.P11846914437213994816

`A041221(2*n)`
-/

namespace A097767.P11846914437213994816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041221 (2 * n)

end

end A097767.P11846914437213994816

namespace A097767

/-- `A041221(2*n)` -/
def P11846914437213994816.Spec : Prop :=
  ∀ n, P11846914437213994816.a n = A097767 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11846914437213994816.correct : P11846914437213994816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097767] [A097767.P11846914437213994816.a, A097767.P12072038196201516734.a] [A041221, A041221.P3510875629754326734.a]

end A097767

/-! ## A097767.P11056153126110006803

`A041931(2*n)`
-/

namespace A097767.P11056153126110006803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041931 (2 * n)

end

end A097767.P11056153126110006803

namespace A097767

/-- `A041931(2*n)` -/
def P11056153126110006803.Spec : Prop :=
  ∀ n, P11056153126110006803.a n = A097767 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11056153126110006803.correct : P11056153126110006803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097767] [A097767.P11056153126110006803.a, A097767.P12072038196201516734.a] [A041931, A041931.P14920958433840631375.a]

end A097767

/-! ## A097767.P15562508306265399259

`record[A041931(n)/A033999(n)]`
-/

namespace A097767.P15562508306265399259
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041931 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097767.P15562508306265399259

namespace A097767

/-- `record[A041931(n)/A033999(n)]` -/
def P15562508306265399259.Spec : Prop :=
  ∀ n, P15562508306265399259.a n = (A097767 n : ℚ)

end A097767

/-!
# A097768: Chebyshev U(n,x) polynomial evaluated at x=289=2*12^2+1.

The programs for A097768, the canonical program `A097768.P6568076574512368575` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097768 has offset 0).

The definition of A097768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097768.P6568076574512368575

`ogf(1/(1-578x+x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097768

/-- `ogf(1/(1-578x+x^2))` -/
def P6568076574512368575.Spec : Prop :=
  ∀ n, P6568076574512368575.a n = A097768 n

theorem P6568076574512368575.correct : P6568076574512368575.Spec := by
  intro n
  simp only [A097768]

end A097768

/-! ## A097768.P14675022288242747833

`2*289*a(n-1)-a(n-2)` with `a(0)=1, a(1)=578`
-/

namespace A097768.P14675022288242747833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 578] fun n a =>
  2 * (289 * a (n - 1)) - a (n - 2)

end

end A097768.P14675022288242747833

namespace A097768

/-- `2*289*a(n-1)-a(n-2)` -/
def P14675022288242747833.Spec : Prop :=
  ∀ n, P14675022288242747833.a n = A097768 n

/-- Found by the tactic `generating_function`. -/
theorem P14675022288242747833.correct : P14675022288242747833.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097768, Nat.add_sub_cancel, A097768.P14675022288242747833.a, A097768.P6568076574512368575.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097768

/-! ## A097768.P8971204530858917082

`∑[A097770(n)]`
-/

namespace A097768.P8971204530858917082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097770 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097768.P8971204530858917082

namespace A097768

/-- `∑[A097770(n)]` -/
def P8971204530858917082.Spec : Prop :=
  ∀ n, P8971204530858917082.a n = A097768 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8971204530858917082.correct : P8971204530858917082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097768, Nat.add_sub_cancel, A097768.P8971204530858917082.f1, A097768.P8971204530858917082.a, A097768.P6568076574512368575.a, A097770, A097770.P6397111499226596180.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -578, 1] [1, -1] [1, -579, 579, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097768

/-! ## A097768.P15665596945919578647

`∑[A041265(2*n)]`
-/

namespace A097768.P15665596945919578647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041265 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097768.P15665596945919578647

namespace A097768

/-- `∑[A041265(2*n)]` -/
def P15665596945919578647.Spec : Prop :=
  ∀ n, P15665596945919578647.a n = A097768 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15665596945919578647.correct : P15665596945919578647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097768] [A097768.P15665596945919578647.f1, A097768.P15665596945919578647.a, A097768.P6568076574512368575.a] [A041265, A041265.P4867592435535228165.a]

end A097768

/-! ## A097768.P14401389436842408877

`∑[A042111(2*n)]`
-/

namespace A097768.P14401389436842408877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042111 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097768.P14401389436842408877

namespace A097768

/-- `∑[A042111(2*n)]` -/
def P14401389436842408877.Spec : Prop :=
  ∀ n, P14401389436842408877.a n = A097768 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14401389436842408877.correct : P14401389436842408877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097768] [A097768.P14401389436842408877.f1, A097768.P14401389436842408877.a, A097768.P6568076574512368575.a] [A042111, A042111.P4827572744601733187.a]

end A097768

/-!
# A097769: Pell equation solutions (12*a(n))^2 - 145*b(n)^2 = -1 with b(n):=A097770(n), n >= 0.

The programs for A097769, the canonical program `A097769.P6453294385598319929` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097769 has offset 0).

The definition of A097769 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097769.P6453294385598319929

`578*a(n-1)-a(n-2)` with `a(0)=1, a(1)=579`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097769

/-- `578*a(n-1)-a(n-2)` -/
def P6453294385598319929.Spec : Prop :=
  ∀ n, P6453294385598319929.a n = A097769 n

theorem P6453294385598319929.correct : P6453294385598319929.Spec := by
  intro n
  simp only [A097769]

end A097769

/-! ## A097769.P36517338489945542

`∑[A090316(2*n)]-1`
-/

namespace A097769.P36517338489945542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090316 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097769.P36517338489945542

namespace A097769

/-- `∑[A090316(2*n)]-1` -/
def P36517338489945542.Spec : Prop :=
  ∀ n, P36517338489945542.a n = A097769 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P36517338489945542.correct : P36517338489945542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097769] [A097769.P36517338489945542.f1, A097769.P36517338489945542.a, A097769.P6453294385598319929.a] [A090316, A090316.P8294252785946216393.a]

end A097769

/-! ## A097769.P6563305131902535643

`∑[2*A097770(n)]-A097770(n)`
-/

namespace A097769.P6563305131902535643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097770 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A097770 n

end

end A097769.P6563305131902535643

namespace A097769

/-- `∑[2*A097770(n)]-A097770(n)` -/
def P6563305131902535643.Spec : Prop :=
  ∀ n, P6563305131902535643.a n = A097769 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6563305131902535643.correct : P6563305131902535643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097769] [A097769.P6563305131902535643.f1, A097769.P6563305131902535643.a, A097769.P6453294385598319929.a] [A097770, A097770.P6397111499226596180.a]

end A097769

/-!
# A097770: Pell equation solutions (12*b(n))^2 - 145*a(n)^2 = -1 with b(n) = A097769(n), n >= 0.

The programs for A097770, the canonical program `A097770.P6397111499226596180` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097770 has offset 0).

The definition of A097770 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097770.P6397111499226596180

`578*a(n-1)-a(n-2)` with `a(0)=1, a(1)=577`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097770

/-- `578*a(n-1)-a(n-2)` -/
def P6397111499226596180.Spec : Prop :=
  ∀ n, P6397111499226596180.a n = A097770 n

theorem P6397111499226596180.correct : P6397111499226596180.Spec := by
  intro n
  simp only [A097770]

end A097770

/-! ## A097770.P15580161204920892241

`A041265(2*n)`
-/

namespace A097770.P15580161204920892241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041265 (2 * n)

end

end A097770.P15580161204920892241

namespace A097770

/-- `A041265(2*n)` -/
def P15580161204920892241.Spec : Prop :=
  ∀ n, P15580161204920892241.a n = A097770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15580161204920892241.correct : P15580161204920892241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097770] [A097770.P15580161204920892241.a, A097770.P6397111499226596180.a] [A041265, A041265.P4867592435535228165.a]

end A097770

/-! ## A097770.P13237158524639606471

`A042111(2*n)`
-/

namespace A097770.P13237158524639606471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042111 (2 * n)

end

end A097770.P13237158524639606471

namespace A097770

/-- `A042111(2*n)` -/
def P13237158524639606471.Spec : Prop :=
  ∀ n, P13237158524639606471.a n = A097770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13237158524639606471.correct : P13237158524639606471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097770] [A097770.P13237158524639606471.a, A097770.P6397111499226596180.a] [A042111, A042111.P4827572744601733187.a]

end A097770

/-! ## A097770.P15503186061978928935

`record[A042111(n)/A033999(n)]`
-/

namespace A097770.P15503186061978928935
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042111 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097770.P15503186061978928935

namespace A097770

/-- `record[A042111(n)/A033999(n)]` -/
def P15503186061978928935.Spec : Prop :=
  ∀ n, P15503186061978928935.a n = (A097770 n : ℚ)

end A097770

/-! ## A097770.P5397895003229230023

`Δ[A097769(n)-A097768(n)]`
-/

namespace A097770.P5397895003229230023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097769 n - A097768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097770.P5397895003229230023

namespace A097770

/-- `Δ[A097769(n)-A097768(n)]` -/
def P5397895003229230023.Spec : Prop :=
  ∀ n, P5397895003229230023.a n = A097770 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5397895003229230023.correct : P5397895003229230023.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097770] [A097770.P5397895003229230023.f1, A097770.P5397895003229230023.a, A097770.P6397111499226596180.a] [A097768, A097768.P6568076574512368575.a, A097769, A097769.P6453294385598319929.a]

end A097770

/-!
# A097771: Chebyshev U(n,x) polynomial evaluated at x=339=2*13^2+1.

The programs for A097771, the canonical program `A097771.P17508969539432772685` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097771 has offset 0).

The definition of A097771 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097771.P17508969539432772685

`ogf(1/(1-678x+x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097771

/-- `ogf(1/(1-678x+x^2))` -/
def P17508969539432772685.Spec : Prop :=
  ∀ n, P17508969539432772685.a n = A097771 n

theorem P17508969539432772685.correct : P17508969539432772685.Spec := by
  intro n
  simp only [A097771]

end A097771

/-! ## A097771.P16549817375031949856

`2*339*a(n-1)-a(n-2)` with `a(0)=1, a(1)=678`
-/

namespace A097771.P16549817375031949856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 678] fun n a =>
  2 * (339 * a (n - 1)) - a (n - 2)

end

end A097771.P16549817375031949856

namespace A097771

/-- `2*339*a(n-1)-a(n-2)` -/
def P16549817375031949856.Spec : Prop :=
  ∀ n, P16549817375031949856.a n = A097771 n

/-- Found by the tactic `generating_function`. -/
theorem P16549817375031949856.correct : P16549817375031949856.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097771, Nat.add_sub_cancel, A097771.P16549817375031949856.a, A097771.P17508969539432772685.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097771

/-! ## A097771.P2041067187806855686

`∑[A097773(n)]`
-/

namespace A097771.P2041067187806855686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097771.P2041067187806855686

namespace A097771

/-- `∑[A097773(n)]` -/
def P2041067187806855686.Spec : Prop :=
  ∀ n, P2041067187806855686.a n = A097771 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2041067187806855686.correct : P2041067187806855686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097771, Nat.add_sub_cancel, A097771.P2041067187806855686.f1, A097771.P2041067187806855686.a, A097771.P17508969539432772685.a, A097773, A097773.P14754512322918726644.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -678, 1] [1, -1] [1, -679, 679, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097771

/-! ## A097771.P13750335840646329298

`∑[A041313(2*n)]`
-/

namespace A097771.P13750335840646329298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041313 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097771.P13750335840646329298

namespace A097771

/-- `∑[A041313(2*n)]` -/
def P13750335840646329298.Spec : Prop :=
  ∀ n, P13750335840646329298.a n = A097771 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13750335840646329298.correct : P13750335840646329298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097771] [A097771.P13750335840646329298.f1, A097771.P13750335840646329298.a, A097771.P17508969539432772685.a] [A041313, A041313.P6128928753998715381.a]

end A097771

/-! ## A097771.P11564846279984501570

`∑[A042307(2*n)]`
-/

namespace A097771.P11564846279984501570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042307 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097771.P11564846279984501570

namespace A097771

/-- `∑[A042307(2*n)]` -/
def P11564846279984501570.Spec : Prop :=
  ∀ n, P11564846279984501570.a n = A097771 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11564846279984501570.correct : P11564846279984501570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097771] [A097771.P11564846279984501570.f1, A097771.P11564846279984501570.a, A097771.P17508969539432772685.a] [A042307, A042307.P1558198845792962237.a]

end A097771

/-!
# A097772: Pell equation solutions (13*a(n))^2 - 170*b(n)^2 = -1 with b(n):=A097771(n), n >= 0.

The programs for A097772, the canonical program `A097772.P15769960260279538871` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097772 has offset 0).

The definition of A097772 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097772.P15769960260279538871

`678*a(n-1)-a(n-2)` with `a(0)=1, a(1)=679`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097772

/-- `678*a(n-1)-a(n-2)` -/
def P15769960260279538871.Spec : Prop :=
  ∀ n, P15769960260279538871.a n = A097772 n

theorem P15769960260279538871.correct : P15769960260279538871.Spec := by
  intro n
  simp only [A097772]

end A097772

/-! ## A097772.P2438946723903615143

`∑[2*A097773(n)]-A097773(n)`
-/

namespace A097772.P2438946723903615143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097773 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A097773 n

end

end A097772.P2438946723903615143

namespace A097772

/-- `∑[2*A097773(n)]-A097773(n)` -/
def P2438946723903615143.Spec : Prop :=
  ∀ n, P2438946723903615143.a n = A097772 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2438946723903615143.correct : P2438946723903615143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097772] [A097772.P2438946723903615143.f1, A097772.P2438946723903615143.a, A097772.P15769960260279538871.a] [A097773, A097773.P14754512322918726644.a]

end A097772

/-! ## A097772.P17626740982473164041

`A041312(2*n)/13`
-/

namespace A097772.P17626740982473164041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041312 (2 * n) : ℚ) / 13

end

end A097772.P17626740982473164041

namespace A097772

/-- `A041312(2*n)/13` -/
def P17626740982473164041.Spec : Prop :=
  ∀ n, P17626740982473164041.a n = (A097772 n : ℚ)

end A097772

/-!
# A097773: Pell equation solutions (13*b(n))^2 - 170*a(n)^2 = -1 with b(n) = A097772(n), n >= 0.

The programs for A097773, the canonical program `A097773.P14754512322918726644` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097773 has offset 0).

The definition of A097773 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097773.P14754512322918726644

`678*a(n-1)-a(n-2)` with `a(0)=1, a(1)=677`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097773

/-- `678*a(n-1)-a(n-2)` -/
def P14754512322918726644.Spec : Prop :=
  ∀ n, P14754512322918726644.a n = A097773 n

theorem P14754512322918726644.correct : P14754512322918726644.Spec := by
  intro n
  simp only [A097773]

end A097773

/-! ## A097773.P17707279575566835019

`A041313(2*n)`
-/

namespace A097773.P17707279575566835019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041313 (2 * n)

end

end A097773.P17707279575566835019

namespace A097773

/-- `A041313(2*n)` -/
def P17707279575566835019.Spec : Prop :=
  ∀ n, P17707279575566835019.a n = A097773 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17707279575566835019.correct : P17707279575566835019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097773] [A097773.P17707279575566835019.a, A097773.P14754512322918726644.a] [A041313, A041313.P6128928753998715381.a]

end A097773

/-! ## A097773.P946453525848837006

`A042307(2*n)`
-/

namespace A097773.P946453525848837006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042307 (2 * n)

end

end A097773.P946453525848837006

namespace A097773

/-- `A042307(2*n)` -/
def P946453525848837006.Spec : Prop :=
  ∀ n, P946453525848837006.a n = A097773 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P946453525848837006.correct : P946453525848837006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097773] [A097773.P946453525848837006.a, A097773.P14754512322918726644.a] [A042307, A042307.P1558198845792962237.a]

end A097773

/-! ## A097773.P747830673864548406

`record[A042307(n)/A033999(n)]`
-/

namespace A097773.P747830673864548406
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A042307 n : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097773.P747830673864548406

namespace A097773

/-- `record[A042307(n)/A033999(n)]` -/
def P747830673864548406.Spec : Prop :=
  ∀ n, P747830673864548406.a n = (A097773 n : ℚ)

end A097773

/-! ## A097773.P18142312402564676784

`record[lcm(A042307(n), A056594(n))]`
-/

namespace A097773.P18142312402564676784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A042307 n) (A056594 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097773.P18142312402564676784

namespace A097773

/-- `record[lcm(A042307(n), A056594(n))]` -/
def P18142312402564676784.Spec : Prop :=
  ∀ n, (P18142312402564676784.a n : ℤ) = A097773 n

end A097773

/-!
# A097774: Chebyshev U(n,x) polynomial evaluated at x=393=2*14^2+1.

The programs for A097774, the canonical program `A097774.P8119053764901972181` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097774 has offset 0).

The definition of A097774 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097774.P8119053764901972181

`ogf(1/(1-786x+x^2))`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097774

/-- `ogf(1/(1-786x+x^2))` -/
def P8119053764901972181.Spec : Prop :=
  ∀ n, P8119053764901972181.a n = A097774 n

theorem P8119053764901972181.correct : P8119053764901972181.Spec := by
  intro n
  simp only [A097774]

end A097774

/-! ## A097774.P11858930317983651598

`2*393*a(n-1)-a(n-2)` with `a(0)=1, a(1)=786`
-/

namespace A097774.P11858930317983651598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 786] fun n a =>
  2 * (393 * a (n - 1)) - a (n - 2)

end

end A097774.P11858930317983651598

namespace A097774

/-- `2*393*a(n-1)-a(n-2)` -/
def P11858930317983651598.Spec : Prop :=
  ∀ n, P11858930317983651598.a n = A097774 n

/-- Found by the tactic `generating_function`. -/
theorem P11858930317983651598.correct : P11858930317983651598.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097774, Nat.add_sub_cancel, A097774.P11858930317983651598.a, A097774.P8119053764901972181.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097774

/-! ## A097774.P9781544887943287114

`∑[A097776(n)]`
-/

namespace A097774.P9781544887943287114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097774.P9781544887943287114

namespace A097774

/-- `∑[A097776(n)]` -/
def P9781544887943287114.Spec : Prop :=
  ∀ n, P9781544887943287114.a n = A097774 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9781544887943287114.correct : P9781544887943287114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097774, Nat.add_sub_cancel, A097774.P9781544887943287114.f1, A097774.P9781544887943287114.a, A097774.P8119053764901972181.a, A097776, A097776.P1930780529449098621.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -786, 1] [1, -1] [1, -787, 787, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A097774

/-! ## A097774.P16146029100802864725

`∑[A041365(2*n)]`
-/

namespace A097774.P16146029100802864725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041365 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097774.P16146029100802864725

namespace A097774

/-- `∑[A041365(2*n)]` -/
def P16146029100802864725.Spec : Prop :=
  ∀ n, P16146029100802864725.a n = A097774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16146029100802864725.correct : P16146029100802864725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097774] [A097774.P16146029100802864725.f1, A097774.P16146029100802864725.a, A097774.P8119053764901972181.a] [A041365, A041365.P10284069409435062416.a]

end A097774

/-! ## A097774.P5314311655052613175

`∑[A042519(2*n)]`
-/

namespace A097774.P5314311655052613175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042519 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097774.P5314311655052613175

namespace A097774

/-- `∑[A042519(2*n)]` -/
def P5314311655052613175.Spec : Prop :=
  ∀ n, P5314311655052613175.a n = A097774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5314311655052613175.correct : P5314311655052613175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097774] [A097774.P5314311655052613175.f1, A097774.P5314311655052613175.a, A097774.P8119053764901972181.a] [A042519, A042519.P1949552566778527829.a]

end A097774

/-!
# A097775: Pell equation solutions (14*a(n))^2 - 197*b(n)^2 = -1 with b(n) = A097776(n), n >= 0.

The programs for A097775, the canonical program `A097775.P3167698831318172712` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097775 has offset 0).

The definition of A097775 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097775.P3167698831318172712

`786*a(n-1)-a(n-2)` with `a(0)=1, a(1)=787`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097775

/-- `786*a(n-1)-a(n-2)` -/
def P3167698831318172712.Spec : Prop :=
  ∀ n, P3167698831318172712.a n = A097775 n

theorem P3167698831318172712.correct : P3167698831318172712.Spec := by
  intro n
  simp only [A097775]

end A097775

/-! ## A097775.P6074830686765716403

`A041364(2*n)/14`
-/

namespace A097775.P6074830686765716403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041364 (2 * n) : ℚ) / 14

end

end A097775.P6074830686765716403

namespace A097775

/-- `A041364(2*n)/14` -/
def P6074830686765716403.Spec : Prop :=
  ∀ n, P6074830686765716403.a n = (A097775 n : ℚ)

end A097775

/-! ## A097775.P2086824074275984946

`∑[2*A097776(n)]-A097776(n)`
-/

namespace A097775.P2086824074275984946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A097776 n

end

end A097775.P2086824074275984946

namespace A097775

/-- `∑[2*A097776(n)]-A097776(n)` -/
def P2086824074275984946.Spec : Prop :=
  ∀ n, P2086824074275984946.a n = A097775 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2086824074275984946.correct : P2086824074275984946.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097775] [A097775.P2086824074275984946.f1, A097775.P2086824074275984946.a, A097775.P3167698831318172712.a] [A097776, A097776.P1930780529449098621.a]

end A097775

/-!
# A097776: Pell equation solutions (14*b(n))^2 - 197*a(n)^2 = -1 with b(n) = A097775(n), n >= 0.

The programs for A097776, the canonical program `A097776.P1930780529449098621` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097776 has offset 0).

The definition of A097776 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097776.P1930780529449098621

`786*a(n-1)-a(n-2)` with `a(0)=1, a(1)=785`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097776

/-- `786*a(n-1)-a(n-2)` -/
def P1930780529449098621.Spec : Prop :=
  ∀ n, P1930780529449098621.a n = A097776 n

theorem P1930780529449098621.correct : P1930780529449098621.Spec := by
  intro n
  simp only [A097776]

end A097776

/-! ## A097776.P2324492810028593429

`A041365(2*n)`
-/

namespace A097776.P2324492810028593429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041365 (2 * n)

end

end A097776.P2324492810028593429

namespace A097776

/-- `A041365(2*n)` -/
def P2324492810028593429.Spec : Prop :=
  ∀ n, P2324492810028593429.a n = A097776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2324492810028593429.correct : P2324492810028593429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097776] [A097776.P2324492810028593429.a, A097776.P1930780529449098621.a] [A041365, A041365.P10284069409435062416.a]

end A097776

/-! ## A097776.P4253752662883198283

`A042519(2*n)`
-/

namespace A097776.P4253752662883198283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042519 (2 * n)

end

end A097776.P4253752662883198283

namespace A097776

/-- `A042519(2*n)` -/
def P4253752662883198283.Spec : Prop :=
  ∀ n, P4253752662883198283.a n = A097776 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4253752662883198283.correct : P4253752662883198283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097776] [A097776.P4253752662883198283.a, A097776.P1930780529449098621.a] [A042519, A042519.P1949552566778527829.a]

end A097776

/-! ## A097776.P15543653432720704481

`record[A041365(A008611(A000265(n+1)))]`
-/

namespace A097776.P15543653432720704481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041365 (A008611 (A000265 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097776.P15543653432720704481

namespace A097776

/-- `record[A041365(A008611(A000265(n+1)))]` -/
def P15543653432720704481.Spec : Prop :=
  ∀ n, P15543653432720704481.a n = A097776 n

end A097776

/-! ## A097776.P4192471425061057046

`record[A041365(A057918(A111284(n+1)))]`
-/

namespace A097776.P4192471425061057046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041365 (A057918 (A111284 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097776.P4192471425061057046

namespace A097776

/-- `record[A041365(A057918(A111284(n+1)))]` -/
def P4192471425061057046.Spec : Prop :=
  ∀ n, P4192471425061057046.a n = A097776 n

end A097776

/-!
# A097777: Triangle read by rows: T(n,k) = number of peakless Motzkin paths of length n containing k U H^j Us for some j>0, where U=(1,1) and H=(1,0) (can be easily expressed using RNA secondary structure terminology).

The programs for A097777, there is no canonical definition to state claims against.
-/

/-! ## A097777.P16291139299952912390

`A054526(2^ceil(ϕ*n))`
-/

namespace A097777.P16291139299952912390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054526 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.goldenRatio * (n : ℝ)⌉ : ℤ))).toNat

end

end A097777.P16291139299952912390

/-! ## A097777.P765258313667566777

`A105154(A090867(∑[n]))`
-/

namespace A097777.P765258313667566777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105154 (A090867 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A097777.P765258313667566777

/-! ## A097777.P10165720531324545120

`A155971(A034776(n+1))`
-/

namespace A097777.P10165720531324545120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155971 (A034776 (n + 1)).toNat

end

end A097777.P10165720531324545120

/-! ## A097777.P17518489476051123084

`A201159(A362081(n+1))`
-/

namespace A097777.P17518489476051123084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201159 (A362081 (n + 1)).toNat

end

end A097777.P17518489476051123084

/-! ## A097777.P16099783878868941449

`A300653(A066062(n))%53`
-/

namespace A097777.P16099783878868941449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A300653 (A066062 n).toNat) 53

end

end A097777.P16099783878868941449

/-!
# A097778: Chebyshev polynomials S(n,23) with Diophantine property.

The programs for A097778, the canonical program `A097778.P9108256962550112587` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097778 has offset 0).

The definition of A097778 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097778.P7358875779750742142

`ogf(1/(1-23x+x^2))`
-/

namespace A097778.P7358875779750742142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -23, 1] n

end

end A097778.P7358875779750742142

namespace A097778

/-- `ogf(1/(1-23x+x^2))` -/
def P7358875779750742142.Spec : Prop :=
  ∀ n, P7358875779750742142.a n = A097778 n

/-- Found by the tactic `generating_function`. -/
theorem P7358875779750742142.correct : P7358875779750742142.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097778, Nat.add_sub_cancel, A097778.P7358875779750742142.a, A097778.P9108256962550112587.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097778

/-! ## A097778.P9108256962550112587

`23*a(n-1)-a(n-2)` with `a(0)=1, a(1)=23`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097778

/-- `23*a(n-1)-a(n-2)` -/
def P9108256962550112587.Spec : Prop :=
  ∀ n, P9108256962550112587.a n = A097778 n

theorem P9108256962550112587.correct : P9108256962550112587.Spec := by
  intro n
  simp only [A097778]

end A097778

/-! ## A097778.P6570121362043428222

`Δ[A334673(n)]`
-/

namespace A097778.P6570121362043428222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334673 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097778.P6570121362043428222

namespace A097778

/-- `Δ[A334673(n)]` -/
def P6570121362043428222.Spec : Prop :=
  ∀ n, P6570121362043428222.a n = A097778 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6570121362043428222.correct : P6570121362043428222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097778] [A097778.P6570121362043428222.f1, A097778.P6570121362043428222.a, A097778.P9108256962550112587.a] [A334673, A334673.P11436505229691272632.a]

end A097778

/-! ## A097778.P829783201501652567

`A290902(2*n)/3-a(n-1)` with `a(0)=1`
-/

namespace A097778.P829783201501652567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A290902 (2 * n) : ℚ) / 3 - a (n - 1)

end

end A097778.P829783201501652567

namespace A097778

/-- `A290902(2*n)/3-a(n-1)` -/
def P829783201501652567.Spec : Prop :=
  ∀ n, P829783201501652567.a n = (A097778 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P829783201501652567.correct : P829783201501652567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097778] [A097778.P829783201501652567.a, A097778.P9108256962550112587.a] [A290902, A290902.P14111088191317817625.a]

end A097778

/-! ## A097778.P3940649952519320318

`A334673(n+1)-A334673(n)`
-/

namespace A097778.P3940649952519320318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334673 (n + 1) - A334673 n

end

end A097778.P3940649952519320318

namespace A097778

/-- `A334673(n+1)-A334673(n)` -/
def P3940649952519320318.Spec : Prop :=
  ∀ n, P3940649952519320318.a n = A097778 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3940649952519320318.correct : P3940649952519320318.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097778] [A097778.P3940649952519320318.a, A097778.P9108256962550112587.a] [A334673, A334673.P11436505229691272632.a]

end A097778

/-! ## A097778.P13016235483622106669

`Δ[A160695(n+1)/5]`
-/

namespace A097778.P13016235483622106669
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A160695 (n + 1) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097778.P13016235483622106669

namespace A097778

/-- `Δ[A160695(n+1)/5]` -/
def P13016235483622106669.Spec : Prop :=
  ∀ n, P13016235483622106669.a n = (A097778 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13016235483622106669.correct : P13016235483622106669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097778] [A097778.P13016235483622106669.f1, A097778.P13016235483622106669.a, A097778.P9108256962550112587.a] [A160695, A160695.P3454518712255288193.a]

end A097778

/-! ## A097778.P14893968331598780067

`A004254(2*(n+1))/5`
-/

namespace A097778.P14893968331598780067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004254 (2 * (n + 1)) : ℚ) / 5

end

end A097778.P14893968331598780067

namespace A097778

/-- `A004254(2*(n+1))/5` -/
def P14893968331598780067.Spec : Prop :=
  ∀ n, P14893968331598780067.a n = (A097778 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P14893968331598780067.correct : P14893968331598780067.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097778] [A097778.P14893968331598780067.a, A097778.P9108256962550112587.a] [A004254, A004254.P3368397127393006179.a]

end A097778

/-! ## A097778.P5195483625251739532

`A144109(2*n+1)/9`
-/

namespace A097778.P5195483625251739532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A144109 (2 * n + 1) : ℚ) / 9

end

end A097778.P5195483625251739532

namespace A097778

/-- `A144109(2*n+1)/9` -/
def P5195483625251739532.Spec : Prop :=
  ∀ n, P5195483625251739532.a n = (A097778 n : ℚ)

end A097778

/-!
# A097779: Number of Motzkin paths of length n, starting with an up step, ending with a down step and having no peaks (can be easily expressed using RNA secondary structure terminology).

The programs for A097779, the canonical program `A097779.P10034048216202361759` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097779 has offset 0).

The definition of A097779 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 248 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097779.P7473741865070158806

`char[1]+Δ[Δ[A203019(n)]]`
-/

namespace A097779.P7473741865070158806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203019 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (f2 (n + 1) - f2 n)

end

end A097779.P7473741865070158806

namespace A097779

/-- `char[1]+Δ[Δ[A203019(n)]]` -/
def P7473741865070158806.Spec : Prop :=
  ∀ n, P7473741865070158806.a n = A097779 n

end A097779

/-! ## A097779.P10034048216202361759

`Δ[Δ[A203019(n)+A004275(n)]]`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A097779

/-- `Δ[Δ[A203019(n)+A004275(n)]]` -/
def P10034048216202361759.Spec : Prop :=
  ∀ n, P10034048216202361759.a n = A097779 n

theorem P10034048216202361759.correct : P10034048216202361759.Spec := by
  intro n
  simp only [A097779]

end A097779

/-! ## A097779.P17579269154528307814

`Δ[Δ[A203019(n)+A004280(n+1)]]`
-/

namespace A097779.P17579269154528307814
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203019 n + A004280 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097779.P17579269154528307814

namespace A097779

/-- `Δ[Δ[A203019(n)+A004280(n+1)]]` -/
def P17579269154528307814.Spec : Prop :=
  ∀ n, P17579269154528307814.a n = A097779 n

end A097779

/-! ## A097779.P2178461259673565519

`Δ[Δ[A203019(n)]-A019590(n+1)]`
-/

namespace A097779.P2178461259673565519
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203019 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - A019590 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097779.P2178461259673565519

namespace A097779

/-- `Δ[Δ[A203019(n)]-A019590(n+1)]` -/
def P2178461259673565519.Spec : Prop :=
  ∀ n, P2178461259673565519.a n = A097779 n

end A097779

/-! ## A097779.P9896403164353187400

`Δ[Δ[A203019(n)]]%A001254(n)`
-/

namespace A097779.P9896403164353187400
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203019 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A001254 n)

end

end A097779.P9896403164353187400

namespace A097779

/-- `Δ[Δ[A203019(n)]]%A001254(n)` -/
def P9896403164353187400.Spec : Prop :=
  ∀ n, P9896403164353187400.a n = A097779 n

end A097779

/-!
# A097780: Chebyshev polynomials S(n,25) with Diophantine property.

The programs for A097780, the canonical program `A097780.P4974519717100866427` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097780 has offset 0).

The definition of A097780 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097780.P10984156602438641044

`ogf(1/(1-25x+x^2))`
-/

namespace A097780.P10984156602438641044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -25, 1] n

end

end A097780.P10984156602438641044

namespace A097780

/-- `ogf(1/(1-25x+x^2))` -/
def P10984156602438641044.Spec : Prop :=
  ∀ n, P10984156602438641044.a n = A097780 n

/-- Found by the tactic `generating_function`. -/
theorem P10984156602438641044.correct : P10984156602438641044.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097780, Nat.add_sub_cancel, A097780.P10984156602438641044.a, A097780.P4974519717100866427.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097780

/-! ## A097780.P4974519717100866427

`25*a(n-1)-a(n-2)` with `a(0)=1, a(1)=25`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097780

/-- `25*a(n-1)-a(n-2)` -/
def P4974519717100866427.Spec : Prop :=
  ∀ n, P4974519717100866427.a n = A097780 n

theorem P4974519717100866427.correct : P4974519717100866427.Spec := by
  intro n
  simp only [A097780]

end A097780

/-! ## A097780.P5121145600116092346

`A154022(n+2)/5`
-/

namespace A097780.P5121145600116092346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A154022 (n + 2) : ℚ) / 5

end

end A097780.P5121145600116092346

namespace A097780

/-- `A154022(n+2)/5` -/
def P5121145600116092346.Spec : Prop :=
  ∀ n, P5121145600116092346.a n = (A097780 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5121145600116092346.correct : P5121145600116092346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097780] [A097780.P5121145600116092346.a, A097780.P4974519717100866427.a] [A154022, A154022.P5395958641103266710.a]

end A097780

/-! ## A097780.P14106207818831133099

`A090733(n)+a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A097780.P14106207818831133099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25] fun n a =>
  A090733 n + a (n - 2)

end

end A097780.P14106207818831133099

namespace A097780

/-- `A090733(n)+a(n-2)` -/
def P14106207818831133099.Spec : Prop :=
  ∀ n, P14106207818831133099.a n = A097780 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14106207818831133099.correct : P14106207818831133099.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097780] [A097780.P14106207818831133099.a, A097780.P4974519717100866427.a] [A090733, A090733.P17060607527050291154.a]

end A097780

/-! ## A097780.P8836979346849132712

`(a(n-1)²-1)/a(n-2)` with `a(0)=1, a(1)=25`
-/

namespace A097780.P8836979346849132712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 25] fun n a =>
  (a (n - 1) ^ 2 - 1) / a (n - 2)

end

end A097780.P8836979346849132712

namespace A097780

/-- `(a(n-1)²-1)/a(n-2)` -/
def P8836979346849132712.Spec : Prop :=
  ∀ n, P8836979346849132712.a n = (A097780 n : ℚ)

end A097780

/-!
# A097781: Chebyshev polynomials S(n,27) with Diophantine property.

The programs for A097781, the canonical program `A097781.P18246602483177827412` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097781 has offset 0).

The definition of A097781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097781.P17323807132949714712

`ogf(1/(1-27x+x^2))`
-/

namespace A097781.P17323807132949714712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -27, 1] n

end

end A097781.P17323807132949714712

namespace A097781

/-- `ogf(1/(1-27x+x^2))` -/
def P17323807132949714712.Spec : Prop :=
  ∀ n, P17323807132949714712.a n = A097781 n

/-- Found by the tactic `generating_function`. -/
theorem P17323807132949714712.correct : P17323807132949714712.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097781, Nat.add_sub_cancel, A097781.P17323807132949714712.a, A097781.P18246602483177827412.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097781

/-! ## A097781.P18246602483177827412

`27*a(n-1)-a(n-2)` with `a(0)=1, a(1)=27`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097781

/-- `27*a(n-1)-a(n-2)` -/
def P18246602483177827412.Spec : Prop :=
  ∀ n, P18246602483177827412.a n = A097781 n

theorem P18246602483177827412.correct : P18246602483177827412.Spec := by
  intro n
  simp only [A097781]

end A097781

/-! ## A097781.P16026161764989441885

`∑[A097835(n)]`
-/

namespace A097781.P16026161764989441885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097835 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097781.P16026161764989441885

namespace A097781

/-- `∑[A097835(n)]` -/
def P16026161764989441885.Spec : Prop :=
  ∀ n, P16026161764989441885.a n = A097781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16026161764989441885.correct : P16026161764989441885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097781] [A097781.P16026161764989441885.f1, A097781.P16026161764989441885.a, A097781.P18246602483177827412.a] [A097835, A097835.P4062051589936731528.a]

end A097781

/-! ## A097781.P9874992793653634555

`∑[A052918(2*n)]`
-/

namespace A097781.P9874992793653634555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052918 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097781.P9874992793653634555

namespace A097781

/-- `∑[A052918(2*n)]` -/
def P9874992793653634555.Spec : Prop :=
  ∀ n, P9874992793653634555.a n = A097781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9874992793653634555.correct : P9874992793653634555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097781] [A097781.P9874992793653634555.f1, A097781.P9874992793653634555.a, A097781.P18246602483177827412.a] [A052918, A052918.P17795233823067635881.a]

end A097781

/-! ## A097781.P8694508363351514623

`A052918(2*n+1)/5`
-/

namespace A097781.P8694508363351514623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052918 (2 * n + 1) : ℚ) / 5

end

end A097781.P8694508363351514623

namespace A097781

/-- `A052918(2*n+1)/5` -/
def P8694508363351514623.Spec : Prop :=
  ∀ n, P8694508363351514623.a n = (A097781 n : ℚ)

end A097781

/-! ## A097781.P3168249187611757230

`A097834(n)-a(n-1)` with `a(0)=1`
-/

namespace A097781.P3168249187611757230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097834 n - a (n - 1)

end

end A097781.P3168249187611757230

namespace A097781

/-- `A097834(n)-a(n-1)` -/
def P3168249187611757230.Spec : Prop :=
  ∀ n, P3168249187611757230.a n = A097781 n

end A097781

/-! ## A097781.P1189588917233461617

`A052918(n+n)+a(n-1)` with `a(0)=1`
-/

namespace A097781.P1189588917233461617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052918 (n + n) + a (n - 1)

end

end A097781.P1189588917233461617

namespace A097781

/-- `A052918(n+n)+a(n-1)` -/
def P1189588917233461617.Spec : Prop :=
  ∀ n, P1189588917233461617.a n = A097781 n

end A097781

/-! ## A097781.P15760935735887799960

`∑[A099365(n+1)+A099365(n)]`
-/

namespace A097781.P15760935735887799960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099365 (n + 1) + A099365 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097781.P15760935735887799960

namespace A097781

/-- `∑[A099365(n+1)+A099365(n)]` -/
def P15760935735887799960.Spec : Prop :=
  ∀ n, P15760935735887799960.a n = A097781 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15760935735887799960.correct : P15760935735887799960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097781] [A097781.P15760935735887799960.f1, A097781.P15760935735887799960.a, A097781.P18246602483177827412.a] [A099365, A099365.P14216801158202948758.a]

end A097781

/-!
# A097782: Chebyshev polynomials S(n,29) with Diophantine property.

The programs for A097782, the canonical program `A097782.P13109860274637230573` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097782 has offset 0).

The definition of A097782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097782.P17709160339751151740

`ogf(1/(1-29x+x^2))`
-/

namespace A097782.P17709160339751151740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -29, 1] n

end

end A097782.P17709160339751151740

namespace A097782

/-- `ogf(1/(1-29x+x^2))` -/
def P17709160339751151740.Spec : Prop :=
  ∀ n, P17709160339751151740.a n = A097782 n

/-- Found by the tactic `generating_function`. -/
theorem P17709160339751151740.correct : P17709160339751151740.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097782, Nat.add_sub_cancel, A097782.P17709160339751151740.a, A097782.P13109860274637230573.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097782

/-! ## A097782.P13109860274637230573

`29*a(n-1)-a(n-2)` with `a(0)=1, a(1)=29`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097782

/-- `29*a(n-1)-a(n-2)` -/
def P13109860274637230573.Spec : Prop :=
  ∀ n, P13109860274637230573.a n = A097782 n

theorem P13109860274637230573.correct : P13109860274637230573.Spec := by
  intro n
  simp only [A097782]

end A097782

/-! ## A097782.P10897483044069245916

`∑{#}[n, A101950(C(n+1, 2)+#)*28^#]`
-/

namespace A097782.P10897483044069245916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A101950 (Nat.choose (n + 1) 2 + k) * (28 ^ k : ℤ)

end

end A097782.P10897483044069245916

namespace A097782

/-- `∑{#}[n, A101950(C(n+1, 2)+#)*28^#]` -/
def P10897483044069245916.Spec : Prop :=
  ∀ n, P10897483044069245916.a n = A097782 n

end A097782

/-! ## A097782.P13456104456256172265

`gcd(2, A042617(2*n+1))*A042617(2*n+1)`
-/

namespace A097782.P13456104456256172265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A042617 (2 * n + 1)) : ℤ) * A042617 (2 * n + 1)

end

end A097782.P13456104456256172265

namespace A097782

/-- `gcd(2, A042617(2*n+1))*A042617(2*n+1)` -/
def P13456104456256172265.Spec : Prop :=
  ∀ n, P13456104456256172265.a n = A097782 n

end A097782

/-! ## A097782.P1495575552780752129

`(a(n-1)²-1)/a(n-2)` with `a(0)=1, a(1)=29`
-/

namespace A097782.P1495575552780752129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 29] fun n a =>
  (a (n - 1) ^ 2 - 1) / a (n - 2)

end

end A097782.P1495575552780752129

namespace A097782

/-- `(a(n-1)²-1)/a(n-2)` -/
def P1495575552780752129.Spec : Prop :=
  ∀ n, P1495575552780752129.a n = (A097782 n : ℚ)

end A097782

/-!
# A097783: Chebyshev polynomials S(n,11) + S(n-1,11) with Diophantine property.

The programs for A097783, the canonical program `A097783.P1298231055740217349` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097783 has offset 0).

The definition of A097783 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097783.P5841858246524643753

`ogf((1+x)/(1-11x+x^2))`
-/

namespace A097783.P5841858246524643753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -11, 1] n

end

end A097783.P5841858246524643753

namespace A097783

/-- `ogf((1+x)/(1-11x+x^2))` -/
def P5841858246524643753.Spec : Prop :=
  ∀ n, P5841858246524643753.a n = A097783 n

/-- Found by the tactic `generating_function`. -/
theorem P5841858246524643753.correct : P5841858246524643753.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097783, Nat.add_sub_cancel, A097783.P5841858246524643753.a, A097783.P1298231055740217349.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A097783

/-! ## A097783.P1298231055740217349

`11*a(n-1)-a(n-2)` with `a(0)=1, a(1)=12`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097783

/-- `11*a(n-1)-a(n-2)` -/
def P1298231055740217349.Spec : Prop :=
  ∀ n, P1298231055740217349.a n = A097783 n

theorem P1298231055740217349.correct : P1298231055740217349.Spec := by
  intro n
  simp only [A097783]

end A097783

/-! ## A097783.P7589635046823634949

`A006497(2*n+1)/3`
-/

namespace A097783.P7589635046823634949
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006497 (2 * n + 1) : ℚ) / 3

end

end A097783.P7589635046823634949

namespace A097783

/-- `A006497(2*n+1)/3` -/
def P7589635046823634949.Spec : Prop :=
  ∀ n, P7589635046823634949.a n = (A097783 n : ℚ)

end A097783

/-! ## A097783.P18022056937814293283

`Δ[A098298(n)]`
-/

namespace A097783.P18022056937814293283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A097783.P18022056937814293283

namespace A097783

/-- `Δ[A098298(n)]` -/
def P18022056937814293283.Spec : Prop :=
  ∀ n, P18022056937814293283.a n = A097783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18022056937814293283.correct : P18022056937814293283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097783] [A097783.P18022056937814293283.f1, A097783.P18022056937814293283.a, A097783.P1298231055740217349.a] [A098298, A098298.P1431164204871899031.a]

end A097783

/-! ## A097783.P6721542028346424880

`∑[A057076(n)]-1`
-/

namespace A097783.P6721542028346424880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057076 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097783.P6721542028346424880

namespace A097783

/-- `∑[A057076(n)]-1` -/
def P6721542028346424880.Spec : Prop :=
  ∀ n, P6721542028346424880.a n = A097783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6721542028346424880.correct : P6721542028346424880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097783] [A097783.P6721542028346424880.f1, A097783.P6721542028346424880.a, A097783.P1298231055740217349.a] [A057076, A057076.P6410077051092806992.a]

end A097783

/-! ## A097783.P5082304159724348580

`∑[A212962(2*n)+1]`
-/

namespace A097783.P5082304159724348580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212962 (2 * n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097783.P5082304159724348580

namespace A097783

/-- `∑[A212962(2*n)+1]` -/
def P5082304159724348580.Spec : Prop :=
  ∀ n, P5082304159724348580.a n = A097783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5082304159724348580.correct : P5082304159724348580.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097783] [A097783.P5082304159724348580.f1, A097783.P5082304159724348580.a, A097783.P1298231055740217349.a] [A212962, A212962.P10778215303560945935.a]

end A097783

/-! ## A097783.P4340264309508443798

`∑[A006497(2*n)]-1`
-/

namespace A097783.P4340264309508443798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006497 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A097783.P4340264309508443798

namespace A097783

/-- `∑[A006497(2*n)]-1` -/
def P4340264309508443798.Spec : Prop :=
  ∀ n, P4340264309508443798.a n = A097783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4340264309508443798.correct : P4340264309508443798.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097783] [A097783.P4340264309508443798.f1, A097783.P4340264309508443798.a, A097783.P1298231055740217349.a] [A006497, A006497.P11628762787641244397.a]

end A097783

/-! ## A097783.P10089173447685030276

`∑[A100230(2*n)]+n`
-/

namespace A097783.P10089173447685030276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100230 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A097783.P10089173447685030276

namespace A097783

/-- `∑[A100230(2*n)]+n` -/
def P10089173447685030276.Spec : Prop :=
  ∀ n, P10089173447685030276.a n = A097783 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10089173447685030276.correct : P10089173447685030276.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A097783] [A097783.P10089173447685030276.f1, A097783.P10089173447685030276.a, A097783.P1298231055740217349.a] [A100230, A100230.P13324368767832438786.a]

end A097783

/-! ## A097783.P2683385283374569620

`A098298(n+1)-A098298(n)`
-/

namespace A097783.P2683385283374569620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098298 (n + 1) - A098298 n

end

end A097783.P2683385283374569620

namespace A097783

/-- `A098298(n+1)-A098298(n)` -/
def P2683385283374569620.Spec : Prop :=
  ∀ n, P2683385283374569620.a n = A097783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2683385283374569620.correct : P2683385283374569620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097783] [A097783.P2683385283374569620.a, A097783.P1298231055740217349.a] [A098298, A098298.P1431164204871899031.a]

end A097783

/-! ## A097783.P10409710043889338484

`A052924(2*n+1)-A004190(n)`
-/

namespace A097783.P10409710043889338484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052924 (2 * n + 1) - A004190 n

end

end A097783.P10409710043889338484

namespace A097783

/-- `A052924(2*n+1)-A004190(n)` -/
def P10409710043889338484.Spec : Prop :=
  ∀ n, P10409710043889338484.a n = A097783 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10409710043889338484.correct : P10409710043889338484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097783] [A097783.P10409710043889338484.a, A097783.P1298231055740217349.a] [A004190, A004190.P14296811237268969978.a, A052924, A052924.P13041191417540024851.a]

end A097783

/-!
# A097784: Partial sums of Chebyshev sequence S(n,10) = U(n,5) = A004189(n+1).

The programs for A097784, the canonical program `A097784.P16042574278890088814` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097784 has offset 0).

The definition of A097784 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A097784.P16019431689869191636

`ogf(1/(1-11x+11x^2-x^3))`
-/

namespace A097784.P16019431689869191636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -11, 11, -1] n

end

end A097784.P16019431689869191636

namespace A097784

/-- `ogf(1/(1-11x+11x^2-x^3))` -/
def P16019431689869191636.Spec : Prop :=
  ∀ n, P16019431689869191636.a n = A097784 n

/-- Found by the tactic `generating_function`. -/
theorem P16019431689869191636.correct : P16019431689869191636.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097784, Nat.add_sub_cancel, A097784.P16019431689869191636.a, A097784.P16042574278890088814.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A097784

/-! ## A097784.P16042574278890088814

`10*a(n-1)-a(n-2)+1` with `a(0)=1, a(1)=11`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097784

/-- `10*a(n-1)-a(n-2)+1` -/
def P16042574278890088814.Spec : Prop :=
  ∀ n, P16042574278890088814.a n = A097784 n

theorem P16042574278890088814.correct : P16042574278890088814.Spec := by
  intro n
  simp only [A097784]

end A097784

/-! ## A097784.P7451249995582423014

`∑[ogf(1/(1-10x+x^2))]`
-/

namespace A097784.P7451249995582423014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P7451249995582423014

namespace A097784

/-- `∑[ogf(1/(1-10x+x^2))]` -/
def P7451249995582423014.Spec : Prop :=
  ∀ n, P7451249995582423014.a n = A097784 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7451249995582423014.correct : P7451249995582423014.Spec := by
  sequence_tactic Tactics.keepers_merged [A097784] [A097784.P7451249995582423014.f1, A097784.P7451249995582423014.a, A097784.P16042574278890088814.a] []

end A097784

/-! ## A097784.P17503654335916801485

`∑[10*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=10`
-/

namespace A097784.P17503654335916801485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n f1 =>
  10 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P17503654335916801485

namespace A097784

/-- `∑[10*a(n-1)-a(n-2)]` -/
def P17503654335916801485.Spec : Prop :=
  ∀ n, P17503654335916801485.a n = A097784 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17503654335916801485.correct : P17503654335916801485.Spec := by
  sequence_tactic Tactics.keepers_merged [A097784] [A097784.P17503654335916801485.f1, A097784.P17503654335916801485.a, A097784.P16042574278890088814.a] []

end A097784

/-! ## A097784.P5229459578976287316

`10*a(n-1)-(a(n-2)-1)` with `a(0)=1, a(1)=11`
-/

namespace A097784.P5229459578976287316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  10 * a (n - 1) - (a (n - 2) - 1)

end

end A097784.P5229459578976287316

namespace A097784

/-- `10*a(n-1)-(a(n-2)-1)` -/
def P5229459578976287316.Spec : Prop :=
  ∀ n, P5229459578976287316.a n = A097784 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5229459578976287316.correct : P5229459578976287316.Spec := by
  intro n
  simp only [A097784, Nat.add_sub_cancel, A097784.P5229459578976287316.a, A097784.P16042574278890088814.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A097784

/-! ## A097784.P3269718216045689318

`∑[∑[A138288(n)]]`
-/

namespace A097784.P3269718216045689318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P3269718216045689318

namespace A097784

/-- `∑[∑[A138288(n)]]` -/
def P3269718216045689318.Spec : Prop :=
  ∀ n, P3269718216045689318.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3269718216045689318.correct : P3269718216045689318.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P3269718216045689318.f2, A097784.P3269718216045689318.f1, A097784.P3269718216045689318.a, A097784.P16042574278890088814.a] [A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A097784

/-! ## A097784.P5779706258284685751

`∑[A004189(n+1)]`
-/

namespace A097784.P5779706258284685751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004189 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P5779706258284685751

namespace A097784

/-- `∑[A004189(n+1)]` -/
def P5779706258284685751.Spec : Prop :=
  ∀ n, P5779706258284685751.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5779706258284685751.correct : P5779706258284685751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P5779706258284685751.f1, A097784.P5779706258284685751.a, A097784.P16042574278890088814.a] [A004189, A004189.P15540389601031025057.a]

end A097784

/-! ## A097784.P15775095998845069342

`∑[∑[A072256(n+1)]]`
-/

namespace A097784.P15775095998845069342
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072256 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P15775095998845069342

namespace A097784

/-- `∑[∑[A072256(n+1)]]` -/
def P15775095998845069342.Spec : Prop :=
  ∀ n, P15775095998845069342.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15775095998845069342.correct : P15775095998845069342.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P15775095998845069342.f2, A097784.P15775095998845069342.f1, A097784.P15775095998845069342.a, A097784.P16042574278890088814.a] [A072256, A072256.P9120941789255463504.a]

end A097784

/-! ## A097784.P11210313210941340934

`∑[∑[A041007(2*n)]]`
-/

namespace A097784.P11210313210941340934
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041007 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P11210313210941340934

namespace A097784

/-- `∑[∑[A041007(2*n)]]` -/
def P11210313210941340934.Spec : Prop :=
  ∀ n, P11210313210941340934.a n = A097784 n

end A097784

/-! ## A097784.P7654537849660291546

`∑[∑[A041039(2*n)]]`
-/

namespace A097784.P7654537849660291546
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041039 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P7654537849660291546

namespace A097784

/-- `∑[∑[A041039(2*n)]]` -/
def P7654537849660291546.Spec : Prop :=
  ∀ n, P7654537849660291546.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7654537849660291546.correct : P7654537849660291546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P7654537849660291546.f2, A097784.P7654537849660291546.f1, A097784.P7654537849660291546.a, A097784.P16042574278890088814.a] [A041039, A041039.P11242654876068723159.a]

end A097784

/-! ## A097784.P4050688957805938762

`∑[∑[A142239(2*n)]]`
-/

namespace A097784.P4050688957805938762
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142239 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P4050688957805938762

namespace A097784

/-- `∑[∑[A142239(2*n)]]` -/
def P4050688957805938762.Spec : Prop :=
  ∀ n, P4050688957805938762.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4050688957805938762.correct : P4050688957805938762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P4050688957805938762.f2, A097784.P4050688957805938762.f1, A097784.P4050688957805938762.a, A097784.P16042574278890088814.a] [A142239, A142239.P13774150768703777367.a]

end A097784

/-! ## A097784.P3068085305994910226

`∑[A001078(n+1)/2]`
-/

namespace A097784.P3068085305994910226
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001078 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P3068085305994910226

namespace A097784

/-- `∑[A001078(n+1)/2]` -/
def P3068085305994910226.Spec : Prop :=
  ∀ n, P3068085305994910226.a n = (A097784 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3068085305994910226.correct : P3068085305994910226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P3068085305994910226.f1, A097784.P3068085305994910226.a, A097784.P16042574278890088814.a] [A001078, A001078.P5768478573712416427.a]

end A097784

/-! ## A097784.P8346849096215298999

`∑[∑[A080872(2*n+1)]]`
-/

namespace A097784.P8346849096215298999
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080872 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P8346849096215298999

namespace A097784

/-- `∑[∑[A080872(2*n+1)]]` -/
def P8346849096215298999.Spec : Prop :=
  ∀ n, P8346849096215298999.a n = A097784 n

end A097784

/-! ## A097784.P8389330544931151123

`A054320(n)+a(n-2)` with `a(0)=1, a(1)=11`
-/

namespace A097784.P8389330544931151123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  A054320 n + a (n - 2)

end

end A097784.P8389330544931151123

namespace A097784

/-- `A054320(n)+a(n-2)` -/
def P8389330544931151123.Spec : Prop :=
  ∀ n, P8389330544931151123.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8389330544931151123.correct : P8389330544931151123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P8389330544931151123.a, A097784.P16042574278890088814.a] [A054320, A054320.P13654860824355659797.a]

end A097784

/-! ## A097784.P12800743446812624429

`A098297(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A097784.P12800743446812624429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A098297 (n + 1) - a (n - 1)

end

end A097784.P12800743446812624429

namespace A097784

/-- `A098297(n+1)-a(n-1)` -/
def P12800743446812624429.Spec : Prop :=
  ∀ n, P12800743446812624429.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12800743446812624429.correct : P12800743446812624429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P12800743446812624429.a, A097784.P16042574278890088814.a] [A098297, A098297.P14684059027801318015.a]

end A097784

/-! ## A097784.P4155343300285368431

`∑[∑[2*A054318(n+1)-1]]`
-/

namespace A097784.P4155343300285368431
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054318 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P4155343300285368431

namespace A097784

/-- `∑[∑[2*A054318(n+1)-1]]` -/
def P4155343300285368431.Spec : Prop :=
  ∀ n, P4155343300285368431.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4155343300285368431.correct : P4155343300285368431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P4155343300285368431.f2, A097784.P4155343300285368431.f1, A097784.P4155343300285368431.a, A097784.P16042574278890088814.a] [A054318, A054318.P483928478254417729.a]

end A097784

/-! ## A097784.P7555241468820506277

`∑[∑[A054320(n)-A001078(n)]]`
-/

namespace A097784.P7555241468820506277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054320 n - A001078 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P7555241468820506277

namespace A097784

/-- `∑[∑[A054320(n)-A001078(n)]]` -/
def P7555241468820506277.Spec : Prop :=
  ∀ n, P7555241468820506277.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7555241468820506277.correct : P7555241468820506277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P7555241468820506277.f2, A097784.P7555241468820506277.f1, A097784.P7555241468820506277.a, A097784.P16042574278890088814.a] [A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A097784

/-! ## A097784.P1518242581137856216

`(A098297(n+1)+A004189(n+1))/2`
-/

namespace A097784.P1518242581137856216
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098297 (n + 1) + A004189 (n + 1) : ℚ) / 2

end

end A097784.P1518242581137856216

namespace A097784

/-- `(A098297(n+1)+A004189(n+1))/2` -/
def P1518242581137856216.Spec : Prop :=
  ∀ n, P1518242581137856216.a n = (A097784 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1518242581137856216.correct : P1518242581137856216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P1518242581137856216.a, A097784.P16042574278890088814.a] [A004189, A004189.P15540389601031025057.a, A098297, A098297.P14684059027801318015.a]

end A097784

/-! ## A097784.P4493874083324538108

`∑[∑[A001078(n+1)]-A098297(n+1)]`
-/

namespace A097784.P4493874083324538108
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001078 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A098297 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P4493874083324538108

namespace A097784

/-- `∑[∑[A001078(n+1)]-A098297(n+1)]` -/
def P4493874083324538108.Spec : Prop :=
  ∀ n, P4493874083324538108.a n = A097784 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4493874083324538108.correct : P4493874083324538108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A097784] [A097784.P4493874083324538108.f2, A097784.P4493874083324538108.f1, A097784.P4493874083324538108.a, A097784.P16042574278890088814.a] [A001078, A001078.P5768478573712416427.a, A098297, A098297.P14684059027801318015.a]

end A097784

/-! ## A097784.P3824136149507440303

`∑[∑[A077410(2*n+1)-A077410(2*n)]]`
-/

namespace A097784.P3824136149507440303
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077410 (2 * n + 1) - A077410 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097784.P3824136149507440303

namespace A097784

/-- `∑[∑[A077410(2*n+1)-A077410(2*n)]]` -/
def P3824136149507440303.Spec : Prop :=
  ∀ n, P3824136149507440303.a n = A097784 n

end A097784

/-!
# A097786: a(n) = 3*a(n-1) + C(n+3,3) for n > 0; a(0)=1.

The programs for A097786, the canonical program `A097786.P442545853659600230` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097786 has offset 0).

The definition of A097786 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+C(n+3, 3)` (program `A097786.P442545853659600230`, by `A097786.P442545853659600230.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097786.P442545853659600230

`3*a(n-1)+C(n+3, 3)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097786

/-- `3*a(n-1)+C(n+3, 3)` -/
def P442545853659600230.Spec : Prop :=
  ∀ n, (P442545853659600230.a n : ℤ) = A097786 n

theorem P442545853659600230.correct : P442545853659600230.Spec := by
  intro n
  simp only [A097786]

end A097786

/-! ## A097786.P13057576302576562571

`∑{#}[n, C(n+4, #+4)*2^#]`
-/

namespace A097786.P13057576302576562571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 4) (k + 4) * 2 ^ k

end

end A097786.P13057576302576562571

namespace A097786

/-- `∑{#}[n, C(n+4, #+4)*2^#]` -/
def P13057576302576562571.Spec : Prop :=
  ∀ n, (P13057576302576562571.a n : ℤ) = A097786 n

end A097786

/-! ## A097786.P9871144004420005006

`ogf(1/(1-7x+18x^2-22x^3+13x^4-3x^5))`
-/

namespace A097786.P9871144004420005006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -7, 18, -22, 13, -3] n

end

end A097786.P9871144004420005006

namespace A097786

/-- `ogf(1/(1-7x+18x^2-22x^3+13x^4-3x^5))` -/
def P9871144004420005006.Spec : Prop :=
  ∀ n, P9871144004420005006.a n = A097786 n

/-- Found by the tactic `generating_function`. -/
theorem P9871144004420005006.correct : P9871144004420005006.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097786, Nat.add_sub_cancel, A097786.P9871144004420005006.a, A097786.P442545853659600230.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A097786

/-! ## A097786.P11932831234501777596

`3^(n+4)/16-(4*n^3+42*n²+152*n+195)/48`
-/

namespace A097786.P11932831234501777596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 4) : ℚ) / 16 - (4 * n ^ 3 + 42 * n ^ 2 + 152 * n + 195 : ℚ) / 48

end

end A097786.P11932831234501777596

namespace A097786

/-- `3^(n+4)/16-(4*n^3+42*n²+152*n+195)/48` -/
def P11932831234501777596.Spec : Prop :=
  ∀ n, P11932831234501777596.a n = (A097786 n : ℚ)

end A097786

/-! ## A097786.P10946870959695648877

`∑[∑[∑[ogf(1/(1-4x+3x^2))]]]`
-/

namespace A097786.P10946870959695648877
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 3] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097786.P10946870959695648877

namespace A097786

/-- `∑[∑[∑[ogf(1/(1-4x+3x^2))]]]` -/
def P10946870959695648877.Spec : Prop :=
  ∀ n, P10946870959695648877.a n = A097786 n

end A097786

/-! ## A097786.P11331540823531617747

`∑[∑[∑[∑[3*a(n-1)]]]]` with `a(0)=1`
-/

namespace A097786.P11331540823531617747
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f4 =>
  3 * f4 (n - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097786.P11331540823531617747

namespace A097786

/-- `∑[∑[∑[∑[3*a(n-1)]]]]` -/
def P11331540823531617747.Spec : Prop :=
  ∀ n, (P11331540823531617747.a n : ℤ) = A097786 n

end A097786

/-! ## A097786.P18262253698257429543

`∑[A052150(n)]`
-/

namespace A097786.P18262253698257429543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097786.P18262253698257429543

namespace A097786

/-- `∑[A052150(n)]` -/
def P18262253698257429543.Spec : Prop :=
  ∀ n, P18262253698257429543.a n = A097786 n

end A097786

/-! ## A097786.P13653571680512432315

`∑[∑[A000340(n)]]`
-/

namespace A097786.P13653571680512432315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000340 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097786.P13653571680512432315

namespace A097786

/-- `∑[∑[A000340(n)]]` -/
def P13653571680512432315.Spec : Prop :=
  ∀ n, P13653571680512432315.a n = A097786 n

end A097786

/-! ## A097786.P3174349494578636270

`A156934(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A097786.P3174349494578636270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A156934 (n + 1) - a (n - 1)

end

end A097786.P3174349494578636270

namespace A097786

/-- `A156934(n+1)-a(n-1)` -/
def P3174349494578636270.Spec : Prop :=
  ∀ n, P3174349494578636270.a n = A097786 n

end A097786

/-! ## A097786.P7685913094401365195

`∑[∑[∑[∑[a(n-1)²/a(n-2)]]]]` with `a(0)=1, a(1)=3`
-/

namespace A097786.P7685913094401365195
noncomputable section

def f4 : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n f4 =>
  f4 (n - 1) ^ 2 / f4 (n - 2)

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097786.P7685913094401365195

namespace A097786

/-- `∑[∑[∑[∑[a(n-1)²/a(n-2)]]]]` -/
def P7685913094401365195.Spec : Prop :=
  ∀ n, P7685913094401365195.a n = (A097786 n : ℚ)

end A097786

/-!
# A097787: a(n)=3a(n-1)+C(n+4,4),n>0, a(0)=1.

The programs for A097787, the canonical program `A097787.P4299699430944808233` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097787 has offset 0).

The definition of A097787 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+C(n+4, 4)` (program `A097787.P4299699430944808233`, by `A097787.P4299699430944808233.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097787.P4299699430944808233

`3*a(n-1)+C(n+4, 4)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097787

/-- `3*a(n-1)+C(n+4, 4)` -/
def P4299699430944808233.Spec : Prop :=
  ∀ n, (P4299699430944808233.a n : ℤ) = A097787 n

theorem P4299699430944808233.correct : P4299699430944808233.Spec := by
  intro n
  simp only [A097787]

end A097787

/-! ## A097787.P6426009103348235904

`ogf(1/(1-8x+25x^2-40x^3+35x^4-16x^5+3x^6))`
-/

namespace A097787.P6426009103348235904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 25, -40, 35, -16, 3] n

end

end A097787.P6426009103348235904

namespace A097787

/-- `ogf(1/(1-8x+25x^2-40x^3+35x^4-16x^5+3x^6))` -/
def P6426009103348235904.Spec : Prop :=
  ∀ n, P6426009103348235904.a n = A097787 n

/-- Found by the tactic `generating_function`. -/
theorem P6426009103348235904.correct : P6426009103348235904.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097787, Nat.add_sub_cancel, A097787.P6426009103348235904.a, A097787.P4299699430944808233.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A097787

/-! ## A097787.P1813395676821130566

`3^(n+5)/32-(2*n^4+32*n^3+196*n²+556*n+633)/96`
-/

namespace A097787.P1813395676821130566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 5) : ℚ) / 32 - (2 * n ^ 4 + 32 * n ^ 3 + 196 * n ^ 2 + 556 * n + 633 : ℚ) / 96

end

end A097787.P1813395676821130566

namespace A097787

/-- `3^(n+5)/32-(2*n^4+32*n^3+196*n²+556*n+633)/96` -/
def P1813395676821130566.Spec : Prop :=
  ∀ n, P1813395676821130566.a n = (A097787 n : ℚ)

end A097787

/-! ## A097787.P15361951725625377715

`∑[∑[∑[∑[ogf(1/(1-4x+3x^2))]]]]`
-/

namespace A097787.P15361951725625377715
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 3] n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097787.P15361951725625377715

namespace A097787

/-- `∑[∑[∑[∑[ogf(1/(1-4x+3x^2))]]]]` -/
def P15361951725625377715.Spec : Prop :=
  ∀ n, P15361951725625377715.a n = A097787 n

end A097787

/-! ## A097787.P8004600340927114685

`∑[∑[∑[∑[∑[3*a(n-1)]]]]]` with `a(0)=1`
-/

namespace A097787.P8004600340927114685
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f5 =>
  3 * f5 (n - 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097787.P8004600340927114685

namespace A097787

/-- `∑[∑[∑[∑[∑[3*a(n-1)]]]]]` -/
def P8004600340927114685.Spec : Prop :=
  ∀ n, (P8004600340927114685.a n : ℤ) = A097787 n

end A097787

/-! ## A097787.P11044813642840096534

`∑[A097786(n)]`
-/

namespace A097787.P11044813642840096534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097786 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097787.P11044813642840096534

namespace A097787

/-- `∑[A097786(n)]` -/
def P11044813642840096534.Spec : Prop :=
  ∀ n, P11044813642840096534.a n = A097787 n

end A097787

/-! ## A097787.P2325427027601478151

`∑[∑[A052150(n)]]`
-/

namespace A097787.P2325427027601478151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052150 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097787.P2325427027601478151

namespace A097787

/-- `∑[∑[A052150(n)]]` -/
def P2325427027601478151.Spec : Prop :=
  ∀ n, P2325427027601478151.a n = A097787 n

end A097787

/-! ## A097787.P13480261115940040951

`∑[∑[∑[A000340(n)]]]`
-/

namespace A097787.P13480261115940040951
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000340 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097787.P13480261115940040951

namespace A097787

/-- `∑[∑[∑[A000340(n)]]]` -/
def P13480261115940040951.Spec : Prop :=
  ∀ n, P13480261115940040951.a n = A097787 n

end A097787

/-!
# A097788: a(n)=4a(n-1)+C(n+3,3),n>0, a(0)=1.

The programs for A097788, the canonical program `A097788.P12485463002306697112` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097788 has offset 0).

The definition of A097788 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+C(n+3, 3)` (program `A097788.P12485463002306697112`, by `A097788.P12485463002306697112.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097788.P12485463002306697112

`4*a(n-1)+C(n+3, 3)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097788

/-- `4*a(n-1)+C(n+3, 3)` -/
def P12485463002306697112.Spec : Prop :=
  ∀ n, (P12485463002306697112.a n : ℤ) = A097788 n

theorem P12485463002306697112.correct : P12485463002306697112.Spec := by
  intro n
  simp only [A097788]

end A097788

/-! ## A097788.P12140206472396240763

`ogf(1/(1-8x+22x^2-28x^3+17x^4-4x^5))`
-/

namespace A097788.P12140206472396240763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 22, -28, 17, -4] n

end

end A097788.P12140206472396240763

namespace A097788

/-- `ogf(1/(1-8x+22x^2-28x^3+17x^4-4x^5))` -/
def P12140206472396240763.Spec : Prop :=
  ∀ n, P12140206472396240763.a n = A097788 n

/-- Found by the tactic `generating_function`. -/
theorem P12140206472396240763.correct : P12140206472396240763.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097788, Nat.add_sub_cancel, A097788.P12140206472396240763.a, A097788.P12485463002306697112.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A097788

/-! ## A097788.P4412047201663933653

`4^(n+4)/81-(9*n^3+90*n²+303*n+350)/162`
-/

namespace A097788.P4412047201663933653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 ^ (n + 4) : ℚ) / 81 - (9 * n ^ 3 + 90 * n ^ 2 + 303 * n + 350 : ℚ) / 162

end

end A097788.P4412047201663933653

namespace A097788

/-- `4^(n+4)/81-(9*n^3+90*n²+303*n+350)/162` -/
def P4412047201663933653.Spec : Prop :=
  ∀ n, P4412047201663933653.a n = (A097788 n : ℚ)

end A097788

/-! ## A097788.P5927938748965095311

`∑[∑[∑[ogf(1/(1-5x+4x^2))]]]`
-/

namespace A097788.P5927938748965095311
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 4] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P5927938748965095311

namespace A097788

/-- `∑[∑[∑[ogf(1/(1-5x+4x^2))]]]` -/
def P5927938748965095311.Spec : Prop :=
  ∀ n, P5927938748965095311.a n = A097788 n

end A097788

/-! ## A097788.P11496690973475964987

`∑[∑[∑[∑[4*a(n-1)]]]]` with `a(0)=1`
-/

namespace A097788.P11496690973475964987
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f4 =>
  4 * f4 (n - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P11496690973475964987

namespace A097788

/-- `∑[∑[∑[∑[4*a(n-1)]]]]` -/
def P11496690973475964987.Spec : Prop :=
  ∀ n, (P11496690973475964987.a n : ℤ) = A097788 n

end A097788

/-! ## A097788.P12167008184778662012

`∑{#}[n, 3^(n-#)*C(n+4, #)]`
-/

namespace A097788.P12167008184778662012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 4) k : ℚ)

end

end A097788.P12167008184778662012

namespace A097788

/-- `∑{#}[n, 3^(n-#)*C(n+4, #)]` -/
def P12167008184778662012.Spec : Prop :=
  ∀ n, P12167008184778662012.a n = (A097788 n : ℚ)

end A097788

/-! ## A097788.P9385431393201233959

`∑[A052161(n)]`
-/

namespace A097788.P9385431393201233959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052161 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P9385431393201233959

namespace A097788

/-- `∑[A052161(n)]` -/
def P9385431393201233959.Spec : Prop :=
  ∀ n, P9385431393201233959.a n = A097788 n

end A097788

/-! ## A097788.P16997232761695821632

`∑[∑[A014825(n+1)]]`
-/

namespace A097788.P16997232761695821632
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014825 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P16997232761695821632

namespace A097788

/-- `∑[∑[A014825(n+1)]]` -/
def P16997232761695821632.Spec : Prop :=
  ∀ n, P16997232761695821632.a n = A097788 n

end A097788

/-! ## A097788.P4260180816643124982

`∑[∑[A091919(2*n)]]`
-/

namespace A097788.P4260180816643124982
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091919 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P4260180816643124982

namespace A097788

/-- `∑[∑[A091919(2*n)]]` -/
def P4260180816643124982.Spec : Prop :=
  ∀ n, P4260180816643124982.a n = A097788 n

end A097788

/-! ## A097788.P585756658500582927

`∑[A389373(2*n+1)]`
-/

namespace A097788.P585756658500582927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389373 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P585756658500582927

namespace A097788

/-- `∑[A389373(2*n+1)]` -/
def P585756658500582927.Spec : Prop :=
  ∀ n, P585756658500582927.a n = A097788 n

end A097788

/-! ## A097788.P17637922463584900076

`∑[∑[A034299(2*n+1)]]`
-/

namespace A097788.P17637922463584900076
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034299 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P17637922463584900076

namespace A097788

/-- `∑[∑[A034299(2*n+1)]]` -/
def P17637922463584900076.Spec : Prop :=
  ∀ n, P17637922463584900076.a n = A097788 n

end A097788

/-! ## A097788.P6730590733139002998

`∑[∑[∑[A001045(2*(n+1))]]]`
-/

namespace A097788.P6730590733139002998
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (2 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097788.P6730590733139002998

namespace A097788

/-- `∑[∑[∑[A001045(2*(n+1))]]]` -/
def P6730590733139002998.Spec : Prop :=
  ∀ n, P6730590733139002998.a n = A097788 n

end A097788

/-! ## A097788.P2847547611324220708

`∑[∑[A145766(n+1)]]/2`
-/

namespace A097788.P2847547611324220708
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145766 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A097788.P2847547611324220708

namespace A097788

/-- `∑[∑[A145766(n+1)]]/2` -/
def P2847547611324220708.Spec : Prop :=
  ∀ n, P2847547611324220708.a n = (A097788 n : ℚ)

end A097788

/-!
# A097789: a(n)=4a(n-1)+C(n+4,4),n>0, a(0)=1.

The programs for A097789, the canonical program `A097789.P11376852224211784031` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097789 has offset 0).

The definition of A097789 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+C(n+4, 4)` (program `A097789.P11376852224211784031`, by `A097789.P11376852224211784031.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097789.P11376852224211784031

`4*a(n-1)+C(n+4, 4)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097789

/-- `4*a(n-1)+C(n+4, 4)` -/
def P11376852224211784031.Spec : Prop :=
  ∀ n, (P11376852224211784031.a n : ℤ) = A097789 n

theorem P11376852224211784031.correct : P11376852224211784031.Spec := by
  intro n
  simp only [A097789]

end A097789

/-! ## A097789.P8558834089649234684

`ogf(1/(1-9x+30x^2-50x^3+45x^4-21x^5+4x^6))`
-/

namespace A097789.P8558834089649234684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 30, -50, 45, -21, 4] n

end

end A097789.P8558834089649234684

namespace A097789

/-- `ogf(1/(1-9x+30x^2-50x^3+45x^4-21x^5+4x^6))` -/
def P8558834089649234684.Spec : Prop :=
  ∀ n, P8558834089649234684.a n = A097789 n

/-- Found by the tactic `generating_function`. -/
theorem P8558834089649234684.correct : P8558834089649234684.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097789, Nat.add_sub_cancel, A097789.P8558834089649234684.a, A097789.P11376852224211784031.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A097789

/-! ## A097789.P7623318740172279585

`∑[∑[∑[∑[∑[4^n]]]]]`
-/

namespace A097789.P7623318740172279585
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097789.P7623318740172279585

namespace A097789

/-- `∑[∑[∑[∑[∑[4^n]]]]]` -/
def P7623318740172279585.Spec : Prop :=
  ∀ n, (P7623318740172279585.a n : ℤ) = A097789 n

end A097789

/-! ## A097789.P9631103929140306968

`∑[∑[∑[∑[∑[4*a(n-1)]]]]]` with `a(0)=1`
-/

namespace A097789.P9631103929140306968
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f5 =>
  4 * f5 (n - 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097789.P9631103929140306968

namespace A097789

/-- `∑[∑[∑[∑[∑[4*a(n-1)]]]]]` -/
def P9631103929140306968.Spec : Prop :=
  ∀ n, (P9631103929140306968.a n : ℤ) = A097789 n

end A097789

/-! ## A097789.P11437251757912850362

`∑[∑[∑[A145766(n+1)]]]/2`
-/

namespace A097789.P11437251757912850362
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145766 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A097789.P11437251757912850362

namespace A097789

/-- `∑[∑[∑[A145766(n+1)]]]/2` -/
def P11437251757912850362.Spec : Prop :=
  ∀ n, P11437251757912850362.a n = (A097789 n : ℚ)

end A097789

/-!
# A097790: a(n)=5a(n-1)+C(n+3,3),n>0, a(0)=1.

The programs for A097790, the canonical program `A097790.P8626132845727294602` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097790 has offset 0).

The definition of A097790 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)+C(n+3, 3)` (program `A097790.P8626132845727294602`, by `A097790.P8626132845727294602.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097790.P15279443307223034073

`ogf(1/(1-9x+26x^2-34x^3+21x^4-5x^5))`
-/

namespace A097790.P15279443307223034073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -9, 26, -34, 21, -5] n

end

end A097790.P15279443307223034073

namespace A097790

/-- `ogf(1/(1-9x+26x^2-34x^3+21x^4-5x^5))` -/
def P15279443307223034073.Spec : Prop :=
  ∀ n, P15279443307223034073.a n = A097790 n

/-- Found by the tactic `generating_function`. -/
theorem P15279443307223034073.correct : P15279443307223034073.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097790, Nat.add_sub_cancel, A097790.P15279443307223034073.a, A097790.P8626132845727294602.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A097790

/-! ## A097790.P8626132845727294602

`5*a(n-1)+C(n+3, 3)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097790

/-- `5*a(n-1)+C(n+3, 3)` -/
def P8626132845727294602.Spec : Prop :=
  ∀ n, (P8626132845727294602.a n : ℤ) = A097790 n

theorem P8626132845727294602.correct : P8626132845727294602.Spec := by
  intro n
  simp only [A097790]

end A097790

/-! ## A097790.P10564823071392391102

`∑{#}[n, C(n+4, #+4)*4^#]`
-/

namespace A097790.P10564823071392391102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 4) (k + 4) * 4 ^ k

end

end A097790.P10564823071392391102

namespace A097790

/-- `∑{#}[n, C(n+4, #+4)*4^#]` -/
def P10564823071392391102.Spec : Prop :=
  ∀ n, (P10564823071392391102.a n : ℤ) = A097790 n

end A097790

/-! ## A097790.P7846951199942775188

`∑[∑[∑[∑[5^n]]]]`
-/

namespace A097790.P7846951199942775188
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097790.P7846951199942775188

namespace A097790

/-- `∑[∑[∑[∑[5^n]]]]` -/
def P7846951199942775188.Spec : Prop :=
  ∀ n, (P7846951199942775188.a n : ℤ) = A097790 n

end A097790

/-! ## A097790.P17606542994928730759

`∑[∑[∑[∑[5*a(n-1)]]]]` with `a(0)=1`
-/

namespace A097790.P17606542994928730759
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f4 =>
  5 * f4 (n - 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097790.P17606542994928730759

namespace A097790

/-- `∑[∑[∑[∑[5*a(n-1)]]]]` -/
def P17606542994928730759.Spec : Prop :=
  ∀ n, (P17606542994928730759.a n : ℤ) = A097790 n

end A097790

/-! ## A097790.P10661429879963295749

`∑[2*A052244(n)]/2`
-/

namespace A097790.P10661429879963295749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052244 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A097790.P10661429879963295749

namespace A097790

/-- `∑[2*A052244(n)]/2` -/
def P10661429879963295749.Spec : Prop :=
  ∀ n, P10661429879963295749.a n = (A097790 n : ℚ)

end A097790

/-! ## A097790.P13359897563141841976

`∑[∑[∑[∑[a(n-1)²/a(n-2)]]]]` with `a(0)=1, a(1)=5`
-/

namespace A097790.P13359897563141841976
noncomputable section

def f4 : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n f4 =>
  f4 (n - 1) ^ 2 / f4 (n - 2)

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097790.P13359897563141841976

namespace A097790

/-- `∑[∑[∑[∑[a(n-1)²/a(n-2)]]]]` -/
def P13359897563141841976.Spec : Prop :=
  ∀ n, P13359897563141841976.a n = (A097790 n : ℚ)

end A097790

/-!
# A097791: a(n)=5a(n-1)+C(n+4,4),n>0, a(0)=1.

The programs for A097791, the canonical program `A097791.P2869256278946483897` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097791 has offset 0).

The definition of A097791 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)+C(n+4, 4)` (program `A097791.P2869256278946483897`, by `A097791.P2869256278946483897.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A097791.P2869256278946483897

`5*a(n-1)+C(n+4, 4)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097791

/-- `5*a(n-1)+C(n+4, 4)` -/
def P2869256278946483897.Spec : Prop :=
  ∀ n, (P2869256278946483897.a n : ℤ) = A097791 n

theorem P2869256278946483897.correct : P2869256278946483897.Spec := by
  intro n
  simp only [A097791]

end A097791

/-! ## A097791.P762347717685875427

`∑{#}[n, C(n+5, #+5)*4^#]`
-/

namespace A097791.P762347717685875427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 5) (k + 5) * 4 ^ k

end

end A097791.P762347717685875427

namespace A097791

/-- `∑{#}[n, C(n+5, #+5)*4^#]` -/
def P762347717685875427.Spec : Prop :=
  ∀ n, (P762347717685875427.a n : ℤ) = A097791 n

end A097791

/-! ## A097791.P10134265463113721190

`ogf(1/(1-10x+35x^2-60x^3+55x^4-26x^5+5x^6))`
-/

namespace A097791.P10134265463113721190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 35, -60, 55, -26, 5] n

end

end A097791.P10134265463113721190

namespace A097791

/-- `ogf(1/(1-10x+35x^2-60x^3+55x^4-26x^5+5x^6))` -/
def P10134265463113721190.Spec : Prop :=
  ∀ n, P10134265463113721190.a n = A097791 n

/-- Found by the tactic `generating_function`. -/
theorem P10134265463113721190.correct : P10134265463113721190.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A097791, Nat.add_sub_cancel, A097791.P10134265463113721190.a, A097791.P2869256278946483897.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A097791

/-! ## A097791.P8967746649108415754

`∑[∑[∑[∑[∑[5^n]]]]]`
-/

namespace A097791.P8967746649108415754
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097791.P8967746649108415754

namespace A097791

/-- `∑[∑[∑[∑[∑[5^n]]]]]` -/
def P8967746649108415754.Spec : Prop :=
  ∀ n, (P8967746649108415754.a n : ℤ) = A097791 n

end A097791

/-! ## A097791.P11294993288775865492

`∑[∑[∑[∑[∑[5*a(n-1)]]]]]` with `a(0)=1`
-/

namespace A097791.P11294993288775865492
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f5 =>
  5 * f5 (n - 1)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A097791.P11294993288775865492

namespace A097791

/-- `∑[∑[∑[∑[∑[5*a(n-1)]]]]]` -/
def P11294993288775865492.Spec : Prop :=
  ∀ n, (P11294993288775865492.a n : ℤ) = A097791 n

end A097791

/-! ## A097791.P17632076213829666317

`A097790(n)+a(n-1)` with `a(0)=1`
-/

namespace A097791.P17632076213829666317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097790 n + a (n - 1)

end

end A097791.P17632076213829666317

namespace A097791

/-- `A097790(n)+a(n-1)` -/
def P17632076213829666317.Spec : Prop :=
  ∀ n, P17632076213829666317.a n = A097791 n

end A097791

/-! ## A097791.P2518230965838487989

`∑[2*A097790(n)]/2`
-/

namespace A097791.P2518230965838487989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A097790 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A097791.P2518230965838487989

namespace A097791

/-- `∑[2*A097790(n)]/2` -/
def P2518230965838487989.Spec : Prop :=
  ∀ n, P2518230965838487989.a n = (A097791 n : ℚ)

end A097791

/-!
# A097792: Numbers of the form 4k^4 or (kp)^p for prime p > 2 and k = 1, 2, 3, ....

The programs for A097792, there is no canonical definition to state claims against.
-/

/-! ## A097792.P1683050356573449738

`filter[A097764(2*n+1), A377988(#)]`
-/

namespace A097792.P1683050356573449738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097764 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A377988 (f1 j).toNat = 1) n)

end

end A097792.P1683050356573449738

/-!
# A097793: McKay-Thompson series of class 56B for the Monster group.

The programs for A097793, there is no canonical definition to state claims against.
-/

/-! ## A097793.P4383445520256746808

`A112197(2*n)`
-/

namespace A097793.P4383445520256746808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112197 (2 * n)

end

end A097793.P4383445520256746808

/-! ## A097793.P13400024459937352367

`A112198(2*n)`
-/

namespace A097793.P13400024459937352367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112198 (2 * n)

end

end A097793.P13400024459937352367

/-! ## A097793.P1415654393641340833

`A290307(A000217(n+7)-7)`
-/

namespace A097793.P1415654393641340833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290307 (A000217 (n + 7) - 7).toNat

end

end A097793.P1415654393641340833

/-! ## A097793.P11378621010765794198

`A048766(A087503(n))`
-/

namespace A097793.P11378621010765794198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A087503 n).toNat

end

end A097793.P11378621010765794198

/-! ## A097793.P4664187045892393911

`A127321(A164165(n))`
-/

namespace A097793.P4664187045892393911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127321 (A164165 n).toNat

end

end A097793.P4664187045892393911

/-!
# A097794: Least k such that the absolute value of k^n-n is prime or zero if no such k exists.

The programs for A097794, there is no canonical definition to state claims against.
-/

/-! ## A097794.P15022796725071598806

`A239474(n+1)^(A000040(A240235(n+1))%2)`
-/

namespace A097794.P15022796725071598806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239474 (n + 1) : ℚ) ^ (Int.tmod (A000040 (A240235 (n + 1)).toNat) 2 : ℤ)

end

end A097794.P15022796725071598806

/-!
# A097795: Number of partitions of 2*n into perfect numbers.

The programs for A097795, the canonical program `A097795.P9943624970562147583` is in `Seq.B000.C017`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097795 has offset 1).

The definition of A097795 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097795.P9943624970562147583

`a(n-3)+val(n+1, 14)` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C017`.
-/

namespace A097795

/-- `a(n-3)+val(n+1, 14)` -/
def P9943624970562147583.Spec : Prop :=
  ∀ n, (P9943624970562147583.a n : ℤ) = A097795 (n + 1)

theorem P9943624970562147583.correct : P9943624970562147583.Spec := by
  intro n
  simp only [A097795, Nat.add_sub_cancel]

end A097795

/-! ## A097795.P9518593420637963430

`A097796(2*(1+n))`
-/

namespace A097795.P9518593420637963430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097796 (2 * (1 + n))

end

end A097795.P9518593420637963430

namespace A097795

/-- `A097796(2*(1+n))` -/
def P9518593420637963430.Spec : Prop :=
  ∀ n, P9518593420637963430.a n = A097795 (n + 1)

end A097795

/-! ## A097795.P18243318980842629625

`A004526(A057359(n+1))-A002264(n)`
-/

namespace A097795.P18243318980842629625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A057359 (n + 1)).toNat - A002264 n

end

end A097795.P18243318980842629625

namespace A097795

/-- `A004526(A057359(n+1))-A002264(n)` -/
def P18243318980842629625.Spec : Prop :=
  ∀ n, P18243318980842629625.a n = A097795 (n + 1)

end A097795

/-! ## A097795.P12372977720075566819

`A108158(n+1)%A130793(n)`
-/

namespace A097795.P12372977720075566819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108158 (n + 1)) (A130793 n)

end

end A097795.P12372977720075566819

namespace A097795

/-- `A108158(n+1)%A130793(n)` -/
def P12372977720075566819.Spec : Prop :=
  ∀ n, P12372977720075566819.a n = A097795 (n + 1)

end A097795

/-! ## A097795.P7858533160397775575

`A145362(A104188(n+1))`
-/

namespace A097795.P7858533160397775575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145362 (A104188 (n + 1)).toNat

end

end A097795.P7858533160397775575

namespace A097795

/-- `A145362(A104188(n+1))` -/
def P7858533160397775575.Spec : Prop :=
  ∀ n, P7858533160397775575.a n = A097795 (n + 1)

end A097795

/-!
# A097796: Number of partitions of n into perfect numbers.

The programs for A097796, the canonical program `A097796.P11790072631369088763` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A097796 has offset 1).

The definition of A097796 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 211 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A097796.P11790072631369088763

`A097795(gcd(xor(1, n²), ∑[n]))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A097796

/-- `A097795(gcd(xor(1, n²), ∑[n]))` -/
def P11790072631369088763.Spec : Prop :=
  ∀ n, P11790072631369088763.a n = A097796 (n + 1)

theorem P11790072631369088763.correct : P11790072631369088763.Spec := by
  intro n
  simp only [A097796, Nat.add_sub_cancel]

end A097796

/-! ## A097796.P493418784231321311

`xor(a(n-1), A097795(ceil(n/2)))` with `a(0)=0`
-/

namespace A097796.P493418784231321311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  Int.xor (a (n - 1)) (A097795 ⌈(n : ℚ) / 2⌉.toNat)

end

end A097796.P493418784231321311

namespace A097796

/-- `xor(a(n-1), A097795(ceil(n/2)))` -/
def P493418784231321311.Spec : Prop :=
  ∀ n, P493418784231321311.a n = A097796 (n + 1)

end A097796

/-! ## A097796.P3598856719686992990

`∑{d}[n+1, A084928(#)*A097795((n+1)/#)]`
-/

namespace A097796.P3598856719686992990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A084928 d * A097795 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A097796.P3598856719686992990

namespace A097796

/-- `∑{d}[n+1, A084928(#)*A097795((n+1)/#)]` -/
def P3598856719686992990.Spec : Prop :=
  ∀ n, P3598856719686992990.a n = A097796 (n + 1)

end A097796

/-! ## A097796.P6390796411494353540

`∑{d}[n+1, A063524(#-1)*A097795((n+1)/#)]`
-/

namespace A097796.P6390796411494353540
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063524 (d - 1) * A097795 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A097796.P6390796411494353540

namespace A097796

/-- `∑{d}[n+1, A063524(#-1)*A097795((n+1)/#)]` -/
def P6390796411494353540.Spec : Prop :=
  ∀ n, P6390796411494353540.a n = A097796 (n + 1)

end A097796

/-! ## A097796.P15709757014552796433

`and(A053146(n+1), A323170(n+1))`
-/

namespace A097796.P15709757014552796433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A053146 (n + 1)) (A323170 (n + 1))

end

end A097796.P15709757014552796433

namespace A097796

/-- `and(A053146(n+1), A323170(n+1))` -/
def P15709757014552796433.Spec : Prop :=
  ∀ n, P15709757014552796433.a n = A097796 (n + 1)

end A097796

/-!
# A097797: Number of partitions of n into deficient numbers.

The programs for A097797, there is no canonical definition to state claims against.
-/

/-! ## A097797.P4655589548717809333

`record[A219601(A163352(n))]`
-/

namespace A097797.P4655589548717809333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219601 (A163352 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097797.P4655589548717809333

/-! ## A097797.P4267374554768137607

`record[A219601(A273005(n))]`
-/

namespace A097797.P4267374554768137607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219601 (A273005 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097797.P4267374554768137607

/-! ## A097797.P8190570558689658391

`record[A219601(A328003(n))]`
-/

namespace A097797.P8190570558689658391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219601 (A328003 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097797.P8190570558689658391

/-! ## A097797.P11123397227941647314

`A130148(A236914(n+1))`
-/

namespace A097797.P11123397227941647314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130148 (A236914 (n + 1)).toNat

end

end A097797.P11123397227941647314

/-!
# A097798: Number of partitions of n into abundant numbers.

The programs for A097798, there is no canonical definition to state claims against.
-/

/-! ## A097798.P4061343540319229262

`A000999(A050932(n)+C(2, n+1))`
-/

namespace A097798.P4061343540319229262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000999 (A050932 n + (Nat.choose 2 (n + 1) : ℤ)).toNat

end

end A097798.P4061343540319229262

/-! ## A097798.P17943497016572694916

`A055640(A050932(n))-A057427(n)`
-/

namespace A097798.P17943497016572694916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055640 (A050932 n).toNat - A057427 n

end

end A097798.P17943497016572694916

/-! ## A097798.P4243834704460581465

`A000999(A050932(n))^A001221(n+1)`
-/

namespace A097798.P4243834704460581465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000999 (A050932 n).toNat : ℚ) ^ (A001221 (n + 1) : ℤ)

end

end A097798.P4243834704460581465

/-! ## A097798.P13252964773302094770

`A000999(A050932(n))+C(A000999(n), n)`
-/

namespace A097798.P13252964773302094770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000999 (A050932 n).toNat + (Nat.choose (A000999 n).toNat n : ℤ)

end

end A097798.P13252964773302094770

/-! ## A097798.P11501771890648332889

`and(A282568(n), A359391(n))`
-/

namespace A097798.P11501771890648332889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A282568 n) (A359391 n)

end

end A097798.P11501771890648332889

/-!
# A097799: Number of partitions of the n-th deficient number into deficient numbers.

The programs for A097799, there is no canonical definition to state claims against.
-/

/-! ## A097799.P10478340105956619885

`A097797(A005100(1+n))`
-/

namespace A097799.P10478340105956619885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097797 (A005100 (1 + n)).toNat

end

end A097799.P10478340105956619885

/-! ## A097799.P1704530676969895150

`record[A097797(n+1)*A294934(n+1)]`
-/

namespace A097799.P1704530676969895150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097797 (n + 1) * A294934 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097799.P1704530676969895150

/-! ## A097799.P98416373843594429

`record[A097797(n+1)/A108775(n+1)]`
-/

namespace A097799.P98416373843594429
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A097797 (n + 1) : ℚ) / (A108775 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097799.P98416373843594429

/-! ## A097799.P8630131080711421734

`record[and(A082551(n+1), A097797(n+1))]`
-/

namespace A097799.P8630131080711421734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A082551 (n + 1)) (A097797 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A097799.P8630131080711421734

/-! ## A097799.P469949975904922153

`∩[A035975(n+1), A095274(n)]`
-/

namespace A097799.P469949975904922153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095274 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A097799.P469949975904922153

