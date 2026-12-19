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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C047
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
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
# A153400: Numbers k such that 18*k+1 is not prime.

The programs for A153400, the canonical program `A153400.P3865027653638314094` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153400 has offset 1).

The definition of A153400 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153400.P3865027653638314094

`comp[A111094(1+n)]`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A153400

/-- `comp[A111094(1+n)]` -/
def P3865027653638314094.Spec : Prop :=
  ∀ n, (P3865027653638314094.a n : ℤ) = A153400 (n + 1)

theorem P3865027653638314094.correct : P3865027653638314094.Spec := by
  intro n
  simp only [A153400, Nat.add_sub_cancel]

end A153400

/-! ## A153400.P7770039020291149102

`floor(A247681(1+n)/18)`
-/

namespace A153400.P7770039020291149102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A247681 (1 + n) : ℚ) / 18⌋

end

end A153400.P7770039020291149102

namespace A153400

/-- `floor(A247681(1+n)/18)` -/
def P7770039020291149102.Spec : Prop :=
  ∀ n, P7770039020291149102.a n = A153400 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7770039020291149102.correct : P7770039020291149102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153400] [A153400.P7770039020291149102.a, A153400.P3865027653638314094.f1, A153400.P3865027653638314094.a] [A111094, A111094.P3574472597700097243.a, A247681, A247681.P8027396333428645478.a, A061237, A061237.P5052601919176040914.f1, A061237.P5052601919176040914.a, A161705, A161705.P9285490780148837046.a]

end A153400

/-! ## A153400.P2924789788276069273

`eq[0, A101264(9*n)]`
-/

namespace A153400.P2924789788276069273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101264 (9 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153400.P2924789788276069273

namespace A153400

/-- `eq[0, A101264(9*n)]` -/
def P2924789788276069273.Spec : Prop :=
  ∀ n, (P2924789788276069273.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P11774020479272470095

`eq[0, A010051(18*n+1)]`
-/

namespace A153400.P11774020479272470095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (18 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153400.P11774020479272470095

namespace A153400

/-- `eq[0, A010051(18*n+1)]` -/
def P11774020479272470095.Spec : Prop :=
  ∀ n, (P11774020479272470095.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P4106786032161421030

`lt[1, A064680(A000005(18*n+1))]`
-/

namespace A153400.P4106786032161421030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064680 (A000005 (18 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153400.P4106786032161421030

namespace A153400

/-- `lt[1, A064680(A000005(18*n+1))]` -/
def P4106786032161421030.Spec : Prop :=
  ∀ n, (P4106786032161421030.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P14789614128937956056

`eq[1, A005171(3*6*n+1)]`
-/

namespace A153400.P14789614128937956056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (3 * (6 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153400.P14789614128937956056

namespace A153400

/-- `eq[1, A005171(3*6*n+1)]` -/
def P14789614128937956056.Spec : Prop :=
  ∀ n, (P14789614128937956056.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P8406711278949087587

`lt[A020639(A016921(3*n)), 4*(n+1)]`
-/

namespace A153400.P8406711278949087587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A016921 (3 * n)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A153400.P8406711278949087587

namespace A153400

/-- `lt[A020639(A016921(3*n)), 4*(n+1)]` -/
def P8406711278949087587.Spec : Prop :=
  ∀ n, (P8406711278949087587.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P14364040237893506060

`lt[3, A354187(9*A004277(n)+1)]`
-/

namespace A153400.P14364040237893506060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354187 (9 * A004277 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153400.P14364040237893506060

namespace A153400

/-- `lt[3, A354187(9*A004277(n)+1)]` -/
def P14364040237893506060.Spec : Prop :=
  ∀ n, (P14364040237893506060.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P7651604670235522143

`lt[A055668(18*n+1), 2]`
-/

namespace A153400.P7651604670235522143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055668 (18 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A153400.P7651604670235522143

namespace A153400

/-- `lt[A055668(18*n+1), 2]` -/
def P7651604670235522143.Spec : Prop :=
  ∀ n, (P7651604670235522143.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P6058153749689853452

`eq[0, A285701(3*6*n+1)]`
-/

namespace A153400.P6058153749689853452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285701 (3 * (6 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153400.P6058153749689853452

namespace A153400

/-- `eq[0, A285701(3*6*n+1)]` -/
def P6058153749689853452.Spec : Prop :=
  ∀ n, (P6058153749689853452.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P11320100720938305978

`lt[18*n, A026234(18*n+1)]`
-/

namespace A153400.P11320100720938305978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026234 (18 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153400.P11320100720938305978

namespace A153400

/-- `lt[18*n, A026234(18*n+1)]` -/
def P11320100720938305978.Spec : Prop :=
  ∀ n, (P11320100720938305978.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P5260039793193515522

`lt[A014963(3*6*n+1), n+2]`
-/

namespace A153400.P5260039793193515522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (3 * (6 * n) + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A153400.P5260039793193515522

namespace A153400

/-- `lt[A014963(3*6*n+1), n+2]` -/
def P5260039793193515522.Spec : Prop :=
  ∀ n, (P5260039793193515522.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P4025438233182410102

`A008618(A247681(n+1))`
-/

namespace A153400.P4025438233182410102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008618 (A247681 (n + 1)).toNat

end

end A153400.P4025438233182410102

namespace A153400

/-- `A008618(A247681(n+1))` -/
def P4025438233182410102.Spec : Prop :=
  ∀ n, P4025438233182410102.a n = A153400 (n + 1)

end A153400

/-! ## A153400.P17555258055503378184

`lt[A014963(A161705(n))-1, A016777(n)]`
-/

namespace A153400.P17555258055503378184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A161705 n).toNat - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A153400.P17555258055503378184

namespace A153400

/-- `lt[A014963(A161705(n))-1, A016777(n)]` -/
def P17555258055503378184.Spec : Prop :=
  ∀ n, (P17555258055503378184.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P15093541383767950566

`lt[A014963(A161705(n))-1, A016873(n)]`
-/

namespace A153400.P15093541383767950566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A161705 n).toNat - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016873 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A153400.P15093541383767950566

namespace A153400

/-- `lt[A014963(A161705(n))-1, A016873(n)]` -/
def P15093541383767950566.Spec : Prop :=
  ∀ n, (P15093541383767950566.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P6858226764828129447

`lt[1, A016945(n)-A014963(A161705(n))]`
-/

namespace A153400.P6858226764828129447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 n - A014963 (A161705 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153400.P6858226764828129447

namespace A153400

/-- `lt[1, A016945(n)-A014963(A161705(n))]` -/
def P6858226764828129447.Spec : Prop :=
  ∀ n, (P6858226764828129447.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P8754927144492058823

`lt[1, A016957(n)-A014963(A161705(n))]`
-/

namespace A153400.P8754927144492058823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016957 n - A014963 (A161705 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153400.P8754927144492058823

namespace A153400

/-- `lt[1, A016957(n)-A014963(A161705(n))]` -/
def P8754927144492058823.Spec : Prop :=
  ∀ n, (P8754927144492058823.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P14460861310402696231

`lt[1, A016969(n)-A014963(A161705(n))]`
-/

namespace A153400.P14460861310402696231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016969 n - A014963 (A161705 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153400.P14460861310402696231

namespace A153400

/-- `lt[1, A016969(n)-A014963(A161705(n))]` -/
def P14460861310402696231.Spec : Prop :=
  ∀ n, (P14460861310402696231.a n : ℤ) = A153400 (n + 1)

end A153400

/-! ## A153400.P1732921719799345785

`lt[A014963(A161705(n))-1, A151800(n)]`
-/

namespace A153400.P1732921719799345785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A161705 n).toNat - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A153400.P1732921719799345785

namespace A153400

/-- `lt[A014963(A161705(n))-1, A151800(n)]` -/
def P1732921719799345785.Spec : Prop :=
  ∀ n, (P1732921719799345785.a n : ℤ) = A153400 (n + 1)

end A153400

/-!
# A153401: a(n) is the least positive number such that in the representation of 2n+1, n>=4, as a sum of the form (2*A000695(k)+a(n))+2(2*A000695(l)+a(n)), both of numbers 2*A000695(k)+a(n) and 2*A000695(l)+a(n) are primes.

The programs for A153401, there is no canonical definition to state claims against.
-/

/-! ## A153401.P9468318615097048569

`A126637(p?[A020653(n+1)*A309425(n+1)])`
-/

namespace A153401.P9468318615097048569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020653 (n + 1) * A309425 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126637 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A153401.P9468318615097048569

/-! ## A153401.P7104606938008826265

`15%Δ[record[A105033(2*n+1)]]`
-/

namespace A153401.P7104606938008826265
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105033 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod 15 (f1 (n + 1) - f1 n)

end

end A153401.P7104606938008826265

/-! ## A153401.P14913404475813176303

`A020639(gcd(A077896(n), A160724(n)))`
-/

namespace A153401.P14913404475813176303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (Int.gcd (A077896 n) (A160724 n))

end

end A153401.P14913404475813176303

/-! ## A153401.P6383012253170741486

`A174414(gcd(A000225(n), A246850(n+1)))`
-/

namespace A153401.P6383012253170741486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174414 (Int.gcd (A000225 n) (A246850 (n + 1)))

end

end A153401.P6383012253170741486

/-!
# A153402: Smaller of 3 consecutive prime numbers such that p1*p2*p3+d1+d2-1=average of twin prime pairs, d1(delta)=p2-p1,d2(delta)=p3-p2.

The programs for A153402, there is no canonical definition to state claims against.
-/

/-! ## A153402.P14566093990152438932

`A151799(A153404(n+1))`
-/

namespace A153402.P14566093990152438932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A153404 (n + 1)).toNat

end

end A153402.P14566093990152438932

/-! ## A153402.P14782955700861160487

`A000040(A000720(A153404(n+1)-1))`
-/

namespace A153402.P14782955700861160487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A000720 (A153404 (n + 1) - 1).toNat).toNat

end

end A153402.P14782955700861160487

/-! ## A153402.P10178232876287490125

`A008578(∑{p}[A153404(n+1), A000720(#)])`
-/

namespace A153402.P10178232876287490125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153404 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000720 p).toNat

end

end A153402.P10178232876287490125

/-! ## A153402.P8035503724390500324

`A065769(A153404(n+1))`
-/

namespace A153402.P8035503724390500324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (A153404 (n + 1)).toNat

end

end A153402.P8035503724390500324

/-!
# A153403: Numbers k such that 10*k+3 is not prime.

The programs for A153403, the canonical program `A153403.P822463468029792832` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153403 has offset 1).

The definition of A153403 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153403.P822463468029792832

`comp[A102338(1+n)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A153403

/-- `comp[A102338(1+n)]` -/
def P822463468029792832.Spec : Prop :=
  ∀ n, (P822463468029792832.a n : ℤ) = A153403 (n + 1)

theorem P822463468029792832.correct : P822463468029792832.Spec := by
  intro n
  simp only [A153403, Nat.add_sub_cancel]

end A153403

/-! ## A153403.P4205014427175022758

`floor(A053179(n+1)/10)`
-/

namespace A153403.P4205014427175022758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A053179 (n + 1) : ℚ) / 10⌋

end

end A153403.P4205014427175022758

namespace A153403

/-- `floor(A053179(n+1)/10)` -/
def P4205014427175022758.Spec : Prop :=
  ∀ n, P4205014427175022758.a n = A153403 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4205014427175022758.correct : P4205014427175022758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153403] [A153403.P4205014427175022758.a, A153403.P822463468029792832.f1, A153403.P822463468029792832.a] [A053179, A053179.P11829121929846558222.a, A102338, A102338.P16079120537261959385.a, A017305, A017305.P18400868229800390008.a, A024913, A024913.P12256429867539270568.a, A024896, A024896.P16795519031503293182.f1, A024896.P16795519031503293182.a]

end A153403

/-! ## A153403.P8892518231933308555

`comp[A126332(1+n)]+1`
-/

namespace A153403.P8892518231933308555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126332 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A153403.P8892518231933308555

namespace A153403

/-- `comp[A126332(1+n)]+1` -/
def P8892518231933308555.Spec : Prop :=
  ∀ n, (P8892518231933308555.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P17996274304442415962

`comp[A024913(1+n)-1]`
-/

namespace A153403.P17996274304442415962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024913 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A153403.P17996274304442415962

namespace A153403

/-- `comp[A024913(1+n)-1]` -/
def P17996274304442415962.Spec : Prop :=
  ∀ n, (P17996274304442415962.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P1171528617610249650

`lt[3, A096915(n+1)]+1`
-/

namespace A153403.P1171528617610249650
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096915 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A153403.P1171528617610249650

namespace A153403

/-- `lt[3, A096915(n+1)]+1` -/
def P1171528617610249650.Spec : Prop :=
  ∀ n, (P1171528617610249650.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P10681752071950111562

`lt[1, A001222(10*n+3)]`
-/

namespace A153403.P10681752071950111562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (10 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153403.P10681752071950111562

namespace A153403

/-- `lt[1, A001222(10*n+3)]` -/
def P10681752071950111562.Spec : Prop :=
  ∀ n, (P10681752071950111562.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P6504140526737512536

`lt[2, A000005(10*n+3)]`
-/

namespace A153403.P6504140526737512536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (10 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153403.P6504140526737512536

namespace A153403

/-- `lt[2, A000005(10*n+3)]` -/
def P6504140526737512536.Spec : Prop :=
  ∀ n, (P6504140526737512536.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P13545639128267067049

`lt[A020639(10*n+3), n+1]`
-/

namespace A153403.P13545639128267067049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (10 * n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A153403.P13545639128267067049

namespace A153403

/-- `lt[A020639(10*n+3), n+1]` -/
def P13545639128267067049.Spec : Prop :=
  ∀ n, (P13545639128267067049.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P18253147915383177129

`lt[A006530(10*n+3), 10*n+3]`
-/

namespace A153403.P18253147915383177129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (10 * n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A153403.P18253147915383177129

namespace A153403

/-- `lt[A006530(10*n+3), 10*n+3]` -/
def P18253147915383177129.Spec : Prop :=
  ∀ n, (P18253147915383177129.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P8071166104830794418

`lt[1, A067760(5*n)]`
-/

namespace A153403.P8071166104830794418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067760 (5 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153403.P8071166104830794418

namespace A153403

/-- `lt[1, A067760(5*n)]` -/
def P8071166104830794418.Spec : Prop :=
  ∀ n, (P8071166104830794418.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P14014543512227990118

`eq[1, A292438(A017281(n)+2)]`
-/

namespace A153403.P14014543512227990118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 (A017281 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153403.P14014543512227990118

namespace A153403

/-- `eq[1, A292438(A017281(n)+2)]` -/
def P14014543512227990118.Spec : Prop :=
  ∀ n, (P14014543512227990118.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P2143505818808198618

`eq[1, A292438(A019428(2*n+1))]`
-/

namespace A153403.P2143505818808198618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292438 (A019428 (2 * n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153403.P2143505818808198618

namespace A153403

/-- `eq[1, A292438(A019428(2*n+1))]` -/
def P2143505818808198618.Spec : Prop :=
  ∀ n, (P2143505818808198618.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P2831917966774696160

`lt[0, A005171(A016885(2*n))]`
-/

namespace A153403.P2831917966774696160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (A016885 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153403.P2831917966774696160

namespace A153403

/-- `lt[0, A005171(A016885(2*n))]` -/
def P2831917966774696160.Spec : Prop :=
  ∀ n, (P2831917966774696160.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P13526858903623952565

`lt[3, A020483(5*n)]`
-/

namespace A153403.P13526858903623952565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020483 (5 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153403.P13526858903623952565

namespace A153403

/-- `lt[3, A020483(5*n)]` -/
def P13526858903623952565.Spec : Prop :=
  ∀ n, (P13526858903623952565.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P1659741204429460325

`eq[0, A061358(10*n+5)]`
-/

namespace A153403.P1659741204429460325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (10 * n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153403.P1659741204429460325

namespace A153403

/-- `eq[0, A061358(10*n+5)]` -/
def P1659741204429460325.Spec : Prop :=
  ∀ n, (P1659741204429460325.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P7374333645580390943

`lt[A014963(10*n+3), n]`
-/

namespace A153403.P7374333645580390943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (10 * n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A153403.P7374333645580390943

namespace A153403

/-- `lt[A014963(10*n+3), n]` -/
def P7374333645580390943.Spec : Prop :=
  ∀ n, (P7374333645580390943.a n : ℤ) = A153403 (n + 1)

end A153403

/-! ## A153403.P13794940077360688802

`A008616(A053179(n+1))`
-/

namespace A153403.P13794940077360688802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (A053179 (n + 1)).toNat

end

end A153403.P13794940077360688802

namespace A153403

/-- `A008616(A053179(n+1))` -/
def P13794940077360688802.Spec : Prop :=
  ∀ n, P13794940077360688802.a n = A153403 (n + 1)

end A153403

/-! ## A153403.P300081097457020323

`eq[A055671(A016885(2*n)), A055671(2*n)]`
-/

namespace A153403.P300081097457020323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (A016885 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A153403.P300081097457020323

namespace A153403

/-- `eq[A055671(A016885(2*n)), A055671(2*n)]` -/
def P300081097457020323.Spec : Prop :=
  ∀ n, (P300081097457020323.a n : ℤ) = A153403 (n + 1)

end A153403

/-!
# A153404: Middle of 3 consecutive prime numbers such that p1*p2*p3 + d1 + d2 - 1 = average of twin prime pairs, d1 (delta) = p2 - p1, d2 (delta) = p3 - p2.

The programs for A153404, there is no canonical definition to state claims against.
-/

/-! ## A153404.P17670940930219632023

`A151800(A153402(n+1))`
-/

namespace A153404.P17670940930219632023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A153402 (n + 1)).toNat

end

end A153404.P17670940930219632023

/-! ## A153404.P16159645273731646099

`A151799(A153405(n+1))`
-/

namespace A153404.P16159645273731646099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A153405 (n + 1)).toNat

end

end A153404.P16159645273731646099

/-! ## A153404.P13703360585948173408

`∑{d}[A153402(n+1), A340071(#)]`
-/

namespace A153404.P13703360585948173408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A340071 d

end

end A153404.P13703360585948173408

/-! ## A153404.P4966716716322643772

`∑{d}[A153402(n+1), A344587(#)]`
-/

namespace A153404.P4966716716322643772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153402 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A344587 d

end

end A153404.P4966716716322643772

/-! ## A153404.P3060494420232854424

`A340071(A153402(n+1))+A007318(∑[n])`
-/

namespace A153404.P3060494420232854424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340071 (A153402 (n + 1)).toNat + A007318 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A153404.P3060494420232854424

/-!
# A153405: Larger of 3 consecutive prime numbers such that p1*p2*p3 + d1 + d2 - 1 = average of twin prime pairs, d1 (delta) = p2 - p1, d2 (delta) = p3 - p2.

The programs for A153405, there is no canonical definition to state claims against.
-/

/-! ## A153405.P4932572764283548823

`A151800(A153404(n+1))`
-/

namespace A153405.P4932572764283548823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A153404 (n + 1)).toNat

end

end A153405.P4932572764283548823

/-! ## A153405.P4110166023357280078

`A000040(∑{p}[A153404(n+1), A000720(#)]+1)`
-/

namespace A153405.P4110166023357280078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153404 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000720 p + 1).toNat

end

end A153405.P4110166023357280078

/-! ## A153405.P8427639091839402045

`∑{d}[A153404(n+1), A340071(#)]`
-/

namespace A153405.P8427639091839402045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153404 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A340071 d

end

end A153405.P8427639091839402045

/-! ## A153405.P6379003982827647985

`∑{d}[A153404(n+1), A344587(#)]`
-/

namespace A153405.P6379003982827647985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153404 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A344587 d

end

end A153405.P6379003982827647985

/-!
# A153406: Smallest of 3 consecutive prime numbers such that p1*p2*p3+d1+d2+1=average of twin prime pairs, d1(delta)=p2-p1,d2(delta)=p3-p2.

The programs for A153406, there is no canonical definition to state claims against.
-/

/-! ## A153406.P2780982143954775484

`A151799(A153407(n+1))`
-/

namespace A153406.P2780982143954775484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A153407 (n + 1)).toNat

end

end A153406.P2780982143954775484

/-!
# A153407: Middle of 3 consecutive prime numbers such that p1*p2*p3+d1+d2+1=average of twin prime pairs, d1(delta)=p2-p1,d2(delta)=p3-p2.

The programs for A153407, there is no canonical definition to state claims against.
-/

/-! ## A153407.P4390287360348874873

`A151800(A153406(n+1))`
-/

namespace A153407.P4390287360348874873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A153406 (n + 1)).toNat

end

end A153407.P4390287360348874873

/-! ## A153407.P4300394813637974392

`A151799(A153408(n+1))`
-/

namespace A153407.P4300394813637974392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A153408 (n + 1)).toNat

end

end A153407.P4300394813637974392

/-! ## A153407.P12826660518652820942

`A065091(∑{d}[A153406(n+1), A000720(#)])`
-/

namespace A153407.P12826660518652820942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d).toNat

end

end A153407.P12826660518652820942

/-! ## A153407.P15258189921949087469

`A000040(∑{d}[A153406(n+1), A000720(#)]+1)`
-/

namespace A153407.P15258189921949087469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d + 1).toNat

end

end A153407.P15258189921949087469

/-! ## A153407.P10126164658315446894

`∑{d}[A153406(n+1), A340071(#)]`
-/

namespace A153407.P10126164658315446894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A340071 d

end

end A153407.P10126164658315446894

/-!
# A153408: Largest of 3 consecutive prime numbers such that p1*p2*p3 + d1 + d2 + 1 = average of twin prime pairs, d1 (delta) = p2 - p1, d2 (delta) = p3 - p2.

The programs for A153408, there is no canonical definition to state claims against.
-/

/-! ## A153408.P5543714093447142839

`A151800(A153407(n+1))`
-/

namespace A153408.P5543714093447142839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A153407 (n + 1)).toNat

end

end A153408.P5543714093447142839

/-! ## A153408.P16966979182892457009

`A000040(∑{d}[A153406(n+1), A000720(#)]+2)`
-/

namespace A153408.P16966979182892457009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (∑ d ∈ Nat.divisors (f1 n).natAbs, A000720 d + 2).toNat

end

end A153408.P16966979182892457009

/-! ## A153408.P14806054160433704783

`∑{d}[A153407(n+1), A340071(#)]`
-/

namespace A153408.P14806054160433704783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153407 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A340071 d

end

end A153408.P14806054160433704783

/-! ## A153408.P3137074024392766392

`∑{d}[A153407(n+1), A344587(#)]`
-/

namespace A153408.P3137074024392766392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153407 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A344587 d

end

end A153408.P3137074024392766392

/-!
# A153409: Smallest of 3 consecutive prime numbers such that p1*p2*p3*d1*d2=average of twin prime pairs; p1,p2,p3 consecutive prime numbers; d1(delta)=p2-p1, d2(delta)=p3-p2.

The programs for A153409, there is no canonical definition to state claims against.
-/

/-! ## A153409.P5556222721694606220

`A151799(A153410(n+1))`
-/

namespace A153409.P5556222721694606220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A153410 (n + 1)).toNat

end

end A153409.P5556222721694606220

/-! ## A153409.P9412619640657494615

`A079068(A153410(n+1))`
-/

namespace A153409.P9412619640657494615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (A153410 (n + 1)).toNat

end

end A153409.P9412619640657494615

/-! ## A153409.P3099385686421521107

`A065769(A153410(n+1))`
-/

namespace A153409.P3099385686421521107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (A153410 (n + 1)).toNat

end

end A153409.P3099385686421521107

/-! ## A153409.P6051978689404965316

`A033302(A153411(n+1))`
-/

namespace A153409.P6051978689404965316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033302 (A153411 (n + 1)).toNat

end

end A153409.P6051978689404965316

/-! ## A153409.P11476592127854413207

`A064989(A153410(n+1))`
-/

namespace A153409.P11476592127854413207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A153410 (n + 1)).toNat

end

end A153409.P11476592127854413207

/-!
# A153410: Middle of 3 consecutive prime numbers, p1, p2, p3, such that p1*p2*p3*d1*d2 = average of twin prime pairs; d1 (delta) = p2 - p1, d2 (delta) = p3 - p2.

The programs for A153410, there is no canonical definition to state claims against.
-/

/-! ## A153410.P13901326756533014171

`A151800(A153409(n+1))`
-/

namespace A153410.P13901326756533014171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A153409 (n + 1)).toNat

end

end A153410.P13901326756533014171

/-! ## A153410.P11323177475216998395

`A151799(A153411(n+1))`
-/

namespace A153410.P11323177475216998395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A153411 (n + 1)).toNat

end

end A153410.P11323177475216998395

/-! ## A153410.P10877452419273175703

`∑{d}[A153409(n+1), A340071(#)]`
-/

namespace A153410.P10877452419273175703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153409 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A340071 d

end

end A153410.P10877452419273175703

/-! ## A153410.P4795870550430702686

`∑{d}[A153409(n+1), A344587(#)]`
-/

namespace A153410.P4795870550430702686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153409 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A344587 d

end

end A153410.P4795870550430702686

/-! ## A153410.P3471444989215177930

`A079068(A153411(n+1))`
-/

namespace A153410.P3471444989215177930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079068 (A153411 (n + 1)).toNat

end

end A153410.P3471444989215177930

/-!
# A153411: Larger of 3 consecutive prime numbers such that p1*p2*p3*d1*d2=average of twin prime pairs; p1,p2,p3 consecutive prime numbers; d1(delta)=p2-p1, d2(delta)=p3-p2.

The programs for A153411, there is no canonical definition to state claims against.
-/

/-! ## A153411.P3549318872336930710

`A151800(A153410(n+1))`
-/

namespace A153411.P3549318872336930710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A153410 (n + 1)).toNat

end

end A153411.P3549318872336930710

/-! ## A153411.P18335732875014412445

`∑{d}[A153410(n+1), A340071(#)]`
-/

namespace A153411.P18335732875014412445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A340071 d

end

end A153411.P18335732875014412445

/-! ## A153411.P2778849257585342094

`∑{d}[A153410(n+1), A344587(#)]`
-/

namespace A153411.P2778849257585342094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153410 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A344587 d

end

end A153411.P2778849257585342094

/-! ## A153411.P7360274839347471251

`A067792(A153410(n+1))`
-/

namespace A153411.P7360274839347471251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067792 (A153410 (n + 1)).toNat

end

end A153411.P7360274839347471251

/-! ## A153411.P1769140142062893528

`A003961(A153410(n+1))`
-/

namespace A153411.P1769140142062893528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003961 (A153410 (n + 1)).toNat

end

end A153411.P1769140142062893528

/-!
# A153413: Smaller of twin prime pairs such that p1*p2+average_of_twin_prime_pair=prime.

The programs for A153413, there is no canonical definition to state claims against.
-/

/-! ## A153413.P8832032733470687123

`A154667(1+n)-1`
-/

namespace A153413.P8832032733470687123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154667 (1 + n) - 1

end

end A153413.P8832032733470687123

/-! ## A153413.P14511021042335106660

`A153414(1+n)-2`
-/

namespace A153413.P14511021042335106660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153414 (1 + n) - 2

end

end A153413.P14511021042335106660

/-! ## A153413.P15707466292520581435

`p?[A136241(n+1)-1]`
-/

namespace A153413.P15707466292520581435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136241 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153413.P15707466292520581435

/-! ## A153413.P11419896909971357577

`p?[A091567(n+1)-2]`
-/

namespace A153413.P11419896909971357577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091567 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153413.P11419896909971357577

/-! ## A153413.P38266308699144380

`p?[p?[A002328(n+1)]-2]`
-/

namespace A153413.P38266308699144380
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153413.P38266308699144380

/-!
# A153414: Larger of twin prime pairs such that p1*p2+average_of_twin_prime_pair=prime.

The programs for A153414, there is no canonical definition to state claims against.
-/

/-! ## A153414.P16214567983382595723

`A154667(1+n)+1`
-/

namespace A153414.P16214567983382595723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154667 (1 + n) + 1

end

end A153414.P16214567983382595723

/-! ## A153414.P7267695679216801869

`∩[A001359(n+1), A180931(n+1)]+2`
-/

namespace A153414.P7267695679216801869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P7267695679216801869

/-! ## A153414.P9468689849038731277

`∩[A054799(n+1), A180931(n+1)]+2`
-/

namespace A153414.P9468689849038731277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P9468689849038731277

/-! ## A153414.P13506468568869714877

`∩[A063693(n+1), A180931(n+1)]+2`
-/

namespace A153414.P13506468568869714877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063693 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P13506468568869714877

/-! ## A153414.P12641145445605611793

`∩[A063700(n+1), A180931(n+1)]+2`
-/

namespace A153414.P12641145445605611793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P12641145445605611793

/-! ## A153414.P5094442728743025368

`∩[A073534(n+1), A180931(n+1)]+2`
-/

namespace A153414.P5094442728743025368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P5094442728743025368

/-! ## A153414.P10791203403209360471

`∩[A124588(n+1), A180931(n+1)]+2`
-/

namespace A153414.P10791203403209360471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P10791203403209360471

/-! ## A153414.P5969408047335841539

`∩[A180931(n+1), A181747(n+1)]+2`
-/

namespace A153414.P5969408047335841539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P5969408047335841539

/-! ## A153414.P16627441329721349502

`∩[A180931(n+1), A238528(n+1)]+2`
-/

namespace A153414.P16627441329721349502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P16627441329721349502

/-! ## A153414.P5406742108299051952

`∩[A180931(n+1), A280255(n+1)]+2`
-/

namespace A153414.P5406742108299051952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280255 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P5406742108299051952

/-! ## A153414.P1887608382293945679

`∩[A180931(n+1), A378983(n+1)]+2`
-/

namespace A153414.P1887608382293945679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378983 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P1887608382293945679

/-! ## A153414.P8819481831522894337

`∩[A180931(n+1), A280590(n+1)]+2`
-/

namespace A153414.P8819481831522894337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P8819481831522894337

/-! ## A153414.P3189625953023506526

`p?[A153590(n+1)+2]`
-/

namespace A153414.P3189625953023506526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153590 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153414.P3189625953023506526

/-! ## A153414.P2232677978130448347

`p?[A180931(n+1)+2]`
-/

namespace A153414.P2232677978130448347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180931 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153414.P2232677978130448347

/-! ## A153414.P4081680561532341775

`p?[ceil(sqrt(A180932(n+1)))]`
-/

namespace A153414.P4081680561532341775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A180932 (n + 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153414.P4081680561532341775

/-! ## A153414.P11268466281010628265

`∩[A001359(n+1), A153590(n+1)]+2`
-/

namespace A153414.P11268466281010628265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153590 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 2

end

end A153414.P11268466281010628265

/-! ## A153414.P8019159283985839439

`p?[p?[A002328(n+1)]-2]+2`
-/

namespace A153414.P8019159283985839439
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2

end

end A153414.P8019159283985839439

/-! ## A153414.P1066404447848441185

`∩[A002328(n+1), A006512(n+1)]`
-/

namespace A153414.P1066404447848441185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153414.P1066404447848441185

/-! ## A153414.P636096139713793403

`A151800(A154667(n+1))`
-/

namespace A153414.P636096139713793403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A154667 (n + 1)).toNat

end

end A153414.P636096139713793403

/-! ## A153414.P11169673950763153908

`filter[A002328(n+1), A353464(#)]`
-/

namespace A153414.P11169673950763153908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353464 (f1 j).toNat = 1) n)

end

end A153414.P11169673950763153908

/-!
# A153417: Primes p such that p+14 is also prime.

The programs for A153417, there is no canonical definition to state claims against.
-/

/-! ## A153417.P13277879389362407801

`A087697(1+n)-7`
-/

namespace A153417.P13277879389362407801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087697 (1 + n) - 7

end

end A153417.P13277879389362407801

/-! ## A153417.P9763590351108294764

`A098933(n+1)-14`
-/

namespace A153417.P9763590351108294764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098933 (n + 1) - 14

end

end A153417.P9763590351108294764

/-! ## A153417.P15040543296920923987

`A140446(Δ[n²])`
-/

namespace A153417.P15040543296920923987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140446 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A153417.P15040543296920923987

/-! ## A153417.P1636169946643927580

`record[A033999(n)*A140446(n+1)]`
-/

namespace A153417.P1636169946643927580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A140446 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153417.P1636169946643927580

/-! ## A153417.P13626150263950576418

`p?[A055670(n+1)-15]`
-/

namespace A153417.P13626150263950576418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (n + 1) - 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P13626150263950576418

/-! ## A153417.P18011423074026396431

`p?[A059456(n+1)-14]`
-/

namespace A153417.P18011423074026396431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059456 (n + 1) - 14

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P18011423074026396431

/-! ## A153417.P7342251044572100587

`p?[A086303(n+1)+1]`
-/

namespace A153417.P7342251044572100587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086303 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P7342251044572100587

/-! ## A153417.P3909667569678503097

`p?[A088967(n+1)-5]`
-/

namespace A153417.P3909667569678503097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088967 (n + 1) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P3909667569678503097

/-! ## A153417.P16674360985364434019

`p?[2*A089559(n+1)+1]`
-/

namespace A153417.P16674360985364434019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089559 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P16674360985364434019

/-! ## A153417.P7447384358855229374

`p?[2*A153081(n+1)-1]`
-/

namespace A153417.P7447384358855229374
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153081 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P7447384358855229374

/-! ## A153417.P15320777882942245489

`p?[p?[2*n+1]-14]`
-/

namespace A153417.P15320777882942245489
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 14

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P15320777882942245489

/-! ## A153417.P10217845425305555336

`p?[A086304(n+1)-8]`
-/

namespace A153417.P10217845425305555336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P10217845425305555336

/-! ## A153417.P12569538044030747294

`p?[A118538(n+1)-8]`
-/

namespace A153417.P12569538044030747294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118538 (n + 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P12569538044030747294

/-! ## A153417.P16573715485009738829

`p?[A172367(n+1)-10]`
-/

namespace A153417.P16573715485009738829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 1) - 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P16573715485009738829

/-! ## A153417.P16677038927847203622

`p?[A154115(n+1)-11]`
-/

namespace A153417.P16677038927847203622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154115 (n + 1) - 11

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P16677038927847203622

/-! ## A153417.P11677508518167189784

`p?[A045319(n+1)-14]`
-/

namespace A153417.P11677508518167189784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1) - 14

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P11677508518167189784

/-! ## A153417.P2119651322188275839

`p?[A065091(n+1)-14]`
-/

namespace A153417.P2119651322188275839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) - 14

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P2119651322188275839

/-! ## A153417.P13359284266250789968

`p?[A023456(p?[2*n+1])]`
-/

namespace A153417.P13359284266250789968
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153417.P13359284266250789968

/-! ## A153417.P11137843882867894048

`A023449(A087697(n+1))`
-/

namespace A153417.P11137843882867894048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023449 (A087697 (n + 1)).toNat

end

end A153417.P11137843882867894048

/-! ## A153417.P5419920773736935359

`A023456(A098933(n+1))`
-/

namespace A153417.P5419920773736935359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 (A098933 (n + 1)).toNat

end

end A153417.P5419920773736935359

/-!
# A153418: Primes p such that p+18 is also prime.

The programs for A153418, there is no canonical definition to state claims against.
-/

/-! ## A153418.P5953708439548174155

`A087678(1+n)-9`
-/

namespace A153418.P5953708439548174155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087678 (1 + n) - 9

end

end A153418.P5953708439548174155

/-! ## A153418.P409803519939744816

`2*A088769(n+1)-9`
-/

namespace A153418.P409803519939744816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088769 (n + 1) - 9

end

end A153418.P409803519939744816

/-! ## A153418.P4634031015660521459

`p?[2*A153143(n+1)+1]`
-/

namespace A153418.P4634031015660521459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153143 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P4634031015660521459

/-! ## A153418.P16185123394895706751

`p?[2*A173059(n+1)-1]`
-/

namespace A153418.P16185123394895706751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A173059 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P16185123394895706751

/-! ## A153418.P2478179138783687266

`p?[p?[2*n+1]-18]`
-/

namespace A153418.P2478179138783687266
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P2478179138783687266

/-! ## A153418.P11475567387785361361

`p?[A040976(n+1)-16]`
-/

namespace A153418.P11475567387785361361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) - 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P11475567387785361361

/-! ## A153418.P18310164642731878013

`p?[A006093(n+1)-17]`
-/

namespace A153418.P18310164642731878013
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P18310164642731878013

/-! ## A153418.P10552291595712033364

`p?[A000040(n+1)-18]`
-/

namespace A153418.P10552291595712033364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P10552291595712033364

/-! ## A153418.P14209726024042903777

`p?[A004273(A089559(n+1)-1)]`
-/

namespace A153418.P14209726024042903777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A089559 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P14209726024042903777

/-! ## A153418.P10053800534470537211

`A156328(Δ[n²])`
-/

namespace A153418.P10053800534470537211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156328 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A153418.P10053800534470537211

/-! ## A153418.P1138385984430914497

`p?[A023460(p?[2*n+1])]`
-/

namespace A153418.P1138385984430914497
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023460 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153418.P1138385984430914497

/-! ## A153418.P406699281673061627

`A023451(A087678(n+1))`
-/

namespace A153418.P406699281673061627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023451 (A087678 (n + 1)).toNat

end

end A153418.P406699281673061627

/-!
# A153419: Primes p such that p+20 is also prime.

The programs for A153419, there is no canonical definition to state claims against.
-/

/-! ## A153419.P18296031627772783362

`A087683(1+n)-10`
-/

namespace A153419.P18296031627772783362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087683 (1 + n) - 10

end

end A153419.P18296031627772783362

/-! ## A153419.P3322196745600061951

`A272816(Δ[n²])`
-/

namespace A153419.P3322196745600061951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272816 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A153419.P3322196745600061951

/-! ## A153419.P2389583907491396807

`p?[2*A153143(n+1)-1]`
-/

namespace A153419.P2389583907491396807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153143 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P2389583907491396807

/-! ## A153419.P8922197779925423567

`p?[p?[2*n+1]-20]`
-/

namespace A153419.P8922197779925423567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P8922197779925423567

/-! ## A153419.P14512500040712853276

`p?[A065091(n+1)-20]`
-/

namespace A153419.P14512500040712853276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1) - 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P14512500040712853276

/-! ## A153419.P15090858949481130962

`p?[A040976(n+1)-18]`
-/

namespace A153419.P15090858949481130962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P15090858949481130962

/-! ## A153419.P17755039634277085430

`p?[A006093(n+1)-19]`
-/

namespace A153419.P17755039634277085430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - 19

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P17755039634277085430

/-! ## A153419.P8652118965809471445

`p?[A000040(n+1)-20]`
-/

namespace A153419.P8652118965809471445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P8652118965809471445

/-! ## A153419.P12320423948843856492

`p?[A008578(n+1)-20]`
-/

namespace A153419.P12320423948843856492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1) - 20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P12320423948843856492

/-! ## A153419.P4704417049316348844

`p?[A008864(n+1)-21]`
-/

namespace A153419.P4704417049316348844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) - 21

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P4704417049316348844

/-! ## A153419.P5146767766434262270

`p?[A023462(p?[2*n+1])]`
-/

namespace A153419.P5146767766434262270
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023462 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A153419.P5146767766434262270

/-! ## A153419.P12253932664203313459

`A023452(A087683(n+1))`
-/

namespace A153419.P12253932664203313459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023452 (A087683 (n + 1)).toNat

end

end A153419.P12253932664203313459

/-!
# A153422: Primes of the form k^2 + 15*k + 13.

The programs for A153422, the canonical program `A153422.P8580579969849460685` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153422 has offset 1).

The definition of A153422 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 362 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153422.P8580579969849460685

`p?[∑[2*n]-43]`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153422

/-- `p?[∑[2*n]-43]` -/
def P8580579969849460685.Spec : Prop :=
  ∀ n, P8580579969849460685.a n = A153422 (n + 1)

theorem P8580579969849460685.correct : P8580579969849460685.Spec := by
  intro n
  simp only [A153422, Nat.add_sub_cancel]

end A153422

/-! ## A153422.P11149004955310319002

`or(1, p?[n²-43+n])`
-/

namespace A153422.P11149004955310319002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 43 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A153422.P11149004955310319002

namespace A153422

/-- `or(1, p?[n²-43+n])` -/
def P11149004955310319002.Spec : Prop :=
  ∀ n, P11149004955310319002.a n = A153422 (n + 1)

end A153422

/-! ## A153422.P13521461539099990444

`floor(p?[n²-43+n]+gcd(3, n)/5)`
-/

namespace A153422.P13521461539099990444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 43 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) + (Nat.gcd 3 n : ℚ) / 5⌋

end

end A153422.P13521461539099990444

namespace A153422

/-- `floor(p?[n²-43+n]+gcd(3, n)/5)` -/
def P13521461539099990444.Spec : Prop :=
  ∀ n, P13521461539099990444.a n = A153422 (n + 1)

end A153422

/-! ## A153422.P3438671254852989549

`p?[n²-43+n]%A006911(n+3)`
-/

namespace A153422.P3438671254852989549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 43 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (A006911 (n + 3))

end

end A153422.P3438671254852989549

namespace A153422

/-- `p?[n²-43+n]%A006911(n+3)` -/
def P3438671254852989549.Spec : Prop :=
  ∀ n, P3438671254852989549.a n = A153422 (n + 1)

end A153422

/-! ## A153422.P10759641297744034608

`∩[A015919(n+1), A243138(n)]`
-/

namespace A153422.P10759641297744034608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P10759641297744034608

namespace A153422

/-- `∩[A015919(n+1), A243138(n)]` -/
def P10759641297744034608.Spec : Prop :=
  ∀ n, (P10759641297744034608.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P13300044954938597338

`∩[A066720(n+1), A243138(n)]`
-/

namespace A153422.P13300044954938597338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066720 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P13300044954938597338

namespace A153422

/-- `∩[A066720(n+1), A243138(n)]` -/
def P13300044954938597338.Spec : Prop :=
  ∀ n, (P13300044954938597338.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P14836394710205245507

`∩[A045438(n+1), A243138(n)]`
-/

namespace A153422.P14836394710205245507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045438 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P14836394710205245507

namespace A153422

/-- `∩[A045438(n+1), A243138(n)]` -/
def P14836394710205245507.Spec : Prop :=
  ∀ n, (P14836394710205245507.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P11567666574432078122

`∩[A045448(n+1), A243138(n)]`
-/

namespace A153422.P11567666574432078122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045448 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P11567666574432078122

namespace A153422

/-- `∩[A045448(n+1), A243138(n)]` -/
def P11567666574432078122.Spec : Prop :=
  ∀ n, (P11567666574432078122.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P10580361197048656413

`∩[A042991(n+1), A243138(n)]`
-/

namespace A153422.P10580361197048656413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P10580361197048656413

namespace A153422

/-- `∩[A042991(n+1), A243138(n)]` -/
def P10580361197048656413.Spec : Prop :=
  ∀ n, (P10580361197048656413.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P3125073873286010718

`∩[A045327(n+1), A243138(n)]`
-/

namespace A153422.P3125073873286010718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045327 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P3125073873286010718

namespace A153422

/-- `∩[A045327(n+1), A243138(n)]` -/
def P3125073873286010718.Spec : Prop :=
  ∀ n, (P3125073873286010718.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P10529247168367846762

`∩[A040159(n+1), A243138(n)]`
-/

namespace A153422.P10529247168367846762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040159 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P10529247168367846762

namespace A153422

/-- `∩[A040159(n+1), A243138(n)]` -/
def P10529247168367846762.Spec : Prop :=
  ∀ n, (P10529247168367846762.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P6692029013928859787

`∩[A040161(n+1), A243138(n)]`
-/

namespace A153422.P6692029013928859787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040161 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P6692029013928859787

namespace A153422

/-- `∩[A040161(n+1), A243138(n)]` -/
def P6692029013928859787.Spec : Prop :=
  ∀ n, (P6692029013928859787.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P261009232852628530

`∩[A040165(n+1), A243138(n)]`
-/

namespace A153422.P261009232852628530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040165 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P261009232852628530

namespace A153422

/-- `∩[A040165(n+1), A243138(n)]` -/
def P261009232852628530.Spec : Prop :=
  ∀ n, (P261009232852628530.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P17494433248470596755

`∩[A040169(n+1), A243138(n)]`
-/

namespace A153422.P17494433248470596755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040169 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P17494433248470596755

namespace A153422

/-- `∩[A040169(n+1), A243138(n)]` -/
def P17494433248470596755.Spec : Prop :=
  ∀ n, (P17494433248470596755.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P1310244757907853497

`∩[A040171(n+1), A243138(n)]`
-/

namespace A153422.P1310244757907853497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040171 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P1310244757907853497

namespace A153422

/-- `∩[A040171(n+1), A243138(n)]` -/
def P1310244757907853497.Spec : Prop :=
  ∀ n, (P1310244757907853497.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P18434558600979298238

`∩[A040177(n+1), A243138(n)]`
-/

namespace A153422.P18434558600979298238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P18434558600979298238

namespace A153422

/-- `∩[A040177(n+1), A243138(n)]` -/
def P18434558600979298238.Spec : Prop :=
  ∀ n, (P18434558600979298238.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P16531471724169270176

`∩[A040179(n+1), A243138(n)]`
-/

namespace A153422.P16531471724169270176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040179 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P16531471724169270176

namespace A153422

/-- `∩[A040179(n+1), A243138(n)]` -/
def P16531471724169270176.Spec : Prop :=
  ∀ n, (P16531471724169270176.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P12759966998571481342

`∩[A040184(n+1), A243138(n)]`
-/

namespace A153422.P12759966998571481342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040184 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P12759966998571481342

namespace A153422

/-- `∩[A040184(n+1), A243138(n)]` -/
def P12759966998571481342.Spec : Prop :=
  ∀ n, (P12759966998571481342.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P195589646647248888

`∩[A040970(n+1), A243138(n)]`
-/

namespace A153422.P195589646647248888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040970 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P195589646647248888

namespace A153422

/-- `∩[A040970(n+1), A243138(n)]` -/
def P195589646647248888.Spec : Prop :=
  ∀ n, (P195589646647248888.a n : ℤ) = A153422 (n + 1)

end A153422

/-! ## A153422.P11533043314457814772

`∩[A040972(n+1), A243138(n)]`
-/

namespace A153422.P11533043314457814772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243138 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153422.P11533043314457814772

namespace A153422

/-- `∩[A040972(n+1), A243138(n)]` -/
def P11533043314457814772.Spec : Prop :=
  ∀ n, (P11533043314457814772.a n : ℤ) = A153422 (n + 1)

end A153422

/-!
# A153423: Primes of the form k^2 + 9*k + 241.

The programs for A153423, there is no canonical definition to state claims against.
-/

/-! ## A153423.P1790918868799720027

`A153424(n+4)`
-/

namespace A153423.P1790918868799720027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153424 (n + 4)

end

end A153423.P1790918868799720027

/-! ## A153423.P9829917370128145818

`record[A153424(A188134(A008574(n)))]`
-/

namespace A153423.P9829917370128145818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153424 (A188134 (A008574 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153423.P9829917370128145818

/-! ## A153423.P13627933447655260473

`p?[∑[a(n-1)+2]]` with `a(0)=241, a(1)=10`
-/

namespace A153423.P13627933447655260473
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [241, 10] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A153423.P13627933447655260473

/-!
# A153424: Primes of the form k^2+3*k+223.

The programs for A153424, there is no canonical definition to state claims against.
-/

/-! ## A153424.P18393117667471717699

`A250521(A287378(n))+A028387(n)`
-/

namespace A153424.P18393117667471717699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250521 (A287378 n).toNat + A028387 n

end

end A153424.P18393117667471717699

/-! ## A153424.P13489837437702114900

`A028387(n)+A007947(A128675(n+1))`
-/

namespace A153424.P13489837437702114900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n + A007947 (A128675 (n + 1)).toNat

end

end A153424.P13489837437702114900

/-!
# A153426: a(n) = (n+1)! mod prime(n).

The programs for A153426, the canonical program `A153426.P16218831940578919028` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153426 has offset 1).

The definition of A153426 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)!%A000040(n+1)` (program `A153426.P16218831940578919028`, by `A153426.P16218831940578919028.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153426.P16218831940578919028

`(n+2)!%A000040(n+1)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153426

/-- `(n+2)!%A000040(n+1)` -/
def P16218831940578919028.Spec : Prop :=
  ∀ n, P16218831940578919028.a n = A153426 (n + 1)

theorem P16218831940578919028.correct : P16218831940578919028.Spec := by
  intro n
  simp only [A153426, Nat.add_sub_cancel]

end A153426

/-! ## A153426.P8120840812002070871

`(n+2)!%Δ[A007504(n)]`
-/

namespace A153426.P8120840812002070871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.factorial (n + 2) : ℤ) (f1 (n + 1) - f1 n)

end

end A153426.P8120840812002070871

namespace A153426

/-- `(n+2)!%Δ[A007504(n)]` -/
def P8120840812002070871.Spec : Prop :=
  ∀ n, P8120840812002070871.a n = A153426 (n + 1)

end A153426

/-! ## A153426.P11832798988438111363

`A000142(n+2)%p?[ceil(2/acot(n))]`
-/

namespace A153426.P11832798988438111363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000142 (n + 2)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A153426.P11832798988438111363

namespace A153426

/-- `A000142(n+2)%p?[ceil(2/acot(n))]` -/
def P11832798988438111363.Spec : Prop :=
  ∀ n, P11832798988438111363.a n = A153426 (n + 1)

end A153426

/-! ## A153426.P16471904967390156396

`∏[a(n-1)+1]%record[A006530(n+2)]` with `a(0)=2`
-/

namespace A153426.P16471904967390156396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A153426.P16471904967390156396

namespace A153426

/-- `∏[a(n-1)+1]%record[A006530(n+2)]` -/
def P16471904967390156396.Spec : Prop :=
  ∀ n, P16471904967390156396.a n = A153426 (n + 1)

end A153426

/-! ## A153426.P9188650763121231794

`∏[abs(2*n+1-n)+1]%record[A014963(n+2)]`
-/

namespace A153426.P9188650763121231794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n + 1 : ℤ) - (n : ℤ)| + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∏ j ∈ Finset.range (n + 1), f1 j) (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n))

end

end A153426.P9188650763121231794

namespace A153426

/-- `∏[abs(2*n+1-n)+1]%record[A014963(n+2)]` -/
def P9188650763121231794.Spec : Prop :=
  ∀ n, P9188650763121231794.a n = A153426 (n + 1)

end A153426

/-!
# A153429: Numbers k such that k! is equal to the sum of two consecutive primes.

The programs for A153429, there is no canonical definition to state claims against.
-/

/-! ## A153429.P6961880603399572731

`A201739(A215279(n+1))`
-/

namespace A153429.P6961880603399572731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201739 (A215279 (n + 1)).toNat

end

end A153429.P6961880603399572731

/-!
# A153435: Numbers with 2n binary digits where every run length is 2, written in binary.

The programs for A153435, there is no canonical definition to state claims against.
-/

/-! ## A153435.P14034328489119643151

`∑[11*(10^n)²-a(n-1)]` with `a(0)=11`
-/

namespace A153435.P14034328489119643151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [11] fun n f1 =>
  (11 * (10 ^ n) ^ 2 : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153435.P14034328489119643151

/-! ## A153435.P7208090326025038019

`A259661(Δ[n²])`
-/

namespace A153435.P7208090326025038019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259661 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A153435.P7208090326025038019

/-! ## A153435.P5480459224256979182

`record[A259661(xor(1, n))]`
-/

namespace A153435.P5480459224256979182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259661 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153435.P5480459224256979182

/-! ## A153435.P6061938827924563422

`11*A281214(2*n)`
-/

namespace A153435.P6061938827924563422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A281214 (2 * n)

end

end A153435.P6061938827924563422

/-! ## A153435.P13003386548252973162

`A002275(2*(n+1))-a(n-1)` with `a(0)=11`
-/

namespace A153435.P13003386548252973162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11] fun n a =>
  A002275 (2 * (n + 1)) - a (n - 1)

end

end A153435.P13003386548252973162

/-! ## A153435.P5277982085425898777

`A290294(2*n+1)-a(n-1)` with `a(0)=11`
-/

namespace A153435.P5277982085425898777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11] fun n a =>
  A290294 (2 * n + 1) - a (n - 1)

end

end A153435.P5277982085425898777

/-! ## A153435.P11380053690001919860

`A319424(∑[A008619(n)])`
-/

namespace A153435.P11380053690001919860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319424 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A153435.P11380053690001919860

/-! ## A153435.P6516881550943695245

`record[A259661(A080883(n))]`
-/

namespace A153435.P6516881550943695245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259661 (A080883 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153435.P6516881550943695245

/-! ## A153435.P7996521662958555743

`record[A259661(A089598(n))]`
-/

namespace A153435.P7996521662958555743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259661 (A089598 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153435.P7996521662958555743

/-!
# A153438: Least k > 1 such that k^(3^n)*(k^(3^n)+1) + 1 is prime.

The programs for A153438, there is no canonical definition to state claims against.
-/

/-! ## A153438.P15579318127301180364

`A085398(3^(n+1))`
-/

namespace A153438.P15579318127301180364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085398 (3 ^ (n + 1))

end

end A153438.P15579318127301180364

/-!
# A153441: Numbers k such that k^27*(k^27+1)+1 is prime.

The programs for A153441, there is no canonical definition to state claims against.
-/

/-! ## A153441.P16532904959468255748

`A276147(2*n+1)*A347777(A022105(n))`
-/

namespace A153441.P16532904959468255748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276147 (2 * n + 1) * A347777 (A022105 n).toNat

end

end A153441.P16532904959468255748

/-!
# A153443: Aurifeuillian primes of the form 2^k+1.

The programs for A153443, there is no canonical definition to state claims against.
-/

/-! ## A153443.P17636384376396968626

`∩[A153601(n+1), A393641(n+1)]`
-/

namespace A153443.P17636384376396968626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153601 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153443.P17636384376396968626

/-! ## A153443.P12546478146515387375

`∩[A153602(n+1), A393641(n+1)]`
-/

namespace A153443.P12546478146515387375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153602 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153443.P12546478146515387375

/-! ## A153443.P12365110692913453672

`∩[A206864(n+1), A393641(n+1)]`
-/

namespace A153443.P12365110692913453672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393641 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153443.P12365110692913453672

/-! ## A153443.P12227466363522346640

`∩[A006288(n), A153602(n+1)]`
-/

namespace A153443.P12227466363522346640
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006288 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153602 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153443.P12227466363522346640

/-! ## A153443.P500853614989612747

`∩[A014657(n+1), A153602(n+1)]`
-/

namespace A153443.P500853614989612747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014657 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153602 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153443.P500853614989612747

/-!
# A153446: Terms in A046034 which are pairwise products of terms in A046034.

The programs for A153446, there is no canonical definition to state claims against.
-/

/-! ## A153446.P13111118484369628132

`A125665(A022406(n+1))`
-/

namespace A153446.P13111118484369628132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125665 (A022406 (n + 1)).toNat

end

end A153446.P13111118484369628132

/-!
# A153448: 3 times 12-gonal (or dodecagonal) numbers: a(n) = 3*n*(5*n-4).

The programs for A153448, the canonical program `A153448.P13695387970658973347` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153448 has offset 0).

The definition of A153448 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n*(5*n-4)` (program `A153448.P13695387970658973347`, by `A153448.P13695387970658973347.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153448.P2421589460322655268

`15*n²-12*n`
-/

namespace A153448.P2421589460322655268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (15 * n ^ 2 : ℤ) - (12 * n : ℤ)

end

end A153448.P2421589460322655268

namespace A153448

/-- `15*n²-12*n` -/
def P2421589460322655268.Spec : Prop :=
  ∀ n, P2421589460322655268.a n = A153448 n

/-- Found by the tactic `unfold_ring`. -/
theorem P2421589460322655268.correct : P2421589460322655268.Spec := by
  intro n
  simp only [A153448, Nat.add_sub_cancel, A153448.P2421589460322655268.a, A153448.P13695387970658973347.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A153448

/-! ## A153448.P13695387970658973347

`3*n*(5*n-4)`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153448

/-- `3*n*(5*n-4)` -/
def P13695387970658973347.Spec : Prop :=
  ∀ n, P13695387970658973347.a n = A153448 n

theorem P13695387970658973347.correct : P13695387970658973347.Spec := by
  intro n
  simp only [A153448]

end A153448

/-! ## A153448.P15651552110056729006

`ogf((3x+27x^2)/(1-3x+3x^2-x^3))`
-/

namespace A153448.P15651552110056729006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 27] [1, -3, 3, -1] n

end

end A153448.P15651552110056729006

namespace A153448

/-- `ogf((3x+27x^2)/(1-3x+3x^2-x^3))` -/
def P15651552110056729006.Spec : Prop :=
  ∀ n, P15651552110056729006.a n = A153448 n

/-- Found by the tactic `generating_function`. -/
theorem P15651552110056729006.correct : P15651552110056729006.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A153448, Nat.add_sub_cancel, A153448.P15651552110056729006.a, A153448.P13695387970658973347.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A153448

/-! ## A153448.P14700295061765785539

`∑[30+a(n-1)]` with `a(0)=0, a(1)=3`
-/

namespace A153448.P14700295061765785539
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  30 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153448.P14700295061765785539

namespace A153448

/-- `∑[30+a(n-1)]` -/
def P14700295061765785539.Spec : Prop :=
  ∀ n, (P14700295061765785539.a n : ℤ) = A153448 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14700295061765785539.correct : P14700295061765785539.Spec := by
  sequence_tactic Tactics.keepers_merged [A153448] [A153448.P14700295061765785539.f1, A153448.P14700295061765785539.a, A153448.P13695387970658973347.a] []

end A153448

/-! ## A153448.P5058749462975559791

`3*A152965(n)/2`
-/

namespace A153448.P5058749462975559791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A152965 n : ℚ) / 2

end

end A153448.P5058749462975559791

namespace A153448

/-- `3*A152965(n)/2` -/
def P5058749462975559791.Spec : Prop :=
  ∀ n, P5058749462975559791.a n = (A153448 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5058749462975559791.correct : P5058749462975559791.Spec := by
  intro n
  simp only [A153448, Nat.add_sub_cancel, A153448.P5058749462975559791.a, A153448.P13695387970658973347.a, A152965, A152965.P8792226006321906066.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153448

/-!
# A153449: 11 times pentagonal numbers: 11*n*(3n-1)/2.

The programs for A153449, the canonical program `A153449.P17548089329346926644` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153449 has offset 0).

The definition of A153449 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11*n*(3*n-1)/2` (program `A153449.P7065500076232100759`, by `A153449.P7065500076232100759.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153449.P9728926952439380301

`ogf((11x+22x^2)/(1-3x+3x^2-x^3))`
-/

namespace A153449.P9728926952439380301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 22] [1, -3, 3, -1] n

end

end A153449.P9728926952439380301

namespace A153449

/-- `ogf((11x+22x^2)/(1-3x+3x^2-x^3))` -/
def P9728926952439380301.Spec : Prop :=
  ∀ n, P9728926952439380301.a n = A153449 n

/-- Found by the tactic `generating_function`. -/
theorem P9728926952439380301.correct : P9728926952439380301.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A153449, Nat.add_sub_cancel, A153449.P9728926952439380301.a, A153449.P17548089329346926644.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A153449

/-! ## A153449.P5147476871210923382

`(33*n²-11*n)/2`
-/

namespace A153449.P5147476871210923382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((33 * n ^ 2 : ℤ) - (11 * n : ℤ) : ℚ) / 2

end

end A153449.P5147476871210923382

namespace A153449

/-- `(33*n²-11*n)/2` -/
def P5147476871210923382.Spec : Prop :=
  ∀ n, P5147476871210923382.a n = (A153449 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P5147476871210923382.correct : P5147476871210923382.Spec := by
  intro n
  induction n with
  | zero => simp [A153449, A153449.P5147476871210923382.a, A153449.P17548089329346926644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A153449, Nat.add_sub_cancel, A153449.P5147476871210923382.a, A153449.P17548089329346926644.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A153449

/-! ## A153449.P7065500076232100759

`11*n*(3*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A153449.P7065500076232100759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 * n : ℤ) * ((3 * n : ℤ) - 1) : ℚ) / 2

end

end A153449.P7065500076232100759

namespace A153449

/-- `11*n*(3*n-1)/2` -/
def P7065500076232100759.Spec : Prop :=
  ∀ n, P7065500076232100759.a n = (A153449 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P7065500076232100759.correct : P7065500076232100759.Spec := by
  intro n
  induction n with
  | zero => simp [A153449, A153449.P7065500076232100759.a, A153449.P17548089329346926644.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A153449, Nat.add_sub_cancel, A153449.P7065500076232100759.a, A153449.P17548089329346926644.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A153449

/-! ## A153449.P17548089329346926644

`33*n+a(n-1)-22` with `a(0)=0`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153449

/-- `33*n+a(n-1)-22` -/
def P17548089329346926644.Spec : Prop :=
  ∀ n, P17548089329346926644.a n = A153449 n

theorem P17548089329346926644.correct : P17548089329346926644.Spec := by
  intro n
  simp only [A153449]

end A153449

/-! ## A153449.P8130091279680819390

`A000326(n)*11`
-/

namespace A153449.P8130091279680819390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 n * 11

end

end A153449.P8130091279680819390

namespace A153449

/-- `A000326(n)*11` -/
def P8130091279680819390.Spec : Prop :=
  ∀ n, P8130091279680819390.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8130091279680819390.correct : P8130091279680819390.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P8130091279680819390.a, A153449.P17548089329346926644.a] [A000326, A000326.P15785277619453972366.a]

end A153449

/-! ## A153449.P12434337593080826408

`∑[a(n-1)+33]` with `a(0)=0, a(1)=11`
-/

namespace A153449.P12434337593080826408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 11] fun n f1 =>
  f1 (n - 1) + 33

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153449.P12434337593080826408

namespace A153449

/-- `∑[a(n-1)+33]` -/
def P12434337593080826408.Spec : Prop :=
  ∀ n, (P12434337593080826408.a n : ℤ) = A153449 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12434337593080826408.correct : P12434337593080826408.Spec := by
  sequence_tactic Tactics.keepers_merged [A153449] [A153449.P12434337593080826408.f1, A153449.P12434337593080826408.a, A153449.P17548089329346926644.a] []

end A153449

/-! ## A153449.P16905040783413897497

`Δ[(n-1)*11*C(n, 2)]`
-/

namespace A153449.P16905040783413897497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (11 * Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153449.P16905040783413897497

namespace A153449

/-- `Δ[(n-1)*11*C(n, 2)]` -/
def P16905040783413897497.Spec : Prop :=
  ∀ n, P16905040783413897497.a n = A153449 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16905040783413897497.correct : P16905040783413897497.Spec := by
  sequence_tactic Tactics.keepers_merged [A153449] [A153449.P16905040783413897497.f1, A153449.P16905040783413897497.a, A153449.P17548089329346926644.a] []

end A153449

/-! ## A153449.P7260106879421262442

`A028994(n)+∑[n]`
-/

namespace A153449.P7260106879421262442
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028994 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A153449.P7260106879421262442

namespace A153449

/-- `A028994(n)+∑[n]` -/
def P7260106879421262442.Spec : Prop :=
  ∀ n, P7260106879421262442.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7260106879421262442.correct : P7260106879421262442.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P7260106879421262442.f1, A153449.P7260106879421262442.a, A153449.P17548089329346926644.a] [A028994, A028994.P2614720213617424781.a]

end A153449

/-! ## A153449.P3884014450743517754

`∑[n]+2*A139273(n)`
-/

namespace A153449.P3884014450743517754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + 2 * A139273 n

end

end A153449.P3884014450743517754

namespace A153449

/-- `∑[n]+2*A139273(n)` -/
def P3884014450743517754.Spec : Prop :=
  ∀ n, P3884014450743517754.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3884014450743517754.correct : P3884014450743517754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P3884014450743517754.f1, A153449.P3884014450743517754.a, A153449.P17548089329346926644.a] [A139273, A139273.P14013562454579091989.a]

end A153449

/-! ## A153449.P14562559510175883555

`∑[n]+n*A113770(n)`
-/

namespace A153449.P14562559510175883555
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (n : ℤ) * A113770 n

end

end A153449.P14562559510175883555

namespace A153449

/-- `∑[n]+n*A113770(n)` -/
def P14562559510175883555.Spec : Prop :=
  ∀ n, P14562559510175883555.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14562559510175883555.correct : P14562559510175883555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P14562559510175883555.f1, A153449.P14562559510175883555.a, A153449.P17548089329346926644.a] [A113770, A113770.P15234837914129290973.a]

end A153449

/-! ## A153449.P13198720711133920745

`A143856(n+1)+∑[n-1]`
-/

namespace A153449.P13198720711133920745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143856 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153449.P13198720711133920745

namespace A153449

/-- `A143856(n+1)+∑[n-1]` -/
def P13198720711133920745.Spec : Prop :=
  ∀ n, P13198720711133920745.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13198720711133920745.correct : P13198720711133920745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P13198720711133920745.f1, A153449.P13198720711133920745.a, A153449.P17548089329346926644.a] [A143856, A143856.P2675302589117971578.a]

end A153449

/-! ## A153449.P3196555026546231412

`∑[n]+2*n*or(1, A086570(n))`
-/

namespace A153449.P3196555026546231412
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (2 * n : ℤ) * Int.lor 1 (A086570 n)

end

end A153449.P3196555026546231412

namespace A153449

/-- `∑[n]+2*n*or(1, A086570(n))` -/
def P3196555026546231412.Spec : Prop :=
  ∀ n, P3196555026546231412.a n = A153449 n

end A153449

/-! ## A153449.P3034328488257323259

`A051866(n)+A022278(n)`
-/

namespace A153449.P3034328488257323259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051866 n + A022278 n

end

end A153449.P3034328488257323259

namespace A153449

/-- `A051866(n)+A022278(n)` -/
def P3034328488257323259.Spec : Prop :=
  ∀ n, P3034328488257323259.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3034328488257323259.correct : P3034328488257323259.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P3034328488257323259.a, A153449.P17548089329346926644.a] [A022278, A022278.P8990971648851060191.a, A051866, A051866.P7037994286834974710.a]

end A153449

/-! ## A153449.P3161285275389828153

`A051868(n)+A022277(n)`
-/

namespace A153449.P3161285275389828153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051868 n + A022277 n

end

end A153449.P3161285275389828153

namespace A153449

/-- `A051868(n)+A022277(n)` -/
def P3161285275389828153.Spec : Prop :=
  ∀ n, P3161285275389828153.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3161285275389828153.correct : P3161285275389828153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P3161285275389828153.a, A153449.P17548089329346926644.a] [A022277, A022277.P4963988917551077895.a, A051868, A051868.P8510755596375269483.a]

end A153449

/-! ## A153449.P10864254425354474033

`A062741(n)+A014642(n)`
-/

namespace A153449.P10864254425354474033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062741 n + A014642 n

end

end A153449.P10864254425354474033

namespace A153449

/-- `A062741(n)+A014642(n)` -/
def P10864254425354474033.Spec : Prop :=
  ∀ n, P10864254425354474033.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10864254425354474033.correct : P10864254425354474033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P10864254425354474033.a, A153449.P17548089329346926644.a] [A014642, A014642.P1230047363248524840.a, A062741, A062741.P8795457046949095258.a]

end A153449

/-! ## A153449.P12561385998955676836

`A051867(n)+A033583(n)`
-/

namespace A153449.P12561385998955676836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051867 n + A033583 n

end

end A153449.P12561385998955676836

namespace A153449

/-- `A051867(n)+A033583(n)` -/
def P12561385998955676836.Spec : Prop :=
  ∀ n, P12561385998955676836.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12561385998955676836.correct : P12561385998955676836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P12561385998955676836.a, A153449.P17548089329346926644.a] [A033583, A033583.P12285480609414282410.a, A051867, A051867.P10177706605214258555.a]

end A153449

/-! ## A153449.P3224839005082665094

`A051871(n)+A033585(n)`
-/

namespace A153449.P3224839005082665094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051871 n + A033585 n

end

end A153449.P3224839005082665094

namespace A153449

/-- `A051871(n)+A033585(n)` -/
def P3224839005082665094.Spec : Prop :=
  ∀ n, P3224839005082665094.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3224839005082665094.correct : P3224839005082665094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P3224839005082665094.a, A153449.P17548089329346926644.a] [A033585, A033585.P9867637388797284521.a, A051871, A051871.P17734771156437103142.a]

end A153449

/-! ## A153449.P16223771095977336544

`A062783(n)+A062708(n)`
-/

namespace A153449.P16223771095977336544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062783 n + A062708 n

end

end A153449.P16223771095977336544

namespace A153449

/-- `A062783(n)+A062708(n)` -/
def P16223771095977336544.Spec : Prop :=
  ∀ n, P16223771095977336544.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16223771095977336544.correct : P16223771095977336544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P16223771095977336544.a, A153449.P17548089329346926644.a] [A062708, A062708.P5225757423091398055.a, A062783, A062783.P15889295991207525073.a]

end A153449

/-! ## A153449.P5103806239389944479

`A098923(n)+A028569(n)`
-/

namespace A153449.P5103806239389944479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098923 n + A028569 n

end

end A153449.P5103806239389944479

namespace A153449

/-- `A098923(n)+A028569(n)` -/
def P5103806239389944479.Spec : Prop :=
  ∀ n, P5103806239389944479.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5103806239389944479.correct : P5103806239389944479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P5103806239389944479.a, A153449.P17548089329346926644.a] [A028569, A028569.P13869279125010986353.a, A098923, A098923.P10115535631400107157.a]

end A153449

/-! ## A153449.P15632035824625654539

`A153780(n)+A000326(n)`
-/

namespace A153449.P15632035824625654539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153780 n + A000326 n

end

end A153449.P15632035824625654539

namespace A153449

/-- `A153780(n)+A000326(n)` -/
def P15632035824625654539.Spec : Prop :=
  ∀ n, P15632035824625654539.a n = A153449 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15632035824625654539.correct : P15632035824625654539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153449] [A153449.P15632035824625654539.a, A153449.P17548089329346926644.a] [A000326, A000326.P15785277619453972366.a, A153780, A153780.P13444899708151239759.a]

end A153449

/-!
# A153450: Number of primes <= 2^(2^n) = pi(A001146(n)).

The programs for A153450, the canonical program `A153450.P11237216334743077294` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153450 has offset 0).

The definition of A153450 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A153450.P11237216334743077294

`A007053(2^n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A153450

/-- `A007053(2^n)` -/
def P11237216334743077294.Spec : Prop :=
  ∀ n, P11237216334743077294.a n = A153450 n

theorem P11237216334743077294.correct : P11237216334743077294.Spec := by
  intro n
  simp only [A153450]

end A153450

/-! ## A153450.P7542643518395221711

`record[A007053(A001316(n))]`
-/

namespace A153450.P7542643518395221711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007053 (A001316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153450.P7542643518395221711

namespace A153450

/-- `record[A007053(A001316(n))]` -/
def P7542643518395221711.Spec : Prop :=
  ∀ n, P7542643518395221711.a n = A153450 n

end A153450

/-! ## A153450.P10531059932064435368

`record[A007053(A077957(n))]`
-/

namespace A153450.P10531059932064435368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007053 (A077957 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153450.P10531059932064435368

namespace A153450

/-- `record[A007053(A077957(n))]` -/
def P10531059932064435368.Spec : Prop :=
  ∀ n, P10531059932064435368.a n = A153450 n

end A153450

/-!
# A153452: a(1) = 1; if n > 1, then a(n) = Sum_{prime q |n} a(n*q' /q), where q' = prevprime(q) for q>2 and 2' = 1.

The programs for A153452, there is no canonical definition to state claims against.
-/

/-! ## A153452.P6972840009210110628

`abs(Δ[A153730(abs(1-n)+1)])`
-/

namespace A153452.P6972840009210110628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153730 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A153452.P6972840009210110628

/-! ## A153452.P3263366350738884437

`Δ[A153730(a(A040000(n)-2)+n)]` with `a(0)=0`
-/

namespace A153452.P3263366350738884437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A153730 (f1 (A040000 n - 2).toNat + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153452.P3263366350738884437

/-! ## A153452.P7283993616747925144

`A000007(n)+Δ[A153730(A028310(n))]`
-/

namespace A153452.P7283993616747925144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153730 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A153452.P7283993616747925144

/-! ## A153452.P542649144425186546

`A000007(n)+Δ[A153730(A000007(n)+n)]`
-/

namespace A153452.P542649144425186546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153730 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A153452.P542649144425186546

/-! ## A153452.P11863824095610617199

`A153730(n+1)+A000007(n)-A153730(A028310(n))`
-/

namespace A153452.P11863824095610617199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153730 (n + 1) + (A000007 n - A153730 (A028310 n).toNat)

end

end A153452.P11863824095610617199

/-! ## A153452.P10296078576201519389

`A028310(Δ[A153730(A028310(n))])`
-/

namespace A153452.P10296078576201519389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153730 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (f1 (n + 1) - f1 n).toNat

end

end A153452.P10296078576201519389

/-! ## A153452.P10739262886808527270

`Δ[A153730(A000038(a(n-1)+1)+n)]` with `a(0)=0`
-/

namespace A153452.P10739262886808527270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A153730 (A000038 (f1 (n - 1) + 1).toNat + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153452.P10739262886808527270

/-! ## A153452.P15244410376455809645

`runs[fp[A153730(n+1)]]`
-/

namespace A153452.P15244410376455809645
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153730 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A153452.P15244410376455809645

/-! ## A153452.P13945212857150660609

`A153734(A215501(n+1)-1)`
-/

namespace A153452.P13945212857150660609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153734 (A215501 (n + 1) - 1).toNat

end

end A153452.P13945212857150660609

/-! ## A153452.P1860010050810160400

`A290252(gcd(A049084(n+1), A156552(n+1)))`
-/

namespace A153452.P1860010050810160400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290252 (Int.gcd (A049084 (n + 1)) (A156552 (n + 1)))

end

end A153452.P1860010050810160400

/-!
# A153453: a(n) = letters(n) + a(n-1); a(0) = 0 in Spanish.

The programs for A153453, there is no canonical definition to state claims against.
-/

/-! ## A153453.P6804319518942552310

`∑[A011762(n)]-4`
-/

namespace A153453.P6804319518942552310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011762 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 4

end

end A153453.P6804319518942552310

/-! ## A153453.P6602021288265748694

`∑[A011762(n)*A057427(n)]`
-/

namespace A153453.P6602021288265748694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011762 n * A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153453.P6602021288265748694

/-! ## A153453.P15738675395472457375

`∑[A011762(n)%A004009(n)]`
-/

namespace A153453.P15738675395472457375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011762 n) (A004009 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153453.P15738675395472457375

/-! ## A153453.P17876625258200423412

`∑[and(A011762(n), A057428(n))]`
-/

namespace A153453.P17876625258200423412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A011762 n) (A057428 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153453.P17876625258200423412

/-! ## A153453.P4596948299626948491

`A011762(n)+a(A023443(n))` with `a(0)=0`
-/

namespace A153453.P4596948299626948491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A011762 n + a (A023443 n).toNat

end

end A153453.P4596948299626948491

/-! ## A153453.P5629544172819250133

`∑[and(1, A000040(n+1))*A011762(n)]`
-/

namespace A153453.P5629544172819250133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A000040 (n + 1)) * A011762 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153453.P5629544172819250133

/-! ## A153453.P10754657535981520981

`A011762(n)-(A000007(n)-a(n-1))` with `a(0)=0`
-/

namespace A153453.P10754657535981520981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A011762 n - (A000007 n - a (n - 1))

end

end A153453.P10754657535981520981

/-!
# A153454: Decimal expansion of log_20 (5).

The programs for A153454, there is no canonical definition to state claims against.
-/

/-! ## A153454.P1586453675613723533

`9-A153124(n)`
-/

namespace A153454.P1586453675613723533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A153124 n

end

end A153454.P1586453675613723533

/-!
# A153459: Decimal expansion of log_3 (6).

The programs for A153459, there is no canonical definition to state claims against.
-/

/-! ## A153459.P7048002244962900012

`A152549(n)-A000007(n)`
-/

namespace A153459.P7048002244962900012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152549 (n + 1) - A000007 n

end

end A153459.P7048002244962900012

/-! ## A153459.P6641339038036325655

`A152549(n)/A054977(n)`
-/

namespace A153459.P6641339038036325655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152549 (n + 1) : ℚ) / (A054977 n : ℚ)

end

end A153459.P6641339038036325655

/-! ## A153459.P11036132912190548939

`A152549(n)^log2(A040000(n))`
-/

namespace A153459.P11036132912190548939
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A152549 (n + 1) : ℝ) ^ (Real.logb 2 (A040000 n : ℝ))

end

end A153459.P11036132912190548939

/-! ## A153459.P10530690422953608836

`A152549(n)/A141044(n+1)`
-/

namespace A153459.P10530690422953608836
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152549 (n + 1) : ℚ) / (A141044 (n + 1) : ℚ)

end

end A153459.P10530690422953608836

/-! ## A153459.P15279634086527495620

`A152549(n)/gcd(n, A141044(n))`
-/

namespace A153459.P15279634086527495620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A152549 (n + 1) : ℚ) / (Int.gcd (n : ℤ) (A141044 n) : ℚ)

end

end A153459.P15279634086527495620

/-! ## A153459.P5980359390464263141

`gcd(log2(A141044(2*n+1)), A152549(n))`
-/

namespace A153459.P5980359390464263141
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (Real.logb 2 (A141044 (2 * n + 1) : ℝ))) (A152549 (n + 1))

end

end A153459.P5980359390464263141

/-! ## A153459.P15381404114406627939

`A152549(n)-A008683(A008574(n))`
-/

namespace A153459.P15381404114406627939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152549 (n + 1) - A008683 (A008574 n).toNat

end

end A153459.P15381404114406627939

/-! ## A153459.P18350131360115432236

`A152549(n)+A008683(2*A008574(n))`
-/

namespace A153459.P18350131360115432236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152549 (n + 1) + A008683 (2 * A008574 n).toNat

end

end A153459.P18350131360115432236

/-!
# A153460: Decimal expansion of log_4 (6).

The programs for A153460, there is no canonical definition to state claims against.
-/

/-! ## A153460.P9269404874317781279

`A154197(2*char[1]+n)`
-/

namespace A153460.P9269404874317781279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154197 (2 * (if ∃ j, f1 j = n then 1 else 0) + n + 1)

end

end A153460.P9269404874317781279

/-! ## A153460.P13298839615446654521

`A155936(n)+a(n-1)-A008554(a(n-1)+1)` with `a(0)=1`
-/

namespace A153460.P13298839615446654521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A155936 (n + 1) + a (n - 1) - A008554 (a (n - 1) + 1).toNat

end

end A153460.P13298839615446654521

/-! ## A153460.P12451617017809401368

`A327500(A006530(n+1))+A155936(n)-1`
-/

namespace A153460.P12451617017809401368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327500 (A006530 (n + 1)).toNat + (A155936 (n + 1) - 1)

end

end A153460.P12451617017809401368

/-!
# A153462: Triangle read by rows, = A000931(n-k+3) * (A000073 * 0^(n-k)).

The programs for A153462, there is no canonical definition to state claims against.
-/

/-! ## A153462.P10119406509249789659

`A090001(A111549(n+1))`
-/

namespace A153462.P10119406509249789659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090001 (A111549 (n + 1)).toNat

end

end A153462.P10119406509249789659

/-! ## A153462.P17622408844197428758

`A178487(lcm(A093768(n), A281446(n+2)))`
-/

namespace A153462.P17622408844197428758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (Int.lcm (A093768 n) (A281446 (n + 2)))

end

end A153462.P17622408844197428758

/-! ## A153462.P17965052725896584946

`A185284(2*n+1)+A000931(A099375(n+1))`
-/

namespace A153462.P17965052725896584946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (2 * n + 1) + A000931 (A099375 (n + 1)).toNat

end

end A153462.P17965052725896584946

/-! ## A153462.P1948896479635689113

`abs(A111941(n+1)%A196380(3*n+2))`
-/

namespace A153462.P1948896479635689113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A111941 (n + 1)) (A196380 (3 * n + 2))|

end

end A153462.P1948896479635689113

/-! ## A153462.P2990092099502578512

`A005251(A025581(n+1)%A358885(2*(n+2)))`
-/

namespace A153462.P2990092099502578512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005251 (Int.tmod (A025581 (n + 1)) (A358885 (2 * (n + 2)))).toNat

end

end A153462.P2990092099502578512

/-!
# A153464: Numbers k such that 4*k+9 is not prime.

The programs for A153464, the canonical program `A153464.P7538650203024915603` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153464 has offset 1).

The definition of A153464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153464.P8231948000834803826

`comp[A111199(1+n)]`
-/

namespace A153464.P8231948000834803826
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111199 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A153464.P8231948000834803826

namespace A153464

/-- `comp[A111199(1+n)]` -/
def P8231948000834803826.Spec : Prop :=
  ∀ n, (P8231948000834803826.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P10755500906192612716

`A153085(1+n)-1`
-/

namespace A153464.P10755500906192612716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153085 (1 + n) - 1

end

end A153464.P10755500906192612716

namespace A153464

/-- `A153085(1+n)-1` -/
def P10755500906192612716.Spec : Prop :=
  ∀ n, P10755500906192612716.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P1699806346982584588

`comp[A111215(n+1)-1]`
-/

namespace A153464.P1699806346982584588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111215 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A153464.P1699806346982584588

namespace A153464

/-- `comp[A111215(n+1)-1]` -/
def P1699806346982584588.Spec : Prop :=
  ∀ n, (P1699806346982584588.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P2871591053855894037

`comp[A005098(n+1)-2]`
-/

namespace A153464.P2871591053855894037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005098 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A153464.P2871591053855894037

namespace A153464

/-- `comp[A005098(n+1)-2]` -/
def P2871591053855894037.Spec : Prop :=
  ∀ n, (P2871591053855894037.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P4728306621356202133

`lt[1, A340101(2*n)]-2`
-/

namespace A153464.P4728306621356202133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340101 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 2

end

end A153464.P4728306621356202133

namespace A153464

/-- `lt[1, A340101(2*n)]-2` -/
def P4728306621356202133.Spec : Prop :=
  ∀ n, P4728306621356202133.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P18165309083579585428

`lt[2, A237053(2*n)]-2`
-/

namespace A153464.P18165309083579585428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237053 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 2

end

end A153464.P18165309083579585428

namespace A153464

/-- `lt[2, A237053(2*n)]-2` -/
def P18165309083579585428.Spec : Prop :=
  ∀ n, P18165309083579585428.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P7538650203024915603

`lt[1, A001222(4*n+9)]`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153464

/-- `lt[1, A001222(4*n+9)]` -/
def P7538650203024915603.Spec : Prop :=
  ∀ n, (P7538650203024915603.a n : ℤ) = A153464 (n + 1)

theorem P7538650203024915603.correct : P7538650203024915603.Spec := by
  intro n
  simp only [A153464, Nat.add_sub_cancel]

end A153464

/-! ## A153464.P18308886944855854263

`lt[2, A000005(4*n+9)]`
-/

namespace A153464.P18308886944855854263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (4 * n + 9)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153464.P18308886944855854263

namespace A153464

/-- `lt[2, A000005(4*n+9)]` -/
def P18308886944855854263.Spec : Prop :=
  ∀ n, (P18308886944855854263.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P10061867229975810962

`lt[A006530(4*n+9), 4*n+9]`
-/

namespace A153464.P10061867229975810962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (4 * n + 9)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A153464.P10061867229975810962

namespace A153464

/-- `lt[A006530(4*n+9), 4*n+9]` -/
def P10061867229975810962.Spec : Prop :=
  ∀ n, (P10061867229975810962.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P12553788323082261904

`A045751(n+2)-2`
-/

namespace A153464.P12553788323082261904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045751 (n + 2) - 2

end

end A153464.P12553788323082261904

namespace A153464

/-- `A045751(n+2)-2` -/
def P12553788323082261904.Spec : Prop :=
  ∀ n, P12553788323082261904.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P12629888148026363227

`lt[4, ∏{e}[8*n+18, #+1]]`
-/

namespace A153464.P12629888148026363227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * n + 18

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f3 n), (Nat.factorization (f3 n) p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A153464.P12629888148026363227

namespace A153464

/-- `lt[4, ∏{e}[8*n+18, #+1]]` -/
def P12629888148026363227.Spec : Prop :=
  ∀ n, (P12629888148026363227.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P14496499566550890942

`eq[1, A260821(n+2)]`
-/

namespace A153464.P14496499566550890942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260821 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153464.P14496499566550890942

namespace A153464

/-- `eq[1, A260821(n+2)]` -/
def P14496499566550890942.Spec : Prop :=
  ∀ n, (P14496499566550890942.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P16985175478332912961

`lt[1, A037039(n+2)]`
-/

namespace A153464.P16985175478332912961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037039 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153464.P16985175478332912961

namespace A153464

/-- `lt[1, A037039(n+2)]` -/
def P16985175478332912961.Spec : Prop :=
  ∀ n, (P16985175478332912961.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P13265910239684460164

`lt[1, A345468(n+2)]`
-/

namespace A153464.P13265910239684460164
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345468 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A153464.P13265910239684460164

namespace A153464

/-- `lt[1, A345468(n+2)]` -/
def P13265910239684460164.Spec : Prop :=
  ∀ n, (P13265910239684460164.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P2615934274166013102

`eq[2, A218831(2*(n+1))]-1`
-/

namespace A153464.P2615934274166013102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218831 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A153464.P2615934274166013102

namespace A153464

/-- `eq[2, A218831(2*(n+1))]-1` -/
def P2615934274166013102.Spec : Prop :=
  ∀ n, P2615934274166013102.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P3558429820462018383

`A023443(A153085(n+1))`
-/

namespace A153464.P3558429820462018383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A153085 (n + 1)).toNat

end

end A153464.P3558429820462018383

namespace A153464

/-- `A023443(A153085(n+1))` -/
def P3558429820462018383.Spec : Prop :=
  ∀ n, P3558429820462018383.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P5403332401467153343

`A023444(A045751(n+2))`
-/

namespace A153464.P5403332401467153343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A045751 (n + 2)).toNat

end

end A153464.P5403332401467153343

namespace A153464

/-- `A023444(A045751(n+2))` -/
def P5403332401467153343.Spec : Prop :=
  ∀ n, P5403332401467153343.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P9383865761445422769

`eq[1, A088422(2*n+1)]`
-/

namespace A153464.P9383865761445422769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088422 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A153464.P9383865761445422769

namespace A153464

/-- `eq[1, A088422(2*n+1)]` -/
def P9383865761445422769.Spec : Prop :=
  ∀ n, (P9383865761445422769.a n : ℤ) = A153464 (n + 1)

end A153464

/-! ## A153464.P1802838619063262001

`lt[1, A193773(2*n)]-2`
-/

namespace A153464.P1802838619063262001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193773 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 2

end

end A153464.P1802838619063262001

namespace A153464

/-- `lt[1, A193773(2*n)]-2` -/
def P1802838619063262001.Spec : Prop :=
  ∀ n, P1802838619063262001.a n = A153464 (n + 1)

end A153464

/-! ## A153464.P12290628756187854956

`lt[1, A281680(2*n)]-2`
-/

namespace A153464.P12290628756187854956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281680 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ) - 2

end

end A153464.P12290628756187854956

namespace A153464

/-- `lt[1, A281680(2*n)]-2` -/
def P12290628756187854956.Spec : Prop :=
  ∀ n, P12290628756187854956.a n = A153464 (n + 1)

end A153464

/-!
# A153465: a(n) = 9*4^n - 2.

The programs for A153465, the canonical program `A153465.P7007142757728881793` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153465 has offset 1).

The definition of A153465 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*4^(n+1)-2` (program `A153465.P7007142757728881793`, by `A153465.P7007142757728881793.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153465.P6077984677791097031

`ogf((34-28x)/(1-5x+4x^2))`
-/

namespace A153465.P6077984677791097031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [34, -28] [1, -5, 4] n

end

end A153465.P6077984677791097031

namespace A153465

/-- `ogf((34-28x)/(1-5x+4x^2))` -/
def P6077984677791097031.Spec : Prop :=
  ∀ n, P6077984677791097031.a n = A153465 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6077984677791097031.correct : P6077984677791097031.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A153465, Nat.add_sub_cancel, A153465.P6077984677791097031.a, A153465.P7007142757728881793.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A153465

/-! ## A153465.P7007142757728881793

`9*4^(n+1)-2`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153465

/-- `9*4^(n+1)-2` -/
def P7007142757728881793.Spec : Prop :=
  ∀ n, P7007142757728881793.a n = A153465 (n + 1)

theorem P7007142757728881793.correct : P7007142757728881793.Spec := by
  intro n
  simp only [A153465, Nat.add_sub_cancel]

end A153465

/-! ## A153465.P16690281371548900820

`5*a(n-1)-4*a(n-2)` with `a(0)=34, a(1)=142`
-/

namespace A153465.P16690281371548900820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [34, 142] fun n a =>
  5 * a (n - 1) - 4 * a (n - 2)

end

end A153465.P16690281371548900820

namespace A153465

/-- `5*a(n-1)-4*a(n-2)` -/
def P16690281371548900820.Spec : Prop :=
  ∀ n, P16690281371548900820.a n = A153465 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P16690281371548900820.correct : P16690281371548900820.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A153465, Nat.add_sub_cancel, A153465.P16690281371548900820.a, A153465.P7007142757728881793.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A153465, Nat.add_sub_cancel, A153465.P16690281371548900820.a, A153465.P7007142757728881793.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A153465

/-! ## A153465.P63069539476701182

`lcm(2, 2-36*4^n)`
-/

namespace A153465.P63069539476701182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (2 - (36 * 4 ^ n : ℤ))

end

end A153465.P63069539476701182

namespace A153465

/-- `lcm(2, 2-36*4^n)` -/
def P63069539476701182.Spec : Prop :=
  ∀ n, (P63069539476701182.a n : ℤ) = A153465 (n + 1)

end A153465

/-! ## A153465.P8660499770576589132

`4*a(n-1)+6` with `a(0)=34`
-/

namespace A153465.P8660499770576589132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [34] fun n a =>
  4 * a (n - 1) + 6

end

end A153465.P8660499770576589132

namespace A153465

/-- `4*a(n-1)+6` -/
def P8660499770576589132.Spec : Prop :=
  ∀ n, (P8660499770576589132.a n : ℤ) = A153465 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P8660499770576589132.correct : P8660499770576589132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A153465, Nat.add_sub_cancel, A153465.P8660499770576589132.a, A153465.P7007142757728881793.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A153465, Nat.add_sub_cancel, A153465.P8660499770576589132.a, A153465.P7007142757728881793.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A153465

/-! ## A153465.P12782454156762465413

`or(6, 4*a(n-1))` with `a(0)=34`
-/

namespace A153465.P12782454156762465413
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [34] fun n a =>
  Nat.lor 6 (4 * a (n - 1))

end

end A153465.P12782454156762465413

namespace A153465

/-- `or(6, 4*a(n-1))` -/
def P12782454156762465413.Spec : Prop :=
  ∀ n, (P12782454156762465413.a n : ℤ) = A153465 (n + 1)

end A153465

/-! ## A153465.P4771059403641001253

`xor(6, 4*a(n-1))` with `a(0)=34`
-/

namespace A153465.P4771059403641001253
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [34] fun n a =>
  Nat.xor 6 (4 * a (n - 1))

end

end A153465.P4771059403641001253

namespace A153465

/-- `xor(6, 4*a(n-1))` -/
def P4771059403641001253.Spec : Prop :=
  ∀ n, (P4771059403641001253.a n : ℤ) = A153465 (n + 1)

end A153465

/-! ## A153465.P11720208525281611517

`Δ[Δ[4*a(n-1)]]-2` with `a(0)=4`
-/

namespace A153465.P11720208525281611517
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [4] fun n f2 =>
  4 * f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A153465.P11720208525281611517

namespace A153465

/-- `Δ[Δ[4*a(n-1)]]-2` -/
def P11720208525281611517.Spec : Prop :=
  ∀ n, P11720208525281611517.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11720208525281611517.correct : P11720208525281611517.Spec := by
  sequence_tactic Tactics.keepers_merged [A153465] [A153465.P11720208525281611517.f2, A153465.P11720208525281611517.f1, A153465.P11720208525281611517.a, A153465.P7007142757728881793.a] []

end A153465

/-! ## A153465.P13555606489756458759

`∑[2*a(n-1)]²-2` with `a(0)=6, a(1)=6`
-/

namespace A153465.P13555606489756458759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6, 6] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 2

end

end A153465.P13555606489756458759

namespace A153465

/-- `∑[2*a(n-1)]²-2` -/
def P13555606489756458759.Spec : Prop :=
  ∀ n, P13555606489756458759.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13555606489756458759.correct : P13555606489756458759.Spec := by
  sequence_tactic Tactics.keepers_merged [A153465] [A153465.P13555606489756458759.f1, A153465.P13555606489756458759.a, A153465.P7007142757728881793.a] []

end A153465

/-! ## A153465.P6022194460640457099

`abs(Δ[abs(lcm(3, 4^(n+1))-4)]-2)`
-/

namespace A153465.P6022194460640457099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.lcm 3 (4 ^ (n + 1)) : ℤ) - 4|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n - 2|

end

end A153465.P6022194460640457099

namespace A153465

/-- `abs(Δ[abs(lcm(3, 4^(n+1))-4)]-2)` -/
def P6022194460640457099.Spec : Prop :=
  ∀ n, P6022194460640457099.a n = A153465 (n + 1)

end A153465

/-! ## A153465.P11674105166792603535

`Δ[A101945(Δ[n²])]`
-/

namespace A153465.P11674105166792603535
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101945 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153465.P11674105166792603535

namespace A153465

/-- `Δ[A101945(Δ[n²])]` -/
def P11674105166792603535.Spec : Prop :=
  ∀ n, P11674105166792603535.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11674105166792603535.correct : P11674105166792603535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153465] [A153465.P11674105166792603535.f2, A153465.P11674105166792603535.f1, A153465.P11674105166792603535.a, A153465.P7007142757728881793.a] [A101945, A101945.P3144833052109670483.a]

end A153465

/-! ## A153465.P16985036655081286082

`A176449(2*(n+1))`
-/

namespace A153465.P16985036655081286082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176449 (2 * (n + 1))

end

end A153465.P16985036655081286082

namespace A153465

/-- `A176449(2*(n+1))` -/
def P16985036655081286082.Spec : Prop :=
  ∀ n, P16985036655081286082.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16985036655081286082.correct : P16985036655081286082.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153465] [A153465.P16985036655081286082.a, A153465.P7007142757728881793.a] [A176449, A176449.P17517383944047529496.a]

end A153465

/-! ## A153465.P9605013702335220305

`Δ[Δ[A024038(n+1)]]`
-/

namespace A153465.P9605013702335220305
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024038 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153465.P9605013702335220305

namespace A153465

/-- `Δ[Δ[A024038(n+1)]]` -/
def P9605013702335220305.Spec : Prop :=
  ∀ n, P9605013702335220305.a n = A153465 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9605013702335220305.correct : P9605013702335220305.Spec := by
  intro n
  simp only [A153465, Nat.add_sub_cancel, A153465.P9605013702335220305.f2, A153465.P9605013702335220305.f1, A153465.P9605013702335220305.a, A153465.P7007142757728881793.a, A024038, A024038.P11088490618402720470.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153465

/-! ## A153465.P6881352293039229883

`abs(4-A164093(n+1))`
-/

namespace A153465.P6881352293039229883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - A164093 (n + 1)|

end

end A153465.P6881352293039229883

namespace A153465

/-- `abs(4-A164093(n+1))` -/
def P6881352293039229883.Spec : Prop :=
  ∀ n, P6881352293039229883.a n = A153465 (n + 1)

end A153465

/-! ## A153465.P16066500210804165659

`Δ[A077802(2*(n+1))]`
-/

namespace A153465.P16066500210804165659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077802 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153465.P16066500210804165659

namespace A153465

/-- `Δ[A077802(2*(n+1))]` -/
def P16066500210804165659.Spec : Prop :=
  ∀ n, P16066500210804165659.a n = A153465 (n + 1)

end A153465

/-! ## A153465.P426009880717452147

`Δ[A079583(2*(n+1))]`
-/

namespace A153465.P426009880717452147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079583 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153465.P426009880717452147

namespace A153465

/-- `Δ[A079583(2*(n+1))]` -/
def P426009880717452147.Spec : Prop :=
  ∀ n, P426009880717452147.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P426009880717452147.correct : P426009880717452147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153465] [A153465.P426009880717452147.f1, A153465.P426009880717452147.a, A153465.P7007142757728881793.a] [A079583, A079583.P17690850374586656008.a]

end A153465

/-! ## A153465.P1786594077859140345

`Δ[A095151(2*(n+1))]`
-/

namespace A153465.P1786594077859140345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095151 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153465.P1786594077859140345

namespace A153465

/-- `Δ[A095151(2*(n+1))]` -/
def P1786594077859140345.Spec : Prop :=
  ∀ n, P1786594077859140345.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1786594077859140345.correct : P1786594077859140345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153465] [A153465.P1786594077859140345.f1, A153465.P1786594077859140345.a, A153465.P7007142757728881793.a] [A095151, A095151.P5582289539786674554.a]

end A153465

/-! ## A153465.P12216211374345346834

`2*(Δ[A002023(n)]-1)`
-/

namespace A153465.P12216211374345346834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002023 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n - 1)

end

end A153465.P12216211374345346834

namespace A153465

/-- `2*(Δ[A002023(n)]-1)` -/
def P12216211374345346834.Spec : Prop :=
  ∀ n, P12216211374345346834.a n = A153465 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12216211374345346834.correct : P12216211374345346834.Spec := by
  intro n
  simp only [A153465, Nat.add_sub_cancel, A153465.P12216211374345346834.f1, A153465.P12216211374345346834.a, A153465.P7007142757728881793.a, A002023, A002023.P733771793984427241.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153465

/-! ## A153465.P3476104586985691063

`Δ[A058968(2*n+3)]`
-/

namespace A153465.P3476104586985691063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058968 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A153465.P3476104586985691063

namespace A153465

/-- `Δ[A058968(2*n+3)]` -/
def P3476104586985691063.Spec : Prop :=
  ∀ n, P3476104586985691063.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3476104586985691063.correct : P3476104586985691063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153465] [A153465.P3476104586985691063.f1, A153465.P3476104586985691063.a, A153465.P7007142757728881793.a] [A058968, A058968.P10462157645897289924.a]

end A153465

/-! ## A153465.P1234279096051196581

`2*A052996(2*n+3)`
-/

namespace A153465.P1234279096051196581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052996 (2 * n + 3)

end

end A153465.P1234279096051196581

namespace A153465

/-- `2*A052996(2*n+3)` -/
def P1234279096051196581.Spec : Prop :=
  ∀ n, P1234279096051196581.a n = A153465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1234279096051196581.correct : P1234279096051196581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153465] [A153465.P1234279096051196581.a, A153465.P7007142757728881793.a] [A052996, A052996.P4414164472271338417.a]

end A153465

/-!
# A153466: a(n) = A027941(n) + A027941(n+6).

The programs for A153466, the canonical program `A153466.P2922486959135561412` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153466 has offset 0).

The definition of A153466 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A027941(n)+A027941(n+6)` (program `A153466.P2922486959135561412`, by `A153466.P2922486959135561412.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153466.P8973558008234348524

`ogf((232-318x+88x^2)/(1-4x+4x^2-x^3))`
-/

namespace A153466.P8973558008234348524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [232, -318, 88] [1, -4, 4, -1] n

end

end A153466.P8973558008234348524

namespace A153466

/-- `ogf((232-318x+88x^2)/(1-4x+4x^2-x^3))` -/
def P8973558008234348524.Spec : Prop :=
  ∀ n, P8973558008234348524.a n = A153466 n

end A153466

/-! ## A153466.P5406542902802325072

`3*a(n-1)-a(n-2)+2` with `a(0)=232, a(1)=610`
-/

namespace A153466.P5406542902802325072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [232, 610] fun n a =>
  3 * a (n - 1) - a (n - 2) + 2

end

end A153466.P5406542902802325072

namespace A153466

/-- `3*a(n-1)-a(n-2)+2` -/
def P5406542902802325072.Spec : Prop :=
  ∀ n, P5406542902802325072.a n = A153466 n

end A153466

/-! ## A153466.P9160760071196454208

`2*A153873(n+3)`
-/

namespace A153466.P9160760071196454208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153873 (n + 3)

end

end A153466.P9160760071196454208

namespace A153466

/-- `2*A153873(n+3)` -/
def P9160760071196454208.Spec : Prop :=
  ∀ n, P9160760071196454208.a n = A153466 n

end A153466

/-! ## A153466.P2922486959135561412

`A027941(n)+A027941(n+6)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A153466

/-- `A027941(n)+A027941(n+6)` -/
def P2922486959135561412.Spec : Prop :=
  ∀ n, P2922486959135561412.a n = A153466 n

theorem P2922486959135561412.correct : P2922486959135561412.Spec := by
  intro n
  simp only [A153466]

end A153466

/-! ## A153466.P10421102846841149427

`A153819(n+3)`
-/

namespace A153466.P10421102846841149427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153819 (n + 3)

end

end A153466.P10421102846841149427

namespace A153466

/-- `A153819(n+3)` -/
def P10421102846841149427.Spec : Prop :=
  ∀ n, P10421102846841149427.a n = A153466 n

end A153466

/-! ## A153466.P10501112430735681779

`record[A153819(abs(3-n))]`
-/

namespace A153466.P10501112430735681779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153819 |3 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153466.P10501112430735681779

namespace A153466

/-- `record[A153819(abs(3-n))]` -/
def P10501112430735681779.Spec : Prop :=
  ∀ n, P10501112430735681779.a n = A153466 n

end A153466

/-! ## A153466.P149193273011617924

`A022352(2*n+7)-2`
-/

namespace A153466.P149193273011617924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022352 (2 * n + 7) - 2

end

end A153466.P149193273011617924

namespace A153466

/-- `A022352(2*n+7)-2` -/
def P149193273011617924.Spec : Prop :=
  ∀ n, P149193273011617924.a n = A153466 n

end A153466

/-! ## A153466.P4752906938170915626

`A153981(n+3)/2`
-/

namespace A153466.P4752906938170915626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153981 (n + 3) : ℚ) / 2

end

end A153466.P4752906938170915626

namespace A153466

/-- `A153981(n+3)/2` -/
def P4752906938170915626.Spec : Prop :=
  ∀ n, P4752906938170915626.a n = (A153466 n : ℚ)

end A153466

/-!
# A153467: 1/4 of the number of 4-colorings of a planar n X n X n triangular grid.

The programs for A153467, there is no canonical definition to state claims against.
-/

/-! ## A153467.P16203245179953115094

`A182798(n+1)/4`
-/

namespace A153467.P16203245179953115094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182798 (n + 1) : ℚ) / 4

end

end A153467.P16203245179953115094

/-! ## A153467.P16190187973746250197

`record[A182798(A272020(n))/4]`
-/

namespace A153467.P16190187973746250197
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182798 (A272020 n).toNat : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153467.P16190187973746250197

/-! ## A153467.P11909721401562706909

`A182797(A141214(n)+7)/4`
-/

namespace A153467.P11909721401562706909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182797 (A141214 n + 7).toNat : ℚ) / 4

end

end A153467.P11909721401562706909

/-!
# A153468: 1/5 of the number of 5-colorings of a planar n X n X n triangular grid.

The programs for A153468, there is no canonical definition to state claims against.
-/

/-! ## A153468.P2308633153718325466

`A182797(A167499(n+3))/5`
-/

namespace A153468.P2308633153718325466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182797 (A167499 (n + 3)).toNat : ℚ) / 5

end

end A153468.P2308633153718325466

/-!
# A153474: Sum of first n Mersenne primes A000668.

The programs for A153474, there is no canonical definition to state claims against.
-/

/-! ## A153474.P10731239883979166369

`∑[A000668(1+n)]`
-/

namespace A153474.P10731239883979166369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000668 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153474.P10731239883979166369

/-! ## A153474.P18249248237115367376

`∑[A343733(n+2)]`
-/

namespace A153474.P18249248237115367376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343733 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153474.P18249248237115367376

/-! ## A153474.P16048459466020296355

`∑[sqrt(A133049(n+1))]`
-/

namespace A153474.P16048459466020296355
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A133049 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153474.P16048459466020296355

/-! ## A153474.P9033916211166328133

`∑[A169628(∑[n+1])]`
-/

namespace A153474.P9033916211166328133
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169628 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153474.P9033916211166328133

/-! ## A153474.P18019859333621791011

`∑[record[A016047(n+1)]]`
-/

namespace A153474.P18019859333621791011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016047 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153474.P18019859333621791011

/-!
# A153475: Sum of the first n even superperfect numbers (A061652).

The programs for A153475, there is no canonical definition to state claims against.
-/

/-! ## A153475.P16798820978342316020

`∑[A019279(1+n)]`
-/

namespace A153475.P16798820978342316020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019279 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153475.P16798820978342316020

/-! ## A153475.P2859144556251181836

`2*A153476(n+1)`
-/

namespace A153475.P2859144556251181836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A153476 (n + 1)

end

end A153475.P2859144556251181836

/-! ## A153475.P8802711947549127791

`∑[sqrt(A152921(n+1))]`
-/

namespace A153475.P8802711947549127791
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A152921 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153475.P8802711947549127791

/-! ## A153475.P3855001231716056499

`∑[A256438(n+1)-1]`
-/

namespace A153475.P3855001231716056499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256438 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153475.P3855001231716056499

/-! ## A153475.P4176750843369052547

`∑[2*A134708(n+1)]`
-/

namespace A153475.P4176750843369052547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A134708 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153475.P4176750843369052547

/-!
# A153476: Sum of first n even superperfect numbers A061652, divided by 2.

The programs for A153476, there is no canonical definition to state claims against.
-/

/-! ## A153476.P10310624390644801249

`A153475(n+1)/2`
-/

namespace A153476.P10310624390644801249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153475 (n + 1) : ℚ) / 2

end

end A153476.P10310624390644801249

/-! ## A153476.P4655330389266245250

`∑[A134708(1+n)]`
-/

namespace A153476.P4655330389266245250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134708 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153476.P4655330389266245250

/-! ## A153476.P11773911207664099411

`∑[sqrt(A152923(n+1))]`
-/

namespace A153476.P11773911207664099411
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A152923 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153476.P11773911207664099411

/-! ## A153476.P16709731060150051873

`∑[A134709(n+1)+1]`
-/

namespace A153476.P16709731060150051873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134709 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153476.P16709731060150051873

/-! ## A153476.P14991529558225160668

`∑[A019279(n+1)/2]`
-/

namespace A153476.P14991529558225160668
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019279 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153476.P14991529558225160668

/-!
# A153477: Primes p such that 2p+1 and 2p^2+4p+1 are also prime.

The programs for A153477, the canonical program `A153477.P5045853048162138776` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153477 has offset 1).

The definition of A153477 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153477.P5045853048162138776

`floor(p?[2*A164042(n+1)+1]/2)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A153477

/-- `floor(p?[2*A164042(n+1)+1]/2)` -/
def P5045853048162138776.Spec : Prop :=
  ∀ n, P5045853048162138776.a n = A153477 (n + 1)

theorem P5045853048162138776.correct : P5045853048162138776.Spec := by
  intro n
  simp only [A153477, Nat.add_sub_cancel]

end A153477

/-! ## A153477.P15087261304627222808

`∩[A005384(n+1), A164042(n+1)]`
-/

namespace A153477.P15087261304627222808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P15087261304627222808

namespace A153477

/-- `∩[A005384(n+1), A164042(n+1)]` -/
def P15087261304627222808.Spec : Prop :=
  ∀ n, (P15087261304627222808.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P11035536565666430324

`∩[A014109(n+1), A164042(n+1)]`
-/

namespace A153477.P11035536565666430324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P11035536565666430324

namespace A153477

/-- `∩[A014109(n+1), A164042(n+1)]` -/
def P11035536565666430324.Spec : Prop :=
  ∀ n, (P11035536565666430324.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P5632211604751864840

`∩[A054639(n+1), A164042(n+1)]`
-/

namespace A153477.P5632211604751864840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P5632211604751864840

namespace A153477

/-- `∩[A054639(n+1), A164042(n+1)]` -/
def P5632211604751864840.Spec : Prop :=
  ∀ n, (P5632211604751864840.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P6532501646257004745

`∩[A074821(n+1), A164042(n+1)]`
-/

namespace A153477.P6532501646257004745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074821 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P6532501646257004745

namespace A153477

/-- `∩[A074821(n+1), A164042(n+1)]` -/
def P6532501646257004745.Spec : Prop :=
  ∀ n, (P6532501646257004745.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P12535228527153372993

`∩[A078762(n+1), A164042(n+1)]`
-/

namespace A153477.P12535228527153372993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P12535228527153372993

namespace A153477

/-- `∩[A078762(n+1), A164042(n+1)]` -/
def P12535228527153372993.Spec : Prop :=
  ∀ n, (P12535228527153372993.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P1483900983931565338

`∩[A156541(n+1), A164042(n+1)]`
-/

namespace A153477.P1483900983931565338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156541 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P1483900983931565338

namespace A153477

/-- `∩[A156541(n+1), A164042(n+1)]` -/
def P1483900983931565338.Spec : Prop :=
  ∀ n, (P1483900983931565338.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P5736863130881754491

`∩[A164042(n+1), A246857(n+1)]`
-/

namespace A153477.P5736863130881754491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246857 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P5736863130881754491

namespace A153477

/-- `∩[A164042(n+1), A246857(n+1)]` -/
def P5736863130881754491.Spec : Prop :=
  ∀ n, (P5736863130881754491.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P5292510206396713756

`∩[A164042(n+1), A259973(n+1)]`
-/

namespace A153477.P5292510206396713756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259973 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P5292510206396713756

namespace A153477

/-- `∩[A164042(n+1), A259973(n+1)]` -/
def P5292510206396713756.Spec : Prop :=
  ∀ n, (P5292510206396713756.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P16921378236835094435

`∩[A164042(n+1), A348511(n+1)]`
-/

namespace A153477.P16921378236835094435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348511 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P16921378236835094435

namespace A153477

/-- `∩[A164042(n+1), A348511(n+1)]` -/
def P16921378236835094435.Spec : Prop :=
  ∀ n, (P16921378236835094435.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P11816243164164700985

`∩[A164042(n+1), A350230(n+1)]`
-/

namespace A153477.P11816243164164700985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350230 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P11816243164164700985

namespace A153477

/-- `∩[A164042(n+1), A350230(n+1)]` -/
def P11816243164164700985.Spec : Prop :=
  ∀ n, (P11816243164164700985.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P514890059870008313

`∩[A164042(n+1), A364926(n+1)]`
-/

namespace A153477.P514890059870008313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364926 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P514890059870008313

namespace A153477

/-- `∩[A164042(n+1), A364926(n+1)]` -/
def P514890059870008313.Spec : Prop :=
  ∀ n, (P514890059870008313.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P7814758323797911564

`∩[A164042(n+1), A074259(n)+a(n-1)]` with `a(0)=2`
-/

namespace A153477.P7814758323797911564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A074259 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P7814758323797911564

namespace A153477

/-- `∩[A164042(n+1), A074259(n)+a(n-1)]` -/
def P7814758323797911564.Spec : Prop :=
  ∀ n, (P7814758323797911564.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P3843665639690600324

`∩[A164042(n+1), A383220(n+1)]`
-/

namespace A153477.P3843665639690600324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383220 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P3843665639690600324

namespace A153477

/-- `∩[A164042(n+1), A383220(n+1)]` -/
def P3843665639690600324.Spec : Prop :=
  ∀ n, (P3843665639690600324.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P960763510832219392

`∩[A117360(n+1), A164042(n+1)]`
-/

namespace A153477.P960763510832219392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117360 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P960763510832219392

namespace A153477

/-- `∩[A117360(n+1), A164042(n+1)]` -/
def P960763510832219392.Spec : Prop :=
  ∀ n, (P960763510832219392.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P13699480018781405953

`∩[A005097(n+1), A164042(n+1)]`
-/

namespace A153477.P13699480018781405953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005097 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P13699480018781405953

namespace A153477

/-- `∩[A005097(n+1), A164042(n+1)]` -/
def P13699480018781405953.Spec : Prop :=
  ∀ n, (P13699480018781405953.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P12853259390587035002

`∩[A102781(n+1), A164042(n+1)]`
-/

namespace A153477.P12853259390587035002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102781 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P12853259390587035002

namespace A153477

/-- `∩[A102781(n+1), A164042(n+1)]` -/
def P12853259390587035002.Spec : Prop :=
  ∀ n, (P12853259390587035002.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P6622733917300530478

`∩[A139791(n+1), A164042(n+1)]`
-/

namespace A153477.P6622733917300530478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139791 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P6622733917300530478

namespace A153477

/-- `∩[A139791(n+1), A164042(n+1)]` -/
def P6622733917300530478.Spec : Prop :=
  ∀ n, (P6622733917300530478.a n : ℤ) = A153477 (n + 1)

end A153477

/-! ## A153477.P8122421204613100427

`∩[A164042(n+1), A326583(n+1)]`
-/

namespace A153477.P8122421204613100427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326583 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A153477.P8122421204613100427

namespace A153477

/-- `∩[A164042(n+1), A326583(n+1)]` -/
def P8122421204613100427.Spec : Prop :=
  ∀ n, (P8122421204613100427.a n : ℤ) = A153477 (n + 1)

end A153477

/-!
# A153478: Sum of first n isolated (or single) primes A007510.

The programs for A153478, the canonical program `A153478.P5844221331024671707` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153478 has offset 1).

The definition of A153478 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153478.P5844221331024671707

`∑[A007510(1+n)]`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A153478

/-- `∑[A007510(1+n)]` -/
def P5844221331024671707.Spec : Prop :=
  ∀ n, P5844221331024671707.a n = A153478 (n + 1)

theorem P5844221331024671707.correct : P5844221331024671707.Spec := by
  intro n
  simp only [A153478, Nat.add_sub_cancel]

end A153478

/-! ## A153478.P2836709787875975571

`∑[1+A167277(n+1)]`
-/

namespace A153478.P2836709787875975571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A167277 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P2836709787875975571

namespace A153478

/-- `∑[1+A167277(n+1)]` -/
def P2836709787875975571.Spec : Prop :=
  ∀ n, P2836709787875975571.a n = A153478 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2836709787875975571.correct : P2836709787875975571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153478] [A153478.P2836709787875975571.f1, A153478.P2836709787875975571.a, A153478.P5844221331024671707.f1, A153478.P5844221331024671707.a] [A007510, A007510.P12699692636498883418.a, A167277, A167277.P12308341413257393222.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a]

end A153478

/-! ## A153478.P11720979806232420647

`A134797(n)+a(n-1)` with `a(0)=2`
-/

namespace A153478.P11720979806232420647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A134797 n + a (n - 1)

end

end A153478.P11720979806232420647

namespace A153478

/-- `A134797(n)+a(n-1)` -/
def P11720979806232420647.Spec : Prop :=
  ∀ n, P11720979806232420647.a n = A153478 (n + 1)

end A153478

/-! ## A153478.P8953447659567435120

`∑[A167397(n+1)+1+n]`
-/

namespace A153478.P8953447659567435120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167397 (n + 1) + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P8953447659567435120

namespace A153478

/-- `∑[A167397(n+1)+1+n]` -/
def P8953447659567435120.Spec : Prop :=
  ∀ n, P8953447659567435120.a n = A153478 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8953447659567435120.correct : P8953447659567435120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153478] [A153478.P8953447659567435120.f1, A153478.P8953447659567435120.a, A153478.P5844221331024671707.f1, A153478.P5844221331024671707.a] [A007510, A007510.P12699692636498883418.a, A167397, A167397.P6695962093421447498.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A334142, A334142.P15450815124474884519.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a]

end A153478

/-! ## A153478.P14624499918562671271

`∑[A163654(n)-a(n-1)]` with `a(0)=2`
-/

namespace A153478.P14624499918562671271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A163654 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P14624499918562671271

namespace A153478

/-- `∑[A163654(n)-a(n-1)]` -/
def P14624499918562671271.Spec : Prop :=
  ∀ n, P14624499918562671271.a n = A153478 (n + 1)

end A153478

/-! ## A153478.P14214438862435646652

`∑[A164274(n+1)-A014574(n+1)]`
-/

namespace A153478.P14214438862435646652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164274 (n + 1) - A014574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P14214438862435646652

namespace A153478

/-- `∑[A164274(n+1)-A014574(n+1)]` -/
def P14214438862435646652.Spec : Prop :=
  ∀ n, P14214438862435646652.a n = A153478 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14214438862435646652.correct : P14214438862435646652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153478] [A153478.P14214438862435646652.f1, A153478.P14214438862435646652.a, A153478.P5844221331024671707.f1, A153478.P5844221331024671707.a] [A007510, A007510.P12699692636498883418.a, A014574, A014574.P4587706211531852143.a, A164274, A164274.P11426709217476400918.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, A176656, A176656.P13726643682834785047.f1, A176656.P13726643682834785047.a, A000010, A000010.P4673923239450215316.a, A063919, A063919.P11181265949704613022.a, A166597, A166597.P946268539703227290.a, A334142, A334142.P15450815124474884519.a, A000007, A000007.P6599383543502402472.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A001097, A001097.P4407188800978097637.a, A001223, A001223.P5034056745985311719.a, A003557, A003557.P6364735403900941810.a, A034460, A034460.P1958235575820581513.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a]

end A153478

/-! ## A153478.P9370341327781107381

`∑[A134797(n+1)]+2-A134797(n+1)`
-/

namespace A153478.P9370341327781107381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134797 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A134797 (n + 1))

end

end A153478.P9370341327781107381

namespace A153478

/-- `∑[A134797(n+1)]+2-A134797(n+1)` -/
def P9370341327781107381.Spec : Prop :=
  ∀ n, P9370341327781107381.a n = A153478 (n + 1)

end A153478

/-! ## A153478.P559444945122971868

`∑[p?[A167706(n+1)]]`
-/

namespace A153478.P559444945122971868
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P559444945122971868

namespace A153478

/-- `∑[p?[A167706(n+1)]]` -/
def P559444945122971868.Spec : Prop :=
  ∀ n, P559444945122971868.a n = A153478 (n + 1)

end A153478

/-! ## A153478.P6440894999875846254

`∑[p?[A062729(n+1)]]`
-/

namespace A153478.P6440894999875846254
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062729 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P6440894999875846254

namespace A153478

/-- `∑[p?[A062729(n+1)]]` -/
def P6440894999875846254.Spec : Prop :=
  ∀ n, P6440894999875846254.a n = A153478 (n + 1)

end A153478

/-! ## A153478.P13818041903007347345

`∑[p?[comp[A001097(n+1)]]]`
-/

namespace A153478.P13818041903007347345
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001097 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P13818041903007347345

namespace A153478

/-- `∑[p?[comp[A001097(n+1)]]]` -/
def P13818041903007347345.Spec : Prop :=
  ∀ n, (P13818041903007347345.a n : ℤ) = A153478 (n + 1)

end A153478

/-! ## A153478.P15790249366514396146

`∑[record[A014963(A062729(n+2))]]`
-/

namespace A153478.P15790249366514396146
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A062729 (n + 2)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153478.P15790249366514396146

namespace A153478

/-- `∑[record[A014963(A062729(n+2))]]` -/
def P15790249366514396146.Spec : Prop :=
  ∀ n, P15790249366514396146.a n = A153478 (n + 1)

end A153478

/-!
# A153479: Recursive triangular symmetrical sequence: A(n,k) := (n - k + 1)A(n - 1, k - 1) + (k)* A(n - 1, k) - (n + 1)*A(n - 2, k - 1).

The programs for A153479, there is no canonical definition to state claims against.
-/

/-! ## A153479.P18208740126456241032

`A117924(A153310(n))`
-/

namespace A153479.P18208740126456241032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117924 (A153310 n).toNat

end

end A153479.P18208740126456241032

/-! ## A153479.P11329636206169391578

`A033677(A153283(n)*A157178(n))`
-/

namespace A153479.P11329636206169391578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033677 (A153283 n * A157178 n).toNat

end

end A153479.P11329636206169391578

/-!
# A153480: a(n) = 2*prime(n)^2 - 4.

The programs for A153480, the canonical program `A153480.P7601742437354690742` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153480 has offset 0).

The definition of A153480 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*A000040(n+1)²-4` (program `A153480.P7601742437354690742`, by `A153480.P7601742437354690742.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153480.P781182470284605165

`2*A049001(n+1)`
-/

namespace A153480.P781182470284605165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049001 (n + 1)

end

end A153480.P781182470284605165

namespace A153480

/-- `2*A049001(n+1)` -/
def P781182470284605165.Spec : Prop :=
  ∀ n, P781182470284605165.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P781182470284605165.correct : P781182470284605165.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P781182470284605165.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A049001, A049001.P8777299766092042792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P7142634603020566560

`A079704(n+1)-4`
-/

namespace A153480.P7142634603020566560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079704 (n + 1) - 4

end

end A153480.P7142634603020566560

namespace A153480

/-- `A079704(n+1)-4` -/
def P7142634603020566560.Spec : Prop :=
  ∀ n, P7142634603020566560.a n = A153480 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7142634603020566560.correct : P7142634603020566560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153480] [A153480.P7142634603020566560.a, A153480.P7601742437354690742.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A079704, A079704.P2518524558801344655.a]

end A153480

/-! ## A153480.P7601742437354690742

`2*A000040(n+1)²-4`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153480

/-- `2*A000040(n+1)²-4` -/
def P7601742437354690742.Spec : Prop :=
  ∀ n, P7601742437354690742.a n = A153480 n

theorem P7601742437354690742.correct : P7601742437354690742.Spec := by
  intro n
  simp only [A153480]

end A153480

/-! ## A153480.P13663786371499665895

`A179262(1+n)-3`
-/

namespace A153480.P13663786371499665895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179262 (1 + n) - 3

end

end A153480.P13663786371499665895

namespace A153480

/-- `A179262(1+n)-3` -/
def P13663786371499665895.Spec : Prop :=
  ∀ n, P13663786371499665895.a n = A153480 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13663786371499665895.correct : P13663786371499665895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153480] [A153480.P13663786371499665895.a, A153480.P7601742437354690742.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A179262, A179262.P11823652442846910111.a]

end A153480

/-! ## A153480.P15533015185133875923

`2*(1+A182200(n+1))`
-/

namespace A153480.P15533015185133875923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (1 + A182200 (n + 1))

end

end A153480.P15533015185133875923

namespace A153480

/-- `2*(1+A182200(n+1))` -/
def P15533015185133875923.Spec : Prop :=
  ∀ n, P15533015185133875923.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P15533015185133875923.correct : P15533015185133875923.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P15533015185133875923.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A182200, A182200.P11759421930425352337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P2816577518402995052

`2*(A084920(n+1)-1)`
-/

namespace A153480.P2816577518402995052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A084920 (n + 1) - 1)

end

end A153480.P2816577518402995052

namespace A153480

/-- `2*(A084920(n+1)-1)` -/
def P2816577518402995052.Spec : Prop :=
  ∀ n, P2816577518402995052.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P2816577518402995052.correct : P2816577518402995052.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P2816577518402995052.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A084920, A084920.P13392903182497119137.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P9129313417333283665

`2*(A166010(n+1)+2)`
-/

namespace A153480.P9129313417333283665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A166010 (n + 1) + 2)

end

end A153480.P9129313417333283665

namespace A153480

/-- `2*(A166010(n+1)+2)` -/
def P9129313417333283665.Spec : Prop :=
  ∀ n, P9129313417333283665.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P9129313417333283665.correct : P9129313417333283665.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P9129313417333283665.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A166010, A166010.P2375559703123786713.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P12934431291443598844

`2*(A001248(n+1)-2)`
-/

namespace A153480.P12934431291443598844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001248 (n + 1) - 2)

end

end A153480.P12934431291443598844

namespace A153480

/-- `2*(A001248(n+1)-2)` -/
def P12934431291443598844.Spec : Prop :=
  ∀ n, P12934431291443598844.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P12934431291443598844.correct : P12934431291443598844.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P12934431291443598844.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P12343028016311149043

`2*(A066872(n+1)-3)`
-/

namespace A153480.P12343028016311149043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A066872 (n + 1) - 3)

end

end A153480.P12343028016311149043

namespace A153480

/-- `2*(A066872(n+1)-3)` -/
def P12343028016311149043.Spec : Prop :=
  ∀ n, P12343028016311149043.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P12343028016311149043.correct : P12343028016311149043.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P12343028016311149043.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A066872, A066872.P16166098773502812344.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P14751099260033964598

`2*(A061725(n+1)-4)`
-/

namespace A153480.P14751099260033964598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A061725 (n + 1) - 4)

end

end A153480.P14751099260033964598

namespace A153480

/-- `2*(A061725(n+1)-4)` -/
def P14751099260033964598.Spec : Prop :=
  ∀ n, P14751099260033964598.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P14751099260033964598.correct : P14751099260033964598.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P14751099260033964598.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A061725, A061725.P7248628641150990420.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P2357905330620938332

`A069262(n+1)/2-4`
-/

namespace A153480.P2357905330620938332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A069262 (n + 1) : ℚ) / 2 - 4

end

end A153480.P2357905330620938332

namespace A153480

/-- `A069262(n+1)/2-4` -/
def P2357905330620938332.Spec : Prop :=
  ∀ n, P2357905330620938332.a n = (A153480 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2357905330620938332.correct : P2357905330620938332.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P2357905330620938332.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P14554842971025481810

`2*(A000040(n+1)²-2)`
-/

namespace A153480.P14554842971025481810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000040 (n + 1) ^ 2 - 2)

end

end A153480.P14554842971025481810

namespace A153480

/-- `2*(A000040(n+1)²-2)` -/
def P14554842971025481810.Spec : Prop :=
  ∀ n, P14554842971025481810.a n = A153480 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14554842971025481810.correct : P14554842971025481810.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P14554842971025481810.a, A153480.P7601742437354690742.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A153480

/-! ## A153480.P1526927230780603912

`2*(A273960(n+1)²-2)`
-/

namespace A153480.P1526927230780603912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A273960 (n + 1) ^ 2 - 2)

end

end A153480.P1526927230780603912

namespace A153480

/-- `2*(A273960(n+1)²-2)` -/
def P1526927230780603912.Spec : Prop :=
  ∀ n, P1526927230780603912.a n = A153480 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1526927230780603912.correct : P1526927230780603912.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153480] [A153480.P1526927230780603912.a, A153480.P7601742437354690742.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A273960, A273960.P15155789231442252926.a]

end A153480

/-! ## A153480.P12030162087653606963

`2*(sqrt(A030514(n+1))-2)`
-/

namespace A153480.P12030162087653606963
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * (Real.sqrt (A030514 (n + 1) : ℝ) - 2)

end

end A153480.P12030162087653606963

namespace A153480

/-- `2*(sqrt(A030514(n+1))-2)` -/
def P12030162087653606963.Spec : Prop :=
  ∀ n, P12030162087653606963.a n = (A153480 n : ℝ)

end A153480

/-! ## A153480.P12303072610280087818

`2*(A182174(n+1)+n-1)`
-/

namespace A153480.P12303072610280087818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A182174 (n + 1) + ((n : ℤ) - 1))

end

end A153480.P12303072610280087818

namespace A153480

/-- `2*(A182174(n+1)+n-1)` -/
def P12303072610280087818.Spec : Prop :=
  ∀ n, P12303072610280087818.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P12303072610280087818.correct : P12303072610280087818.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P12303072610280087818.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A182174, A182174.P16448291357391898493.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P14654439510013889586

`A166010(n+1)+A001248(n+1)`
-/

namespace A153480.P14654439510013889586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166010 (n + 1) + A001248 (n + 1)

end

end A153480.P14654439510013889586

namespace A153480

/-- `A166010(n+1)+A001248(n+1)` -/
def P14654439510013889586.Spec : Prop :=
  ∀ n, P14654439510013889586.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P14654439510013889586.correct : P14654439510013889586.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P14654439510013889586.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A166010, A166010.P2375559703123786713.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P18225219027947089919

`A182200(n+1)+A084920(n+1)`
-/

namespace A153480.P18225219027947089919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182200 (n + 1) + A084920 (n + 1)

end

end A153480.P18225219027947089919

namespace A153480

/-- `A182200(n+1)+A084920(n+1)` -/
def P18225219027947089919.Spec : Prop :=
  ∀ n, P18225219027947089919.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P18225219027947089919.correct : P18225219027947089919.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P18225219027947089919.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A084920, A084920.P13392903182497119137.a, A182200, A182200.P11759421930425352337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P13576515481443662251

`A079705(n+1)-A287922(n+1)`
-/

namespace A153480.P13576515481443662251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079705 (n + 1) - A287922 (n + 1)

end

end A153480.P13576515481443662251

namespace A153480

/-- `A079705(n+1)-A287922(n+1)` -/
def P13576515481443662251.Spec : Prop :=
  ∀ n, P13576515481443662251.a n = A153480 n

end A153480

/-! ## A153480.P15023690529350758813

`A382097(n+1)-A129070(n+1)`
-/

namespace A153480.P15023690529350758813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382097 (n + 1) - A129070 (n + 1)

end

end A153480.P15023690529350758813

namespace A153480

/-- `A382097(n+1)-A129070(n+1)` -/
def P15023690529350758813.Spec : Prop :=
  ∀ n, P15023690529350758813.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P15023690529350758813.correct : P15023690529350758813.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P15023690529350758813.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129070, A129070.P1599856947045960151.a, A382097, A382097.P6504080317338827745.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-! ## A153480.P10413116082431372813

`A166010(n+1)+A000040(n+1)²`
-/

namespace A153480.P10413116082431372813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166010 (n + 1) + A000040 (n + 1) ^ 2

end

end A153480.P10413116082431372813

namespace A153480

/-- `A166010(n+1)+A000040(n+1)²` -/
def P10413116082431372813.Spec : Prop :=
  ∀ n, P10413116082431372813.a n = A153480 n

/-- Found by the tactic `unfold_references`. -/
theorem P10413116082431372813.correct : P10413116082431372813.Spec := by
  intro n
  simp only [A153480, Nat.add_sub_cancel, A153480.P10413116082431372813.a, A153480.P7601742437354690742.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A166010, A166010.P2375559703123786713.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153480

/-!
# A153481: a(n) = prime(n)^3 - 2.

The programs for A153481, the canonical program `A153481.P8415490273972627534` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153481 has offset 1).

The definition of A153481 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)^3-2` (program `A153481.P8415490273972627534`, by `A153481.P8415490273972627534.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153481.P8415490273972627534

`A000040(n+1)^3-2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153481

/-- `A000040(n+1)^3-2` -/
def P8415490273972627534.Spec : Prop :=
  ∀ n, P8415490273972627534.a n = A153481 (n + 1)

theorem P8415490273972627534.correct : P8415490273972627534.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel]

end A153481

/-! ## A153481.P358582065963150333

`A030078(1+n)-2`
-/

namespace A153481.P358582065963150333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030078 (1 + n) - 2

end

end A153481.P358582065963150333

namespace A153481

/-- `A030078(1+n)-2` -/
def P358582065963150333.Spec : Prop :=
  ∀ n, P358582065963150333.a n = A153481 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P358582065963150333.correct : P358582065963150333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153481] [A153481.P358582065963150333.a, A153481.P8415490273972627534.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030078, A030078.P13819432151207990454.a]

end A153481

/-! ## A153481.P8709967270680923318

`abs(Δ[A242188(n)])-2`
-/

namespace A153481.P8709967270680923318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242188 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n| - 2

end

end A153481.P8709967270680923318

namespace A153481

/-- `abs(Δ[A242188(n)])-2` -/
def P8709967270680923318.Spec : Prop :=
  ∀ n, P8709967270680923318.a n = A153481 (n + 1)

end A153481

/-! ## A153481.P9825200739344552043

`sqrt(A030516(n+1))-2`
-/

namespace A153481.P9825200739344552043
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A030516 (n + 1) : ℝ) - 2

end

end A153481.P9825200739344552043

namespace A153481

/-- `sqrt(A030516(n+1))-2` -/
def P9825200739344552043.Spec : Prop :=
  ∀ n, P9825200739344552043.a n = (A153481 (n + 1) : ℝ)

end A153481

/-! ## A153481.P9029838669247404951

`Δ[A007504(n)]^3-2`
-/

namespace A153481.P9029838669247404951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3 - 2

end

end A153481.P9029838669247404951

namespace A153481

/-- `Δ[A007504(n)]^3-2` -/
def P9029838669247404951.Spec : Prop :=
  ∀ n, P9029838669247404951.a n = A153481 (n + 1)

end A153481

/-! ## A153481.P13179996409083039633

`A172190(n+1)/2-2`
-/

namespace A153481.P13179996409083039633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A172190 (n + 1) : ℚ) / 2 - 2

end

end A153481.P13179996409083039633

namespace A153481

/-- `A172190(n+1)/2-2` -/
def P13179996409083039633.Spec : Prop :=
  ∀ n, P13179996409083039633.a n = (A153481 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13179996409083039633.correct : P13179996409083039633.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P13179996409083039633.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A172190, A172190.P9019848423872375971.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P5292887453411953980

`sqrt(sqrt(A030631(n+1)))-2`
-/

namespace A153481.P5292887453411953980
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A030631 (n + 1) : ℝ)) - 2

end

end A153481.P5292887453411953980

namespace A153481

/-- `sqrt(sqrt(A030631(n+1)))-2` -/
def P5292887453411953980.Spec : Prop :=
  ∀ n, P5292887453411953980.a n = (A153481 (n + 1) : ℝ)

end A153481

/-! ## A153481.P6099137836994514167

`ceil(sqrt(A138408(n+1)))-2`
-/

namespace A153481.P6099137836994514167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A138408 (n + 1) : ℝ)⌉ - 2

end

end A153481.P6099137836994514167

namespace A153481

/-- `ceil(sqrt(A138408(n+1)))-2` -/
def P6099137836994514167.Spec : Prop :=
  ∀ n, P6099137836994514167.a n = A153481 (n + 1)

end A153481

/-! ## A153481.P5259840689050201473

`A127917(n+1)+A040976(n+1)`
-/

namespace A153481.P5259840689050201473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127917 (n + 1) + A040976 (n + 1)

end

end A153481.P5259840689050201473

namespace A153481

/-- `A127917(n+1)+A040976(n+1)` -/
def P5259840689050201473.Spec : Prop :=
  ∀ n, P5259840689050201473.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5259840689050201473.correct : P5259840689050201473.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P5259840689050201473.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, A127917, A127917.P3075272387178552324.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P17054336808786454420

`A135177(n+1)+A049001(n+1)`
-/

namespace A153481.P17054336808786454420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135177 (n + 1) + A049001 (n + 1)

end

end A153481.P17054336808786454420

namespace A153481

/-- `A135177(n+1)+A049001(n+1)` -/
def P17054336808786454420.Spec : Prop :=
  ∀ n, P17054336808786454420.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17054336808786454420.correct : P17054336808786454420.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P17054336808786454420.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A049001, A049001.P8777299766092042792.a, A135177, A135177.P13258641397500885273.a, A001248, A001248.P16278241061688229202.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P3005053440765083628

`A135178(n+1)-A061725(n+1)`
-/

namespace A153481.P3005053440765083628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135178 (n + 1) - A061725 (n + 1)

end

end A153481.P3005053440765083628

namespace A153481

/-- `A135178(n+1)-A061725(n+1)` -/
def P3005053440765083628.Spec : Prop :=
  ∀ n, P3005053440765083628.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3005053440765083628.correct : P3005053440765083628.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P3005053440765083628.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A061725, A061725.P7248628641150990420.a, A135178, A135178.P2117100385622879640.a, A001248, A001248.P16278241061688229202.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P17407002192690423201

`A181150(n+1)-A113935(n+1)`
-/

namespace A153481.P17407002192690423201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181150 (n + 1) - A113935 (n + 1)

end

end A153481.P17407002192690423201

namespace A153481

/-- `A181150(n+1)-A113935(n+1)` -/
def P17407002192690423201.Spec : Prop :=
  ∀ n, P17407002192690423201.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17407002192690423201.correct : P17407002192690423201.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P17407002192690423201.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a, A181150, A181150.P17848570442886437115.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P10686537129052055097

`A006093(n+1)+A127917(n+1)-1`
-/

namespace A153481.P10686537129052055097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (A127917 (n + 1) - 1)

end

end A153481.P10686537129052055097

namespace A153481

/-- `A006093(n+1)+A127917(n+1)-1` -/
def P10686537129052055097.Spec : Prop :=
  ∀ n, P10686537129052055097.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10686537129052055097.correct : P10686537129052055097.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P10686537129052055097.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A127917, A127917.P3075272387178552324.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P11380702042367628598

`A181149(n+1)-(A060800(n+1)+1)`
-/

namespace A153481.P11380702042367628598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181149 (n + 1) - (A060800 (n + 1) + 1)

end

end A153481.P11380702042367628598

namespace A153481

/-- `A181149(n+1)-(A060800(n+1)+1)` -/
def P11380702042367628598.Spec : Prop :=
  ∀ n, P11380702042367628598.a n = A153481 (n + 1)

end A153481

/-! ## A153481.P4042828462607868974

`A036689(n+1)+A083558(n+1)-2`
-/

namespace A153481.P4042828462607868974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036689 (n + 1) + (A083558 (n + 1) - 2)

end

end A153481.P4042828462607868974

namespace A153481

/-- `A036689(n+1)+A083558(n+1)-2` -/
def P4042828462607868974.Spec : Prop :=
  ∀ n, P4042828462607868974.a n = A153481 (n + 1)

end A153481

/-! ## A153481.P8411891345682200167

`A000040(n+1)+A127917(n+1)-2`
-/

namespace A153481.P8411891345682200167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A127917 (n + 1) - 2)

end

end A153481.P8411891345682200167

namespace A153481

/-- `A000040(n+1)+A127917(n+1)-2` -/
def P8411891345682200167.Spec : Prop :=
  ∀ n, P8411891345682200167.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8411891345682200167.correct : P8411891345682200167.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P8411891345682200167.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A127917, A127917.P3075272387178552324.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P9129340739811303760

`A001248(n+1)+A135177(n+1)-2`
-/

namespace A153481.P9129340739811303760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (n + 1) + (A135177 (n + 1) - 2)

end

end A153481.P9129340739811303760

namespace A153481

/-- `A001248(n+1)+A135177(n+1)-2` -/
def P9129340739811303760.Spec : Prop :=
  ∀ n, P9129340739811303760.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9129340739811303760.correct : P9129340739811303760.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P9129340739811303760.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A135177, A135177.P13258641397500885273.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P13222041233226257730

`A135178(n+1)-(A001248(n+1)+2)`
-/

namespace A153481.P13222041233226257730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135178 (n + 1) - (A001248 (n + 1) + 2)

end

end A153481.P13222041233226257730

namespace A153481

/-- `A135178(n+1)-(A001248(n+1)+2)` -/
def P13222041233226257730.Spec : Prop :=
  ∀ n, P13222041233226257730.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13222041233226257730.correct : P13222041233226257730.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P13222041233226257730.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a, A135178, A135178.P2117100385622879640.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P9027262083101665753

`A030514(n+1)-(A138403(n+1)+2)`
-/

namespace A153481.P9027262083101665753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030514 (n + 1) - (A138403 (n + 1) + 2)

end

end A153481.P9027262083101665753

namespace A153481

/-- `A030514(n+1)-(A138403(n+1)+2)` -/
def P9027262083101665753.Spec : Prop :=
  ∀ n, P9027262083101665753.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9027262083101665753.correct : P9027262083101665753.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P9027262083101665753.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030514, A030514.P11974636125371552077.a, A138403, A138403.P9837002245501069480.a, A030078, A030078.P13819432151207990454.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P11407122893912724913

`A030516(n+1)-(A138410(n+1)+2)`
-/

namespace A153481.P11407122893912724913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030516 (n + 1) - (A138410 (n + 1) + 2)

end

end A153481.P11407122893912724913

namespace A153481

/-- `A030516(n+1)-(A138410(n+1)+2)` -/
def P11407122893912724913.Spec : Prop :=
  ∀ n, P11407122893912724913.a n = A153481 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11407122893912724913.correct : P11407122893912724913.Spec := by
  intro n
  simp only [A153481, Nat.add_sub_cancel, A153481.P11407122893912724913.a, A153481.P8415490273972627534.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030516, A030516.P1711246340231228216.a, A138410, A138410.P12107948146534111339.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153481

/-! ## A153481.P14031116265884037959

`p?[comp[n²]]^3-2`
-/

namespace A153481.P14031116265884037959
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 3 : ℤ) - 2

end

end A153481.P14031116265884037959

namespace A153481

/-- `p?[comp[n²]]^3-2` -/
def P14031116265884037959.Spec : Prop :=
  ∀ n, P14031116265884037959.a n = A153481 (n + 1)

end A153481

/-!
# A153482: a(n) = prime(n)^4 - 8.

The programs for A153482, the canonical program `A153482.P6295298797751901056` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153482 has offset 1).

The definition of A153482 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)^4-8` (program `A153482.P6295298797751901056`, by `A153482.P6295298797751901056.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153482.P6295298797751901056

`A000040(n+1)^4-8`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153482

/-- `A000040(n+1)^4-8` -/
def P6295298797751901056.Spec : Prop :=
  ∀ n, P6295298797751901056.a n = A153482 (n + 1)

theorem P6295298797751901056.correct : P6295298797751901056.Spec := by
  intro n
  simp only [A153482, Nat.add_sub_cancel]

end A153482

/-! ## A153482.P6508216157829014742

`A030514(1+n)-8`
-/

namespace A153482.P6508216157829014742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030514 (1 + n) - 8

end

end A153482.P6508216157829014742

namespace A153482

/-- `A030514(1+n)-8` -/
def P6508216157829014742.Spec : Prop :=
  ∀ n, P6508216157829014742.a n = A153482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6508216157829014742.correct : P6508216157829014742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153482] [A153482.P6508216157829014742.a, A153482.P6295298797751901056.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A030514, A030514.P11974636125371552077.a]

end A153482

/-! ## A153482.P7431285560500792508

`A001248(1+n)²-8`
-/

namespace A153482.P7431285560500792508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (1 + n) ^ 2 - 8

end

end A153482.P7431285560500792508

namespace A153482

/-- `A001248(1+n)²-8` -/
def P7431285560500792508.Spec : Prop :=
  ∀ n, P7431285560500792508.a n = A153482 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7431285560500792508.correct : P7431285560500792508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153482] [A153482.P7431285560500792508.a, A153482.P6295298797751901056.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A153482

/-! ## A153482.P15349269136648255064

`Δ[A008348(n)]²²-8`
-/

namespace A153482.P15349269136648255064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) ^ 2) ^ 2 - 8

end

end A153482.P15349269136648255064

namespace A153482

/-- `Δ[A008348(n)]²²-8` -/
def P15349269136648255064.Spec : Prop :=
  ∀ n, P15349269136648255064.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P8733185294014740838

`Δ[A309222(n)]²²-8`
-/

namespace A153482.P8733185294014740838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) ^ 2) ^ 2 - 8

end

end A153482.P8733185294014740838

namespace A153482

/-- `Δ[A309222(n)]²²-8` -/
def P8733185294014740838.Spec : Prop :=
  ∀ n, P8733185294014740838.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P4860187815003646589

`(A040976(n+1)+2)²²-8`
-/

namespace A153482.P4860187815003646589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((A040976 (n + 1) + 2) ^ 2) ^ 2 - 8

end

end A153482.P4860187815003646589

namespace A153482

/-- `(A040976(n+1)+2)²²-8` -/
def P4860187815003646589.Spec : Prop :=
  ∀ n, P4860187815003646589.a n = A153482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4860187815003646589.correct : P4860187815003646589.Spec := by
  intro n
  simp only [A153482, Nat.add_sub_cancel, A153482.P4860187815003646589.a, A153482.P6295298797751901056.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153482

/-! ## A153482.P13002450028300081987

`A049001(n+1)+A061725(n+1)*A182200(n+1)`
-/

namespace A153482.P13002450028300081987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049001 (n + 1) + A061725 (n + 1) * A182200 (n + 1)

end

end A153482.P13002450028300081987

namespace A153482

/-- `A049001(n+1)+A061725(n+1)*A182200(n+1)` -/
def P13002450028300081987.Spec : Prop :=
  ∀ n, P13002450028300081987.a n = A153482 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13002450028300081987.correct : P13002450028300081987.Spec := by
  intro n
  simp only [A153482, Nat.add_sub_cancel, A153482.P13002450028300081987.a, A153482.P6295298797751901056.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A049001, A049001.P8777299766092042792.a, A061725, A061725.P7248628641150990420.a, A182200, A182200.P11759421930425352337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153482

/-! ## A153482.P14108306291925065164

`Δ[A024525(n)]²-8`
-/

namespace A153482.P14108306291925065164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024525 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - 8

end

end A153482.P14108306291925065164

namespace A153482

/-- `Δ[A024525(n)]²-8` -/
def P14108306291925065164.Spec : Prop :=
  ∀ n, P14108306291925065164.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P2307065077696379738

`A280076(2+n)²-8`
-/

namespace A153482.P2307065077696379738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280076 (2 + n) ^ 2 - 8

end

end A153482.P2307065077696379738

namespace A153482

/-- `A280076(2+n)²-8` -/
def P2307065077696379738.Spec : Prop :=
  ∀ n, P2307065077696379738.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P7123144761898191188

`record[A006530(n+2)^4-8]`
-/

namespace A153482.P7123144761898191188
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) ^ 4 - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153482.P7123144761898191188

namespace A153482

/-- `record[A006530(n+2)^4-8]` -/
def P7123144761898191188.Spec : Prop :=
  ∀ n, P7123144761898191188.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P7718494100523722093

`record[A020639(n+2)^4-8]`
-/

namespace A153482.P7718494100523722093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) ^ 4 - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A153482.P7718494100523722093

namespace A153482

/-- `record[A020639(n+2)^4-8]` -/
def P7718494100523722093.Spec : Prop :=
  ∀ n, P7718494100523722093.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P11288848793938488414

`record[(A000010(n+1)+1)²]²-8`
-/

namespace A153482.P11288848793938488414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2 - 8

end

end A153482.P11288848793938488414

namespace A153482

/-- `record[(A000010(n+1)+1)²]²-8` -/
def P11288848793938488414.Spec : Prop :=
  ∀ n, P11288848793938488414.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P13310143802439225482

`(eq[1, A001222(n+1)]+1)²²-8`
-/

namespace A153482.P13310143802439225482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2) ^ 2 : ℤ) - 8

end

end A153482.P13310143802439225482

namespace A153482

/-- `(eq[1, A001222(n+1)]+1)²²-8` -/
def P13310143802439225482.Spec : Prop :=
  ∀ n, P13310143802439225482.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P6270158758258502046

`(eq[2, A000005(n+1)]+1)²²-8`
-/

namespace A153482.P6270158758258502046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) ^ 2) ^ 2 : ℤ) - 8

end

end A153482.P6270158758258502046

namespace A153482

/-- `(eq[2, A000005(n+1)]+1)²²-8` -/
def P6270158758258502046.Spec : Prop :=
  ∀ n, P6270158758258502046.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P15626649279123146726

`(lt[A001222(n+2), 2]+2)²²-8`
-/

namespace A153482.P15626649279123146726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2) ^ 2) ^ 2 : ℤ) - 8

end

end A153482.P15626649279123146726

namespace A153482

/-- `(lt[A001222(n+2), 2]+2)²²-8` -/
def P15626649279123146726.Spec : Prop :=
  ∀ n, P15626649279123146726.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P11520115551720071885

`(lt[A000005(n+2), 3]+2)²²-8`
-/

namespace A153482.P11520115551720071885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2) ^ 2) ^ 2 : ℤ) - 8

end

end A153482.P11520115551720071885

namespace A153482

/-- `(lt[A000005(n+2), 3]+2)²²-8` -/
def P11520115551720071885.Spec : Prop :=
  ∀ n, P11520115551720071885.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P3637204306868772287

`(lt[n, A000010(n+2)]+2)²²-8`
-/

namespace A153482.P3637204306868772287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 2) ^ 2) ^ 2 : ℤ) - 8

end

end A153482.P3637204306868772287

namespace A153482

/-- `(lt[n, A000010(n+2)]+2)²²-8` -/
def P3637204306868772287.Spec : Prop :=
  ∀ n, P3637204306868772287.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P9936452308644341697

`A033476(2*n)²-8`
-/

namespace A153482.P9936452308644341697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033476 (2 * n) ^ 2 - 8

end

end A153482.P9936452308644341697

namespace A153482

/-- `A033476(2*n)²-8` -/
def P9936452308644341697.Spec : Prop :=
  ∀ n, P9936452308644341697.a n = A153482 (n + 1)

end A153482

/-! ## A153482.P16863986994821876246

`A079142(3*n)²-8`
-/

namespace A153482.P16863986994821876246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079142 (3 * n) ^ 2 - 8

end

end A153482.P16863986994821876246

namespace A153482

/-- `A079142(3*n)²-8` -/
def P16863986994821876246.Spec : Prop :=
  ∀ n, P16863986994821876246.a n = A153482 (n + 1)

end A153482

/-!
# A153483: a(n) = prime(n)^4 - 32.

The programs for A153483, the canonical program `A153483.P8337830714113877736` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153483 has offset 1).

The definition of A153483 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)^4-32` (program `A153483.P8337830714113877736`, by `A153483.P8337830714113877736.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153483.P8337830714113877736

`A000040(n+1)^4-32`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153483

/-- `A000040(n+1)^4-32` -/
def P8337830714113877736.Spec : Prop :=
  ∀ n, P8337830714113877736.a n = A153483 (n + 1)

theorem P8337830714113877736.correct : P8337830714113877736.Spec := by
  intro n
  simp only [A153483, Nat.add_sub_cancel]

end A153483

/-! ## A153483.P13287958851778650725

`A030514(n+1)-32`
-/

namespace A153483.P13287958851778650725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030514 (n + 1) - 32

end

end A153483.P13287958851778650725

namespace A153483

/-- `A030514(n+1)-32` -/
def P13287958851778650725.Spec : Prop :=
  ∀ n, P13287958851778650725.a n = A153483 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P13287958851778650725.correct : P13287958851778650725.Spec := by
  sequence_tactic Tactics.offset_window_closers [A153483] [A153483.P13287958851778650725.a, A153483.P8337830714113877736.a] []

end A153483

/-! ## A153483.P8438757384052943333

`A001248(1+n)²-32`
-/

namespace A153483.P8438757384052943333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (1 + n) ^ 2 - 32

end

end A153483.P8438757384052943333

namespace A153483

/-- `A001248(1+n)²-32` -/
def P8438757384052943333.Spec : Prop :=
  ∀ n, P8438757384052943333.a n = A153483 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8438757384052943333.correct : P8438757384052943333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153483] [A153483.P8438757384052943333.a, A153483.P8337830714113877736.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A153483

/-! ## A153483.P18252969839363730859

`Δ[A008348(n)]²²-32`
-/

namespace A153483.P18252969839363730859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) ^ 2) ^ 2 - 32

end

end A153483.P18252969839363730859

namespace A153483

/-- `Δ[A008348(n)]²²-32` -/
def P18252969839363730859.Spec : Prop :=
  ∀ n, P18252969839363730859.a n = A153483 (n + 1)

end A153483

/-! ## A153483.P12861507094813375102

`(A006093(n+1)+1)²²-32`
-/

namespace A153483.P12861507094813375102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((A006093 (n + 1) + 1) ^ 2) ^ 2 - 32

end

end A153483.P12861507094813375102

namespace A153483

/-- `(A006093(n+1)+1)²²-32` -/
def P12861507094813375102.Spec : Prop :=
  ∀ n, P12861507094813375102.a n = A153483 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12861507094813375102.correct : P12861507094813375102.Spec := by
  intro n
  simp only [A153483, Nat.add_sub_cancel, A153483.P12861507094813375102.a, A153483.P8337830714113877736.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A153483

/-! ## A153483.P11075299353291064203

`A008578(n+2)²²-32`
-/

namespace A153483.P11075299353291064203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008578 (n + 2) ^ 2) ^ 2 - 32

end

end A153483.P11075299353291064203

namespace A153483

/-- `A008578(n+2)²²-32` -/
def P11075299353291064203.Spec : Prop :=
  ∀ n, P11075299353291064203.a n = A153483 (n + 1)

end A153483

/-! ## A153483.P5257166552475845959

`p?[comp[n²]]²²-32`
-/

namespace A153483.P5257166552475845959
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) ^ 2) ^ 2 : ℤ) - 32

end

end A153483.P5257166552475845959

namespace A153483

/-- `p?[comp[n²]]²²-32` -/
def P5257166552475845959.Spec : Prop :=
  ∀ n, P5257166552475845959.a n = A153483 (n + 1)

end A153483

/-!
# A153484: a(n) = prime(n)^5 - 128.

The programs for A153484, the canonical program `A153484.P16406118346395983638` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153484 has offset 1).

The definition of A153484 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)^5-128` (program `A153484.P16406118346395983638`, by `A153484.P16406118346395983638.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153484.P16406118346395983638

`A000040(n+1)^5-128`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153484

/-- `A000040(n+1)^5-128` -/
def P16406118346395983638.Spec : Prop :=
  ∀ n, P16406118346395983638.a n = A153484 (n + 1)

theorem P16406118346395983638.correct : P16406118346395983638.Spec := by
  intro n
  simp only [A153484, Nat.add_sub_cancel]

end A153484

/-! ## A153484.P5532742015635711719

`Δ[A007504(n)]^5-128`
-/

namespace A153484.P5532742015635711719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 5 - 128

end

end A153484.P5532742015635711719

namespace A153484

/-- `Δ[A007504(n)]^5-128` -/
def P5532742015635711719.Spec : Prop :=
  ∀ n, P5532742015635711719.a n = A153484 (n + 1)

end A153484

/-! ## A153484.P5363183946755065559

`A050997(1+n)-16*16/2`
-/

namespace A153484.P5363183946755065559
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050997 (1 + n) : ℚ) - 16 * ((16 : ℚ) / 2)

end

end A153484.P5363183946755065559

namespace A153484

/-- `A050997(1+n)-16*16/2` -/
def P5363183946755065559.Spec : Prop :=
  ∀ n, P5363183946755065559.a n = (A153484 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5363183946755065559.correct : P5363183946755065559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153484] [A153484.P5363183946755065559.a, A153484.P16406118346395983638.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A050997, A050997.P5231147570234137425.a]

end A153484

/-! ## A153484.P13783606090328321746

`A000584(A000040(1+n))-128`
-/

namespace A153484.P13783606090328321746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 (A000040 (1 + n)).toNat - 128

end

end A153484.P13783606090328321746

namespace A153484

/-- `A000584(A000040(1+n))-128` -/
def P13783606090328321746.Spec : Prop :=
  ∀ n, P13783606090328321746.a n = A153484 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13783606090328321746.correct : P13783606090328321746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153484] [A153484.P13783606090328321746.a, A153484.P16406118346395983638.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000584, A000584.P5477385692209315495.a]

end A153484

/-! ## A153484.P3763675331116636682

`A138404(n+1)+A000040(n+1)-A368170(A179664(2*(n+1)))`
-/

namespace A153484.P3763675331116636682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138404 (n + 1) + A000040 (n + 1) - A368170 (A179664 (2 * (n + 1))).toNat

end

end A153484.P3763675331116636682

namespace A153484

/-- `A138404(n+1)+A000040(n+1)-A368170(A179664(2*(n+1)))` -/
def P3763675331116636682.Spec : Prop :=
  ∀ n, P3763675331116636682.a n = A153484 (n + 1)

end A153484

/-!
# A153485: Sum of all aliquot divisors of all positive integers <= n.

The programs for A153485, the canonical program `A153485.P1399869421749084233` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153485 has offset 1).

The definition of A153485 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A004125, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A153485.P1399869421749084233

`A000217(n)-A004125(n+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A153485

/-- `A000217(n)-A004125(n+1)` -/
def P1399869421749084233.Spec : Prop :=
  ∀ n, P1399869421749084233.a n = A153485 (n + 1)

theorem P1399869421749084233.correct : P1399869421749084233.Spec := by
  intro n
  simp only [A153485, Nat.add_sub_cancel]

end A153485

/-! ## A153485.P3447421852571176129

`A024916(n+1)-A000217(n+1)`
-/

namespace A153485.P3447421852571176129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024916 (n + 1) - A000217 (n + 1)

end

end A153485.P3447421852571176129

namespace A153485

/-- `A024916(n+1)-A000217(n+1)` -/
def P3447421852571176129.Spec : Prop :=
  ∀ n, P3447421852571176129.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P11364181249463756576

`A244048(n+2)`
-/

namespace A153485.P11364181249463756576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244048 (n + 2)

end

end A153485.P11364181249463756576

namespace A153485

/-- `A244048(n+2)` -/
def P11364181249463756576.Spec : Prop :=
  ∀ n, P11364181249463756576.a n = A153485 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11364181249463756576.correct : P11364181249463756576.Spec := by
  sequence_tactic Tactics.window7_closers_references [A153485] [A153485.P11364181249463756576.a, A153485.P1399869421749084233.a] [A000217, A000217.P10269402890581615239.a, A004125, A004125.P17154347137318566864.a, A244048, A244048.P6865276920681536651.a, A024816, A024816.P7425508905437877161.f1, A024816.P7425508905437877161.f2, A024816.P7425508905437877161.a, A111490, A111490.P12273219940558635463.f2, A111490.P12273219940558635463.f1, A111490.P12273219940558635463.a]

end A153485

/-! ## A153485.P10761176009901718485

`A024816(n+2)-A004125(n+2)`
-/

namespace A153485.P10761176009901718485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024816 (n + 2) - A004125 (n + 2)

end

end A153485.P10761176009901718485

namespace A153485

/-- `A024816(n+2)-A004125(n+2)` -/
def P10761176009901718485.Spec : Prop :=
  ∀ n, P10761176009901718485.a n = A153485 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10761176009901718485.correct : P10761176009901718485.Spec := by
  sequence_tactic Tactics.window7_closers_references [A153485] [A153485.P10761176009901718485.a, A153485.P1399869421749084233.a] [A000217, A000217.P10269402890581615239.a, A004125, A004125.P17154347137318566864.a, A024816, A024816.P7425508905437877161.f1, A024816.P7425508905437877161.f2, A024816.P7425508905437877161.a, A111490, A111490.P12273219940558635463.f2, A111490.P12273219940558635463.f1, A111490.P12273219940558635463.a]

end A153485

/-! ## A153485.P1699235174218582829

`∑{#}[n, (#+1)*floor((n+1-(#+1))/(#+1))]`
-/

namespace A153485.P1699235174218582829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * ⌊((n + 1 : ℤ) - (k + 1 : ℤ) : ℚ) / (k + 1 : ℚ)⌋

end

end A153485.P1699235174218582829

namespace A153485

/-- `∑{#}[n, (#+1)*floor((n+1-(#+1))/(#+1))]` -/
def P1699235174218582829.Spec : Prop :=
  ∀ n, P1699235174218582829.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P1134470860682423167

`∑[∑[Δ[∑{d}[n, #]]-1]]`
-/

namespace A153485.P1134470860682423167
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f4 n), d

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P1134470860682423167

namespace A153485

/-- `∑[∑[Δ[∑{d}[n, #]]-1]]` -/
def P1134470860682423167.Spec : Prop :=
  ∀ n, P1134470860682423167.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P8247883822380734953

`∑[∑{d}[n+1, #]-(n+1)]`
-/

namespace A153485.P8247883822380734953
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P8247883822380734953

namespace A153485

/-- `∑[∑{d}[n+1, #]-(n+1)]` -/
def P8247883822380734953.Spec : Prop :=
  ∀ n, P8247883822380734953.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P12179580730545935139

`∑[∑{d}[n+1, #%(n+1)]]`
-/

namespace A153485.P12179580730545935139
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P12179580730545935139

namespace A153485

/-- `∑[∑{d}[n+1, #%(n+1)]]` -/
def P12179580730545935139.Spec : Prop :=
  ∀ n, (P12179580730545935139.a n : ℤ) = A153485 (n + 1)

end A153485

/-! ## A153485.P15291798554328213634

`∑{d}[n+1, #]+a(n-1)-(n+1)` with `a(0)=0`
-/

namespace A153485.P15291798554328213634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) + (a (n - 1) - (n + 1 : ℤ))

end

end A153485.P15291798554328213634

namespace A153485

/-- `∑{d}[n+1, #]+a(n-1)-(n+1)` -/
def P15291798554328213634.Spec : Prop :=
  ∀ n, P15291798554328213634.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P18300238854755561525

`∑[A001065(n+1)]`
-/

namespace A153485.P18300238854755561525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P18300238854755561525

namespace A153485

/-- `∑[A001065(n+1)]` -/
def P18300238854755561525.Spec : Prop :=
  ∀ n, P18300238854755561525.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P14404793829622991879

`A244049(n+1)+n`
-/

namespace A153485.P14404793829622991879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244049 (n + 1) + (n : ℤ)

end

end A153485.P14404793829622991879

namespace A153485

/-- `A244049(n+1)+n` -/
def P14404793829622991879.Spec : Prop :=
  ∀ n, P14404793829622991879.a n = A153485 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14404793829622991879.correct : P14404793829622991879.Spec := by
  intro n
  simp only [A153485, Nat.add_sub_cancel, A153485.P14404793829622991879.a, A153485.P1399869421749084233.a, A000217, A000217.P10269402890581615239.a, A004125, A004125.P17154347137318566864.a, A244049, A244049.P15221357512083652868.a, A111490, A111490.P12273219940558635463.f2, A111490.P12273219940558635463.f1, A111490.P12273219940558635463.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153485

/-! ## A153485.P9100264003631495778

`∑[A173455(n+1)]-1`
-/

namespace A153485.P9100264003631495778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173455 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A153485.P9100264003631495778

namespace A153485

/-- `∑[A173455(n+1)]-1` -/
def P9100264003631495778.Spec : Prop :=
  ∀ n, P9100264003631495778.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P7322508688361119812

`∑[A091818(n+1)/2]`
-/

namespace A153485.P7322508688361119812
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091818 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P7322508688361119812

namespace A153485

/-- `∑[A091818(n+1)/2]` -/
def P7322508688361119812.Spec : Prop :=
  ∀ n, P7322508688361119812.a n = (A153485 (n + 1) : ℚ)

end A153485

/-! ## A153485.P17320355292548545023

`∑[A048050(n+1)]+n`
-/

namespace A153485.P17320355292548545023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048050 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A153485.P17320355292548545023

namespace A153485

/-- `∑[A048050(n+1)]+n` -/
def P17320355292548545023.Spec : Prop :=
  ∀ n, P17320355292548545023.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P14136143340325244777

`∑[A237588(n+1)+n]`
-/

namespace A153485.P14136143340325244777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237588 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P14136143340325244777

namespace A153485

/-- `∑[A237588(n+1)+n]` -/
def P14136143340325244777.Spec : Prop :=
  ∀ n, P14136143340325244777.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P9338085253881245095

`∑[n]-A004125(n+1)`
-/

namespace A153485.P9338085253881245095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A004125 (n + 1)

end

end A153485.P9338085253881245095

namespace A153485

/-- `∑[n]-A004125(n+1)` -/
def P9338085253881245095.Spec : Prop :=
  ∀ n, P9338085253881245095.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P16878620565984092094

`∑[A039653(n+1)-n]`
-/

namespace A153485.P16878620565984092094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039653 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P16878620565984092094

namespace A153485

/-- `∑[A039653(n+1)-n]` -/
def P16878620565984092094.Spec : Prop :=
  ∀ n, P16878620565984092094.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P8780103603355876769

`∑[n-A235796(n+1)]`
-/

namespace A153485.P8780103603355876769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A235796 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P8780103603355876769

namespace A153485

/-- `∑[n-A235796(n+1)]` -/
def P8780103603355876769.Spec : Prop :=
  ∀ n, P8780103603355876769.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P2351490310347463648

`∑[∑[A340793(n+1)-1]]`
-/

namespace A153485.P2351490310347463648
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340793 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P2351490310347463648

namespace A153485

/-- `∑[∑[A340793(n+1)-1]]` -/
def P2351490310347463648.Spec : Prop :=
  ∀ n, P2351490310347463648.a n = A153485 (n + 1)

end A153485

/-! ## A153485.P17618904636829559067

`∑[∑[n]-A024816(n+1)]`
-/

namespace A153485.P17618904636829559067
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A024816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153485.P17618904636829559067

namespace A153485

/-- `∑[∑[n]-A024816(n+1)]` -/
def P17618904636829559067.Spec : Prop :=
  ∀ n, P17618904636829559067.a n = A153485 (n + 1)

end A153485

/-!
# A153486: a(n) = prime(n)^6 - 512.

The programs for A153486, the canonical program `A153486.P16414506602923300769` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153486 has offset 1).

The definition of A153486 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)^6-512` (program `A153486.P16414506602923300769`, by `A153486.P16414506602923300769.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A153486.P16414506602923300769

`A000040(n+1)^6-512`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153486

/-- `A000040(n+1)^6-512` -/
def P16414506602923300769.Spec : Prop :=
  ∀ n, P16414506602923300769.a n = A153486 (n + 1)

theorem P16414506602923300769.correct : P16414506602923300769.Spec := by
  intro n
  simp only [A153486, Nat.add_sub_cancel]

end A153486

/-! ## A153486.P2195823545550157244

`A030516(n+1)-512`
-/

namespace A153486.P2195823545550157244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030516 (n + 1) - 512

end

end A153486.P2195823545550157244

namespace A153486

/-- `A030516(n+1)-512` -/
def P2195823545550157244.Spec : Prop :=
  ∀ n, P2195823545550157244.a n = A153486 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2195823545550157244.correct : P2195823545550157244.Spec := by
  sequence_tactic Tactics.offset_window_closers [A153486] [A153486.P2195823545550157244.a, A153486.P16414506602923300769.a] []

end A153486

/-! ## A153486.P9955110365405813446

`A001248(1+n)^3-512`
-/

namespace A153486.P9955110365405813446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (1 + n) ^ 3 - 512

end

end A153486.P9955110365405813446

namespace A153486

/-- `A001248(1+n)^3-512` -/
def P9955110365405813446.Spec : Prop :=
  ∀ n, P9955110365405813446.a n = A153486 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9955110365405813446.correct : P9955110365405813446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153486] [A153486.P9955110365405813446.a, A153486.P16414506602923300769.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001248, A001248.P16278241061688229202.a]

end A153486

/-! ## A153486.P11899273645816446634

`A001014(A000040(1+n))-512`
-/

namespace A153486.P11899273645816446634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001014 (A000040 (1 + n)).toNat - 512

end

end A153486.P11899273645816446634

namespace A153486

/-- `A001014(A000040(1+n))-512` -/
def P11899273645816446634.Spec : Prop :=
  ∀ n, P11899273645816446634.a n = A153486 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11899273645816446634.correct : P11899273645816446634.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A153486] [A153486.P11899273645816446634.a, A153486.P16414506602923300769.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001014, A001014.P10270364271630987481.a]

end A153486

/-!
# A153487: Sum of first n perfect numbers A000396, divided by 2.

The programs for A153487, there is no canonical definition to state claims against.
-/

/-! ## A153487.P18316128292094938066

`A092336(n+1)/2`
-/

namespace A153487.P18316128292094938066
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092336 (n + 1) : ℚ) / 2

end

end A153487.P18316128292094938066

/-! ## A153487.P7942013931658090786

`∑[A133028(1+n)]`
-/

namespace A153487.P7942013931658090786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133028 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153487.P7942013931658090786

/-! ## A153487.P10862999134693243689

`∑[A133067(n+1)+1]`
-/

namespace A153487.P10862999134693243689
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133067 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153487.P10862999134693243689

/-! ## A153487.P3080726741601994185

`∑[A000396(1+n)/2]`
-/

namespace A153487.P3080726741601994185
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000396 (1 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153487.P3080726741601994185

/-! ## A153487.P17973097627432215608

`∑[A139256(n+1)/4]`
-/

namespace A153487.P17973097627432215608
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139256 (n + 1) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A153487.P17973097627432215608

/-!
# A153488: Triangle T(n, k) = prime(n)^k - 2^(2*k-3) with T(n, 1) = prime(n), read by rows.

The programs for A153488, there is no canonical definition to state claims against.
-/

/-! ## A153488.P601249109768230927

`A038568(2*A033467(n))`
-/

namespace A153488.P601249109768230927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038568 (2 * A033467 n).toNat

end

end A153488.P601249109768230927

/-! ## A153488.P3834129340515248866

`A274640(or(n, A002387(2*n)))`
-/

namespace A153488.P3834129340515248866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274640 (Int.lor (n : ℤ) (A002387 (2 * n))).toNat

end

end A153488.P3834129340515248866

/-!
# A153489: Triangular recursive sequence: a(n,k)=(n - k + 1)A(n - 1, k - 1) + (k)* A(n - 1, k) - 18*A(n - 2, k - 1).

The programs for A153489, there is no canonical definition to state claims against.
-/

/-! ## A153489.P5339845336983991714

`A375814(A153759(n+1))`
-/

namespace A153489.P5339845336983991714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375814 (A153759 (n + 1)).toNat

end

end A153489.P5339845336983991714

/-! ## A153489.P11674448780044079710

`xor(A002262(A174921(n)), A153310(n))`
-/

namespace A153489.P11674448780044079710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002262 (A174921 n).toNat) (A153310 n)

end

end A153489.P11674448780044079710

/-! ## A153489.P12138859261276162408

`xor(A153283(n), A335681(A176560(n)))`
-/

namespace A153489.P12138859261276162408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A153283 n) (A335681 (A176560 n).toNat)

end

end A153489.P12138859261276162408

/-! ## A153489.P2512058063651624214

`xor(A153288(n), A335681(A176560(n)))`
-/

namespace A153489.P2512058063651624214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A153288 n) (A335681 (A176560 n).toNat)

end

end A153489.P2512058063651624214

/-! ## A153489.P16898953208164091064

`xor(A153311(n), A335681(A176560(n)))`
-/

namespace A153489.P16898953208164091064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A153311 n) (A335681 (A176560 n).toNat)

end

end A153489.P16898953208164091064

/-!
# A153490: Sierpinski carpet, read by antidiagonals.

The programs for A153490, there is no canonical definition to state claims against.
-/

/-! ## A153490.P1772873930919777052

`row(A211312(n))`
-/

namespace A153490.P1772873930919777052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A211312 n).toNat

end

end A153490.P1772873930919777052

/-! ## A153490.P2243234203994994967

`A008288(n)²%3`
-/

namespace A153490.P2243234203994994967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008288 n ^ 2) 3

end

end A153490.P2243234203994994967

/-! ## A153490.P15971115030583240815

`A059474(n)²%3`
-/

namespace A153490.P15971115030583240815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059474 n ^ 2) 3

end

end A153490.P15971115030583240815

/-! ## A153490.P3640650447108629274

`A059576(n)²%3`
-/

namespace A153490.P3640650447108629274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A059576 n ^ 2) 3

end

end A153490.P3640650447108629274

/-! ## A153490.P10738970447925894608

`A081579(n)²%3`
-/

namespace A153490.P10738970447925894608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081579 n ^ 2) 3

end

end A153490.P10738970447925894608

/-! ## A153490.P7366907198962274919

`A081582(n)²%3`
-/

namespace A153490.P7366907198962274919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A081582 n ^ 2) 3

end

end A153490.P7366907198962274919

/-! ## A153490.P4177080976141219484

`A098593(n)²%3`
-/

namespace A153490.P4177080976141219484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A098593 n ^ 2) 3

end

end A153490.P4177080976141219484

/-! ## A153490.P4126427711538672875

`A108625(n)²%3`
-/

namespace A153490.P4126427711538672875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A108625 n ^ 2) 3

end

end A153490.P4126427711538672875

/-! ## A153490.P10183868349829531420

`dr(A047671(n+1))%2`
-/

namespace A153490.P10183868349829531420
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A047671 (n + 1)) % 2

end

end A153490.P10183868349829531420

/-! ## A153490.P13907375844631960035

`A049600(comp[∑[n]])²%3`
-/

namespace A153490.P13907375844631960035
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049600 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 2) 3

end

end A153490.P13907375844631960035

/-!
# A153491: Triangle T(n,m)= 11*binomial(n,k) - 8 read by rows, 0<=k<=n.

The programs for A153491, the canonical program `A153491.P5433564092227727412` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153491 has offset 0).

The definition of A153491 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153491.P3086446538969275706

`11*C(row(n), col(n))-8`
-/

namespace A153491.P3086446538969275706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - 8

end

end A153491.P3086446538969275706

namespace A153491

/-- `11*C(row(n), col(n))-8` -/
def P3086446538969275706.Spec : Prop :=
  ∀ n, P3086446538969275706.a n = A153491 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3086446538969275706.correct : P3086446538969275706.Spec := by
  sequence_tactic Tactics.offset_window_closers [A153491] [A153491.P3086446538969275706.a, A153491.P5433564092227727412.a] []

end A153491

/-! ## A153491.P13138573609797347588

`11*A014473(n)+3`
-/

namespace A153491.P13138573609797347588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A014473 n + 3

end

end A153491.P13138573609797347588

namespace A153491

/-- `11*A014473(n)+3` -/
def P13138573609797347588.Spec : Prop :=
  ∀ n, P13138573609797347588.a n = A153491 n

end A153491

/-! ## A153491.P5433564092227727412

`11*A007318(n)-8`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A153491

/-- `11*A007318(n)-8` -/
def P5433564092227727412.Spec : Prop :=
  ∀ n, P5433564092227727412.a n = A153491 n

theorem P5433564092227727412.correct : P5433564092227727412.Spec := by
  intro n
  simp only [A153491]

end A153491

/-! ## A153491.P6644052176032341640

`11*floor(A132731(n)/2)+3`
-/

namespace A153491.P6644052176032341640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * ⌊(A132731 n : ℚ) / 2⌋ + 3

end

end A153491.P6644052176032341640

namespace A153491

/-- `11*floor(A132731(n)/2)+3` -/
def P6644052176032341640.Spec : Prop :=
  ∀ n, P6644052176032341640.a n = A153491 n

end A153491

/-! ## A153491.P12411063633932361866

`floor(11*2*A131060(n)/6)`
-/

namespace A153491.P12411063633932361866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(11 * (2 * A131060 n) : ℚ) / 6⌋

end

end A153491.P12411063633932361866

namespace A153491

/-- `floor(11*2*A131060(n)/6)` -/
def P12411063633932361866.Spec : Prop :=
  ∀ n, P12411063633932361866.a n = A153491 n

end A153491

/-! ## A153491.P15624101725284688087

`11*(Δ[A102363(n)]-1)+3`
-/

namespace A153491.P15624101725284688087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * (f1 (n + 1) - f1 n - 1) + 3

end

end A153491.P15624101725284688087

namespace A153491

/-- `11*(Δ[A102363(n)]-1)+3` -/
def P15624101725284688087.Spec : Prop :=
  ∀ n, P15624101725284688087.a n = A153491 n

end A153491

/-! ## A153491.P2288412633323522827

`A131061(n)+A131067(n)+1`
-/

namespace A153491.P2288412633323522827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131061 n + (A131067 n + 1)

end

end A153491.P2288412633323522827

namespace A153491

/-- `A131061(n)+A131067(n)+1` -/
def P2288412633323522827.Spec : Prop :=
  ∀ n, P2288412633323522827.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P2288412633323522827.correct : P2288412633323522827.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P2288412633323522827.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131061, A131061.P3587332916456542118.a, A131067, A131067.P17085963103663265053.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P3797171631117381854

`A131063(n)+A131065(n)+1`
-/

namespace A153491.P3797171631117381854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131063 n + (A131065 n + 1)

end

end A153491.P3797171631117381854

namespace A153491

/-- `A131063(n)+A131065(n)+1` -/
def P3797171631117381854.Spec : Prop :=
  ∀ n, P3797171631117381854.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P3797171631117381854.correct : P3797171631117381854.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P3797171631117381854.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131063, A131063.P365354353460309481.a, A131065, A131065.P14918655097173088384.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P8958650390393449592

`A131060(n)+A168625(n)+1`
-/

namespace A153491.P8958650390393449592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131060 n + (A168625 n + 1)

end

end A153491.P8958650390393449592

namespace A153491

/-- `A131060(n)+A168625(n)+1` -/
def P8958650390393449592.Spec : Prop :=
  ∀ n, P8958650390393449592.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P8958650390393449592.correct : P8958650390393449592.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P8958650390393449592.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131060, A131060.P6336280471409396356.a, A168625, A168625.P17215245163449372926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P1812588734937347751

`A007318(n)+2*A131063(n)`
-/

namespace A153491.P1812588734937347751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + 2 * A131063 n

end

end A153491.P1812588734937347751

namespace A153491

/-- `A007318(n)+2*A131063(n)` -/
def P1812588734937347751.Spec : Prop :=
  ∀ n, P1812588734937347751.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P1812588734937347751.correct : P1812588734937347751.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P1812588734937347751.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131063, A131063.P365354353460309481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P17013251966555433424

`A131067(n)+2*A109128(n)`
-/

namespace A153491.P17013251966555433424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131067 n + 2 * A109128 n

end

end A153491.P17013251966555433424

namespace A153491

/-- `A131067(n)+2*A109128(n)` -/
def P17013251966555433424.Spec : Prop :=
  ∀ n, P17013251966555433424.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P17013251966555433424.correct : P17013251966555433424.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P17013251966555433424.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A109128, A109128.P7867596798531783597.a, A131067, A131067.P17085963103663265053.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P10704272247312658183

`A131060(n)+2*A131061(n)`
-/

namespace A153491.P10704272247312658183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131060 n + 2 * A131061 n

end

end A153491.P10704272247312658183

namespace A153491

/-- `A131060(n)+2*A131061(n)` -/
def P10704272247312658183.Spec : Prop :=
  ∀ n, P10704272247312658183.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P10704272247312658183.correct : P10704272247312658183.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P10704272247312658183.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131060, A131060.P6336280471409396356.a, A131061, A131061.P3587332916456542118.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P4522293601322866595

`A131063(n)+2*A131060(n)`
-/

namespace A153491.P4522293601322866595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131063 n + 2 * A131060 n

end

end A153491.P4522293601322866595

namespace A153491

/-- `A131063(n)+2*A131060(n)` -/
def P4522293601322866595.Spec : Prop :=
  ∀ n, P4522293601322866595.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P4522293601322866595.correct : P4522293601322866595.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P4522293601322866595.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131060, A131060.P6336280471409396356.a, A131063, A131063.P365354353460309481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P16459296582468218927

`A007318(n)+A131065(n)+A131061(n)`
-/

namespace A153491.P16459296582468218927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A131065 n + A131061 n)

end

end A153491.P16459296582468218927

namespace A153491

/-- `A007318(n)+A131065(n)+A131061(n)` -/
def P16459296582468218927.Spec : Prop :=
  ∀ n, P16459296582468218927.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P16459296582468218927.correct : P16459296582468218927.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P16459296582468218927.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131061, A131061.P3587332916456542118.a, A131065, A131065.P14918655097173088384.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P11371993655222077762

`A007318(n)+A131067(n)+A131060(n)`
-/

namespace A153491.P11371993655222077762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A131067 n + A131060 n)

end

end A153491.P11371993655222077762

namespace A153491

/-- `A007318(n)+A131067(n)+A131060(n)` -/
def P11371993655222077762.Spec : Prop :=
  ∀ n, P11371993655222077762.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P11371993655222077762.correct : P11371993655222077762.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P11371993655222077762.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A131060, A131060.P6336280471409396356.a, A131067, A131067.P17085963103663265053.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P10333360637296771795

`A007318(n)+A168625(n)+A109128(n)`
-/

namespace A153491.P10333360637296771795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n + (A168625 n + A109128 n)

end

end A153491.P10333360637296771795

namespace A153491

/-- `A007318(n)+A168625(n)+A109128(n)` -/
def P10333360637296771795.Spec : Prop :=
  ∀ n, P10333360637296771795.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P10333360637296771795.correct : P10333360637296771795.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P10333360637296771795.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A109128, A109128.P7867596798531783597.a, A168625, A168625.P17215245163449372926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P9741770691325350176

`A109128(n)+A131063(n)+A131061(n)`
-/

namespace A153491.P9741770691325350176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109128 n + (A131063 n + A131061 n)

end

end A153491.P9741770691325350176

namespace A153491

/-- `A109128(n)+A131063(n)+A131061(n)` -/
def P9741770691325350176.Spec : Prop :=
  ∀ n, P9741770691325350176.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P9741770691325350176.correct : P9741770691325350176.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P9741770691325350176.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A109128, A109128.P7867596798531783597.a, A131061, A131061.P3587332916456542118.a, A131063, A131063.P365354353460309481.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P1203700973876829287

`A109128(n)+A131065(n)+A131060(n)`
-/

namespace A153491.P1203700973876829287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109128 n + (A131065 n + A131060 n)

end

end A153491.P1203700973876829287

namespace A153491

/-- `A109128(n)+A131065(n)+A131060(n)` -/
def P1203700973876829287.Spec : Prop :=
  ∀ n, P1203700973876829287.a n = A153491 n

/-- Found by the tactic `unfold_references`. -/
theorem P1203700973876829287.correct : P1203700973876829287.Spec := by
  intro n
  simp only [A153491, Nat.add_sub_cancel, A153491.P1203700973876829287.a, A153491.P5433564092227727412.a, A007318, A007318.P11755526479805562006.a, A109128, A109128.P7867596798531783597.a, A131060, A131060.P6336280471409396356.a, A131065, A131065.P14918655097173088384.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A153491

/-! ## A153491.P10260872665771359378

`A017425(A014473(n))`
-/

namespace A153491.P10260872665771359378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017425 (A014473 n).toNat

end

end A153491.P10260872665771359378

namespace A153491

/-- `A017425(A014473(n))` -/
def P10260872665771359378.Spec : Prop :=
  ∀ n, P10260872665771359378.a n = A153491 n

end A153491

/-! ## A153491.P16562481095510176099

`A017413(A007318(n)-1)+1`
-/

namespace A153491.P16562481095510176099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017413 (A007318 n - 1).toNat + 1

end

end A153491.P16562481095510176099

namespace A153491

/-- `A017413(A007318(n)-1)+1` -/
def P16562481095510176099.Spec : Prop :=
  ∀ n, P16562481095510176099.a n = A153491 n

end A153491

/-!
# A153497: a(n) is the number whose binary expansion is A153498(n).

The programs for A153497, the canonical program `A153497.P13975629244249385196` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153497 has offset 1).

The definition of A153497 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A153497.P13975629244249385196

`ogf((1+2x+16x^3-24x^4+32x^5)/(1-5x+14x^2-50x^3+56x^4-80x^5+64x^6))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153497

/-- `ogf((1+2x+16x^3-24x^4+32x^5)/(1-5x+14x^2-50x^3+56x^4-80x^5+64x^6))` -/
def P13975629244249385196.Spec : Prop :=
  ∀ n, P13975629244249385196.a n = A153497 (n + 1)

theorem P13975629244249385196.correct : P13975629244249385196.Spec := by
  intro n
  simp only [A153497, Nat.add_sub_cancel]

end A153497

/-! ## A153497.P6799415930914715422

`A006995(A136401(n+3)+A000079(n))`
-/

namespace A153497.P6799415930914715422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006995 (A136401 (n + 3) + A000079 n).toNat

end

end A153497.P6799415930914715422

namespace A153497

/-- `A006995(A136401(n+3)+A000079(n))` -/
def P6799415930914715422.Spec : Prop :=
  ∀ n, P6799415930914715422.a n = A153497 (n + 1)

end A153497

/-!
# A153498: Palindromes formed from concatenation of A147759(n) and the same string A147759(n) but without its initial digit.

The programs for A153498, there is no canonical definition to state claims against.
-/

/-! ## A153498.P13579512002868004292

`A000533(n)*A147759(n+1)-A178500(n)`
-/

namespace A153498.P13579512002868004292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000533 n * A147759 (n + 1) - A178500 n

end

end A153498.P13579512002868004292

/-! ## A153498.P1777610959168545509

`A342040(A136401(n+3))`
-/

namespace A153498.P1777610959168545509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342040 (A136401 (n + 3)).toNat

end

end A153498.P1777610959168545509

/-! ## A153498.P7210983361135508112

`A007088(A153497(n+1))`
-/

namespace A153498.P7210983361135508112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A153497 (n + 1)).toNat

end

end A153498.P7210983361135508112

/-!
# A153499: a(n) is the number whose binary expansion is A153500(n).

The programs for A153499, the canonical program `A153499.P7310600905297187078` is in `Seq.B000.C026`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A153499 has offset 1).

The definition of A153499 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 165 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A153499.P7310600905297187078

`ogf((1+6x^2+20x^3-16x^4+80x^5-64x^6)/(1-5x+14x^2-50x^3+56x^4-80x^5+64x^6))`

The canonical program, it is in `Seq.B000.C026`.
-/

namespace A153499

/-- `ogf((1+6x^2+20x^3-16x^4+80x^5-64x^6)/(1-5x+14x^2-50x^3+56x^4-80x^5+64x^6))` -/
def P7310600905297187078.Spec : Prop :=
  ∀ n, P7310600905297187078.a n = A153499 (n + 1)

theorem P7310600905297187078.correct : P7310600905297187078.Spec := by
  intro n
  simp only [A153499, Nat.add_sub_cancel]

end A153499

