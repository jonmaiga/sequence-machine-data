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
import Seq.B000.C017
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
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
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C012
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C005
import Seq.B004.C000
import Seq.B006.C000
import Seq.B007.C000
import Seq.B008.C000
import Seq.B009.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C007
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C018
import Seq.Opaque.C020
import Seq.Opaque.C021
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A022200: Gaussian binomial coefficients [ n,9 ] for q = 3.

The programs for A022200, there is no canonical definition to state claims against.
-/

/-! ## A022200.P5673153157674723566

`A022167(eq[9, A002262(n)])`
-/

namespace A022200.P5673153157674723566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022200.P5673153157674723566

/-! ## A022200.P4279618636461958885

`A038997(3^n)`
-/

namespace A022200.P4279618636461958885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038997 (3 ^ n)

end

end A022200.P4279618636461958885

/-!
# A022201: Gaussian binomial coefficients [ n,10 ] for q = 3.

The programs for A022201, there is no canonical definition to state claims against.
-/

/-! ## A022201.P12401388905878236897

`A022167(eq[10, A002262(n)])`
-/

namespace A022201.P12401388905878236897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022201.P12401388905878236897

/-! ## A022201.P11195218393022364747

`A038998(3^n)`
-/

namespace A022201.P11195218393022364747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038998 (3 ^ n)

end

end A022201.P11195218393022364747

/-!
# A022202: Gaussian binomial coefficients [ n,11 ] for q = 3.

The programs for A022202, there is no canonical definition to state claims against.
-/

/-! ## A022202.P15260992898675315259

`A022167(eq[11, A002262(n)])`
-/

namespace A022202.P15260992898675315259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022202.P15260992898675315259

/-! ## A022202.P7001654791509692706

`A038999(3^n)`
-/

namespace A022202.P7001654791509692706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038999 (3 ^ n)

end

end A022202.P7001654791509692706

/-!
# A022203: Gaussian binomial coefficients [ n,12 ] for q = 3.

The programs for A022203, there is no canonical definition to state claims against.
-/

/-! ## A022203.P11072790164515485128

`A022167(eq[6, A002262(n)/2])`
-/

namespace A022203.P11072790164515485128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002262 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022167 (SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n)

end

end A022203.P11072790164515485128

/-!
# A022204: Gaussian binomial coefficients [ n,5 ] for q = 4.

The programs for A022204, there is no canonical definition to state claims against.
-/

/-! ## A022204.P11641488125708973337

`A022168(C(n+7, 2)-(n+1))`
-/

namespace A022204.P11641488125708973337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 (Nat.choose (n + 7) 2 - (n + 1))

end

end A022204.P11641488125708973337

/-!
# A022205: Gaussian binomial coefficients [ n,6 ] for q = 4.

The programs for A022205, there is no canonical definition to state claims against.
-/

/-! ## A022205.P10294246849881019351

`A022168(eq[64, A059268(n)])`
-/

namespace A022205.P10294246849881019351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  64

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022205.P10294246849881019351

/-!
# A022206: Gaussian binomial coefficients [ n,7 ] for q = 4.

The programs for A022206, there is no canonical definition to state claims against.
-/

/-! ## A022206.P4444040975111094213

`A022168(A167487(n+6))`
-/

namespace A022206.P4444040975111094213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 (A167487 (n + 6)).toNat

end

end A022206.P4444040975111094213

/-!
# A022208: Gaussian binomial coefficients [ n,9 ] for q = 4.

The programs for A022208, there is no canonical definition to state claims against.
-/

/-! ## A022208.P17381319712929841987

`A022168(A000217(n+9)+n)`
-/

namespace A022208.P17381319712929841987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022168 (A000217 (n + 9) + (n : ℤ)).toNat

end

end A022208.P17381319712929841987

/-!
# A022212: Gaussian binomial coefficients [ n,5 ] for q = 5.

The programs for A022212, there is no canonical definition to state claims against.
-/

/-! ## A022212.P10693316670676028107

`A022169(A167499(n+4))`
-/

namespace A022212.P10693316670676028107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022169 (A167499 (n + 4)).toNat

end

end A022212.P10693316670676028107

/-! ## A022212.P9652944037025178874

`A022169(A055999(n+3))`
-/

namespace A022212.P9652944037025178874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022169 (A055999 (n + 3)).toNat

end

end A022212.P9652944037025178874

/-!
# A022213: Gaussian binomial coefficients [ n,6 ] for q = 5.

The programs for A022213, there is no canonical definition to state claims against.
-/

/-! ## A022213.P9190132887889224456

`A022169(eq[7, A002260(n+1)])`
-/

namespace A022213.P9190132887889224456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022169 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022213.P9190132887889224456

/-! ## A022213.P5135558152391014503

`A022169(eq[6, A025581(n)])`
-/

namespace A022213.P5135558152391014503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022169 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022213.P5135558152391014503

/-!
# A022214: Gaussian binomial coefficients [ n,7 ] for q = 5.

The programs for A022214, there is no canonical definition to state claims against.
-/

/-! ## A022214.P15620217816556450550

`A022169(eq[8, A002260(n+1)])`
-/

namespace A022214.P15620217816556450550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022169 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022214.P15620217816556450550

/-! ## A022214.P15665911067666775005

`A022169(eq[7, A025581(n)])`
-/

namespace A022214.P15665911067666775005
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022169 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022214.P15665911067666775005

/-!
# A022215: Gaussian binomial coefficients [ n,8 ] for q = 5.

The programs for A022215, there is no canonical definition to state claims against.
-/

/-! ## A022215.P1529341914460047281

`A038996(5^n)`
-/

namespace A022215.P1529341914460047281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038996 (5 ^ n)

end

end A022215.P1529341914460047281

/-!
# A022216: Gaussian binomial coefficients [ n,9 ] for q = 5.

The programs for A022216, there is no canonical definition to state claims against.
-/

/-! ## A022216.P1073870865890559259

`A038997(5^n)`
-/

namespace A022216.P1073870865890559259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038997 (5 ^ n)

end

end A022216.P1073870865890559259

/-!
# A022217: Gaussian binomial coefficients [ n,10 ] for q = 5.

The programs for A022217, there is no canonical definition to state claims against.
-/

/-! ## A022217.P11277246959454543592

`A038998(5^n)`
-/

namespace A022217.P11277246959454543592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038998 (5 ^ n)

end

end A022217.P11277246959454543592

/-!
# A022218: Gaussian binomial coefficients [ n,11 ] for q = 5.

The programs for A022218, there is no canonical definition to state claims against.
-/

/-! ## A022218.P13821244033909131095

`A038999(5^n)`
-/

namespace A022218.P13821244033909131095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038999 (5 ^ n)

end

end A022218.P13821244033909131095

/-!
# A022220: Gaussian binomial coefficients [ n,2 ] for q = 6.

The programs for A022220, the canonical program `A022220.P12309963652393116025` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022220 has offset 2).

The definition of A022220 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022220.P12309963652393116025

`ogf(1/(1-43x+258x^2-216x^3))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022220

/-- `ogf(1/(1-43x+258x^2-216x^3))` -/
def P12309963652393116025.Spec : Prop :=
  ∀ n, P12309963652393116025.a n = A022220 (n + 2)

theorem P12309963652393116025.correct : P12309963652393116025.Spec := by
  intro n
  simp only [A022220, Nat.add_sub_cancel]

end A022220

/-! ## A022220.P13478451667320396391

`∑[6^n*∑[6^n]]`
-/

namespace A022220.P13478451667320396391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022220.P13478451667320396391

namespace A022220

/-- `∑[6^n*∑[6^n]]` -/
def P13478451667320396391.Spec : Prop :=
  ∀ n, (P13478451667320396391.a n : ℤ) = A022220 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P13478451667320396391.correct : P13478451667320396391.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022220, Nat.add_sub_cancel, A022220.P13478451667320396391.f2, A022220.P13478451667320396391.f1, A022220.P13478451667320396391.a, A022220.P12309963652393116025.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A022220

/-! ## A022220.P479978796132876850

`A022170(∑[n+2]+3)`
-/

namespace A022220.P479978796132876850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A022220.P479978796132876850

namespace A022220

/-- `A022170(∑[n+2]+3)` -/
def P479978796132876850.Spec : Prop :=
  ∀ n, P479978796132876850.a n = A022220 (n + 2)

end A022220

/-! ## A022220.P12388738125549145968

`record[ratio[A022170(A080036(n))]]`
-/

namespace A022220.P12388738125549145968
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (A080036 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022220.P12388738125549145968

namespace A022220

/-- `record[ratio[A022170(A080036(n))]]` -/
def P12388738125549145968.Spec : Prop :=
  ∀ n, P12388738125549145968.a n = (A022220 (n + 2) : ℚ)

end A022220

/-! ## A022220.P5021203028758218758

`record[A022170(A055998(∑{e}[n, #]))]`
-/

namespace A022220.P5021203028758218758
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (A055998 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022220.P5021203028758218758

namespace A022220

/-- `record[A022170(A055998(∑{e}[n, #]))]` -/
def P5021203028758218758.Spec : Prop :=
  ∀ n, P5021203028758218758.a n = A022220 (n + 2)

end A022220

/-!
# A022221: Gaussian binomial coefficients [ n,3 ] for q = 6.

The programs for A022221, there is no canonical definition to state claims against.
-/

/-! ## A022221.P7126796881881788237

`∑[A000400(n)*A022220(n+2)]`
-/

namespace A022221.P7126796881881788237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n * A022220 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022221.P7126796881881788237

/-! ## A022221.P8066402561306599554

`A022170(eq[3, col(n)])`
-/

namespace A022221.P8066402561306599554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A022221.P8066402561306599554

/-!
# A022222: Gaussian binomial coefficients [ n,4 ] for q = 6.

The programs for A022222, there is no canonical definition to state claims against.
-/

/-! ## A022222.P17838733075745049236

`∑[A000400(n)*A022221(n+3)]`
-/

namespace A022222.P17838733075745049236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000400 n * A022221 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022222.P17838733075745049236

/-! ## A022222.P11489907881525911647

`A022170(eq[2, col(n)-2])`
-/

namespace A022222.P11489907881525911647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022222.P11489907881525911647

/-!
# A022223: Gaussian binomial coefficients [ n,5 ] for q = 6.

The programs for A022223, there is no canonical definition to state claims against.
-/

/-! ## A022223.P5653059245623457604

`A022170(A056115(n)+20)`
-/

namespace A022223.P5653059245623457604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (A056115 n + 20).toNat

end

end A022223.P5653059245623457604

/-!
# A022224: Gaussian binomial coefficients [ n,6 ] for q = 6.

The programs for A022224, there is no canonical definition to state claims against.
-/

/-! ## A022224.P10375781298359816334

`A022170(eq[6, A002262(n)])`
-/

namespace A022224.P10375781298359816334
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022224.P10375781298359816334

/-!
# A022225: Gaussian binomial coefficients [ n,7 ] for q = 6.

The programs for A022225, there is no canonical definition to state claims against.
-/

/-! ## A022225.P7133315200291376274

`A022170(eq[7, A002262(n)])`
-/

namespace A022225.P7133315200291376274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022225.P7133315200291376274

/-!
# A022226: Gaussian binomial coefficients [ n,8 ] for q = 6.

The programs for A022226, there is no canonical definition to state claims against.
-/

/-! ## A022226.P9256076388575458669

`A022170(eq[9, A002260(n+1)])`
-/

namespace A022226.P9256076388575458669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022226.P9256076388575458669

/-!
# A022227: Gaussian binomial coefficients [ n,9 ] for q = 6.

The programs for A022227, there is no canonical definition to state claims against.
-/

/-! ## A022227.P540869690127718057

`A022170(eq[9, A002262(n)])`
-/

namespace A022227.P540869690127718057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022170 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022227.P540869690127718057

/-!
# A022231: Gaussian binomial coefficients [ n,2 ] for q = 7.

The programs for A022231, the canonical program `A022231.P11321337050923428612` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022231 has offset 2).

The definition of A022231 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A022231.P11321337050923428612

`ogf(1/(1-57x+399x^2-343x^3))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022231

/-- `ogf(1/(1-57x+399x^2-343x^3))` -/
def P11321337050923428612.Spec : Prop :=
  ∀ n, P11321337050923428612.a n = A022231 (n + 2)

theorem P11321337050923428612.correct : P11321337050923428612.Spec := by
  intro n
  simp only [A022231, Nat.add_sub_cancel]

end A022231

/-! ## A022231.P17502034876521126123

`(7^(n+1)-1)*(7^(n+2)-1)/288`
-/

namespace A022231.P17502034876521126123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((7 ^ (n + 1) : ℤ) - 1) * ((7 ^ (n + 2) : ℤ) - 1) : ℚ) / 288

end

end A022231.P17502034876521126123

namespace A022231

/-- `(7^(n+1)-1)*(7^(n+2)-1)/288` -/
def P17502034876521126123.Spec : Prop :=
  ∀ n, P17502034876521126123.a n = (A022231 (n + 2) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17502034876521126123.correct : P17502034876521126123.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022231, Nat.add_sub_cancel, A022231.P17502034876521126123.a, A022231.P11321337050923428612.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022231

/-! ## A022231.P15936791804491504245

`∑[A000420(n)*∑[A000420(n)]]`
-/

namespace A022231.P15936791804491504245
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022231.P15936791804491504245

namespace A022231

/-- `∑[A000420(n)*∑[A000420(n)]]` -/
def P15936791804491504245.Spec : Prop :=
  ∀ n, P15936791804491504245.a n = A022231 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15936791804491504245.correct : P15936791804491504245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022231] [A022231.P15936791804491504245.f2, A022231.P15936791804491504245.f1, A022231.P15936791804491504245.a, A022231.P11321337050923428612.a] [A000420, A000420.P3695589171832359676.a]

end A022231

/-! ## A022231.P12311217780809432269

`∑[A023000(2*n+1)-A023000(n)]`
-/

namespace A022231.P12311217780809432269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 (2 * n + 1) - A023000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022231.P12311217780809432269

namespace A022231

/-- `∑[A023000(2*n+1)-A023000(n)]` -/
def P12311217780809432269.Spec : Prop :=
  ∀ n, P12311217780809432269.a n = A022231 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12311217780809432269.correct : P12311217780809432269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022231] [A022231.P12311217780809432269.f1, A022231.P12311217780809432269.a, A022231.P11321337050923428612.a] [A023000, A023000.P211291010459174643.a]

end A022231

/-! ## A022231.P12038418943545152149

`A022171(∑[n+2]+3)`
-/

namespace A022231.P12038418943545152149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A022231.P12038418943545152149

namespace A022231

/-- `A022171(∑[n+2]+3)` -/
def P12038418943545152149.Spec : Prop :=
  ∀ n, P12038418943545152149.a n = A022231 (n + 2)

end A022231

/-!
# A022232: Gaussian binomial coefficients [ n,3 ] for q = 7.

The programs for A022232, there is no canonical definition to state claims against.
-/

/-! ## A022232.P774456590197343000

`∑[Δ[A023000(n)]*A022231(n+2)]`
-/

namespace A022232.P774456590197343000
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A022231 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022232.P774456590197343000

/-! ## A022232.P9393366659853312115

`A022171(∑[n+3]+6)`
-/

namespace A022232.P9393366659853312115
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A022232.P9393366659853312115

/-! ## A022232.P16924268588164390185

`record[gcd(A022171(n+1), A303913(n))]`
-/

namespace A022232.P16924268588164390185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022171 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022232.P16924268588164390185

/-!
# A022233: Gaussian binomial coefficients [ n,4 ] for q = 7.

The programs for A022233, there is no canonical definition to state claims against.
-/

/-! ## A022233.P808420095527076817

`A022171(A056000(n)+14)`
-/

namespace A022233.P808420095527076817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (A056000 n + 14).toNat

end

end A022233.P808420095527076817

/-!
# A022234: Gaussian binomial coefficients [ n,5 ] for q = 7.

The programs for A022234, there is no canonical definition to state claims against.
-/

/-! ## A022234.P3100460320142751754

`A022171(A167499(n+4))`
-/

namespace A022234.P3100460320142751754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (A167499 (n + 4)).toNat

end

end A022234.P3100460320142751754

/-!
# A022235: Gaussian binomial coefficients [ n,6 ] for q = 7.

The programs for A022235, there is no canonical definition to state claims against.
-/

/-! ## A022235.P912520962967143500

`A022171(eq[6, A002262(n)])`
-/

namespace A022235.P912520962967143500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022235.P912520962967143500

/-!
# A022236: Gaussian binomial coefficients [ n,7 ] for q = 7.

The programs for A022236, there is no canonical definition to state claims against.
-/

/-! ## A022236.P8875149124377128355

`A022171(eq[7, A002262(n)])`
-/

namespace A022236.P8875149124377128355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022236.P8875149124377128355

/-!
# A022237: Gaussian binomial coefficients [ n,8 ] for q = 7.

The programs for A022237, there is no canonical definition to state claims against.
-/

/-! ## A022237.P2911341719534530407

`A022171(eq[8, A002262(n)])`
-/

namespace A022237.P2911341719534530407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022237.P2911341719534530407

/-!
# A022238: Gaussian binomial coefficients [ n,9 ] for q = 7.

The programs for A022238, there is no canonical definition to state claims against.
-/

/-! ## A022238.P16429342017997493907

`A022171(eq[9, A002262(n)])`
-/

namespace A022238.P16429342017997493907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022238.P16429342017997493907

/-!
# A022239: Gaussian binomial coefficients [ n,10 ] for q = 7.

The programs for A022239, there is no canonical definition to state claims against.
-/

/-! ## A022239.P17676539028633243647

`A022171(eq[10, A002262(n)])`
-/

namespace A022239.P17676539028633243647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022239.P17676539028633243647

/-!
# A022240: Gaussian binomial coefficients [ n,11 ] for q = 7.

The programs for A022240, there is no canonical definition to state claims against.
-/

/-! ## A022240.P6834556027707087643

`A022171(eq[11, A002262(n)])`
-/

namespace A022240.P6834556027707087643
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022240.P6834556027707087643

/-!
# A022241: Gaussian binomial coefficients [ n,12 ] for q = 7.

The programs for A022241, there is no canonical definition to state claims against.
-/

/-! ## A022241.P5735004500512913360

`A022171(eq[12, A002262(n)])`
-/

namespace A022241.P5735004500512913360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022171 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022241.P5735004500512913360

/-!
# A022242: Gaussian binomial coefficients [ n,2 ] for q = 8.

The programs for A022242, there is no canonical definition to state claims against.
-/

/-! ## A022242.P4464850033173078876

`∑[8^n*∑[8^n]]`
-/

namespace A022242.P4464850033173078876
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022242.P4464850033173078876

/-! ## A022242.P3151908467932395488

`A033118(2*n+1)+a(n-1)+7*or(1, a(n-1))` with `a(0)=1`
-/

namespace A022242.P3151908467932395488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A033118 (2 * n + 1) + (a (n - 1) + 7 * Int.lor 1 (a (n - 1)))

end

end A022242.P3151908467932395488

/-! ## A022242.P5763648307772312012

`A022172(∑[n+2]+3)`
-/

namespace A022242.P5763648307772312012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A022242.P5763648307772312012

/-!
# A022243: Gaussian binomial coefficients [ n,3 ] for q = 8.

The programs for A022243, there is no canonical definition to state claims against.
-/

/-! ## A022243.P13767050127639704137

`A022172(A167614(n+2))`
-/

namespace A022243.P13767050127639704137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (A167614 (n + 2)).toNat

end

end A022243.P13767050127639704137

/-! ## A022243.P17266624267088843811

`record[A022172(A167614(A134478(n)))]`
-/

namespace A022243.P17266624267088843811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (A167614 (A134478 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022243.P17266624267088843811

/-! ## A022243.P743864627385382019

`A022172(∑[n+4]+2)`
-/

namespace A022243.P743864627385382019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A022243.P743864627385382019

/-!
# A022244: Gaussian binomial coefficients [ n,4 ] for q = 8.

The programs for A022244, there is no canonical definition to state claims against.
-/

/-! ## A022244.P74583083106126201

`A022172(eq[5, A004736(n+1)])`
-/

namespace A022244.P74583083106126201
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022244.P74583083106126201

/-! ## A022244.P601710402627943071

`A022172(eq[3, A332954(n)])`
-/

namespace A022244.P601710402627943071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332954 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022244.P601710402627943071

/-!
# A022245: Gaussian binomial coefficients [ n,5 ] for q = 8.

The programs for A022245, there is no canonical definition to state claims against.
-/

/-! ## A022245.P2819199451797491441

`A022172(A167499(Δ[A141214(n)]))`
-/

namespace A022245.P2819199451797491441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (A167499 (f1 (n + 1) - f1 n).toNat).toNat

end

end A022245.P2819199451797491441

/-! ## A022245.P6299150871491711121

`A022172(eq[5, A025581(n)])`
-/

namespace A022245.P6299150871491711121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022245.P6299150871491711121

/-!
# A022246: Gaussian binomial coefficients [ n,6 ] for q = 8.

The programs for A022246, there is no canonical definition to state claims against.
-/

/-! ## A022246.P6264761899043123079

`A022172(eq[7, A004736(n+1)])`
-/

namespace A022246.P6264761899043123079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022246.P6264761899043123079

/-!
# A022247: Gaussian binomial coefficients [ n,7 ] for q = 8.

The programs for A022247, there is no canonical definition to state claims against.
-/

/-! ## A022247.P9433263976120548993

`A022172(eq[7, A025581(n)])`
-/

namespace A022247.P9433263976120548993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022247.P9433263976120548993

/-!
# A022249: Gaussian binomial coefficients [ n,9 ] for q = 8.

The programs for A022249, there is no canonical definition to state claims against.
-/

/-! ## A022249.P14815366942251632156

`A022172(eq[9, A025581(n)])`
-/

namespace A022249.P14815366942251632156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022172 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022249.P14815366942251632156

/-!
# A022253: Gaussian binomial coefficients [ n,2 ] for q = 9.

The programs for A022253, there is no canonical definition to state claims against.
-/

/-! ## A022253.P4817859111839747062

`∑[9^n*∑[9^n]]`
-/

namespace A022253.P4817859111839747062
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022253.P4817859111839747062

/-! ## A022253.P16145360980167925576

`∑[A053535(2*n+1)]/6`
-/

namespace A022253.P16145360980167925576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053535 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 6

end

end A022253.P16145360980167925576

/-! ## A022253.P12805208327537055926

`∑[A016142(2*n+1)]/12`
-/

namespace A022253.P12805208327537055926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016142 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 12

end

end A022253.P12805208327537055926

/-! ## A022253.P1058617948445383838

`A022173(∑[n+2]+3)`
-/

namespace A022253.P1058617948445383838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A022253.P1058617948445383838

/-! ## A022253.P11483787597296034311

`record[A022173(A198464(n+1)-1)]`
-/

namespace A022253.P11483787597296034311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (A198464 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022253.P11483787597296034311

/-!
# A022254: Gaussian binomial coefficients [ n,3 ] for q = 9.

The programs for A022254, there is no canonical definition to state claims against.
-/

/-! ## A022254.P11066425456090688891

`A022173(eq[1, col(n)-2])`
-/

namespace A022254.P11066425456090688891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022254.P11066425456090688891

/-!
# A022255: Gaussian binomial coefficients [ n,4 ] for q = 9.

The programs for A022255, there is no canonical definition to state claims against.
-/

/-! ## A022255.P17063891729232287858

`A022173(∑[n+4]+10)`
-/

namespace A022255.P17063891729232287858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A022255.P17063891729232287858

/-!
# A022256: Gaussian binomial coefficients [ n,5 ] for q = 9.

The programs for A022256, there is no canonical definition to state claims against.
-/

/-! ## A022256.P2188657584757313659

`A022173(A167499(n+4))`
-/

namespace A022256.P2188657584757313659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (A167499 (n + 4)).toNat

end

end A022256.P2188657584757313659

/-!
# A022257: Gaussian binomial coefficients [ n,6 ] for q = 9.

The programs for A022257, there is no canonical definition to state claims against.
-/

/-! ## A022257.P3162168729962383902

`A022173(eq[6, A002262(n)])`
-/

namespace A022257.P3162168729962383902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022257.P3162168729962383902

/-!
# A022258: Gaussian binomial coefficients [ n,7 ] for q = 9.

The programs for A022258, there is no canonical definition to state claims against.
-/

/-! ## A022258.P523052161328387990

`A022173(eq[7, A002262(n)])`
-/

namespace A022258.P523052161328387990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022258.P523052161328387990

/-!
# A022259: Gaussian binomial coefficients [ n,8 ] for q = 9.

The programs for A022259, there is no canonical definition to state claims against.
-/

/-! ## A022259.P6719785909679564290

`A022173(eq[10, A131818(n+2)])`
-/

namespace A022259.P6719785909679564290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022259.P6719785909679564290

/-! ## A022259.P5511075543743849869

`A022173(eq[6, A219347(n+1)])`
-/

namespace A022259.P5511075543743849869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022259.P5511075543743849869

/-!
# A022260: Gaussian binomial coefficients [ n,9 ] for q = 9.

The programs for A022260, there is no canonical definition to state claims against.
-/

/-! ## A022260.P71538779255465567

`A022173(A000124(n+9)+8)`
-/

namespace A022260.P71538779255465567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (A000124 (n + 9) + 8).toNat

end

end A022260.P71538779255465567

/-!
# A022261: Gaussian binomial coefficients [ n,10 ] for q = 9.

The programs for A022261, there is no canonical definition to state claims against.
-/

/-! ## A022261.P3952774697595795141

`A022173(eq[10, A002262(n)])`
-/

namespace A022261.P3952774697595795141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022173 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A022261.P3952774697595795141

/-!
# A022264: a(n) = n*(7*n - 1)/2.

The programs for A022264, the canonical program `A022264.P2699644023608496467` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022264 has offset 0).

The definition of A022264 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(7*n-1)/2` (program `A022264.P2444227580264785769`, by `A022264.P2444227580264785769.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022264.P8997997537171601633

`C(7*n, 2)/7`
-/

namespace A022264.P8997997537171601633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (7 * n) 2 : ℚ) / 7

end

end A022264.P8997997537171601633

namespace A022264

/-- `C(7*n, 2)/7` -/
def P8997997537171601633.Spec : Prop :=
  ∀ n, P8997997537171601633.a n = (A022264 n : ℚ)

end A022264

/-! ## A022264.P2444227580264785769

`n*(7*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022264.P2444227580264785769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((7 * n : ℤ) - 1) : ℚ) / 2

end

end A022264.P2444227580264785769

namespace A022264

/-- `n*(7*n-1)/2` -/
def P2444227580264785769.Spec : Prop :=
  ∀ n, P2444227580264785769.a n = (A022264 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P2444227580264785769.correct : P2444227580264785769.Spec := by
  intro n
  induction n with
  | zero => simp [A022264, A022264.P2444227580264785769.a, A022264.P2699644023608496467.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022264, Nat.add_sub_cancel, A022264.P2444227580264785769.a, A022264.P2699644023608496467.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022264

/-! ## A022264.P7584641307747255535

`ogf((3x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022264.P7584641307747255535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 4] [1, -3, 3, -1] n

end

end A022264.P7584641307747255535

namespace A022264

/-- `ogf((3x+4x^2)/(1-3x+3x^2-x^3))` -/
def P7584641307747255535.Spec : Prop :=
  ∀ n, P7584641307747255535.a n = A022264 n

/-- Found by the tactic `generating_function`. -/
theorem P7584641307747255535.correct : P7584641307747255535.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022264, Nat.add_sub_cancel, A022264.P7584641307747255535.a, A022264.P2699644023608496467.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022264

/-! ## A022264.P2699644023608496467

`7*n+a(n-1)-4` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022264

/-- `7*n+a(n-1)-4` -/
def P2699644023608496467.Spec : Prop :=
  ∀ n, P2699644023608496467.a n = A022264 n

theorem P2699644023608496467.correct : P2699644023608496467.Spec := by
  intro n
  simp only [A022264]

end A022264

/-! ## A022264.P9855487028690322494

`A005449(n)+A000384(n)`
-/

namespace A022264.P9855487028690322494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005449 n + A000384 n

end

end A022264.P9855487028690322494

namespace A022264

/-- `A005449(n)+A000384(n)` -/
def P9855487028690322494.Spec : Prop :=
  ∀ n, P9855487028690322494.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9855487028690322494.correct : P9855487028690322494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P9855487028690322494.a, A022264.P2699644023608496467.a] [A000384, A000384.P5392390561999168282.a, A005449, A005449.P12864083839943164145.a]

end A022264

/-! ## A022264.P4950036505768868484

`A049450(n)+A000217(n)`
-/

namespace A022264.P4950036505768868484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049450 n + A000217 n

end

end A022264.P4950036505768868484

namespace A022264

/-- `A049450(n)+A000217(n)` -/
def P4950036505768868484.Spec : Prop :=
  ∀ n, P4950036505768868484.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4950036505768868484.correct : P4950036505768868484.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P4950036505768868484.a, A022264.P2699644023608496467.a] [A000217, A000217.P10269402890581615239.a, A049450, A049450.P1815257678583562472.a]

end A022264

/-! ## A022264.P18175926285971373460

`A016742(n)-A000217(n)`
-/

namespace A022264.P18175926285971373460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 n - A000217 n

end

end A022264.P18175926285971373460

namespace A022264

/-- `A016742(n)-A000217(n)` -/
def P18175926285971373460.Spec : Prop :=
  ∀ n, P18175926285971373460.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18175926285971373460.correct : P18175926285971373460.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P18175926285971373460.a, A022264.P2699644023608496467.a] [A000217, A000217.P10269402890581615239.a, A016742, A016742.P17821809754172938154.a]

end A022264

/-! ## A022264.P5528714857683365575

`A174738(7*n+2)`
-/

namespace A022264.P5528714857683365575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174738 (7 * n + 2)

end

end A022264.P5528714857683365575

namespace A022264

/-- `A174738(7*n+2)` -/
def P5528714857683365575.Spec : Prop :=
  ∀ n, P5528714857683365575.a n = A022264 n

end A022264

/-! ## A022264.P7722522750410948241

`C(n, 2)+3*n²`
-/

namespace A022264.P7722522750410948241
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 3 * n ^ 2

end

end A022264.P7722522750410948241

namespace A022264

/-- `C(n, 2)+3*n²` -/
def P7722522750410948241.Spec : Prop :=
  ∀ n, (P7722522750410948241.a n : ℤ) = A022264 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7722522750410948241.correct : P7722522750410948241.Spec := by
  sequence_tactic Tactics.keepers_merged [A022264] [A022264.P7722522750410948241.a, A022264.P2699644023608496467.a] []

end A022264

/-! ## A022264.P13299216835722889366

`∑[a(n-1)+7]` with `a(0)=0, a(1)=3`
-/

namespace A022264.P13299216835722889366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  f1 (n - 1) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022264.P13299216835722889366

namespace A022264

/-- `∑[a(n-1)+7]` -/
def P13299216835722889366.Spec : Prop :=
  ∀ n, (P13299216835722889366.a n : ℤ) = A022264 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13299216835722889366.correct : P13299216835722889366.Spec := by
  sequence_tactic Tactics.keepers_merged [A022264] [A022264.P13299216835722889366.f1, A022264.P13299216835722889366.a, A022264.P2699644023608496467.a] []

end A022264

/-! ## A022264.P9841670406308315197

`∑[ogf((3x+4x^2)/(1-2x+x^2))]`
-/

namespace A022264.P9841670406308315197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022264.P9841670406308315197

namespace A022264

/-- `∑[ogf((3x+4x^2)/(1-2x+x^2))]` -/
def P9841670406308315197.Spec : Prop :=
  ∀ n, P9841670406308315197.a n = A022264 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9841670406308315197.correct : P9841670406308315197.Spec := by
  sequence_tactic Tactics.keepers_merged [A022264] [A022264.P9841670406308315197.f1, A022264.P9841670406308315197.a, A022264.P2699644023608496467.a] []

end A022264

/-! ## A022264.P2471810872542381085

`4-∑[a(n-1)-7]` with `a(0)=4`
-/

namespace A022264.P2471810872542381085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022264.P2471810872542381085

namespace A022264

/-- `4-∑[a(n-1)-7]` -/
def P2471810872542381085.Spec : Prop :=
  ∀ n, P2471810872542381085.a n = A022264 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2471810872542381085.correct : P2471810872542381085.Spec := by
  sequence_tactic Tactics.keepers_merged [A022264] [A022264.P2471810872542381085.f1, A022264.P2471810872542381085.a, A022264.P2699644023608496467.a] []

end A022264

/-! ## A022264.P15010632872049187420

`7*n-(4-a(n-1))` with `a(0)=0`
-/

namespace A022264.P15010632872049187420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (7 * n : ℤ) - (4 - a (n - 1))

end

end A022264.P15010632872049187420

namespace A022264

/-- `7*n-(4-a(n-1))` -/
def P15010632872049187420.Spec : Prop :=
  ∀ n, P15010632872049187420.a n = A022264 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15010632872049187420.correct : P15010632872049187420.Spec := by
  intro n
  simp only [A022264, Nat.add_sub_cancel, A022264.P15010632872049187420.a, A022264.P2699644023608496467.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A022264

/-! ## A022264.P8573235796097671605

`∑[lcm(2, Δ[(2*n+1)*(n-2)])-(n+2)]`
-/

namespace A022264.P8573235796097671605
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * ((n : ℤ) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (f2 (n + 1) - f2 n) : ℤ) - (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022264.P8573235796097671605

namespace A022264

/-- `∑[lcm(2, Δ[(2*n+1)*(n-2)])-(n+2)]` -/
def P8573235796097671605.Spec : Prop :=
  ∀ n, P8573235796097671605.a n = A022264 n

end A022264

/-! ## A022264.P2751264683553044657

`A140063(n)-1`
-/

namespace A022264.P2751264683553044657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140063 n - 1

end

end A022264.P2751264683553044657

namespace A022264

/-- `A140063(n)-1` -/
def P2751264683553044657.Spec : Prop :=
  ∀ n, P2751264683553044657.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2751264683553044657.correct : P2751264683553044657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P2751264683553044657.a, A022264.P2699644023608496467.a] [A140063, A140063.P12547633941281743223.a]

end A022264

/-! ## A022264.P9639564461215382176

`A218471(n)+n`
-/

namespace A022264.P9639564461215382176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218471 n + (n : ℤ)

end

end A022264.P9639564461215382176

namespace A022264

/-- `A218471(n)+n` -/
def P9639564461215382176.Spec : Prop :=
  ∀ n, P9639564461215382176.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9639564461215382176.correct : P9639564461215382176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P9639564461215382176.a, A022264.P2699644023608496467.a] [A218471, A218471.P15875399518389417074.a]

end A022264

/-! ## A022264.P8963031731657942785

`A022265(n)-n`
-/

namespace A022264.P8963031731657942785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022265 n - (n : ℤ)

end

end A022264.P8963031731657942785

namespace A022264

/-- `A022265(n)-n` -/
def P8963031731657942785.Spec : Prop :=
  ∀ n, P8963031731657942785.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8963031731657942785.correct : P8963031731657942785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P8963031731657942785.a, A022264.P2699644023608496467.a] [A022265, A022265.P16574911985288338222.a]

end A022264

/-! ## A022264.P13203325306633692135

`A005476(n)+n²`
-/

namespace A022264.P13203325306633692135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005476 n + (n ^ 2 : ℤ)

end

end A022264.P13203325306633692135

namespace A022264

/-- `A005476(n)+n²` -/
def P13203325306633692135.Spec : Prop :=
  ∀ n, P13203325306633692135.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13203325306633692135.correct : P13203325306633692135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P13203325306633692135.a, A022264.P2699644023608496467.a] [A005476, A005476.P15608745038286327048.a]

end A022264

/-! ## A022264.P10248683874238207119

`A022266(n)-n²`
-/

namespace A022264.P10248683874238207119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022266 n - (n ^ 2 : ℤ)

end

end A022264.P10248683874238207119

namespace A022264

/-- `A022266(n)-n²` -/
def P10248683874238207119.Spec : Prop :=
  ∀ n, P10248683874238207119.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10248683874238207119.correct : P10248683874238207119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P10248683874238207119.a, A022264.P2699644023608496467.a] [A022266, A022266.P7379945511447748601.a]

end A022264

/-! ## A022264.P8869772682008954848

`A049450(n)+∑[n]`
-/

namespace A022264.P8869772682008954848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049450 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022264.P8869772682008954848

namespace A022264

/-- `A049450(n)+∑[n]` -/
def P8869772682008954848.Spec : Prop :=
  ∀ n, P8869772682008954848.a n = A022264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8869772682008954848.correct : P8869772682008954848.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022264] [A022264.P8869772682008954848.f1, A022264.P8869772682008954848.a, A022264.P2699644023608496467.a] [A049450, A049450.P1815257678583562472.a]

end A022264

/-!
# A022265: a(n) = n*(7*n + 1)/2.

The programs for A022265, the canonical program `A022265.P16574911985288338222` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022265 has offset 0).

The definition of A022265 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(7*n+1)/2` (program `A022265.P1507790066662011827`, by `A022265.P1507790066662011827.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022265.P16630272814952323157

`C(7*n+1, 2)/7`
-/

namespace A022265.P16630272814952323157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (7 * n + 1) 2 : ℚ) / 7

end

end A022265.P16630272814952323157

namespace A022265

/-- `C(7*n+1, 2)/7` -/
def P16630272814952323157.Spec : Prop :=
  ∀ n, P16630272814952323157.a n = (A022265 n : ℚ)

end A022265

/-! ## A022265.P1507790066662011827

`n*(7*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022265.P1507790066662011827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (7 * n + 1) : ℚ) / 2

end

end A022265.P1507790066662011827

namespace A022265

/-- `n*(7*n+1)/2` -/
def P1507790066662011827.Spec : Prop :=
  ∀ n, P1507790066662011827.a n = (A022265 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P1507790066662011827.correct : P1507790066662011827.Spec := by
  intro n
  induction n with
  | zero => simp [A022265, A022265.P1507790066662011827.a, A022265.P16574911985288338222.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022265, Nat.add_sub_cancel, A022265.P1507790066662011827.a, A022265.P16574911985288338222.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022265

/-! ## A022265.P14676358635531443343

`ogf((4x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022265.P14676358635531443343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 3] [1, -3, 3, -1] n

end

end A022265.P14676358635531443343

namespace A022265

/-- `ogf((4x+3x^2)/(1-3x+3x^2-x^3))` -/
def P14676358635531443343.Spec : Prop :=
  ∀ n, P14676358635531443343.a n = A022265 n

/-- Found by the tactic `generating_function`. -/
theorem P14676358635531443343.correct : P14676358635531443343.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022265, Nat.add_sub_cancel, A022265.P14676358635531443343.a, A022265.P16574911985288338222.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022265

/-! ## A022265.P16574911985288338222

`7*n+a(n-1)-3` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022265

/-- `7*n+a(n-1)-3` -/
def P16574911985288338222.Spec : Prop :=
  ∀ n, P16574911985288338222.a n = A022265 n

theorem P16574911985288338222.correct : P16574911985288338222.Spec := by
  intro n
  simp only [A022265]

end A022265

/-! ## A022265.P8242181877183053874

`A049453(n)-A005475(n)`
-/

namespace A022265.P8242181877183053874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049453 n - A005475 n

end

end A022265.P8242181877183053874

namespace A022265

/-- `A049453(n)-A005475(n)` -/
def P8242181877183053874.Spec : Prop :=
  ∀ n, P8242181877183053874.a n = A022265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8242181877183053874.correct : P8242181877183053874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022265] [A022265.P8242181877183053874.a, A022265.P16574911985288338222.a] [A005475, A005475.P15184904620928258333.a, A049453, A049453.P17699736680454431626.a]

end A022265

/-! ## A022265.P13287121107740525509

`A000217(n)+3*A000290(n)`
-/

namespace A022265.P13287121107740525509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + 3 * A000290 n

end

end A022265.P13287121107740525509

namespace A022265

/-- `A000217(n)+3*A000290(n)` -/
def P13287121107740525509.Spec : Prop :=
  ∀ n, P13287121107740525509.a n = A022265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13287121107740525509.correct : P13287121107740525509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022265] [A022265.P13287121107740525509.a, A022265.P16574911985288338222.a] [A000217, A000217.P10269402890581615239.a, A000290, A000290.P12206242496348924484.a]

end A022265

/-! ## A022265.P17802468061077359832

`A000217(4*n)-A000217(3*n)`
-/

namespace A022265.P17802468061077359832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (4 * n) - A000217 (3 * n)

end

end A022265.P17802468061077359832

namespace A022265

/-- `A000217(4*n)-A000217(3*n)` -/
def P17802468061077359832.Spec : Prop :=
  ∀ n, P17802468061077359832.a n = A022265 n

end A022265

/-! ## A022265.P5248503134717904338

`A174738(7*n+3)`
-/

namespace A022265.P5248503134717904338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174738 (7 * n + 3)

end

end A022265.P5248503134717904338

namespace A022265

/-- `A174738(7*n+3)` -/
def P5248503134717904338.Spec : Prop :=
  ∀ n, P5248503134717904338.a n = A022265 n

end A022265

/-! ## A022265.P8506838782335002606

`(2*n)²-C(n, 2)`
-/

namespace A022265.P8506838782335002606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022265.P8506838782335002606

namespace A022265

/-- `(2*n)²-C(n, 2)` -/
def P8506838782335002606.Spec : Prop :=
  ∀ n, P8506838782335002606.a n = A022265 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8506838782335002606.correct : P8506838782335002606.Spec := by
  sequence_tactic Tactics.keepers_merged [A022265] [A022265.P8506838782335002606.a, A022265.P16574911985288338222.a] []

end A022265

/-! ## A022265.P11208135112464250838

`∑[a(n-1)+7]` with `a(0)=0, a(1)=4`
-/

namespace A022265.P11208135112464250838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  f1 (n - 1) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022265.P11208135112464250838

namespace A022265

/-- `∑[a(n-1)+7]` -/
def P11208135112464250838.Spec : Prop :=
  ∀ n, (P11208135112464250838.a n : ℤ) = A022265 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11208135112464250838.correct : P11208135112464250838.Spec := by
  sequence_tactic Tactics.keepers_merged [A022265] [A022265.P11208135112464250838.f1, A022265.P11208135112464250838.a, A022265.P16574911985288338222.a] []

end A022265

/-! ## A022265.P18332097514165181383

`∑[ogf((4x+3x^2)/(1-2x+x^2))]`
-/

namespace A022265.P18332097514165181383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022265.P18332097514165181383

namespace A022265

/-- `∑[ogf((4x+3x^2)/(1-2x+x^2))]` -/
def P18332097514165181383.Spec : Prop :=
  ∀ n, P18332097514165181383.a n = A022265 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18332097514165181383.correct : P18332097514165181383.Spec := by
  sequence_tactic Tactics.keepers_merged [A022265] [A022265.P18332097514165181383.f1, A022265.P18332097514165181383.a, A022265.P16574911985288338222.a] []

end A022265

/-! ## A022265.P17705127754166788930

`3-∑[a(n-1)-7]` with `a(0)=3`
-/

namespace A022265.P17705127754166788930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022265.P17705127754166788930

namespace A022265

/-- `3-∑[a(n-1)-7]` -/
def P17705127754166788930.Spec : Prop :=
  ∀ n, P17705127754166788930.a n = A022265 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17705127754166788930.correct : P17705127754166788930.Spec := by
  sequence_tactic Tactics.keepers_merged [A022265] [A022265.P17705127754166788930.f1, A022265.P17705127754166788930.a, A022265.P16574911985288338222.a] []

end A022265

/-! ## A022265.P5954367864725247281

`7*n-(3-a(n-1))` with `a(0)=0`
-/

namespace A022265.P5954367864725247281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (7 * n : ℤ) - (3 - a (n - 1))

end

end A022265.P5954367864725247281

namespace A022265

/-- `7*n-(3-a(n-1))` -/
def P5954367864725247281.Spec : Prop :=
  ∀ n, P5954367864725247281.a n = A022265 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5954367864725247281.correct : P5954367864725247281.Spec := by
  intro n
  simp only [A022265, Nat.add_sub_cancel, A022265.P5954367864725247281.a, A022265.P16574911985288338222.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A022265

/-! ## A022265.P13374799400351940104

`(2*n)²-lcm(n, n-1)/2`
-/

namespace A022265.P13374799400351940104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ 2 : ℚ) - (Int.lcm (n : ℤ) ((n : ℤ) - 1) : ℚ) / 2

end

end A022265.P13374799400351940104

namespace A022265

/-- `(2*n)²-lcm(n, n-1)/2` -/
def P13374799400351940104.Spec : Prop :=
  ∀ n, P13374799400351940104.a n = (A022265 n : ℚ)

end A022265

/-! ## A022265.P14522199861658987836

`xor(∑[n-1]-(2*n)², -1)`
-/

namespace A022265.P14522199861658987836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (∑ j ∈ Finset.range (n + 1), f1 j - ((2 * n) ^ 2 : ℤ)) (-1)

end

end A022265.P14522199861658987836

namespace A022265

/-- `xor(∑[n-1]-(2*n)², -1)` -/
def P14522199861658987836.Spec : Prop :=
  ∀ n, P14522199861658987836.a n = A022265 n

end A022265

/-! ## A022265.P16879546715972052141

`A006124(n)-3`
-/

namespace A022265.P16879546715972052141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006124 n - 3

end

end A022265.P16879546715972052141

namespace A022265

/-- `A006124(n)-3` -/
def P16879546715972052141.Spec : Prop :=
  ∀ n, P16879546715972052141.a n = A022265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16879546715972052141.correct : P16879546715972052141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022265] [A022265.P16879546715972052141.a, A022265.P16574911985288338222.a] [A006124, A006124.P12203166438121238281.a]

end A022265

/-! ## A022265.P14349652730317413997

`A022264(n)+n`
-/

namespace A022265.P14349652730317413997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022264 n + (n : ℤ)

end

end A022265.P14349652730317413997

namespace A022265

/-- `A022264(n)+n` -/
def P14349652730317413997.Spec : Prop :=
  ∀ n, P14349652730317413997.a n = A022265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14349652730317413997.correct : P14349652730317413997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022265] [A022265.P14349652730317413997.a, A022265.P16574911985288338222.a] [A022264, A022264.P2699644023608496467.a]

end A022265

/-! ## A022265.P2983814250133518028

`A186029(n)-n`
-/

namespace A022265.P2983814250133518028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186029 n - (n : ℤ)

end

end A022265.P2983814250133518028

namespace A022265

/-- `A186029(n)-n` -/
def P2983814250133518028.Spec : Prop :=
  ∀ n, P2983814250133518028.a n = A022265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2983814250133518028.correct : P2983814250133518028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022265] [A022265.P2983814250133518028.a, A022265.P16574911985288338222.a] [A186029, A186029.P5831791685190948445.a]

end A022265

/-! ## A022265.P3247676491455548648

`A005475(n)+n²`
-/

namespace A022265.P3247676491455548648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005475 n + (n ^ 2 : ℤ)

end

end A022265.P3247676491455548648

namespace A022265

/-- `A005475(n)+n²` -/
def P3247676491455548648.Spec : Prop :=
  ∀ n, P3247676491455548648.a n = A022265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3247676491455548648.correct : P3247676491455548648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022265] [A022265.P3247676491455548648.a, A022265.P16574911985288338222.a] [A005475, A005475.P15184904620928258333.a]

end A022265

/-! ## A022265.P8919405879504013

`A022267(n)-n²`
-/

namespace A022265.P8919405879504013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022267 n - (n ^ 2 : ℤ)

end

end A022265.P8919405879504013

namespace A022265

/-- `A022267(n)-n²` -/
def P8919405879504013.Spec : Prop :=
  ∀ n, P8919405879504013.a n = A022265 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8919405879504013.correct : P8919405879504013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022265] [A022265.P8919405879504013.a, A022265.P16574911985288338222.a] [A022267, A022267.P13664173545083149253.a]

end A022265

/-!
# A022266: a(n) = n*(9*n - 1)/2.

The programs for A022266, the canonical program `A022266.P7379945511447748601` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022266 has offset 0).

The definition of A022266 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(9*n-1)/2` (program `A022266.P15142665201138217865`, by `A022266.P15142665201138217865.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022266.P17036417405594876715

`C(9*n, 2)/9`
-/

namespace A022266.P17036417405594876715
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (9 * n) 2 : ℚ) / 9

end

end A022266.P17036417405594876715

namespace A022266

/-- `C(9*n, 2)/9` -/
def P17036417405594876715.Spec : Prop :=
  ∀ n, P17036417405594876715.a n = (A022266 n : ℚ)

end A022266

/-! ## A022266.P15142665201138217865

`n*(9*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022266.P15142665201138217865
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((9 * n : ℤ) - 1) : ℚ) / 2

end

end A022266.P15142665201138217865

namespace A022266

/-- `n*(9*n-1)/2` -/
def P15142665201138217865.Spec : Prop :=
  ∀ n, P15142665201138217865.a n = (A022266 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P15142665201138217865.correct : P15142665201138217865.Spec := by
  intro n
  induction n with
  | zero => simp [A022266, A022266.P15142665201138217865.a, A022266.P7379945511447748601.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022266, Nat.add_sub_cancel, A022266.P15142665201138217865.a, A022266.P7379945511447748601.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022266

/-! ## A022266.P8183953487434596699

`ogf((4x+5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022266.P8183953487434596699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 5] [1, -3, 3, -1] n

end

end A022266.P8183953487434596699

namespace A022266

/-- `ogf((4x+5x^2)/(1-3x+3x^2-x^3))` -/
def P8183953487434596699.Spec : Prop :=
  ∀ n, P8183953487434596699.a n = A022266 n

/-- Found by the tactic `generating_function`. -/
theorem P8183953487434596699.correct : P8183953487434596699.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022266, Nat.add_sub_cancel, A022266.P8183953487434596699.a, A022266.P7379945511447748601.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022266

/-! ## A022266.P7379945511447748601

`9*n+a(n-1)-5` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022266

/-- `9*n+a(n-1)-5` -/
def P7379945511447748601.Spec : Prop :=
  ∀ n, P7379945511447748601.a n = A022266 n

theorem P7379945511447748601.correct : P7379945511447748601.Spec := by
  intro n
  simp only [A022266]

end A022266

/-! ## A022266.P682918024224344804

`A049452(n)-A000326(n)`
-/

namespace A022266.P682918024224344804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049452 n - A000326 n

end

end A022266.P682918024224344804

namespace A022266

/-- `A049452(n)-A000326(n)` -/
def P682918024224344804.Spec : Prop :=
  ∀ n, P682918024224344804.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P682918024224344804.correct : P682918024224344804.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P682918024224344804.a, A022266.P7379945511447748601.a] [A000326, A000326.P15785277619453972366.a, A049452, A049452.P12714994684333640872.a]

end A022266

/-! ## A022266.P1191373314598551702

`A218470(9*n+3)`
-/

namespace A022266.P1191373314598551702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218470 (9 * n + 3)

end

end A022266.P1191373314598551702

namespace A022266

/-- `A218470(9*n+3)` -/
def P1191373314598551702.Spec : Prop :=
  ∀ n, P1191373314598551702.a n = A022266 n

end A022266

/-! ## A022266.P16268611495928545964

`C(3*n, 2)+n`
-/

namespace A022266.P16268611495928545964
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) 2 + n

end

end A022266.P16268611495928545964

namespace A022266

/-- `C(3*n, 2)+n` -/
def P16268611495928545964.Spec : Prop :=
  ∀ n, (P16268611495928545964.a n : ℤ) = A022266 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16268611495928545964.correct : P16268611495928545964.Spec := by
  sequence_tactic Tactics.offset_window_closers [A022266] [A022266.P16268611495928545964.a, A022266.P7379945511447748601.a] []

end A022266

/-! ## A022266.P3773394276876932352

`∑[a(n-1)+9]` with `a(0)=0, a(1)=4`
-/

namespace A022266.P3773394276876932352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  f1 (n - 1) + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022266.P3773394276876932352

namespace A022266

/-- `∑[a(n-1)+9]` -/
def P3773394276876932352.Spec : Prop :=
  ∀ n, (P3773394276876932352.a n : ℤ) = A022266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3773394276876932352.correct : P3773394276876932352.Spec := by
  sequence_tactic Tactics.keepers_merged [A022266] [A022266.P3773394276876932352.f1, A022266.P3773394276876932352.a, A022266.P7379945511447748601.a] []

end A022266

/-! ## A022266.P10041165019834893219

`∑[ogf((4x+5x^2)/(1-2x+x^2))]`
-/

namespace A022266.P10041165019834893219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022266.P10041165019834893219

namespace A022266

/-- `∑[ogf((4x+5x^2)/(1-2x+x^2))]` -/
def P10041165019834893219.Spec : Prop :=
  ∀ n, P10041165019834893219.a n = A022266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10041165019834893219.correct : P10041165019834893219.Spec := by
  sequence_tactic Tactics.keepers_merged [A022266] [A022266.P10041165019834893219.f1, A022266.P10041165019834893219.a, A022266.P7379945511447748601.a] []

end A022266

/-! ## A022266.P1614757605101656085

`5-∑[a(n-1)-9]` with `a(0)=5`
-/

namespace A022266.P1614757605101656085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022266.P1614757605101656085

namespace A022266

/-- `5-∑[a(n-1)-9]` -/
def P1614757605101656085.Spec : Prop :=
  ∀ n, P1614757605101656085.a n = A022266 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1614757605101656085.correct : P1614757605101656085.Spec := by
  sequence_tactic Tactics.keepers_merged [A022266] [A022266.P1614757605101656085.f1, A022266.P1614757605101656085.a, A022266.P7379945511447748601.a] []

end A022266

/-! ## A022266.P2198598717290543613

`∑[fp[((n+3)/3)²/(n+1)]]`
-/

namespace A022266.P2198598717290543613
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℚ) / 3) ^ 2 / (n + 1 : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022266.P2198598717290543613

namespace A022266

/-- `∑[fp[((n+3)/3)²/(n+1)]]` -/
def P2198598717290543613.Spec : Prop :=
  ∀ n, (P2198598717290543613.a n : ℤ) = A022266 n

end A022266

/-! ## A022266.P10951774607142217976

`A276819(n)-1`
-/

namespace A022266.P10951774607142217976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276819 n - 1

end

end A022266.P10951774607142217976

namespace A022266

/-- `A276819(n)-1` -/
def P10951774607142217976.Spec : Prop :=
  ∀ n, P10951774607142217976.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10951774607142217976.correct : P10951774607142217976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P10951774607142217976.a, A022266.P7379945511447748601.a] [A276819, A276819.P10114342423501417068.a]

end A022266

/-! ## A022266.P10136974188616127385

`A062741(n)+n`
-/

namespace A022266.P10136974188616127385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062741 n + (n : ℤ)

end

end A022266.P10136974188616127385

namespace A022266

/-- `A062741(n)+n` -/
def P10136974188616127385.Spec : Prop :=
  ∀ n, P10136974188616127385.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10136974188616127385.correct : P10136974188616127385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P10136974188616127385.a, A022266.P7379945511447748601.a] [A062741, A062741.P8795457046949095258.a]

end A022266

/-! ## A022266.P17300949381072542720

`A022267(n)-n`
-/

namespace A022266.P17300949381072542720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022267 n - (n : ℤ)

end

end A022266.P17300949381072542720

namespace A022266

/-- `A022267(n)-n` -/
def P17300949381072542720.Spec : Prop :=
  ∀ n, P17300949381072542720.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17300949381072542720.correct : P17300949381072542720.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P17300949381072542720.a, A022266.P7379945511447748601.a] [A022267, A022267.P13664173545083149253.a]

end A022266

/-! ## A022266.P684713075237459249

`A022264(n)+n²`
-/

namespace A022266.P684713075237459249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022264 n + (n ^ 2 : ℤ)

end

end A022266.P684713075237459249

namespace A022266

/-- `A022264(n)+n²` -/
def P684713075237459249.Spec : Prop :=
  ∀ n, P684713075237459249.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P684713075237459249.correct : P684713075237459249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P684713075237459249.a, A022266.P7379945511447748601.a] [A022264, A022264.P2699644023608496467.a]

end A022266

/-! ## A022266.P1302082691716824995

`A022268(n)-n²`
-/

namespace A022266.P1302082691716824995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022268 n - (n ^ 2 : ℤ)

end

end A022266.P1302082691716824995

namespace A022266

/-- `A022268(n)-n²` -/
def P1302082691716824995.Spec : Prop :=
  ∀ n, P1302082691716824995.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1302082691716824995.correct : P1302082691716824995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P1302082691716824995.a, A022266.P7379945511447748601.a] [A022268, A022268.P10958892736804617201.a]

end A022266

/-! ## A022266.P11894759990777133211

`A033991(n)+∑[n]`
-/

namespace A022266.P11894759990777133211
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033991 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022266.P11894759990777133211

namespace A022266

/-- `A033991(n)+∑[n]` -/
def P11894759990777133211.Spec : Prop :=
  ∀ n, P11894759990777133211.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11894759990777133211.correct : P11894759990777133211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P11894759990777133211.f1, A022266.P11894759990777133211.a, A022266.P7379945511447748601.a] [A033991, A033991.P11968073306702908903.a]

end A022266

/-! ## A022266.P5840671241116976119

`A033429(n)-∑[n]`
-/

namespace A022266.P5840671241116976119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033429 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022266.P5840671241116976119

namespace A022266

/-- `A033429(n)-∑[n]` -/
def P5840671241116976119.Spec : Prop :=
  ∀ n, P5840671241116976119.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5840671241116976119.correct : P5840671241116976119.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P5840671241116976119.f1, A022266.P5840671241116976119.a, A022266.P7379945511447748601.a] [A033429, A033429.P6959806467874002675.a]

end A022266

/-! ## A022266.P5545931848318744192

`A006137(n)-(n+1)`
-/

namespace A022266.P5545931848318744192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006137 n - (n + 1 : ℤ)

end

end A022266.P5545931848318744192

namespace A022266

/-- `A006137(n)-(n+1)` -/
def P5545931848318744192.Spec : Prop :=
  ∀ n, P5545931848318744192.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5545931848318744192.correct : P5545931848318744192.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P5545931848318744192.a, A022266.P7379945511447748601.a] [A006137, A006137.P269046196185100711.a]

end A022266

/-! ## A022266.P12284212805367853583

`A080855(n)-1+n`
-/

namespace A022266.P12284212805367853583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080855 n - 1 + (n : ℤ)

end

end A022266.P12284212805367853583

namespace A022266

/-- `A080855(n)-1+n` -/
def P12284212805367853583.Spec : Prop :=
  ∀ n, P12284212805367853583.a n = A022266 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12284212805367853583.correct : P12284212805367853583.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022266] [A022266.P12284212805367853583.a, A022266.P7379945511447748601.a] [A080855, A080855.P11017831889788592155.a]

end A022266

/-!
# A022267: a(n) = n*(9*n + 1)/2.

The programs for A022267, the canonical program `A022267.P13664173545083149253` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022267 has offset 0).

The definition of A022267 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(9*n+1)/2` (program `A022267.P16926893697860587047`, by `A022267.P16926893697860587047.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022267.P12699257515948345652

`C(9*n+1, 2)/9`
-/

namespace A022267.P12699257515948345652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (9 * n + 1) 2 : ℚ) / 9

end

end A022267.P12699257515948345652

namespace A022267

/-- `C(9*n+1, 2)/9` -/
def P12699257515948345652.Spec : Prop :=
  ∀ n, P12699257515948345652.a n = (A022267 n : ℚ)

end A022267

/-! ## A022267.P16926893697860587047

`n*(9*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022267.P16926893697860587047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (9 * n + 1) : ℚ) / 2

end

end A022267.P16926893697860587047

namespace A022267

/-- `n*(9*n+1)/2` -/
def P16926893697860587047.Spec : Prop :=
  ∀ n, P16926893697860587047.a n = (A022267 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P16926893697860587047.correct : P16926893697860587047.Spec := by
  intro n
  induction n with
  | zero => simp [A022267, A022267.P16926893697860587047.a, A022267.P13664173545083149253.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022267, Nat.add_sub_cancel, A022267.P16926893697860587047.a, A022267.P13664173545083149253.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022267

/-! ## A022267.P6857507584972726413

`ogf((5x+4x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022267.P6857507584972726413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 4] [1, -3, 3, -1] n

end

end A022267.P6857507584972726413

namespace A022267

/-- `ogf((5x+4x^2)/(1-3x+3x^2-x^3))` -/
def P6857507584972726413.Spec : Prop :=
  ∀ n, P6857507584972726413.a n = A022267 n

/-- Found by the tactic `generating_function`. -/
theorem P6857507584972726413.correct : P6857507584972726413.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022267, Nat.add_sub_cancel, A022267.P6857507584972726413.a, A022267.P13664173545083149253.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022267

/-! ## A022267.P13664173545083149253

`9*n+a(n-1)-4` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022267

/-- `9*n+a(n-1)-4` -/
def P13664173545083149253.Spec : Prop :=
  ∀ n, P13664173545083149253.a n = A022267 n

theorem P13664173545083149253.correct : P13664173545083149253.Spec := by
  intro n
  simp only [A022267]

end A022267

/-! ## A022267.P3478724111961155470

`A060544(n+1)-A016813(n)`
-/

namespace A022267.P3478724111961155470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060544 (n + 1) - A016813 n

end

end A022267.P3478724111961155470

namespace A022267

/-- `A060544(n+1)-A016813(n)` -/
def P3478724111961155470.Spec : Prop :=
  ∀ n, P3478724111961155470.a n = A022267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3478724111961155470.correct : P3478724111961155470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022267] [A022267.P3478724111961155470.a, A022267.P13664173545083149253.a] [A016813, A016813.P15626904835145642280.a, A060544, A060544.P10494938980490359141.a]

end A022267

/-! ## A022267.P72904052607513666

`4*A000217(n)+A000566(n)`
-/

namespace A022267.P72904052607513666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000217 n + A000566 n

end

end A022267.P72904052607513666

namespace A022267

/-- `4*A000217(n)+A000566(n)` -/
def P72904052607513666.Spec : Prop :=
  ∀ n, P72904052607513666.a n = A022267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P72904052607513666.correct : P72904052607513666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022267] [A022267.P72904052607513666.a, A022267.P13664173545083149253.a] [A000217, A000217.P10269402890581615239.a, A000566, A000566.P16729495925051193587.a]

end A022267

/-! ## A022267.P96163814065845413

`A000217(5*n)-A000217(4*n)`
-/

namespace A022267.P96163814065845413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (5 * n) - A000217 (4 * n)

end

end A022267.P96163814065845413

namespace A022267

/-- `A000217(5*n)-A000217(4*n)` -/
def P96163814065845413.Spec : Prop :=
  ∀ n, P96163814065845413.a n = A022267 n

end A022267

/-! ## A022267.P10850584814433508807

`A218470(9*n+4)`
-/

namespace A022267.P10850584814433508807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218470 (9 * n + 4)

end

end A022267.P10850584814433508807

namespace A022267

/-- `A218470(9*n+4)` -/
def P10850584814433508807.Spec : Prop :=
  ∀ n, P10850584814433508807.a n = A022267 n

end A022267

/-! ## A022267.P2527361663779526092

`5*n²-C(n, 2)`
-/

namespace A022267.P2527361663779526092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022267.P2527361663779526092

namespace A022267

/-- `5*n²-C(n, 2)` -/
def P2527361663779526092.Spec : Prop :=
  ∀ n, P2527361663779526092.a n = A022267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2527361663779526092.correct : P2527361663779526092.Spec := by
  sequence_tactic Tactics.keepers_merged [A022267] [A022267.P2527361663779526092.a, A022267.P13664173545083149253.a] []

end A022267

/-! ## A022267.P5794876886782675445

`∑[a(n-1)+9]` with `a(0)=0, a(1)=5`
-/

namespace A022267.P5794876886782675445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  f1 (n - 1) + 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022267.P5794876886782675445

namespace A022267

/-- `∑[a(n-1)+9]` -/
def P5794876886782675445.Spec : Prop :=
  ∀ n, (P5794876886782675445.a n : ℤ) = A022267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5794876886782675445.correct : P5794876886782675445.Spec := by
  sequence_tactic Tactics.keepers_merged [A022267] [A022267.P5794876886782675445.f1, A022267.P5794876886782675445.a, A022267.P13664173545083149253.a] []

end A022267

/-! ## A022267.P17040095022507204878

`C(3*n+1, 2)-n`
-/

namespace A022267.P17040095022507204878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (3 * n + 1) 2 : ℤ) - (n : ℤ)

end

end A022267.P17040095022507204878

namespace A022267

/-- `C(3*n+1, 2)-n` -/
def P17040095022507204878.Spec : Prop :=
  ∀ n, P17040095022507204878.a n = A022267 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17040095022507204878.correct : P17040095022507204878.Spec := by
  sequence_tactic Tactics.offset_window_closers [A022267] [A022267.P17040095022507204878.a, A022267.P13664173545083149253.a] []

end A022267

/-! ## A022267.P5223879023217211841

`∑[ogf((5x+4x^2)/(1-2x+x^2))]`
-/

namespace A022267.P5223879023217211841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 4] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022267.P5223879023217211841

namespace A022267

/-- `∑[ogf((5x+4x^2)/(1-2x+x^2))]` -/
def P5223879023217211841.Spec : Prop :=
  ∀ n, P5223879023217211841.a n = A022267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5223879023217211841.correct : P5223879023217211841.Spec := by
  sequence_tactic Tactics.keepers_merged [A022267] [A022267.P5223879023217211841.f1, A022267.P5223879023217211841.a, A022267.P13664173545083149253.a] []

end A022267

/-! ## A022267.P12572219459098400228

`4-∑[a(n-1)-9]` with `a(0)=4`
-/

namespace A022267.P12572219459098400228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f1 =>
  f1 (n - 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022267.P12572219459098400228

namespace A022267

/-- `4-∑[a(n-1)-9]` -/
def P12572219459098400228.Spec : Prop :=
  ∀ n, P12572219459098400228.a n = A022267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12572219459098400228.correct : P12572219459098400228.Spec := by
  sequence_tactic Tactics.keepers_merged [A022267] [A022267.P12572219459098400228.f1, A022267.P12572219459098400228.a, A022267.P13664173545083149253.a] []

end A022267

/-! ## A022267.P13833229935377889077

`9*n-(4-a(n-1))` with `a(0)=0`
-/

namespace A022267.P13833229935377889077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (9 * n : ℤ) - (4 - a (n - 1))

end

end A022267.P13833229935377889077

namespace A022267

/-- `9*n-(4-a(n-1))` -/
def P13833229935377889077.Spec : Prop :=
  ∀ n, P13833229935377889077.a n = A022267 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13833229935377889077.correct : P13833229935377889077.Spec := by
  intro n
  simp only [A022267, Nat.add_sub_cancel, A022267.P13833229935377889077.a, A022267.P13664173545083149253.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A022267

/-! ## A022267.P17936509514635727283

`∑[fp[((n+3)/3)²/(n+2)]]`
-/

namespace A022267.P17936509514635727283
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3 : ℚ) / 3) ^ 2 / (n + 2 : ℚ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022267.P17936509514635727283

namespace A022267

/-- `∑[fp[((n+3)/3)²/(n+2)]]` -/
def P17936509514635727283.Spec : Prop :=
  ∀ n, (P17936509514635727283.a n : ℤ) = A022267 n

end A022267

/-! ## A022267.P6764616545462715546

`Δ[(n-1)*Δ[(n-1)*C(n, 2)]]`
-/

namespace A022267.P6764616545462715546
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (Nat.choose n 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022267.P6764616545462715546

namespace A022267

/-- `Δ[(n-1)*Δ[(n-1)*C(n, 2)]]` -/
def P6764616545462715546.Spec : Prop :=
  ∀ n, P6764616545462715546.a n = A022267 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6764616545462715546.correct : P6764616545462715546.Spec := by
  sequence_tactic Tactics.keepers_merged [A022267] [A022267.P6764616545462715546.f2, A022267.P6764616545462715546.f1, A022267.P6764616545462715546.a, A022267.P13664173545083149253.a] []

end A022267

/-! ## A022267.P1570361355591439660

`A006137(n)-1`
-/

namespace A022267.P1570361355591439660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006137 n - 1

end

end A022267.P1570361355591439660

namespace A022267

/-- `A006137(n)-1` -/
def P1570361355591439660.Spec : Prop :=
  ∀ n, P1570361355591439660.a n = A022267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1570361355591439660.correct : P1570361355591439660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022267] [A022267.P1570361355591439660.a, A022267.P13664173545083149253.a] [A006137, A006137.P269046196185100711.a]

end A022267

/-! ## A022267.P14346256460829148867

`A022266(n)+n`
-/

namespace A022267.P14346256460829148867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022266 n + (n : ℤ)

end

end A022267.P14346256460829148867

namespace A022267

/-- `A022266(n)+n` -/
def P14346256460829148867.Spec : Prop :=
  ∀ n, P14346256460829148867.a n = A022267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14346256460829148867.correct : P14346256460829148867.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022267] [A022267.P14346256460829148867.a, A022267.P13664173545083149253.a] [A022266, A022266.P7379945511447748601.a]

end A022267

/-! ## A022267.P9392747159076712587

`A081266(n)-n`
-/

namespace A022267.P9392747159076712587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081266 n - (n : ℤ)

end

end A022267.P9392747159076712587

namespace A022267

/-- `A081266(n)-n` -/
def P9392747159076712587.Spec : Prop :=
  ∀ n, P9392747159076712587.a n = A022267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9392747159076712587.correct : P9392747159076712587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022267] [A022267.P9392747159076712587.a, A022267.P13664173545083149253.a] [A081266, A081266.P4675071685135098826.a]

end A022267

/-! ## A022267.P1862566390542901836

`∑[A122709(n)-1]`
-/

namespace A022267.P1862566390542901836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122709 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022267.P1862566390542901836

namespace A022267

/-- `∑[A122709(n)-1]` -/
def P1862566390542901836.Spec : Prop :=
  ∀ n, P1862566390542901836.a n = A022267 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1862566390542901836.correct : P1862566390542901836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022267] [A022267.P1862566390542901836.f1, A022267.P1862566390542901836.a, A022267.P13664173545083149253.a] [A122709, A122709.P4151605629982792970.a]

end A022267

/-!
# A022268: a(n) = n*(11*n - 1)/2.

The programs for A022268, the canonical program `A022268.P10958892736804617201` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022268 has offset 0).

The definition of A022268 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(11*n-1)/2` (program `A022268.P7631669911160276569`, by `A022268.P7631669911160276569.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022268.P7631669911160276569

`n*(11*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022268.P7631669911160276569
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((11 * n : ℤ) - 1) : ℚ) / 2

end

end A022268.P7631669911160276569

namespace A022268

/-- `n*(11*n-1)/2` -/
def P7631669911160276569.Spec : Prop :=
  ∀ n, P7631669911160276569.a n = (A022268 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P7631669911160276569.correct : P7631669911160276569.Spec := by
  intro n
  induction n with
  | zero => simp [A022268, A022268.P7631669911160276569.a, A022268.P10958892736804617201.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022268, Nat.add_sub_cancel, A022268.P7631669911160276569.a, A022268.P10958892736804617201.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022268

/-! ## A022268.P5576740772171615712

`ogf((5x+6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022268.P5576740772171615712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 6] [1, -3, 3, -1] n

end

end A022268.P5576740772171615712

namespace A022268

/-- `ogf((5x+6x^2)/(1-3x+3x^2-x^3))` -/
def P5576740772171615712.Spec : Prop :=
  ∀ n, P5576740772171615712.a n = A022268 n

/-- Found by the tactic `generating_function`. -/
theorem P5576740772171615712.correct : P5576740772171615712.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022268, Nat.add_sub_cancel, A022268.P5576740772171615712.a, A022268.P10958892736804617201.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022268

/-! ## A022268.P10958892736804617201

`11*n+a(n-1)-6` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022268

/-- `11*n+a(n-1)-6` -/
def P10958892736804617201.Spec : Prop :=
  ∀ n, P10958892736804617201.a n = A022268 n

theorem P10958892736804617201.correct : P10958892736804617201.Spec := by
  intro n
  simp only [A022268]

end A022268

/-! ## A022268.P8382583280915558322

`C(11*n, 2)/11`
-/

namespace A022268.P8382583280915558322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (11 * n) 2 : ℚ) / 11

end

end A022268.P8382583280915558322

namespace A022268

/-- `C(11*n, 2)/11` -/
def P8382583280915558322.Spec : Prop :=
  ∀ n, P8382583280915558322.a n = (A022268 n : ℚ)

end A022268

/-! ## A022268.P6107327447432964028

`5*n²+C(n, 2)`
-/

namespace A022268.P6107327447432964028
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n ^ 2 + Nat.choose n 2

end

end A022268.P6107327447432964028

namespace A022268

/-- `5*n²+C(n, 2)` -/
def P6107327447432964028.Spec : Prop :=
  ∀ n, (P6107327447432964028.a n : ℤ) = A022268 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6107327447432964028.correct : P6107327447432964028.Spec := by
  sequence_tactic Tactics.keepers_merged [A022268] [A022268.P6107327447432964028.a, A022268.P10958892736804617201.a] []

end A022268

/-! ## A022268.P7010563969553295900

`∑[a(n-1)+11]` with `a(0)=0, a(1)=5`
-/

namespace A022268.P7010563969553295900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  f1 (n - 1) + 11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022268.P7010563969553295900

namespace A022268

/-- `∑[a(n-1)+11]` -/
def P7010563969553295900.Spec : Prop :=
  ∀ n, (P7010563969553295900.a n : ℤ) = A022268 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7010563969553295900.correct : P7010563969553295900.Spec := by
  sequence_tactic Tactics.keepers_merged [A022268] [A022268.P7010563969553295900.f1, A022268.P7010563969553295900.a, A022268.P10958892736804617201.a] []

end A022268

/-! ## A022268.P10350452934330753206

`∑[ogf((5x+6x^2)/(1-2x+x^2))]`
-/

namespace A022268.P10350452934330753206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 6] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022268.P10350452934330753206

namespace A022268

/-- `∑[ogf((5x+6x^2)/(1-2x+x^2))]` -/
def P10350452934330753206.Spec : Prop :=
  ∀ n, P10350452934330753206.a n = A022268 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10350452934330753206.correct : P10350452934330753206.Spec := by
  sequence_tactic Tactics.keepers_merged [A022268] [A022268.P10350452934330753206.f1, A022268.P10350452934330753206.a, A022268.P10958892736804617201.a] []

end A022268

/-! ## A022268.P3272564096930725353

`6-∑[a(n-1)-11]` with `a(0)=6`
-/

namespace A022268.P3272564096930725353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - 11

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022268.P3272564096930725353

namespace A022268

/-- `6-∑[a(n-1)-11]` -/
def P3272564096930725353.Spec : Prop :=
  ∀ n, P3272564096930725353.a n = A022268 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3272564096930725353.correct : P3272564096930725353.Spec := by
  sequence_tactic Tactics.keepers_merged [A022268] [A022268.P3272564096930725353.f1, A022268.P3272564096930725353.a, A022268.P10958892736804617201.a] []

end A022268

/-! ## A022268.P2798490759370291674

`(5*n-3)*3*n-(19*C(n, 2)+n)`
-/

namespace A022268.P2798490759370291674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((5 * n : ℤ) - 3) * (3 * n : ℤ) - (19 * Nat.choose n 2 + n : ℤ)

end

end A022268.P2798490759370291674

namespace A022268

/-- `(5*n-3)*3*n-(19*C(n, 2)+n)` -/
def P2798490759370291674.Spec : Prop :=
  ∀ n, P2798490759370291674.a n = A022268 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2798490759370291674.correct : P2798490759370291674.Spec := by
  sequence_tactic Tactics.keepers_merged [A022268] [A022268.P2798490759370291674.a, A022268.P10958892736804617201.a] []

end A022268

/-! ## A022268.P6397007531710661602

`A022269(n)-n`
-/

namespace A022268.P6397007531710661602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022269 n - (n : ℤ)

end

end A022268.P6397007531710661602

namespace A022268

/-- `A022269(n)-n` -/
def P6397007531710661602.Spec : Prop :=
  ∀ n, P6397007531710661602.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6397007531710661602.correct : P6397007531710661602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P6397007531710661602.a, A022268.P10958892736804617201.a] [A022269, A022269.P5798965338642264025.a]

end A022268

/-! ## A022268.P13738908302100908901

`A022266(n)+n²`
-/

namespace A022268.P13738908302100908901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022266 n + (n ^ 2 : ℤ)

end

end A022268.P13738908302100908901

namespace A022268

/-- `A022266(n)+n²` -/
def P13738908302100908901.Spec : Prop :=
  ∀ n, P13738908302100908901.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13738908302100908901.correct : P13738908302100908901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P13738908302100908901.a, A022268.P10958892736804617201.a] [A022266, A022266.P7379945511447748601.a]

end A022268

/-! ## A022268.P4319089291061597295

`A022270(n)-n²`
-/

namespace A022268.P4319089291061597295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022270 n - (n ^ 2 : ℤ)

end

end A022268.P4319089291061597295

namespace A022268

/-- `A022270(n)-n²` -/
def P4319089291061597295.Spec : Prop :=
  ∀ n, P4319089291061597295.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4319089291061597295.correct : P4319089291061597295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P4319089291061597295.a, A022268.P10958892736804617201.a] [A022270, A022270.P2547502979335075585.a]

end A022268

/-! ## A022268.P15421803156692296074

`A033581(n)-∑[n]`
-/

namespace A022268.P15421803156692296074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022268.P15421803156692296074

namespace A022268

/-- `A033581(n)-∑[n]` -/
def P15421803156692296074.Spec : Prop :=
  ∀ n, P15421803156692296074.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15421803156692296074.correct : P15421803156692296074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P15421803156692296074.f1, A022268.P15421803156692296074.a, A022268.P10958892736804617201.a] [A033581, A033581.P13583599227635646969.a]

end A022268

/-! ## A022268.P796594750883028893

`A226492(n)+2*n`
-/

namespace A022268.P796594750883028893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226492 n + (2 * n : ℤ)

end

end A022268.P796594750883028893

namespace A022268

/-- `A226492(n)+2*n` -/
def P796594750883028893.Spec : Prop :=
  ∀ n, P796594750883028893.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P796594750883028893.correct : P796594750883028893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P796594750883028893.a, A022268.P10958892736804617201.a] [A226492, A226492.P5755862298223284097.a]

end A022268

/-! ## A022268.P15463217744668029910

`A180223(n)+3*n`
-/

namespace A022268.P15463217744668029910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180223 n + (3 * n : ℤ)

end

end A022268.P15463217744668029910

namespace A022268

/-- `A180223(n)+3*n` -/
def P15463217744668029910.Spec : Prop :=
  ∀ n, P15463217744668029910.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15463217744668029910.correct : P15463217744668029910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P15463217744668029910.a, A022268.P10958892736804617201.a] [A180223, A180223.P16620297182991990532.a]

end A022268

/-! ## A022268.P11832330437522608246

`A254963(n)-2*n`
-/

namespace A022268.P11832330437522608246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254963 n - (2 * n : ℤ)

end

end A022268.P11832330437522608246

namespace A022268

/-- `A254963(n)-2*n` -/
def P11832330437522608246.Spec : Prop :=
  ∀ n, P11832330437522608246.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11832330437522608246.correct : P11832330437522608246.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P11832330437522608246.a, A022268.P10958892736804617201.a] [A254963, A254963.P14413098843753197950.a]

end A022268

/-! ## A022268.P16083766945192703640

`A051865(n)+4*n`
-/

namespace A022268.P16083766945192703640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051865 n + (4 * n : ℤ)

end

end A022268.P16083766945192703640

namespace A022268

/-- `A051865(n)+4*n` -/
def P16083766945192703640.Spec : Prop :=
  ∀ n, P16083766945192703640.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16083766945192703640.correct : P16083766945192703640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P16083766945192703640.a, A022268.P10958892736804617201.a] [A051865, A051865.P6403725485047841460.a]

end A022268

/-! ## A022268.P18231974533142640964

`A211013(n)-5*n`
-/

namespace A022268.P18231974533142640964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211013 n - (5 * n : ℤ)

end

end A022268.P18231974533142640964

namespace A022268

/-- `A211013(n)-5*n` -/
def P18231974533142640964.Spec : Prop :=
  ∀ n, P18231974533142640964.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18231974533142640964.correct : P18231974533142640964.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P18231974533142640964.a, A022268.P10958892736804617201.a] [A211013, A211013.P8757857130538096310.a]

end A022268

/-! ## A022268.P7610151107095543628

`A062741(n)+n²+n`
-/

namespace A022268.P7610151107095543628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062741 n + (n ^ 2 + n : ℤ)

end

end A022268.P7610151107095543628

namespace A022268

/-- `A062741(n)+n²+n` -/
def P7610151107095543628.Spec : Prop :=
  ∀ n, P7610151107095543628.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7610151107095543628.correct : P7610151107095543628.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P7610151107095543628.a, A022268.P10958892736804617201.a] [A062741, A062741.P8795457046949095258.a]

end A022268

/-! ## A022268.P8685680401557318675

`A022271(n)-(n²+n)`
-/

namespace A022268.P8685680401557318675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022271 n - (n ^ 2 + n : ℤ)

end

end A022268.P8685680401557318675

namespace A022268

/-- `A022271(n)-(n²+n)` -/
def P8685680401557318675.Spec : Prop :=
  ∀ n, P8685680401557318675.a n = A022268 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8685680401557318675.correct : P8685680401557318675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022268] [A022268.P8685680401557318675.a, A022268.P10958892736804617201.a] [A022271, A022271.P11082766484875666443.a]

end A022268

/-!
# A022269: a(n) = n*(11*n+1)/2.

The programs for A022269, the canonical program `A022269.P5798965338642264025` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022269 has offset 0).

The definition of A022269 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(11*n+1)/2` (program `A022269.P3896963725451025286`, by `A022269.P3896963725451025286.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022269.P3896963725451025286

`n*(11*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022269.P3896963725451025286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (11 * n + 1) : ℚ) / 2

end

end A022269.P3896963725451025286

namespace A022269

/-- `n*(11*n+1)/2` -/
def P3896963725451025286.Spec : Prop :=
  ∀ n, P3896963725451025286.a n = (A022269 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P3896963725451025286.correct : P3896963725451025286.Spec := by
  intro n
  induction n with
  | zero => simp [A022269, A022269.P3896963725451025286.a, A022269.P5798965338642264025.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022269, Nat.add_sub_cancel, A022269.P3896963725451025286.a, A022269.P5798965338642264025.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022269

/-! ## A022269.P11832172397989060124

`ogf((6x+5x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022269.P11832172397989060124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 5] [1, -3, 3, -1] n

end

end A022269.P11832172397989060124

namespace A022269

/-- `ogf((6x+5x^2)/(1-3x+3x^2-x^3))` -/
def P11832172397989060124.Spec : Prop :=
  ∀ n, P11832172397989060124.a n = A022269 n

/-- Found by the tactic `generating_function`. -/
theorem P11832172397989060124.correct : P11832172397989060124.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022269, Nat.add_sub_cancel, A022269.P11832172397989060124.a, A022269.P5798965338642264025.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022269

/-! ## A022269.P5798965338642264025

`11*n+a(n-1)-5` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022269

/-- `11*n+a(n-1)-5` -/
def P5798965338642264025.Spec : Prop :=
  ∀ n, P5798965338642264025.a n = A022269 n

theorem P5798965338642264025.correct : P5798965338642264025.Spec := by
  intro n
  simp only [A022269]

end A022269

/-! ## A022269.P6908441761776710343

`A000217(6*n)-A000217(5*n)`
-/

namespace A022269.P6908441761776710343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (6 * n) - A000217 (5 * n)

end

end A022269.P6908441761776710343

namespace A022269

/-- `A000217(6*n)-A000217(5*n)` -/
def P6908441761776710343.Spec : Prop :=
  ∀ n, P6908441761776710343.a n = A022269 n

end A022269

/-! ## A022269.P6323008707648252172

`A218530(11*n+5)`
-/

namespace A022269.P6323008707648252172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218530 (11 * n + 5)

end

end A022269.P6323008707648252172

namespace A022269

/-- `A218530(11*n+5)` -/
def P6323008707648252172.Spec : Prop :=
  ∀ n, P6323008707648252172.a n = A022269 n

end A022269

/-! ## A022269.P6721490077750756814

`∑[a(n-1)+11]` with `a(0)=0, a(1)=6`
-/

namespace A022269.P6721490077750756814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f1 =>
  f1 (n - 1) + 11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022269.P6721490077750756814

namespace A022269

/-- `∑[a(n-1)+11]` -/
def P6721490077750756814.Spec : Prop :=
  ∀ n, (P6721490077750756814.a n : ℤ) = A022269 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6721490077750756814.correct : P6721490077750756814.Spec := by
  sequence_tactic Tactics.keepers_merged [A022269] [A022269.P6721490077750756814.f1, A022269.P6721490077750756814.a, A022269.P5798965338642264025.a] []

end A022269

/-! ## A022269.P13561732555251377128

`6*n+11*C(n, 2)`
-/

namespace A022269.P13561732555251377128
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 11 * Nat.choose n 2

end

end A022269.P13561732555251377128

namespace A022269

/-- `6*n+11*C(n, 2)` -/
def P13561732555251377128.Spec : Prop :=
  ∀ n, (P13561732555251377128.a n : ℤ) = A022269 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13561732555251377128.correct : P13561732555251377128.Spec := by
  sequence_tactic Tactics.keepers_merged [A022269] [A022269.P13561732555251377128.a, A022269.P5798965338642264025.a] []

end A022269

/-! ## A022269.P2862749418051129440

`∑[ogf((6x+5x^2)/(1-2x+x^2))]`
-/

namespace A022269.P2862749418051129440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 5] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022269.P2862749418051129440

namespace A022269

/-- `∑[ogf((6x+5x^2)/(1-2x+x^2))]` -/
def P2862749418051129440.Spec : Prop :=
  ∀ n, P2862749418051129440.a n = A022269 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2862749418051129440.correct : P2862749418051129440.Spec := by
  sequence_tactic Tactics.keepers_merged [A022269] [A022269.P2862749418051129440.f1, A022269.P2862749418051129440.a, A022269.P5798965338642264025.a] []

end A022269

/-! ## A022269.P15484456250836487434

`5-∑[a(n-1)-11]` with `a(0)=5`
-/

namespace A022269.P15484456250836487434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5] fun n f1 =>
  f1 (n - 1) - 11

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022269.P15484456250836487434

namespace A022269

/-- `5-∑[a(n-1)-11]` -/
def P15484456250836487434.Spec : Prop :=
  ∀ n, P15484456250836487434.a n = A022269 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15484456250836487434.correct : P15484456250836487434.Spec := by
  sequence_tactic Tactics.keepers_merged [A022269] [A022269.P15484456250836487434.f1, A022269.P15484456250836487434.a, A022269.P5798965338642264025.a] []

end A022269

/-! ## A022269.P15452507326185757431

`abs(C(2*n, 2)-(8*n²-∑[n]))`
-/

namespace A022269.P15452507326185757431
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (2 * n) 2 : ℤ) - ((8 * n ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))|

end

end A022269.P15452507326185757431

namespace A022269

/-- `abs(C(2*n, 2)-(8*n²-∑[n]))` -/
def P15452507326185757431.Spec : Prop :=
  ∀ n, P15452507326185757431.a n = A022269 n

end A022269

/-! ## A022269.P6144776691644773212

`A022268(n)+n`
-/

namespace A022269.P6144776691644773212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022268 n + (n : ℤ)

end

end A022269.P6144776691644773212

namespace A022269

/-- `A022268(n)+n` -/
def P6144776691644773212.Spec : Prop :=
  ∀ n, P6144776691644773212.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6144776691644773212.correct : P6144776691644773212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P6144776691644773212.a, A022269.P5798965338642264025.a] [A022268, A022268.P10958892736804617201.a]

end A022269

/-! ## A022269.P12929797543957526627

`A254963(n)-n`
-/

namespace A022269.P12929797543957526627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254963 n - (n : ℤ)

end

end A022269.P12929797543957526627

namespace A022269

/-- `A254963(n)-n` -/
def P12929797543957526627.Spec : Prop :=
  ∀ n, P12929797543957526627.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12929797543957526627.correct : P12929797543957526627.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P12929797543957526627.a, A022269.P5798965338642264025.a] [A254963, A254963.P14413098843753197950.a]

end A022269

/-! ## A022269.P17320231870151478855

`A022267(n)+n²`
-/

namespace A022269.P17320231870151478855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022267 n + (n ^ 2 : ℤ)

end

end A022269.P17320231870151478855

namespace A022269

/-- `A022267(n)+n²` -/
def P17320231870151478855.Spec : Prop :=
  ∀ n, P17320231870151478855.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17320231870151478855.correct : P17320231870151478855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P17320231870151478855.a, A022269.P5798965338642264025.a] [A022267, A022267.P13664173545083149253.a]

end A022269

/-! ## A022269.P12725912758183976007

`A022271(n)-n²`
-/

namespace A022269.P12725912758183976007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022271 n - (n ^ 2 : ℤ)

end

end A022269.P12725912758183976007

namespace A022269

/-- `A022271(n)-n²` -/
def P12725912758183976007.Spec : Prop :=
  ∀ n, P12725912758183976007.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12725912758183976007.correct : P12725912758183976007.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P12725912758183976007.a, A022269.P5798965338642264025.a] [A022271, A022271.P11082766484875666443.a]

end A022269

/-! ## A022269.P10008508371970775435

`A033429(n)+∑[n]`
-/

namespace A022269.P10008508371970775435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033429 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022269.P10008508371970775435

namespace A022269

/-- `A033429(n)+∑[n]` -/
def P10008508371970775435.Spec : Prop :=
  ∀ n, P10008508371970775435.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10008508371970775435.correct : P10008508371970775435.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P10008508371970775435.f1, A022269.P10008508371970775435.a, A022269.P5798965338642264025.a] [A033429, A033429.P6959806467874002675.a]

end A022269

/-! ## A022269.P7655631083382033581

`A049453(n)-∑[n]`
-/

namespace A022269.P7655631083382033581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049453 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022269.P7655631083382033581

namespace A022269

/-- `A049453(n)-∑[n]` -/
def P7655631083382033581.Spec : Prop :=
  ∀ n, P7655631083382033581.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7655631083382033581.correct : P7655631083382033581.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P7655631083382033581.f1, A022269.P7655631083382033581.a, A022269.P5798965338642264025.a] [A049453, A049453.P17699736680454431626.a]

end A022269

/-! ## A022269.P10495967894851112361

`A226492(n)+3*n`
-/

namespace A022269.P10495967894851112361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226492 n + (3 * n : ℤ)

end

end A022269.P10495967894851112361

namespace A022269

/-- `A226492(n)+3*n` -/
def P10495967894851112361.Spec : Prop :=
  ∀ n, P10495967894851112361.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10495967894851112361.correct : P10495967894851112361.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P10495967894851112361.a, A022269.P5798965338642264025.a] [A226492, A226492.P5755862298223284097.a]

end A022269

/-! ## A022269.P9467536906610492207

`A180223(n)+4*n`
-/

namespace A022269.P9467536906610492207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180223 n + (4 * n : ℤ)

end

end A022269.P9467536906610492207

namespace A022269

/-- `A180223(n)+4*n` -/
def P9467536906610492207.Spec : Prop :=
  ∀ n, P9467536906610492207.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9467536906610492207.correct : P9467536906610492207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P9467536906610492207.a, A022269.P5798965338642264025.a] [A180223, A180223.P16620297182991990532.a]

end A022269

/-! ## A022269.P11293402705225322730

`n/2*A017401(n)`
-/

namespace A022269.P11293402705225322730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A017401 n : ℚ)

end

end A022269.P11293402705225322730

namespace A022269

/-- `n/2*A017401(n)` -/
def P11293402705225322730.Spec : Prop :=
  ∀ n, P11293402705225322730.a n = (A022269 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P11293402705225322730.correct : P11293402705225322730.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022269, Nat.add_sub_cancel, A022269.P11293402705225322730.a, A022269.P5798965338642264025.a, A017401, A017401.P13777489390994228607.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022269, Nat.add_sub_cancel, A022269.P11293402705225322730.a, A022269.P5798965338642264025.a, A017401, A017401.P13777489390994228607.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022269

/-! ## A022269.P14638377648601356336

`A051865(n)+5*n`
-/

namespace A022269.P14638377648601356336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051865 n + (5 * n : ℤ)

end

end A022269.P14638377648601356336

namespace A022269

/-- `A051865(n)+5*n` -/
def P14638377648601356336.Spec : Prop :=
  ∀ n, P14638377648601356336.a n = A022269 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14638377648601356336.correct : P14638377648601356336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022269] [A022269.P14638377648601356336.a, A022269.P5798965338642264025.a] [A051865, A051865.P6403725485047841460.a]

end A022269

/-!
# A022270: a(n) = n*(13*n - 1)/2.

The programs for A022270, the canonical program `A022270.P2547502979335075585` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022270 has offset 0).

The definition of A022270 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(13*n-1)/2` (program `A022270.P120090510297821205`, by `A022270.P120090510297821205.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022270.P120090510297821205

`n*(13*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022270.P120090510297821205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((13 * n : ℤ) - 1) : ℚ) / 2

end

end A022270.P120090510297821205

namespace A022270

/-- `n*(13*n-1)/2` -/
def P120090510297821205.Spec : Prop :=
  ∀ n, P120090510297821205.a n = (A022270 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P120090510297821205.correct : P120090510297821205.Spec := by
  intro n
  induction n with
  | zero => simp [A022270, A022270.P120090510297821205.a, A022270.P2547502979335075585.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022270, Nat.add_sub_cancel, A022270.P120090510297821205.a, A022270.P2547502979335075585.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022270

/-! ## A022270.P17303222734422876827

`ogf((6x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022270.P17303222734422876827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 7] [1, -3, 3, -1] n

end

end A022270.P17303222734422876827

namespace A022270

/-- `ogf((6x+7x^2)/(1-3x+3x^2-x^3))` -/
def P17303222734422876827.Spec : Prop :=
  ∀ n, P17303222734422876827.a n = A022270 n

/-- Found by the tactic `generating_function`. -/
theorem P17303222734422876827.correct : P17303222734422876827.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022270, Nat.add_sub_cancel, A022270.P17303222734422876827.a, A022270.P2547502979335075585.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022270

/-! ## A022270.P2547502979335075585

`13*n+a(n-1)-7` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022270

/-- `13*n+a(n-1)-7` -/
def P2547502979335075585.Spec : Prop :=
  ∀ n, P2547502979335075585.a n = A022270 n

theorem P2547502979335075585.correct : P2547502979335075585.Spec := by
  intro n
  simp only [A022270]

end A022270

/-! ## A022270.P15407575344854464683

`C(13*n, 2)/13`
-/

namespace A022270.P15407575344854464683
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (13 * n) 2 : ℚ) / 13

end

end A022270.P15407575344854464683

namespace A022270

/-- `C(13*n, 2)/13` -/
def P15407575344854464683.Spec : Prop :=
  ∀ n, P15407575344854464683.a n = (A022270 n : ℚ)

end A022270

/-! ## A022270.P9361997109104195014

`6*n²+C(n, 2)`
-/

namespace A022270.P9361997109104195014
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n ^ 2 + Nat.choose n 2

end

end A022270.P9361997109104195014

namespace A022270

/-- `6*n²+C(n, 2)` -/
def P9361997109104195014.Spec : Prop :=
  ∀ n, (P9361997109104195014.a n : ℤ) = A022270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9361997109104195014.correct : P9361997109104195014.Spec := by
  sequence_tactic Tactics.keepers_merged [A022270] [A022270.P9361997109104195014.a, A022270.P2547502979335075585.a] []

end A022270

/-! ## A022270.P10160164400169378139

`∑[a(n-1)+13]` with `a(0)=0, a(1)=6`
-/

namespace A022270.P10160164400169378139
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f1 =>
  f1 (n - 1) + 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022270.P10160164400169378139

namespace A022270

/-- `∑[a(n-1)+13]` -/
def P10160164400169378139.Spec : Prop :=
  ∀ n, (P10160164400169378139.a n : ℤ) = A022270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10160164400169378139.correct : P10160164400169378139.Spec := by
  sequence_tactic Tactics.keepers_merged [A022270] [A022270.P10160164400169378139.f1, A022270.P10160164400169378139.a, A022270.P2547502979335075585.a] []

end A022270

/-! ## A022270.P15036414270937327619

`6*n+13*C(n, 2)`
-/

namespace A022270.P15036414270937327619
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 13 * Nat.choose n 2

end

end A022270.P15036414270937327619

namespace A022270

/-- `6*n+13*C(n, 2)` -/
def P15036414270937327619.Spec : Prop :=
  ∀ n, (P15036414270937327619.a n : ℤ) = A022270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15036414270937327619.correct : P15036414270937327619.Spec := by
  sequence_tactic Tactics.keepers_merged [A022270] [A022270.P15036414270937327619.a, A022270.P2547502979335075585.a] []

end A022270

/-! ## A022270.P18197946144373545150

`∑[ogf((6x+7x^2)/(1-2x+x^2))]`
-/

namespace A022270.P18197946144373545150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 7] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022270.P18197946144373545150

namespace A022270

/-- `∑[ogf((6x+7x^2)/(1-2x+x^2))]` -/
def P18197946144373545150.Spec : Prop :=
  ∀ n, P18197946144373545150.a n = A022270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18197946144373545150.correct : P18197946144373545150.Spec := by
  sequence_tactic Tactics.keepers_merged [A022270] [A022270.P18197946144373545150.f1, A022270.P18197946144373545150.a, A022270.P2547502979335075585.a] []

end A022270

/-! ## A022270.P13037295918891718786

`7-∑[a(n-1)-13]` with `a(0)=7`
-/

namespace A022270.P13037295918891718786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  f1 (n - 1) - 13

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022270.P13037295918891718786

namespace A022270

/-- `7-∑[a(n-1)-13]` -/
def P13037295918891718786.Spec : Prop :=
  ∀ n, P13037295918891718786.a n = A022270 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13037295918891718786.correct : P13037295918891718786.Spec := by
  sequence_tactic Tactics.keepers_merged [A022270] [A022270.P13037295918891718786.f1, A022270.P13037295918891718786.a, A022270.P2547502979335075585.a] []

end A022270

/-! ## A022270.P8733905854551263302

`A186030(n)+n`
-/

namespace A022270.P8733905854551263302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186030 n + (n : ℤ)

end

end A022270.P8733905854551263302

namespace A022270

/-- `A186030(n)+n` -/
def P8733905854551263302.Spec : Prop :=
  ∀ n, P8733905854551263302.a n = A022270 n

end A022270

/-! ## A022270.P4439301128123509620

`A022271(n)-n`
-/

namespace A022270.P4439301128123509620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022271 n - (n : ℤ)

end

end A022270.P4439301128123509620

namespace A022270

/-- `A022271(n)-n` -/
def P4439301128123509620.Spec : Prop :=
  ∀ n, P4439301128123509620.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4439301128123509620.correct : P4439301128123509620.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P4439301128123509620.a, A022270.P2547502979335075585.a] [A022271, A022271.P11082766484875666443.a]

end A022270

/-! ## A022270.P3436338576954085270

`A022268(n)+n²`
-/

namespace A022270.P3436338576954085270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022268 n + (n ^ 2 : ℤ)

end

end A022270.P3436338576954085270

namespace A022270

/-- `A022268(n)+n²` -/
def P3436338576954085270.Spec : Prop :=
  ∀ n, P3436338576954085270.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3436338576954085270.correct : P3436338576954085270.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P3436338576954085270.a, A022270.P2547502979335075585.a] [A022268, A022268.P10958892736804617201.a]

end A022270

/-! ## A022270.P2323868320411700108

`A022272(n)-n²`
-/

namespace A022270.P2323868320411700108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022272 n - (n ^ 2 : ℤ)

end

end A022270.P2323868320411700108

namespace A022270

/-- `A022272(n)-n²` -/
def P2323868320411700108.Spec : Prop :=
  ∀ n, P2323868320411700108.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2323868320411700108.correct : P2323868320411700108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P2323868320411700108.a, A022270.P2547502979335075585.a] [A022272, A022272.P12488576985694989628.a]

end A022270

/-! ## A022270.P10826951295175488452

`A049452(n)+∑[n]`
-/

namespace A022270.P10826951295175488452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049452 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022270.P10826951295175488452

namespace A022270

/-- `A049452(n)+∑[n]` -/
def P10826951295175488452.Spec : Prop :=
  ∀ n, P10826951295175488452.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10826951295175488452.correct : P10826951295175488452.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P10826951295175488452.f1, A022270.P10826951295175488452.a, A022270.P2547502979335075585.a] [A049452, A049452.P12714994684333640872.a]

end A022270

/-! ## A022270.P9626331249039931304

`A033582(n)-∑[n]`
-/

namespace A022270.P9626331249039931304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033582 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022270.P9626331249039931304

namespace A022270

/-- `A033582(n)-∑[n]` -/
def P9626331249039931304.Spec : Prop :=
  ∀ n, P9626331249039931304.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9626331249039931304.correct : P9626331249039931304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P9626331249039931304.f1, A022270.P9626331249039931304.a, A022270.P2547502979335075585.a] [A033582, A033582.P4303886374806047270.a]

end A022270

/-! ## A022270.P526658210416619089

`A226488(n)+4*n`
-/

namespace A022270.P526658210416619089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226488 n + (4 * n : ℤ)

end

end A022270.P526658210416619089

namespace A022270

/-- `A226488(n)+4*n` -/
def P526658210416619089.Spec : Prop :=
  ∀ n, P526658210416619089.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P526658210416619089.correct : P526658210416619089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P526658210416619089.a, A022270.P2547502979335075585.a] [A226488, A226488.P16937017010371018835.a]

end A022270

/-! ## A022270.P8272860382309747618

`A051867(n)+5*n`
-/

namespace A022270.P8272860382309747618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051867 n + (5 * n : ℤ)

end

end A022270.P8272860382309747618

namespace A022270

/-- `A051867(n)+5*n` -/
def P8272860382309747618.Spec : Prop :=
  ∀ n, P8272860382309747618.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8272860382309747618.correct : P8272860382309747618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P8272860382309747618.a, A022270.P2547502979335075585.a] [A051867, A051867.P10177706605214258555.a]

end A022270

/-! ## A022270.P282689050252120828

`7*n²-A000217(n)`
-/

namespace A022270.P282689050252120828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n ^ 2 : ℤ) - A000217 n

end

end A022270.P282689050252120828

namespace A022270

/-- `7*n²-A000217(n)` -/
def P282689050252120828.Spec : Prop :=
  ∀ n, P282689050252120828.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P282689050252120828.correct : P282689050252120828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P282689050252120828.a, A022270.P2547502979335075585.a] [A000217, A000217.P10269402890581615239.a]

end A022270

/-! ## A022270.P702451379177270008

`A022273(n)-(n²+n)`
-/

namespace A022270.P702451379177270008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022273 n - (n ^ 2 + n : ℤ)

end

end A022270.P702451379177270008

namespace A022270

/-- `A022273(n)-(n²+n)` -/
def P702451379177270008.Spec : Prop :=
  ∀ n, P702451379177270008.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P702451379177270008.correct : P702451379177270008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P702451379177270008.a, A022270.P2547502979335075585.a] [A022273, A022273.P2071249530846667850.a]

end A022270

/-! ## A022270.P9413452470403669952

`∑[7*(A004277(n)-1)-n]`
-/

namespace A022270.P9413452470403669952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * (A004277 n - 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022270.P9413452470403669952

namespace A022270

/-- `∑[7*(A004277(n)-1)-n]` -/
def P9413452470403669952.Spec : Prop :=
  ∀ n, P9413452470403669952.a n = A022270 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9413452470403669952.correct : P9413452470403669952.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022270] [A022270.P9413452470403669952.f1, A022270.P9413452470403669952.a, A022270.P2547502979335075585.a] [A004277, A004277.P16884561295845951342.a]

end A022270

/-!
# A022271: a(n) = n*(13*n + 1)/2.

The programs for A022271, the canonical program `A022271.P11082766484875666443` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022271 has offset 0).

The definition of A022271 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(13*n+1)/2` (program `A022271.P2736542733463840870`, by `A022271.P2736542733463840870.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022271.P2736542733463840870

`n*(13*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022271.P2736542733463840870
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (13 * n + 1) : ℚ) / 2

end

end A022271.P2736542733463840870

namespace A022271

/-- `n*(13*n+1)/2` -/
def P2736542733463840870.Spec : Prop :=
  ∀ n, P2736542733463840870.a n = (A022271 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P2736542733463840870.correct : P2736542733463840870.Spec := by
  intro n
  induction n with
  | zero => simp [A022271, A022271.P2736542733463840870.a, A022271.P11082766484875666443.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022271, Nat.add_sub_cancel, A022271.P2736542733463840870.a, A022271.P11082766484875666443.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022271

/-! ## A022271.P888022638645878519

`ogf((7x+6x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022271.P888022638645878519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 6] [1, -3, 3, -1] n

end

end A022271.P888022638645878519

namespace A022271

/-- `ogf((7x+6x^2)/(1-3x+3x^2-x^3))` -/
def P888022638645878519.Spec : Prop :=
  ∀ n, P888022638645878519.a n = A022271 n

/-- Found by the tactic `generating_function`. -/
theorem P888022638645878519.correct : P888022638645878519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022271, Nat.add_sub_cancel, A022271.P888022638645878519.a, A022271.P11082766484875666443.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022271

/-! ## A022271.P11082766484875666443

`13*n+a(n-1)-6` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022271

/-- `13*n+a(n-1)-6` -/
def P11082766484875666443.Spec : Prop :=
  ∀ n, P11082766484875666443.a n = A022271 n

theorem P11082766484875666443.correct : P11082766484875666443.Spec := by
  intro n
  simp only [A022271]

end A022271

/-! ## A022271.P10883338616558607201

`A000217(7*n)-A000217(6*n)`
-/

namespace A022271.P10883338616558607201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (7 * n) - A000217 (6 * n)

end

end A022271.P10883338616558607201

namespace A022271

/-- `A000217(7*n)-A000217(6*n)` -/
def P10883338616558607201.Spec : Prop :=
  ∀ n, P10883338616558607201.a n = A022271 n

end A022271

/-! ## A022271.P12168876917174041395

`7*n²-C(n, 2)`
-/

namespace A022271.P12168876917174041395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022271.P12168876917174041395

namespace A022271

/-- `7*n²-C(n, 2)` -/
def P12168876917174041395.Spec : Prop :=
  ∀ n, P12168876917174041395.a n = A022271 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12168876917174041395.correct : P12168876917174041395.Spec := by
  sequence_tactic Tactics.keepers_merged [A022271] [A022271.P12168876917174041395.a, A022271.P11082766484875666443.a] []

end A022271

/-! ## A022271.P8612617830732066787

`∑[a(n-1)+13]` with `a(0)=0, a(1)=7`
-/

namespace A022271.P8612617830732066787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 7] fun n f1 =>
  f1 (n - 1) + 13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022271.P8612617830732066787

namespace A022271

/-- `∑[a(n-1)+13]` -/
def P8612617830732066787.Spec : Prop :=
  ∀ n, (P8612617830732066787.a n : ℤ) = A022271 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8612617830732066787.correct : P8612617830732066787.Spec := by
  sequence_tactic Tactics.keepers_merged [A022271] [A022271.P8612617830732066787.f1, A022271.P8612617830732066787.a, A022271.P11082766484875666443.a] []

end A022271

/-! ## A022271.P9464505449371423233

`∑[ogf((7x+6x^2)/(1-2x+x^2))]`
-/

namespace A022271.P9464505449371423233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 6] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022271.P9464505449371423233

namespace A022271

/-- `∑[ogf((7x+6x^2)/(1-2x+x^2))]` -/
def P9464505449371423233.Spec : Prop :=
  ∀ n, P9464505449371423233.a n = A022271 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9464505449371423233.correct : P9464505449371423233.Spec := by
  sequence_tactic Tactics.keepers_merged [A022271] [A022271.P9464505449371423233.f1, A022271.P9464505449371423233.a, A022271.P11082766484875666443.a] []

end A022271

/-! ## A022271.P12818625999976984695

`6-∑[a(n-1)-13]` with `a(0)=6`
-/

namespace A022271.P12818625999976984695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 (n - 1) - 13

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022271.P12818625999976984695

namespace A022271

/-- `6-∑[a(n-1)-13]` -/
def P12818625999976984695.Spec : Prop :=
  ∀ n, P12818625999976984695.a n = A022271 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12818625999976984695.correct : P12818625999976984695.Spec := by
  sequence_tactic Tactics.keepers_merged [A022271] [A022271.P12818625999976984695.f1, A022271.P12818625999976984695.a, A022271.P11082766484875666443.a] []

end A022271

/-! ## A022271.P14112199559436922969

`(n+2)*2*n+C(3*n, 2)-2*n`
-/

namespace A022271.P14112199559436922969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) * (2 * n) : ℤ) + ((Nat.choose (3 * n) 2 : ℤ) - (2 * n : ℤ))

end

end A022271.P14112199559436922969

namespace A022271

/-- `(n+2)*2*n+C(3*n, 2)-2*n` -/
def P14112199559436922969.Spec : Prop :=
  ∀ n, P14112199559436922969.a n = A022271 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14112199559436922969.correct : P14112199559436922969.Spec := by
  sequence_tactic Tactics.offset_window_closers [A022271] [A022271.P14112199559436922969.a, A022271.P11082766484875666443.a] []

end A022271

/-! ## A022271.P11081371586986974911

`A022270(n)+n`
-/

namespace A022271.P11081371586986974911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022270 n + (n : ℤ)

end

end A022271.P11081371586986974911

namespace A022271

/-- `A022270(n)+n` -/
def P11081371586986974911.Spec : Prop :=
  ∀ n, P11081371586986974911.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11081371586986974911.correct : P11081371586986974911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P11081371586986974911.a, A022271.P11082766484875666443.a] [A022270, A022270.P2547502979335075585.a]

end A022271

/-! ## A022271.P17188133286627740984

`A022269(n)+n²`
-/

namespace A022271.P17188133286627740984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022269 n + (n ^ 2 : ℤ)

end

end A022271.P17188133286627740984

namespace A022271

/-- `A022269(n)+n²` -/
def P17188133286627740984.Spec : Prop :=
  ∀ n, P17188133286627740984.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17188133286627740984.correct : P17188133286627740984.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P17188133286627740984.a, A022271.P11082766484875666443.a] [A022269, A022269.P5798965338642264025.a]

end A022271

/-! ## A022271.P18009019583376963291

`A022273(n)-n²`
-/

namespace A022271.P18009019583376963291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022273 n - (n ^ 2 : ℤ)

end

end A022271.P18009019583376963291

namespace A022271

/-- `A022273(n)-n²` -/
def P18009019583376963291.Spec : Prop :=
  ∀ n, P18009019583376963291.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18009019583376963291.correct : P18009019583376963291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P18009019583376963291.a, A022271.P11082766484875666443.a] [A022273, A022273.P2071249530846667850.a]

end A022271

/-! ## A022271.P8509169187782922088

`A033581(n)+∑[n]`
-/

namespace A022271.P8509169187782922088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022271.P8509169187782922088

namespace A022271

/-- `A033581(n)+∑[n]` -/
def P8509169187782922088.Spec : Prop :=
  ∀ n, P8509169187782922088.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8509169187782922088.correct : P8509169187782922088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P8509169187782922088.f1, A022271.P8509169187782922088.a, A022271.P11082766484875666443.a] [A033581, A033581.P13583599227635646969.a]

end A022271

/-! ## A022271.P13866037433443758116

`A092277(n)-∑[n]`
-/

namespace A022271.P13866037433443758116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092277 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022271.P13866037433443758116

namespace A022271

/-- `A092277(n)-∑[n]` -/
def P13866037433443758116.Spec : Prop :=
  ∀ n, P13866037433443758116.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13866037433443758116.correct : P13866037433443758116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P13866037433443758116.f1, A022271.P13866037433443758116.a, A022271.P11082766484875666443.a] [A092277, A092277.P17700678065174571920.a]

end A022271

/-! ## A022271.P18332459427022998788

`A186030(n)+2*n`
-/

namespace A022271.P18332459427022998788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186030 n + (2 * n : ℤ)

end

end A022271.P18332459427022998788

namespace A022271

/-- `A186030(n)+2*n` -/
def P18332459427022998788.Spec : Prop :=
  ∀ n, P18332459427022998788.a n = A022271 n

end A022271

/-! ## A022271.P10448867395288532472

`n/2*A190991(n)`
-/

namespace A022271.P10448867395288532472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A190991 n : ℚ)

end

end A022271.P10448867395288532472

namespace A022271

/-- `n/2*A190991(n)` -/
def P10448867395288532472.Spec : Prop :=
  ∀ n, P10448867395288532472.a n = (A022271 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P10448867395288532472.correct : P10448867395288532472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022271, Nat.add_sub_cancel, A022271.P10448867395288532472.a, A022271.P11082766484875666443.a, A190991, A190991.P11410187498899268460.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022271, Nat.add_sub_cancel, A022271.P10448867395288532472.a, A022271.P11082766484875666443.a, A190991, A190991.P11410187498899268460.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022271

/-! ## A022271.P5698579261107799609

`A226488(n)+5*n`
-/

namespace A022271.P5698579261107799609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226488 n + (5 * n : ℤ)

end

end A022271.P5698579261107799609

namespace A022271

/-- `A226488(n)+5*n` -/
def P5698579261107799609.Spec : Prop :=
  ∀ n, P5698579261107799609.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5698579261107799609.correct : P5698579261107799609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P5698579261107799609.a, A022271.P11082766484875666443.a] [A226488, A226488.P16937017010371018835.a]

end A022271

/-! ## A022271.P7342097881334861279

`A033569(n)+∑[n+1]`
-/

namespace A022271.P7342097881334861279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033569 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022271.P7342097881334861279

namespace A022271

/-- `A033569(n)+∑[n+1]` -/
def P7342097881334861279.Spec : Prop :=
  ∀ n, P7342097881334861279.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7342097881334861279.correct : P7342097881334861279.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P7342097881334861279.f1, A022271.P7342097881334861279.a, A022271.P11082766484875666443.a] [A033569, A033569.P5108390427402809841.a]

end A022271

/-! ## A022271.P8695558396506701963

`A022268(n)+n²+n`
-/

namespace A022271.P8695558396506701963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022268 n + (n ^ 2 + n : ℤ)

end

end A022271.P8695558396506701963

namespace A022271

/-- `A022268(n)+n²+n` -/
def P8695558396506701963.Spec : Prop :=
  ∀ n, P8695558396506701963.a n = A022271 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8695558396506701963.correct : P8695558396506701963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022271] [A022271.P8695558396506701963.a, A022271.P11082766484875666443.a] [A022268, A022268.P10958892736804617201.a]

end A022271

/-! ## A022271.P3375090933403134161

`∑[3*record[2*A006257(n)]+n]`
-/

namespace A022271.P3375090933403134161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006257 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022271.P3375090933403134161

namespace A022271

/-- `∑[3*record[2*A006257(n)]+n]` -/
def P3375090933403134161.Spec : Prop :=
  ∀ n, P3375090933403134161.a n = A022271 n

end A022271

/-!
# A022272: a(n) = n*(15*n - 1)/2.

The programs for A022272, the canonical program `A022272.P12488576985694989628` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022272 has offset 0).

The definition of A022272 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(15*n-1)/2` (program `A022272.P17313903302214821050`, by `A022272.P17313903302214821050.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022272.P17313903302214821050

`n*(15*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022272.P17313903302214821050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((15 * n : ℤ) - 1) : ℚ) / 2

end

end A022272.P17313903302214821050

namespace A022272

/-- `n*(15*n-1)/2` -/
def P17313903302214821050.Spec : Prop :=
  ∀ n, P17313903302214821050.a n = (A022272 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P17313903302214821050.correct : P17313903302214821050.Spec := by
  intro n
  induction n with
  | zero => simp [A022272, A022272.P17313903302214821050.a, A022272.P12488576985694989628.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022272, Nat.add_sub_cancel, A022272.P17313903302214821050.a, A022272.P12488576985694989628.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022272

/-! ## A022272.P1300330150361055720

`ogf((7x+8x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022272.P1300330150361055720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 8] [1, -3, 3, -1] n

end

end A022272.P1300330150361055720

namespace A022272

/-- `ogf((7x+8x^2)/(1-3x+3x^2-x^3))` -/
def P1300330150361055720.Spec : Prop :=
  ∀ n, P1300330150361055720.a n = A022272 n

/-- Found by the tactic `generating_function`. -/
theorem P1300330150361055720.correct : P1300330150361055720.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022272, Nat.add_sub_cancel, A022272.P1300330150361055720.a, A022272.P12488576985694989628.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022272

/-! ## A022272.P12488576985694989628

`15*n+a(n-1)-8` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022272

/-- `15*n+a(n-1)-8` -/
def P12488576985694989628.Spec : Prop :=
  ∀ n, P12488576985694989628.a n = A022272 n

theorem P12488576985694989628.correct : P12488576985694989628.Spec := by
  intro n
  simp only [A022272]

end A022272

/-! ## A022272.P12990236324585640227

`C(15*n, 2)/15`
-/

namespace A022272.P12990236324585640227
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (15 * n) 2 : ℚ) / 15

end

end A022272.P12990236324585640227

namespace A022272

/-- `C(15*n, 2)/15` -/
def P12990236324585640227.Spec : Prop :=
  ∀ n, P12990236324585640227.a n = (A022272 n : ℚ)

end A022272

/-! ## A022272.P6672395414670281027

`∑[record[lcm(8, n)]-n]`
-/

namespace A022272.P6672395414670281027
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 8 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022272.P6672395414670281027

namespace A022272

/-- `∑[record[lcm(8, n)]-n]` -/
def P6672395414670281027.Spec : Prop :=
  ∀ n, P6672395414670281027.a n = A022272 n

end A022272

/-! ## A022272.P4704836573521307113

`C(n, 2)+7*n²`
-/

namespace A022272.P4704836573521307113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 7 * n ^ 2

end

end A022272.P4704836573521307113

namespace A022272

/-- `C(n, 2)+7*n²` -/
def P4704836573521307113.Spec : Prop :=
  ∀ n, (P4704836573521307113.a n : ℤ) = A022272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4704836573521307113.correct : P4704836573521307113.Spec := by
  sequence_tactic Tactics.keepers_merged [A022272] [A022272.P4704836573521307113.a, A022272.P12488576985694989628.a] []

end A022272

/-! ## A022272.P17756174918674855996

`∑[a(n-1)+15]` with `a(0)=0, a(1)=7`
-/

namespace A022272.P17756174918674855996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 7] fun n f1 =>
  f1 (n - 1) + 15

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022272.P17756174918674855996

namespace A022272

/-- `∑[a(n-1)+15]` -/
def P17756174918674855996.Spec : Prop :=
  ∀ n, (P17756174918674855996.a n : ℤ) = A022272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17756174918674855996.correct : P17756174918674855996.Spec := by
  sequence_tactic Tactics.keepers_merged [A022272] [A022272.P17756174918674855996.f1, A022272.P17756174918674855996.a, A022272.P12488576985694989628.a] []

end A022272

/-! ## A022272.P4971996095921845241

`∑[ogf((7x+8x^2)/(1-2x+x^2))]`
-/

namespace A022272.P4971996095921845241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 8] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022272.P4971996095921845241

namespace A022272

/-- `∑[ogf((7x+8x^2)/(1-2x+x^2))]` -/
def P4971996095921845241.Spec : Prop :=
  ∀ n, P4971996095921845241.a n = A022272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4971996095921845241.correct : P4971996095921845241.Spec := by
  sequence_tactic Tactics.keepers_merged [A022272] [A022272.P4971996095921845241.f1, A022272.P4971996095921845241.a, A022272.P12488576985694989628.a] []

end A022272

/-! ## A022272.P7907684625514111933

`8-∑[a(n-1)-15]` with `a(0)=8`
-/

namespace A022272.P7907684625514111933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  f1 (n - 1) - 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022272.P7907684625514111933

namespace A022272

/-- `8-∑[a(n-1)-15]` -/
def P7907684625514111933.Spec : Prop :=
  ∀ n, P7907684625514111933.a n = A022272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7907684625514111933.correct : P7907684625514111933.Spec := by
  sequence_tactic Tactics.keepers_merged [A022272] [A022272.P7907684625514111933.f1, A022272.P7907684625514111933.a, A022272.P12488576985694989628.a] []

end A022272

/-! ## A022272.P8490463912091561440

`Δ[(5*C(n, 2)+n)*(n-1)]`
-/

namespace A022272.P8490463912091561440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose n 2 + n : ℤ) * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022272.P8490463912091561440

namespace A022272

/-- `Δ[(5*C(n, 2)+n)*(n-1)]` -/
def P8490463912091561440.Spec : Prop :=
  ∀ n, P8490463912091561440.a n = A022272 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8490463912091561440.correct : P8490463912091561440.Spec := by
  sequence_tactic Tactics.keepers_merged [A022272] [A022272.P8490463912091561440.f1, A022272.P8490463912091561440.a, A022272.P12488576985694989628.a] []

end A022272

/-! ## A022272.P7338577312704181931

`2*n*record[xor(3, n)]-(∑[n+6]-6)`
-/

namespace A022272.P7338577312704181931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) : ℤ) - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 6)

end

end A022272.P7338577312704181931

namespace A022272

/-- `2*n*record[xor(3, n)]-(∑[n+6]-6)` -/
def P7338577312704181931.Spec : Prop :=
  ∀ n, P7338577312704181931.a n = A022272 n

end A022272

/-! ## A022272.P11327541515624801382

`abs(abs((2*n)%2-n*8*n)-∑[n])`
-/

namespace A022272.P11327541515624801382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(|((2 * n % 2 : ℕ) : ℤ) - (n * (8 * n) : ℤ)| - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))|

end

end A022272.P11327541515624801382

namespace A022272

/-- `abs(abs((2*n)%2-n*8*n)-∑[n])` -/
def P11327541515624801382.Spec : Prop :=
  ∀ n, P11327541515624801382.a n = A022272 n

end A022272

/-! ## A022272.P4133679493326780132

`A022273(n)-n`
-/

namespace A022272.P4133679493326780132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022273 n - (n : ℤ)

end

end A022272.P4133679493326780132

namespace A022272

/-- `A022273(n)-n` -/
def P4133679493326780132.Spec : Prop :=
  ∀ n, P4133679493326780132.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4133679493326780132.correct : P4133679493326780132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P4133679493326780132.a, A022272.P12488576985694989628.a] [A022273, A022273.P2071249530846667850.a]

end A022272

/-! ## A022272.P14448258736536243457

`A022270(n)+n²`
-/

namespace A022272.P14448258736536243457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022270 n + (n ^ 2 : ℤ)

end

end A022272.P14448258736536243457

namespace A022272

/-- `A022270(n)+n²` -/
def P14448258736536243457.Spec : Prop :=
  ∀ n, P14448258736536243457.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14448258736536243457.correct : P14448258736536243457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P14448258736536243457.a, A022272.P12488576985694989628.a] [A022270, A022270.P2547502979335075585.a]

end A022272

/-! ## A022272.P3993197453552906565

`A022274(n)-n²`
-/

namespace A022272.P3993197453552906565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022274 n - (n ^ 2 : ℤ)

end

end A022272.P3993197453552906565

namespace A022272

/-- `A022274(n)-n²` -/
def P3993197453552906565.Spec : Prop :=
  ∀ n, P3993197453552906565.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3993197453552906565.correct : P3993197453552906565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P3993197453552906565.a, A022272.P12488576985694989628.a] [A022274, A022274.P1294137991941262979.a]

end A022272

/-! ## A022272.P15197606597218922216

`A139098(n)-∑[n]`
-/

namespace A022272.P15197606597218922216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139098 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022272.P15197606597218922216

namespace A022272

/-- `A139098(n)-∑[n]` -/
def P15197606597218922216.Spec : Prop :=
  ∀ n, P15197606597218922216.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15197606597218922216.correct : P15197606597218922216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P15197606597218922216.f1, A022272.P15197606597218922216.a, A022272.P12488576985694989628.a] [A139098, A139098.P9529922579529552041.a]

end A022272

/-! ## A022272.P13366439886250294725

`A152734(n)+2*n`
-/

namespace A022272.P13366439886250294725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152734 n + (2 * n : ℤ)

end

end A022272.P13366439886250294725

namespace A022272

/-- `A152734(n)+2*n` -/
def P13366439886250294725.Spec : Prop :=
  ∀ n, P13366439886250294725.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13366439886250294725.correct : P13366439886250294725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P13366439886250294725.a, A022272.P12488576985694989628.a] [A152734, A152734.P5361139759362888017.a]

end A022272

/-! ## A022272.P13845312147950585906

`3*A005476(n)+n`
-/

namespace A022272.P13845312147950585906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A005476 n + (n : ℤ)

end

end A022272.P13845312147950585906

namespace A022272

/-- `3*A005476(n)+n` -/
def P13845312147950585906.Spec : Prop :=
  ∀ n, P13845312147950585906.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13845312147950585906.correct : P13845312147950585906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P13845312147950585906.a, A022272.P12488576985694989628.a] [A005476, A005476.P15608745038286327048.a]

end A022272

/-! ## A022272.P18240592415872973589

`A152773(n)+4*n`
-/

namespace A022272.P18240592415872973589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152773 n + (4 * n : ℤ)

end

end A022272.P18240592415872973589

namespace A022272

/-- `A152773(n)+4*n` -/
def P18240592415872973589.Spec : Prop :=
  ∀ n, P18240592415872973589.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18240592415872973589.correct : P18240592415872973589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P18240592415872973589.a, A022272.P12488576985694989628.a] [A152773, A152773.P4356461927346527955.a]

end A022272

/-! ## A022272.P8111597714566398871

`A226489(n)+5*n`
-/

namespace A022272.P8111597714566398871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226489 n + (5 * n : ℤ)

end

end A022272.P8111597714566398871

namespace A022272

/-- `A226489(n)+5*n` -/
def P8111597714566398871.Spec : Prop :=
  ∀ n, P8111597714566398871.a n = A022272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8111597714566398871.correct : P8111597714566398871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022272] [A022272.P8111597714566398871.a, A022272.P12488576985694989628.a] [A226489, A226489.P8381247043211521888.a]

end A022272

/-!
# A022273: a(n) = n*(15*n + 1)/2.

The programs for A022273, the canonical program `A022273.P2071249530846667850` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022273 has offset 0).

The definition of A022273 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(15*n+1)/2` (program `A022273.P9643017466232025378`, by `A022273.P9643017466232025378.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022273.P9643017466232025378

`n*(15*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022273.P9643017466232025378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (15 * n + 1) : ℚ) / 2

end

end A022273.P9643017466232025378

namespace A022273

/-- `n*(15*n+1)/2` -/
def P9643017466232025378.Spec : Prop :=
  ∀ n, P9643017466232025378.a n = (A022273 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P9643017466232025378.correct : P9643017466232025378.Spec := by
  intro n
  induction n with
  | zero => simp [A022273, A022273.P9643017466232025378.a, A022273.P2071249530846667850.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022273, Nat.add_sub_cancel, A022273.P9643017466232025378.a, A022273.P2071249530846667850.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022273

/-! ## A022273.P12935287452736646008

`ogf((8x+7x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022273.P12935287452736646008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 7] [1, -3, 3, -1] n

end

end A022273.P12935287452736646008

namespace A022273

/-- `ogf((8x+7x^2)/(1-3x+3x^2-x^3))` -/
def P12935287452736646008.Spec : Prop :=
  ∀ n, P12935287452736646008.a n = A022273 n

/-- Found by the tactic `generating_function`. -/
theorem P12935287452736646008.correct : P12935287452736646008.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022273, Nat.add_sub_cancel, A022273.P12935287452736646008.a, A022273.P2071249530846667850.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022273

/-! ## A022273.P2071249530846667850

`15*n+a(n-1)-7` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022273

/-- `15*n+a(n-1)-7` -/
def P2071249530846667850.Spec : Prop :=
  ∀ n, P2071249530846667850.a n = A022273 n

theorem P2071249530846667850.correct : P2071249530846667850.Spec := by
  intro n
  simp only [A022273]

end A022273

/-! ## A022273.P2034698094233783512

`A000217(8*n)-A000217(7*n)`
-/

namespace A022273.P2034698094233783512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (8 * n) - A000217 (7 * n)

end

end A022273.P2034698094233783512

namespace A022273

/-- `A000217(8*n)-A000217(7*n)` -/
def P2034698094233783512.Spec : Prop :=
  ∀ n, P2034698094233783512.a n = A022273 n

end A022273

/-! ## A022273.P7335474893484555680

`8*n²-C(n, 2)`
-/

namespace A022273.P7335474893484555680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022273.P7335474893484555680

namespace A022273

/-- `8*n²-C(n, 2)` -/
def P7335474893484555680.Spec : Prop :=
  ∀ n, P7335474893484555680.a n = A022273 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7335474893484555680.correct : P7335474893484555680.Spec := by
  sequence_tactic Tactics.keepers_merged [A022273] [A022273.P7335474893484555680.a, A022273.P2071249530846667850.a] []

end A022273

/-! ## A022273.P6410113051410009335

`∑[a(n-1)+15]` with `a(0)=0, a(1)=8`
-/

namespace A022273.P6410113051410009335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 8] fun n f1 =>
  f1 (n - 1) + 15

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022273.P6410113051410009335

namespace A022273

/-- `∑[a(n-1)+15]` -/
def P6410113051410009335.Spec : Prop :=
  ∀ n, (P6410113051410009335.a n : ℤ) = A022273 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6410113051410009335.correct : P6410113051410009335.Spec := by
  sequence_tactic Tactics.keepers_merged [A022273] [A022273.P6410113051410009335.f1, A022273.P6410113051410009335.a, A022273.P2071249530846667850.a] []

end A022273

/-! ## A022273.P7477462514190140206

`∑[ogf((8x+7x^2)/(1-2x+x^2))]`
-/

namespace A022273.P7477462514190140206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 7] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022273.P7477462514190140206

namespace A022273

/-- `∑[ogf((8x+7x^2)/(1-2x+x^2))]` -/
def P7477462514190140206.Spec : Prop :=
  ∀ n, P7477462514190140206.a n = A022273 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7477462514190140206.correct : P7477462514190140206.Spec := by
  sequence_tactic Tactics.keepers_merged [A022273] [A022273.P7477462514190140206.f1, A022273.P7477462514190140206.a, A022273.P2071249530846667850.a] []

end A022273

/-! ## A022273.P4638418141506832248

`7-∑[a(n-1)-15]` with `a(0)=7`
-/

namespace A022273.P4638418141506832248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  f1 (n - 1) - 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022273.P4638418141506832248

namespace A022273

/-- `7-∑[a(n-1)-15]` -/
def P4638418141506832248.Spec : Prop :=
  ∀ n, P4638418141506832248.a n = A022273 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4638418141506832248.correct : P4638418141506832248.Spec := by
  sequence_tactic Tactics.keepers_merged [A022273] [A022273.P4638418141506832248.f1, A022273.P4638418141506832248.a, A022273.P2071249530846667850.a] []

end A022273

/-! ## A022273.P11367894891699120333

`2*C(2*n, 2)+∑[7*n]-n`
-/

namespace A022273.P11367894891699120333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (2 * n) 2 : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ))

end

end A022273.P11367894891699120333

namespace A022273

/-- `2*C(2*n, 2)+∑[7*n]-n` -/
def P11367894891699120333.Spec : Prop :=
  ∀ n, P11367894891699120333.a n = A022273 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P11367894891699120333.correct : P11367894891699120333.Spec := by
  sequence_tactic Tactics.offset_window_closers [A022273] [A022273.P11367894891699120333.f1, A022273.P11367894891699120333.a, A022273.P2071249530846667850.a] []

end A022273

/-! ## A022273.P13310706821097322743

`2*n*record[xor(3, n)]-(∑[n+5]-5)`
-/

namespace A022273.P13310706821097322743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) : ℤ) - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 5)

end

end A022273.P13310706821097322743

namespace A022273

/-- `2*n*record[xor(3, n)]-(∑[n+5]-5)` -/
def P13310706821097322743.Spec : Prop :=
  ∀ n, P13310706821097322743.a n = A022273 n

end A022273

/-! ## A022273.P17659191779306757216

`abs(abs((2*n)%2-n-n*8*n)-∑[n])`
-/

namespace A022273.P17659191779306757216
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(|((2 * n % 2 : ℕ) : ℤ) - (n : ℤ) - (n * (8 * n) : ℤ)| - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))|

end

end A022273.P17659191779306757216

namespace A022273

/-- `abs(abs((2*n)%2-n-n*8*n)-∑[n])` -/
def P17659191779306757216.Spec : Prop :=
  ∀ n, P17659191779306757216.a n = A022273 n

end A022273

/-! ## A022273.P7512807093198861016

`A022272(n)+n`
-/

namespace A022273.P7512807093198861016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022272 n + (n : ℤ)

end

end A022273.P7512807093198861016

namespace A022273

/-- `A022272(n)+n` -/
def P7512807093198861016.Spec : Prop :=
  ∀ n, P7512807093198861016.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7512807093198861016.correct : P7512807093198861016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P7512807093198861016.a, A022273.P2071249530846667850.a] [A022272, A022272.P12488576985694989628.a]

end A022273

/-! ## A022273.P17696079579847249722

`A022271(n)+n²`
-/

namespace A022273.P17696079579847249722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022271 n + (n ^ 2 : ℤ)

end

end A022273.P17696079579847249722

namespace A022273

/-- `A022271(n)+n²` -/
def P17696079579847249722.Spec : Prop :=
  ∀ n, P17696079579847249722.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17696079579847249722.correct : P17696079579847249722.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P17696079579847249722.a, A022273.P2071249530846667850.a] [A022271, A022271.P11082766484875666443.a]

end A022273

/-! ## A022273.P16050529929240866037

`A022275(n)-n²`
-/

namespace A022273.P16050529929240866037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022275 n - (n ^ 2 : ℤ)

end

end A022273.P16050529929240866037

namespace A022273

/-- `A022275(n)-n²` -/
def P16050529929240866037.Spec : Prop :=
  ∀ n, P16050529929240866037.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16050529929240866037.correct : P16050529929240866037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P16050529929240866037.a, A022273.P2071249530846667850.a] [A022275, A022275.P3271719630850696146.a]

end A022273

/-! ## A022273.P9036908008531411861

`A033582(n)+∑[n]`
-/

namespace A022273.P9036908008531411861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033582 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022273.P9036908008531411861

namespace A022273

/-- `A033582(n)+∑[n]` -/
def P9036908008531411861.Spec : Prop :=
  ∀ n, P9036908008531411861.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9036908008531411861.correct : P9036908008531411861.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P9036908008531411861.f1, A022273.P9036908008531411861.a, A022273.P2071249530846667850.a] [A033582, A033582.P4303886374806047270.a]

end A022273

/-! ## A022273.P14120633718688461800

`A139275(n)-∑[n]`
-/

namespace A022273.P14120633718688461800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139275 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022273.P14120633718688461800

namespace A022273

/-- `A139275(n)-∑[n]` -/
def P14120633718688461800.Spec : Prop :=
  ∀ n, P14120633718688461800.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14120633718688461800.correct : P14120633718688461800.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P14120633718688461800.f1, A022273.P14120633718688461800.a, A022273.P2071249530846667850.a] [A139275, A139275.P8551963079479354628.a]

end A022273

/-! ## A022273.P9372733537239892855

`A152734(n)+3*n`
-/

namespace A022273.P9372733537239892855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152734 n + (3 * n : ℤ)

end

end A022273.P9372733537239892855

namespace A022273

/-- `A152734(n)+3*n` -/
def P9372733537239892855.Spec : Prop :=
  ∀ n, P9372733537239892855.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9372733537239892855.correct : P9372733537239892855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P9372733537239892855.a, A022273.P2071249530846667850.a] [A152734, A152734.P5361139759362888017.a]

end A022273

/-! ## A022273.P1506444684371607470

`3*A005475(n)-n`
-/

namespace A022273.P1506444684371607470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A005475 n - (n : ℤ)

end

end A022273.P1506444684371607470

namespace A022273

/-- `3*A005475(n)-n` -/
def P1506444684371607470.Spec : Prop :=
  ∀ n, P1506444684371607470.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1506444684371607470.correct : P1506444684371607470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P1506444684371607470.a, A022273.P2071249530846667850.a] [A005475, A005475.P15184904620928258333.a]

end A022273

/-! ## A022273.P18301231268206844545

`A152773(n)+5*n`
-/

namespace A022273.P18301231268206844545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152773 n + (5 * n : ℤ)

end

end A022273.P18301231268206844545

namespace A022273

/-- `A152773(n)+5*n` -/
def P18301231268206844545.Spec : Prop :=
  ∀ n, P18301231268206844545.a n = A022273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18301231268206844545.correct : P18301231268206844545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022273] [A022273.P18301231268206844545.a, A022273.P2071249530846667850.a] [A152773, A152773.P4356461927346527955.a]

end A022273

/-! ## A022273.P765720289550610660

`∑[record[A014682(5*n)]]`
-/

namespace A022273.P765720289550610660
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (5 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022273.P765720289550610660

namespace A022273

/-- `∑[record[A014682(5*n)]]` -/
def P765720289550610660.Spec : Prop :=
  ∀ n, P765720289550610660.a n = A022273 n

end A022273

/-!
# A022274: a(n) = n*(17*n - 1)/2.

The programs for A022274, the canonical program `A022274.P1294137991941262979` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022274 has offset 0).

The definition of A022274 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(17*n-1)/2` (program `A022274.P2279061651033547081`, by `A022274.P2279061651033547081.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022274.P2279061651033547081

`n*(17*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022274.P2279061651033547081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((17 * n : ℤ) - 1) : ℚ) / 2

end

end A022274.P2279061651033547081

namespace A022274

/-- `n*(17*n-1)/2` -/
def P2279061651033547081.Spec : Prop :=
  ∀ n, P2279061651033547081.a n = (A022274 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P2279061651033547081.correct : P2279061651033547081.Spec := by
  intro n
  induction n with
  | zero => simp [A022274, A022274.P2279061651033547081.a, A022274.P1294137991941262979.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022274, Nat.add_sub_cancel, A022274.P2279061651033547081.a, A022274.P1294137991941262979.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022274

/-! ## A022274.P13892244018410172274

`ogf((8x+9x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022274.P13892244018410172274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 9] [1, -3, 3, -1] n

end

end A022274.P13892244018410172274

namespace A022274

/-- `ogf((8x+9x^2)/(1-3x+3x^2-x^3))` -/
def P13892244018410172274.Spec : Prop :=
  ∀ n, P13892244018410172274.a n = A022274 n

/-- Found by the tactic `generating_function`. -/
theorem P13892244018410172274.correct : P13892244018410172274.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022274, Nat.add_sub_cancel, A022274.P13892244018410172274.a, A022274.P1294137991941262979.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022274

/-! ## A022274.P1294137991941262979

`17*n+a(n-1)-9` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022274

/-- `17*n+a(n-1)-9` -/
def P1294137991941262979.Spec : Prop :=
  ∀ n, P1294137991941262979.a n = A022274 n

theorem P1294137991941262979.correct : P1294137991941262979.Spec := by
  intro n
  simp only [A022274]

end A022274

/-! ## A022274.P12529492687988959953

`C(17*n, 2)/17`
-/

namespace A022274.P12529492687988959953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (17 * n) 2 : ℚ) / 17

end

end A022274.P12529492687988959953

namespace A022274

/-- `C(17*n, 2)/17` -/
def P12529492687988959953.Spec : Prop :=
  ∀ n, P12529492687988959953.a n = (A022274 n : ℚ)

end A022274

/-! ## A022274.P5279848539837617476

`C(n, 2)+8*n²`
-/

namespace A022274.P5279848539837617476
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 8 * n ^ 2

end

end A022274.P5279848539837617476

namespace A022274

/-- `C(n, 2)+8*n²` -/
def P5279848539837617476.Spec : Prop :=
  ∀ n, (P5279848539837617476.a n : ℤ) = A022274 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5279848539837617476.correct : P5279848539837617476.Spec := by
  sequence_tactic Tactics.keepers_merged [A022274] [A022274.P5279848539837617476.a, A022274.P1294137991941262979.a] []

end A022274

/-! ## A022274.P1282963871307926217

`∑[17+a(n-1)]` with `a(0)=0, a(1)=8`
-/

namespace A022274.P1282963871307926217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 8] fun n f1 =>
  17 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022274.P1282963871307926217

namespace A022274

/-- `∑[17+a(n-1)]` -/
def P1282963871307926217.Spec : Prop :=
  ∀ n, (P1282963871307926217.a n : ℤ) = A022274 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1282963871307926217.correct : P1282963871307926217.Spec := by
  sequence_tactic Tactics.keepers_merged [A022274] [A022274.P1282963871307926217.f1, A022274.P1282963871307926217.a, A022274.P1294137991941262979.a] []

end A022274

/-! ## A022274.P1090558903492081215

`∑[ogf((8x+9x^2)/(1-2x+x^2))]`
-/

namespace A022274.P1090558903492081215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 9] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022274.P1090558903492081215

namespace A022274

/-- `∑[ogf((8x+9x^2)/(1-2x+x^2))]` -/
def P1090558903492081215.Spec : Prop :=
  ∀ n, P1090558903492081215.a n = A022274 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1090558903492081215.correct : P1090558903492081215.Spec := by
  sequence_tactic Tactics.keepers_merged [A022274] [A022274.P1090558903492081215.f1, A022274.P1090558903492081215.a, A022274.P1294137991941262979.a] []

end A022274

/-! ## A022274.P6241826509157711777

`9-∑[a(n-1)-17]` with `a(0)=9`
-/

namespace A022274.P6241826509157711777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [9] fun n f1 =>
  f1 (n - 1) - 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022274.P6241826509157711777

namespace A022274

/-- `9-∑[a(n-1)-17]` -/
def P6241826509157711777.Spec : Prop :=
  ∀ n, P6241826509157711777.a n = A022274 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6241826509157711777.correct : P6241826509157711777.Spec := by
  sequence_tactic Tactics.keepers_merged [A022274] [A022274.P6241826509157711777.f1, A022274.P6241826509157711777.a, A022274.P1294137991941262979.a] []

end A022274

/-! ## A022274.P2523596194591275342

`(3*n)²-C(n, 2)-n`
-/

namespace A022274.P2523596194591275342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * n) ^ 2 : ℤ) - (Nat.choose n 2 : ℤ) - (n : ℤ)

end

end A022274.P2523596194591275342

namespace A022274

/-- `(3*n)²-C(n, 2)-n` -/
def P2523596194591275342.Spec : Prop :=
  ∀ n, P2523596194591275342.a n = A022274 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2523596194591275342.correct : P2523596194591275342.Spec := by
  sequence_tactic Tactics.keepers_merged [A022274] [A022274.P2523596194591275342.a, A022274.P1294137991941262979.a] []

end A022274

/-! ## A022274.P3112059508098196582

`A022275(n)-n`
-/

namespace A022274.P3112059508098196582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022275 n - (n : ℤ)

end

end A022274.P3112059508098196582

namespace A022274

/-- `A022275(n)-n` -/
def P3112059508098196582.Spec : Prop :=
  ∀ n, P3112059508098196582.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3112059508098196582.correct : P3112059508098196582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P3112059508098196582.a, A022274.P1294137991941262979.a] [A022275, A022275.P3271719630850696146.a]

end A022274

/-! ## A022274.P9338256077447037785

`A022272(n)+n²`
-/

namespace A022274.P9338256077447037785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022272 n + (n ^ 2 : ℤ)

end

end A022274.P9338256077447037785

namespace A022274

/-- `A022272(n)+n²` -/
def P9338256077447037785.Spec : Prop :=
  ∀ n, P9338256077447037785.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9338256077447037785.correct : P9338256077447037785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P9338256077447037785.a, A022274.P1294137991941262979.a] [A022272, A022272.P12488576985694989628.a]

end A022274

/-! ## A022274.P5172311333761094934

`A022276(n)-n²`
-/

namespace A022274.P5172311333761094934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n - (n ^ 2 : ℤ)

end

end A022274.P5172311333761094934

namespace A022274

/-- `A022276(n)-n²` -/
def P5172311333761094934.Spec : Prop :=
  ∀ n, P5172311333761094934.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5172311333761094934.correct : P5172311333761094934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P5172311333761094934.a, A022274.P1294137991941262979.a] [A022276, A022276.P2397352583262610903.a]

end A022274

/-! ## A022274.P3149510499884967582

`A139274(n)+∑[n]`
-/

namespace A022274.P3149510499884967582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139274 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022274.P3149510499884967582

namespace A022274

/-- `A139274(n)+∑[n]` -/
def P3149510499884967582.Spec : Prop :=
  ∀ n, P3149510499884967582.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3149510499884967582.correct : P3149510499884967582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P3149510499884967582.f1, A022274.P3149510499884967582.a, A022274.P1294137991941262979.a] [A139274, A139274.P5572148062200826074.a]

end A022274

/-! ## A022274.P1235045058847136324

`A016766(n)-∑[n]`
-/

namespace A022274.P1235045058847136324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022274.P1235045058847136324

namespace A022274

/-- `A016766(n)-∑[n]` -/
def P1235045058847136324.Spec : Prop :=
  ∀ n, P1235045058847136324.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1235045058847136324.correct : P1235045058847136324.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P1235045058847136324.f1, A022274.P1235045058847136324.a, A022274.P1294137991941262979.a] [A016766, A016766.P3834823630241441293.a]

end A022274

/-! ## A022274.P12141504877153210609

`A008585(n)²-∑[n]`
-/

namespace A022274.P12141504877153210609
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n ^ 2 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022274.P12141504877153210609

namespace A022274

/-- `A008585(n)²-∑[n]` -/
def P12141504877153210609.Spec : Prop :=
  ∀ n, P12141504877153210609.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12141504877153210609.correct : P12141504877153210609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P12141504877153210609.f1, A022274.P12141504877153210609.a, A022274.P1294137991941262979.a] [A008585, A008585.P13732812384316341435.a]

end A022274

/-! ## A022274.P9295839644525577358

`(3*n)²-A000217(n)`
-/

namespace A022274.P9295839644525577358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * n) ^ 2 : ℤ) - A000217 n

end

end A022274.P9295839644525577358

namespace A022274

/-- `(3*n)²-A000217(n)` -/
def P9295839644525577358.Spec : Prop :=
  ∀ n, P9295839644525577358.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9295839644525577358.correct : P9295839644525577358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P9295839644525577358.a, A022274.P1294137991941262979.a] [A000217, A000217.P10269402890581615239.a]

end A022274

/-! ## A022274.P5757869669616363737

`A022277(n)-(n²+n)`
-/

namespace A022274.P5757869669616363737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022277 n - (n ^ 2 + n : ℤ)

end

end A022274.P5757869669616363737

namespace A022274

/-- `A022277(n)-(n²+n)` -/
def P5757869669616363737.Spec : Prop :=
  ∀ n, P5757869669616363737.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5757869669616363737.correct : P5757869669616363737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P5757869669616363737.a, A022274.P1294137991941262979.a] [A022277, A022277.P4963988917551077895.a]

end A022274

/-! ## A022274.P14428300950456424331

`(A016777(n)-1)²-∑[n]`
-/

namespace A022274.P14428300950456424331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A016777 n - 1) ^ 2 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022274.P14428300950456424331

namespace A022274

/-- `(A016777(n)-1)²-∑[n]` -/
def P14428300950456424331.Spec : Prop :=
  ∀ n, P14428300950456424331.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14428300950456424331.correct : P14428300950456424331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P14428300950456424331.f1, A022274.P14428300950456424331.a, A022274.P1294137991941262979.a] [A016777, A016777.P9931792138852554157.a]

end A022274

/-! ## A022274.P1165885909815783845

`(3*n)²+1-A000124(n)`
-/

namespace A022274.P1165885909815783845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * n) ^ 2 + 1 : ℤ) - A000124 n

end

end A022274.P1165885909815783845

namespace A022274

/-- `(3*n)²+1-A000124(n)` -/
def P1165885909815783845.Spec : Prop :=
  ∀ n, P1165885909815783845.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1165885909815783845.correct : P1165885909815783845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P1165885909815783845.a, A022274.P1294137991941262979.a] [A000124, A000124.P675563980313077261.a]

end A022274

/-! ## A022274.P2719975906194986291

`A014635(n)+A000096(n)`
-/

namespace A022274.P2719975906194986291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014635 n + A000096 n

end

end A022274.P2719975906194986291

namespace A022274

/-- `A014635(n)+A000096(n)` -/
def P2719975906194986291.Spec : Prop :=
  ∀ n, P2719975906194986291.a n = A022274 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2719975906194986291.correct : P2719975906194986291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022274] [A022274.P2719975906194986291.a, A022274.P1294137991941262979.a] [A000096, A000096.P6925830517264718723.a, A014635, A014635.P12617269699985302371.a]

end A022274

/-!
# A022275: a(n) = n*(17*n + 1)/2.

The programs for A022275, the canonical program `A022275.P3271719630850696146` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022275 has offset 0).

The definition of A022275 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(17*n+1)/2` (program `A022275.P3857002840533671146`, by `A022275.P3857002840533671146.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022275.P3857002840533671146

`n*(17*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022275.P3857002840533671146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (17 * n + 1) : ℚ) / 2

end

end A022275.P3857002840533671146

namespace A022275

/-- `n*(17*n+1)/2` -/
def P3857002840533671146.Spec : Prop :=
  ∀ n, P3857002840533671146.a n = (A022275 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P3857002840533671146.correct : P3857002840533671146.Spec := by
  intro n
  induction n with
  | zero => simp [A022275, A022275.P3857002840533671146.a, A022275.P3271719630850696146.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022275, Nat.add_sub_cancel, A022275.P3857002840533671146.a, A022275.P3271719630850696146.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022275

/-! ## A022275.P10454435233828252089

`ogf((9x+8x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022275.P10454435233828252089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 8] [1, -3, 3, -1] n

end

end A022275.P10454435233828252089

namespace A022275

/-- `ogf((9x+8x^2)/(1-3x+3x^2-x^3))` -/
def P10454435233828252089.Spec : Prop :=
  ∀ n, P10454435233828252089.a n = A022275 n

/-- Found by the tactic `generating_function`. -/
theorem P10454435233828252089.correct : P10454435233828252089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022275, Nat.add_sub_cancel, A022275.P10454435233828252089.a, A022275.P3271719630850696146.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022275

/-! ## A022275.P3271719630850696146

`17*n+a(n-1)-8` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022275

/-- `17*n+a(n-1)-8` -/
def P3271719630850696146.Spec : Prop :=
  ∀ n, P3271719630850696146.a n = A022275 n

theorem P3271719630850696146.correct : P3271719630850696146.Spec := by
  intro n
  simp only [A022275]

end A022275

/-! ## A022275.P13142225878516778954

`A000217(9*n)-A000217(8*n)`
-/

namespace A022275.P13142225878516778954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (9 * n) - A000217 (8 * n)

end

end A022275.P13142225878516778954

namespace A022275

/-- `A000217(9*n)-A000217(8*n)` -/
def P13142225878516778954.Spec : Prop :=
  ∀ n, P13142225878516778954.a n = A022275 n

end A022275

/-! ## A022275.P17843703325952285129

`∑[record[lcm(8, n)]+n]`
-/

namespace A022275.P17843703325952285129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 8 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022275.P17843703325952285129

namespace A022275

/-- `∑[record[lcm(8, n)]+n]` -/
def P17843703325952285129.Spec : Prop :=
  ∀ n, (P17843703325952285129.a n : ℤ) = A022275 n

end A022275

/-! ## A022275.P7410512210680841105

`(3*n)²-C(n, 2)`
-/

namespace A022275.P7410512210680841105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * n) ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022275.P7410512210680841105

namespace A022275

/-- `(3*n)²-C(n, 2)` -/
def P7410512210680841105.Spec : Prop :=
  ∀ n, P7410512210680841105.a n = A022275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7410512210680841105.correct : P7410512210680841105.Spec := by
  sequence_tactic Tactics.keepers_merged [A022275] [A022275.P7410512210680841105.a, A022275.P3271719630850696146.a] []

end A022275

/-! ## A022275.P5320295531417390939

`∑[a(n-1)+17]` with `a(0)=0, a(1)=9`
-/

namespace A022275.P5320295531417390939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 9] fun n f1 =>
  f1 (n - 1) + 17

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022275.P5320295531417390939

namespace A022275

/-- `∑[a(n-1)+17]` -/
def P5320295531417390939.Spec : Prop :=
  ∀ n, (P5320295531417390939.a n : ℤ) = A022275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5320295531417390939.correct : P5320295531417390939.Spec := by
  sequence_tactic Tactics.keepers_merged [A022275] [A022275.P5320295531417390939.f1, A022275.P5320295531417390939.a, A022275.P3271719630850696146.a] []

end A022275

/-! ## A022275.P713649490636671481

`∑[ogf((9x+8x^2)/(1-2x+x^2))]`
-/

namespace A022275.P713649490636671481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 8] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022275.P713649490636671481

namespace A022275

/-- `∑[ogf((9x+8x^2)/(1-2x+x^2))]` -/
def P713649490636671481.Spec : Prop :=
  ∀ n, P713649490636671481.a n = A022275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P713649490636671481.correct : P713649490636671481.Spec := by
  sequence_tactic Tactics.keepers_merged [A022275] [A022275.P713649490636671481.f1, A022275.P713649490636671481.a, A022275.P3271719630850696146.a] []

end A022275

/-! ## A022275.P11130488563486979148

`8-∑[a(n-1)-17]` with `a(0)=8`
-/

namespace A022275.P11130488563486979148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  f1 (n - 1) - 17

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022275.P11130488563486979148

namespace A022275

/-- `8-∑[a(n-1)-17]` -/
def P11130488563486979148.Spec : Prop :=
  ∀ n, P11130488563486979148.a n = A022275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11130488563486979148.correct : P11130488563486979148.Spec := by
  sequence_tactic Tactics.keepers_merged [A022275] [A022275.P11130488563486979148.f1, A022275.P11130488563486979148.a, A022275.P3271719630850696146.a] []

end A022275

/-! ## A022275.P9803826787765581938

`∑[record[4*n*gcd(2, n+1)]+n]`
-/

namespace A022275.P9803826787765581938
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n * Nat.gcd 2 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022275.P9803826787765581938

namespace A022275

/-- `∑[record[4*n*gcd(2, n+1)]+n]` -/
def P9803826787765581938.Spec : Prop :=
  ∀ n, (P9803826787765581938.a n : ℤ) = A022275 n

end A022275

/-! ## A022275.P3279162538809007856

`A022274(n)+n`
-/

namespace A022275.P3279162538809007856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022274 n + (n : ℤ)

end

end A022275.P3279162538809007856

namespace A022275

/-- `A022274(n)+n` -/
def P3279162538809007856.Spec : Prop :=
  ∀ n, P3279162538809007856.a n = A022275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3279162538809007856.correct : P3279162538809007856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P3279162538809007856.a, A022275.P3271719630850696146.a] [A022274, A022274.P1294137991941262979.a]

end A022275

/-! ## A022275.P2578143248908269636

`A022273(n)+n²`
-/

namespace A022275.P2578143248908269636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022273 n + (n ^ 2 : ℤ)

end

end A022275.P2578143248908269636

namespace A022275

/-- `A022273(n)+n²` -/
def P2578143248908269636.Spec : Prop :=
  ∀ n, P2578143248908269636.a n = A022275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2578143248908269636.correct : P2578143248908269636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P2578143248908269636.a, A022275.P3271719630850696146.a] [A022273, A022273.P2071249530846667850.a]

end A022275

/-! ## A022275.P517762514575349275

`A022277(n)-n²`
-/

namespace A022275.P517762514575349275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022277 n - (n ^ 2 : ℤ)

end

end A022275.P517762514575349275

namespace A022275

/-- `A022277(n)-n²` -/
def P517762514575349275.Spec : Prop :=
  ∀ n, P517762514575349275.a n = A022275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P517762514575349275.correct : P517762514575349275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P517762514575349275.a, A022275.P3271719630850696146.a] [A022277, A022277.P4963988917551077895.a]

end A022275

/-! ## A022275.P16034405978175020688

`A139098(n)+∑[n]`
-/

namespace A022275.P16034405978175020688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139098 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022275.P16034405978175020688

namespace A022275

/-- `A139098(n)+∑[n]` -/
def P16034405978175020688.Spec : Prop :=
  ∀ n, P16034405978175020688.a n = A022275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16034405978175020688.correct : P16034405978175020688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P16034405978175020688.f1, A022275.P16034405978175020688.a, A022275.P3271719630850696146.a] [A139098, A139098.P9529922579529552041.a]

end A022275

/-! ## A022275.P8202001453898935126

`n/2*A215137(n)`
-/

namespace A022275.P8202001453898935126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A215137 n : ℚ)

end

end A022275.P8202001453898935126

namespace A022275

/-- `n/2*A215137(n)` -/
def P8202001453898935126.Spec : Prop :=
  ∀ n, P8202001453898935126.a n = (A022275 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8202001453898935126.correct : P8202001453898935126.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022275, Nat.add_sub_cancel, A022275.P8202001453898935126.a, A022275.P3271719630850696146.a, A215137, A215137.P16345260773211617231.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022275, Nat.add_sub_cancel, A022275.P8202001453898935126.a, A022275.P3271719630850696146.a, A215137, A215137.P16345260773211617231.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022275

/-! ## A022275.P18100791060578272743

`(3*n)²-A161680(n)`
-/

namespace A022275.P18100791060578272743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * n) ^ 2 : ℤ) - A161680 n

end

end A022275.P18100791060578272743

namespace A022275

/-- `(3*n)²-A161680(n)` -/
def P18100791060578272743.Spec : Prop :=
  ∀ n, P18100791060578272743.a n = A022275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18100791060578272743.correct : P18100791060578272743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P18100791060578272743.a, A022275.P3271719630850696146.a] [A161680, A161680.P17206074215489759881.a]

end A022275

/-! ## A022275.P7147335949865955656

`A277990(n)/6-∑[n]`
-/

namespace A022275.P7147335949865955656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277990 n : ℚ) / 6 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A022275.P7147335949865955656

namespace A022275

/-- `A277990(n)/6-∑[n]` -/
def P7147335949865955656.Spec : Prop :=
  ∀ n, P7147335949865955656.a n = (A022275 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7147335949865955656.correct : P7147335949865955656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P7147335949865955656.f1, A022275.P7147335949865955656.a, A022275.P3271719630850696146.a] [A277990, A277990.P6687017974836704064.a]

end A022275

/-! ## A022275.P13937524703478741079

`A022272(n)+n²+n`
-/

namespace A022275.P13937524703478741079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022272 n + (n ^ 2 + n : ℤ)

end

end A022275.P13937524703478741079

namespace A022275

/-- `A022272(n)+n²+n` -/
def P13937524703478741079.Spec : Prop :=
  ∀ n, P13937524703478741079.a n = A022275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13937524703478741079.correct : P13937524703478741079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P13937524703478741079.a, A022275.P3271719630850696146.a] [A022272, A022272.P12488576985694989628.a]

end A022275

/-! ## A022275.P15305796719661436774

`A139275(n)+∑[n]-n`
-/

namespace A022275.P15305796719661436774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139275 n + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ))

end

end A022275.P15305796719661436774

namespace A022275

/-- `A139275(n)+∑[n]-n` -/
def P15305796719661436774.Spec : Prop :=
  ∀ n, P15305796719661436774.a n = A022275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15305796719661436774.correct : P15305796719661436774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022275] [A022275.P15305796719661436774.f1, A022275.P15305796719661436774.a, A022275.P3271719630850696146.a] [A139275, A139275.P8551963079479354628.a]

end A022275

/-! ## A022275.P8432980320446253593

`abs(∑[n]-n-9*A000290(n))`
-/

namespace A022275.P8432980320446253593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) - 9 * A000290 n|

end

end A022275.P8432980320446253593

namespace A022275

/-- `abs(∑[n]-n-9*A000290(n))` -/
def P8432980320446253593.Spec : Prop :=
  ∀ n, P8432980320446253593.a n = A022275 n

end A022275

/-!
# A022276: a(n) = n*(19*n - 1)/2.

The programs for A022276, the canonical program `A022276.P2397352583262610903` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022276 has offset 0).

The definition of A022276 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(19*n-1)/2` (program `A022276.P18055709504843208503`, by `A022276.P18055709504843208503.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022276.P18055709504843208503

`n*(19*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022276.P18055709504843208503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((19 * n : ℤ) - 1) : ℚ) / 2

end

end A022276.P18055709504843208503

namespace A022276

/-- `n*(19*n-1)/2` -/
def P18055709504843208503.Spec : Prop :=
  ∀ n, P18055709504843208503.a n = (A022276 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P18055709504843208503.correct : P18055709504843208503.Spec := by
  intro n
  induction n with
  | zero => simp [A022276, A022276.P18055709504843208503.a, A022276.P2397352583262610903.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022276, Nat.add_sub_cancel, A022276.P18055709504843208503.a, A022276.P2397352583262610903.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022276

/-! ## A022276.P5939262652970086894

`ogf((9x+10x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022276.P5939262652970086894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 10] [1, -3, 3, -1] n

end

end A022276.P5939262652970086894

namespace A022276

/-- `ogf((9x+10x^2)/(1-3x+3x^2-x^3))` -/
def P5939262652970086894.Spec : Prop :=
  ∀ n, P5939262652970086894.a n = A022276 n

/-- Found by the tactic `generating_function`. -/
theorem P5939262652970086894.correct : P5939262652970086894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022276, Nat.add_sub_cancel, A022276.P5939262652970086894.a, A022276.P2397352583262610903.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022276

/-! ## A022276.P2397352583262610903

`19*n+a(n-1)-10` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022276

/-- `19*n+a(n-1)-10` -/
def P2397352583262610903.Spec : Prop :=
  ∀ n, P2397352583262610903.a n = A022276 n

theorem P2397352583262610903.correct : P2397352583262610903.Spec := by
  intro n
  simp only [A022276]

end A022276

/-! ## A022276.P12542762589560545420

`(3*n)²+C(n, 2)`
-/

namespace A022276.P12542762589560545420
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n) ^ 2 + Nat.choose n 2

end

end A022276.P12542762589560545420

namespace A022276

/-- `(3*n)²+C(n, 2)` -/
def P12542762589560545420.Spec : Prop :=
  ∀ n, (P12542762589560545420.a n : ℤ) = A022276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12542762589560545420.correct : P12542762589560545420.Spec := by
  sequence_tactic Tactics.keepers_merged [A022276] [A022276.P12542762589560545420.a, A022276.P2397352583262610903.a] []

end A022276

/-! ## A022276.P17197449764620154938

`∑[a(n-1)+19]` with `a(0)=0, a(1)=9`
-/

namespace A022276.P17197449764620154938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 9] fun n f1 =>
  f1 (n - 1) + 19

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022276.P17197449764620154938

namespace A022276

/-- `∑[a(n-1)+19]` -/
def P17197449764620154938.Spec : Prop :=
  ∀ n, (P17197449764620154938.a n : ℤ) = A022276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17197449764620154938.correct : P17197449764620154938.Spec := by
  sequence_tactic Tactics.keepers_merged [A022276] [A022276.P17197449764620154938.f1, A022276.P17197449764620154938.a, A022276.P2397352583262610903.a] []

end A022276

/-! ## A022276.P9165528252563517728

`∑[ogf((9x+10x^2)/(1-2x+x^2))]`
-/

namespace A022276.P9165528252563517728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 10] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022276.P9165528252563517728

namespace A022276

/-- `∑[ogf((9x+10x^2)/(1-2x+x^2))]` -/
def P9165528252563517728.Spec : Prop :=
  ∀ n, P9165528252563517728.a n = A022276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9165528252563517728.correct : P9165528252563517728.Spec := by
  sequence_tactic Tactics.keepers_merged [A022276] [A022276.P9165528252563517728.f1, A022276.P9165528252563517728.a, A022276.P2397352583262610903.a] []

end A022276

/-! ## A022276.P11817454267229173404

`10-∑[a(n-1)-19]` with `a(0)=10`
-/

namespace A022276.P11817454267229173404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [10] fun n f1 =>
  f1 (n - 1) - 19

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022276.P11817454267229173404

namespace A022276

/-- `10-∑[a(n-1)-19]` -/
def P11817454267229173404.Spec : Prop :=
  ∀ n, P11817454267229173404.a n = A022276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11817454267229173404.correct : P11817454267229173404.Spec := by
  sequence_tactic Tactics.keepers_merged [A022276] [A022276.P11817454267229173404.f1, A022276.P11817454267229173404.a, A022276.P2397352583262610903.a] []

end A022276

/-! ## A022276.P4869344660449060805

`abs(13*C(n, 2)+n-n*(16*n-6))`
-/

namespace A022276.P4869344660449060805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(13 * Nat.choose n 2 + n : ℤ) - (n : ℤ) * ((16 * n : ℤ) - 6)|

end

end A022276.P4869344660449060805

namespace A022276

/-- `abs(13*C(n, 2)+n-n*(16*n-6))` -/
def P4869344660449060805.Spec : Prop :=
  ∀ n, P4869344660449060805.a n = A022276 n

end A022276

/-! ## A022276.P1626724002130917956

`((3*n+1)*(n+1)²+10*n²)%∑[(3*n+1)²]`
-/

namespace A022276.P1626724002130917956
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((3 * n + 1) * (n + 1) ^ 2 + 10 * n ^ 2) % (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A022276.P1626724002130917956

namespace A022276

/-- `((3*n+1)*(n+1)²+10*n²)%∑[(3*n+1)²]` -/
def P1626724002130917956.Spec : Prop :=
  ∀ n, (P1626724002130917956.a n : ℤ) = A022276 n

end A022276

/-! ## A022276.P7239348876464321755

`A022277(n)-n`
-/

namespace A022276.P7239348876464321755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022277 n - (n : ℤ)

end

end A022276.P7239348876464321755

namespace A022276

/-- `A022277(n)-n` -/
def P7239348876464321755.Spec : Prop :=
  ∀ n, P7239348876464321755.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7239348876464321755.correct : P7239348876464321755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P7239348876464321755.a, A022276.P2397352583262610903.a] [A022277, A022277.P4963988917551077895.a]

end A022276

/-! ## A022276.P9104415126350497153

`A022274(n)+n²`
-/

namespace A022276.P9104415126350497153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022274 n + (n ^ 2 : ℤ)

end

end A022276.P9104415126350497153

namespace A022276

/-- `A022274(n)+n²` -/
def P9104415126350497153.Spec : Prop :=
  ∀ n, P9104415126350497153.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9104415126350497153.correct : P9104415126350497153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P9104415126350497153.a, A022276.P2397352583262610903.a] [A022274, A022274.P1294137991941262979.a]

end A022276

/-! ## A022276.P11469060311394241732

`A022278(n)-n²`
-/

namespace A022276.P11469060311394241732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n - (n ^ 2 : ℤ)

end

end A022276.P11469060311394241732

namespace A022276

/-- `A022278(n)-n²` -/
def P11469060311394241732.Spec : Prop :=
  ∀ n, P11469060311394241732.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11469060311394241732.correct : P11469060311394241732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P11469060311394241732.a, A022276.P2397352583262610903.a] [A022278, A022278.P8990971648851060191.a]

end A022276

/-! ## A022276.P2624017737718113055

`A033583(n)-∑[n]`
-/

namespace A022276.P2624017737718113055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022276.P2624017737718113055

namespace A022276

/-- `A033583(n)-∑[n]` -/
def P2624017737718113055.Spec : Prop :=
  ∀ n, P2624017737718113055.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2624017737718113055.correct : P2624017737718113055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P2624017737718113055.f1, A022276.P2624017737718113055.a, A022276.P2397352583262610903.a] [A033583, A033583.P12285480609414282410.a]

end A022276

/-! ## A022276.P14418072746887602568

`10*n²-A000217(n)`
-/

namespace A022276.P14418072746887602568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * n ^ 2 : ℤ) - A000217 n

end

end A022276.P14418072746887602568

namespace A022276

/-- `10*n²-A000217(n)` -/
def P14418072746887602568.Spec : Prop :=
  ∀ n, P14418072746887602568.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14418072746887602568.correct : P14418072746887602568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P14418072746887602568.a, A022276.P2397352583262610903.a] [A000217, A000217.P10269402890581615239.a]

end A022276

/-! ## A022276.P6204312160985630068

`A022279(n)-(n²+n)`
-/

namespace A022276.P6204312160985630068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022279 n - (n ^ 2 + n : ℤ)

end

end A022276.P6204312160985630068

namespace A022276

/-- `A022279(n)-(n²+n)` -/
def P6204312160985630068.Spec : Prop :=
  ∀ n, P6204312160985630068.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6204312160985630068.correct : P6204312160985630068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P6204312160985630068.a, A022276.P2397352583262610903.a] [A022279, A022279.P6909010909644651453.a]

end A022276

/-! ## A022276.P857946694253492274

`C(n+1, 2)+sqrt(A016768(n))-n`
-/

namespace A022276.P857946694253492274
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 : ℝ) + (Real.sqrt (A016768 n : ℝ) - (n : ℝ))

end

end A022276.P857946694253492274

namespace A022276

/-- `C(n+1, 2)+sqrt(A016768(n))-n` -/
def P857946694253492274.Spec : Prop :=
  ∀ n, P857946694253492274.a n = (A022276 n : ℝ)

end A022276

/-! ## A022276.P10850115501844094098

`A013656(n)+A000096(n)`
-/

namespace A022276.P10850115501844094098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013656 n + A000096 n

end

end A022276.P10850115501844094098

namespace A022276

/-- `A013656(n)+A000096(n)` -/
def P10850115501844094098.Spec : Prop :=
  ∀ n, P10850115501844094098.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10850115501844094098.correct : P10850115501844094098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P10850115501844094098.a, A022276.P2397352583262610903.a] [A000096, A000096.P6925830517264718723.a, A013656, A013656.P11559324039876728310.a]

end A022276

/-! ## A022276.P1056695880733927092

`A022273(n)+A000384(n)`
-/

namespace A022276.P1056695880733927092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022273 n + A000384 n

end

end A022276.P1056695880733927092

namespace A022276

/-- `A022273(n)+A000384(n)` -/
def P1056695880733927092.Spec : Prop :=
  ∀ n, P1056695880733927092.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1056695880733927092.correct : P1056695880733927092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P1056695880733927092.a, A022276.P2397352583262610903.a] [A000384, A000384.P5392390561999168282.a, A022273, A022273.P2071249530846667850.a]

end A022276

/-! ## A022276.P11525330187994935763

`A022272(n)+A001105(n)`
-/

namespace A022276.P11525330187994935763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022272 n + A001105 n

end

end A022276.P11525330187994935763

namespace A022276

/-- `A022272(n)+A001105(n)` -/
def P11525330187994935763.Spec : Prop :=
  ∀ n, P11525330187994935763.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11525330187994935763.correct : P11525330187994935763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P11525330187994935763.a, A022276.P2397352583262610903.a] [A001105, A001105.P6098599260439307493.a, A022272, A022272.P12488576985694989628.a]

end A022276

/-! ## A022276.P6576896636907102446

`A033580(n)+A001106(n)`
-/

namespace A022276.P6576896636907102446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033580 n + A001106 n

end

end A022276.P6576896636907102446

namespace A022276

/-- `A033580(n)+A001106(n)` -/
def P6576896636907102446.Spec : Prop :=
  ∀ n, P6576896636907102446.a n = A022276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6576896636907102446.correct : P6576896636907102446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022276] [A022276.P6576896636907102446.a, A022276.P2397352583262610903.a] [A001106, A001106.P14394773760670510598.a, A033580, A033580.P10508890947649140634.a]

end A022276

/-!
# A022277: a(n) = n*(19*n + 1)/2.

The programs for A022277, the canonical program `A022277.P4963988917551077895` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022277 has offset 0).

The definition of A022277 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(19*n+1)/2` (program `A022277.P3737477083866034393`, by `A022277.P3737477083866034393.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022277.P3737477083866034393

`n*(19*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022277.P3737477083866034393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (19 * n + 1) : ℚ) / 2

end

end A022277.P3737477083866034393

namespace A022277

/-- `n*(19*n+1)/2` -/
def P3737477083866034393.Spec : Prop :=
  ∀ n, P3737477083866034393.a n = (A022277 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P3737477083866034393.correct : P3737477083866034393.Spec := by
  intro n
  induction n with
  | zero => simp [A022277, A022277.P3737477083866034393.a, A022277.P4963988917551077895.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022277, Nat.add_sub_cancel, A022277.P3737477083866034393.a, A022277.P4963988917551077895.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022277

/-! ## A022277.P17704772271316455852

`ogf((10x+9x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022277.P17704772271316455852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 9] [1, -3, 3, -1] n

end

end A022277.P17704772271316455852

namespace A022277

/-- `ogf((10x+9x^2)/(1-3x+3x^2-x^3))` -/
def P17704772271316455852.Spec : Prop :=
  ∀ n, P17704772271316455852.a n = A022277 n

/-- Found by the tactic `generating_function`. -/
theorem P17704772271316455852.correct : P17704772271316455852.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022277, Nat.add_sub_cancel, A022277.P17704772271316455852.a, A022277.P4963988917551077895.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022277

/-! ## A022277.P4963988917551077895

`19*n+a(n-1)-9` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022277

/-- `19*n+a(n-1)-9` -/
def P4963988917551077895.Spec : Prop :=
  ∀ n, P4963988917551077895.a n = A022277 n

theorem P4963988917551077895.correct : P4963988917551077895.Spec := by
  intro n
  simp only [A022277]

end A022277

/-! ## A022277.P3102160895251486579

`A000217(10*n)-A000217(9*n)`
-/

namespace A022277.P3102160895251486579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (10 * n) - A000217 (9 * n)

end

end A022277.P3102160895251486579

namespace A022277

/-- `A000217(10*n)-A000217(9*n)` -/
def P3102160895251486579.Spec : Prop :=
  ∀ n, P3102160895251486579.a n = A022277 n

end A022277

/-! ## A022277.P187743468717897749

`10*n²-C(n, 2)`
-/

namespace A022277.P187743468717897749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022277.P187743468717897749

namespace A022277

/-- `10*n²-C(n, 2)` -/
def P187743468717897749.Spec : Prop :=
  ∀ n, P187743468717897749.a n = A022277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P187743468717897749.correct : P187743468717897749.Spec := by
  sequence_tactic Tactics.keepers_merged [A022277] [A022277.P187743468717897749.a, A022277.P4963988917551077895.a] []

end A022277

/-! ## A022277.P17791541399182594524

`C(19*n+1, 2)/19`
-/

namespace A022277.P17791541399182594524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (19 * n + 1) 2 : ℚ) / 19

end

end A022277.P17791541399182594524

namespace A022277

/-- `C(19*n+1, 2)/19` -/
def P17791541399182594524.Spec : Prop :=
  ∀ n, P17791541399182594524.a n = (A022277 n : ℚ)

end A022277

/-! ## A022277.P684420519033407573

`∑[a(n-1)+19]` with `a(0)=0, a(1)=10`
-/

namespace A022277.P684420519033407573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 10] fun n f1 =>
  f1 (n - 1) + 19

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022277.P684420519033407573

namespace A022277

/-- `∑[a(n-1)+19]` -/
def P684420519033407573.Spec : Prop :=
  ∀ n, (P684420519033407573.a n : ℤ) = A022277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P684420519033407573.correct : P684420519033407573.Spec := by
  sequence_tactic Tactics.keepers_merged [A022277] [A022277.P684420519033407573.f1, A022277.P684420519033407573.a, A022277.P4963988917551077895.a] []

end A022277

/-! ## A022277.P6355803344156368532

`∑[ogf((10x+9x^2)/(1-2x+x^2))]`
-/

namespace A022277.P6355803344156368532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 9] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022277.P6355803344156368532

namespace A022277

/-- `∑[ogf((10x+9x^2)/(1-2x+x^2))]` -/
def P6355803344156368532.Spec : Prop :=
  ∀ n, P6355803344156368532.a n = A022277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6355803344156368532.correct : P6355803344156368532.Spec := by
  sequence_tactic Tactics.keepers_merged [A022277] [A022277.P6355803344156368532.f1, A022277.P6355803344156368532.a, A022277.P4963988917551077895.a] []

end A022277

/-! ## A022277.P3340220756171684345

`9-∑[a(n-1)-19]` with `a(0)=9`
-/

namespace A022277.P3340220756171684345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [9] fun n f1 =>
  f1 (n - 1) - 19

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022277.P3340220756171684345

namespace A022277

/-- `9-∑[a(n-1)-19]` -/
def P3340220756171684345.Spec : Prop :=
  ∀ n, P3340220756171684345.a n = A022277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3340220756171684345.correct : P3340220756171684345.Spec := by
  sequence_tactic Tactics.keepers_merged [A022277] [A022277.P3340220756171684345.f1, A022277.P3340220756171684345.a, A022277.P4963988917551077895.a] []

end A022277

/-! ## A022277.P6972523034346739713

`A022276(n)+n`
-/

namespace A022277.P6972523034346739713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n + (n : ℤ)

end

end A022277.P6972523034346739713

namespace A022277

/-- `A022276(n)+n` -/
def P6972523034346739713.Spec : Prop :=
  ∀ n, P6972523034346739713.a n = A022277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6972523034346739713.correct : P6972523034346739713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022277] [A022277.P6972523034346739713.a, A022277.P4963988917551077895.a] [A022276, A022276.P2397352583262610903.a]

end A022277

/-! ## A022277.P5917256957794592908

`A022275(n)+n²`
-/

namespace A022277.P5917256957794592908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022275 n + (n ^ 2 : ℤ)

end

end A022277.P5917256957794592908

namespace A022277

/-- `A022275(n)+n²` -/
def P5917256957794592908.Spec : Prop :=
  ∀ n, P5917256957794592908.a n = A022277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5917256957794592908.correct : P5917256957794592908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022277] [A022277.P5917256957794592908.a, A022277.P4963988917551077895.a] [A022275, A022275.P3271719630850696146.a]

end A022277

/-! ## A022277.P10588710755726999865

`A022279(n)-n²`
-/

namespace A022277.P10588710755726999865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022279 n - (n ^ 2 : ℤ)

end

end A022277.P10588710755726999865

namespace A022277

/-- `A022279(n)-n²` -/
def P10588710755726999865.Spec : Prop :=
  ∀ n, P10588710755726999865.a n = A022277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10588710755726999865.correct : P10588710755726999865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022277] [A022277.P10588710755726999865.a, A022277.P4963988917551077895.a] [A022279, A022279.P6909010909644651453.a]

end A022277

/-! ## A022277.P13523507412425736012

`A016766(n)+∑[n]`
-/

namespace A022277.P13523507412425736012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022277.P13523507412425736012

namespace A022277

/-- `A016766(n)+∑[n]` -/
def P13523507412425736012.Spec : Prop :=
  ∀ n, P13523507412425736012.a n = A022277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13523507412425736012.correct : P13523507412425736012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022277] [A022277.P13523507412425736012.f1, A022277.P13523507412425736012.a, A022277.P4963988917551077895.a] [A016766, A016766.P3834823630241441293.a]

end A022277

/-! ## A022277.P12863332821758183585

`n/2*A215144(n)`
-/

namespace A022277.P12863332821758183585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A215144 n : ℚ)

end

end A022277.P12863332821758183585

namespace A022277

/-- `n/2*A215144(n)` -/
def P12863332821758183585.Spec : Prop :=
  ∀ n, P12863332821758183585.a n = (A022277 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12863332821758183585.correct : P12863332821758183585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022277, Nat.add_sub_cancel, A022277.P12863332821758183585.a, A022277.P4963988917551077895.a, A215144, A215144.P14003921798403721273.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022277, Nat.add_sub_cancel, A022277.P12863332821758183585.a, A022277.P4963988917551077895.a, A215144, A215144.P14003921798403721273.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022277

/-! ## A022277.P4472585506631560787

`∑[n]+A008585(n)²`
-/

namespace A022277.P4472585506631560787
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + A008585 n ^ 2

end

end A022277.P4472585506631560787

namespace A022277

/-- `∑[n]+A008585(n)²` -/
def P4472585506631560787.Spec : Prop :=
  ∀ n, P4472585506631560787.a n = A022277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4472585506631560787.correct : P4472585506631560787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022277] [A022277.P4472585506631560787.f1, A022277.P4472585506631560787.a, A022277.P4963988917551077895.a] [A008585, A008585.P13732812384316341435.a]

end A022277

/-! ## A022277.P10647345498276607196

`A022274(n)+n²+n`
-/

namespace A022277.P10647345498276607196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022274 n + (n ^ 2 + n : ℤ)

end

end A022277.P10647345498276607196

namespace A022277

/-- `A022274(n)+n²+n` -/
def P10647345498276607196.Spec : Prop :=
  ∀ n, P10647345498276607196.a n = A022277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10647345498276607196.correct : P10647345498276607196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022277] [A022277.P10647345498276607196.a, A022277.P4963988917551077895.a] [A022274, A022274.P1294137991941262979.a]

end A022277

/-! ## A022277.P482636507080213274

`10*n+A051873(n)-n`
-/

namespace A022277.P482636507080213274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 * n : ℤ) + (A051873 n - (n : ℤ))

end

end A022277.P482636507080213274

namespace A022277

/-- `10*n+A051873(n)-n` -/
def P482636507080213274.Spec : Prop :=
  ∀ n, P482636507080213274.a n = A022277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P482636507080213274.correct : P482636507080213274.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022277] [A022277.P482636507080213274.a, A022277.P4963988917551077895.a] [A051873, A051873.P12199030438265474004.a]

end A022277

/-! ## A022277.P749900805924402472

`A158187(n)-∑[abs(1-n)]`
-/

namespace A022277.P749900805924402472
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158187 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022277.P749900805924402472

namespace A022277

/-- `A158187(n)-∑[abs(1-n)]` -/
def P749900805924402472.Spec : Prop :=
  ∀ n, P749900805924402472.a n = A022277 n

end A022277

/-! ## A022277.P16572593291106671561

`∑[record[9*A006257(n)]+n]`
-/

namespace A022277.P16572593291106671561
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A006257 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022277.P16572593291106671561

namespace A022277

/-- `∑[record[9*A006257(n)]+n]` -/
def P16572593291106671561.Spec : Prop :=
  ∀ n, P16572593291106671561.a n = A022277 n

end A022277

/-! ## A022277.P11746791685213142453

`abs(∑[9*n]-2*n-A195025(n))`
-/

namespace A022277.P11746791685213142453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (2 * n : ℤ) - A195025 n|

end

end A022277.P11746791685213142453

namespace A022277

/-- `abs(∑[9*n]-2*n-A195025(n))` -/
def P11746791685213142453.Spec : Prop :=
  ∀ n, P11746791685213142453.a n = A022277 n

end A022277

/-!
# A022278: a(n) = n*(21*n-1)/2.

The programs for A022278, the canonical program `A022278.P8990971648851060191` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022278 has offset 0).

The definition of A022278 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(21*n-1)/2` (program `A022278.P17778157747449237191`, by `A022278.P17778157747449237191.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022278.P17778157747449237191

`n*(21*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022278.P17778157747449237191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((21 * n : ℤ) - 1) : ℚ) / 2

end

end A022278.P17778157747449237191

namespace A022278

/-- `n*(21*n-1)/2` -/
def P17778157747449237191.Spec : Prop :=
  ∀ n, P17778157747449237191.a n = (A022278 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P17778157747449237191.correct : P17778157747449237191.Spec := by
  intro n
  induction n with
  | zero => simp [A022278, A022278.P17778157747449237191.a, A022278.P8990971648851060191.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022278, Nat.add_sub_cancel, A022278.P17778157747449237191.a, A022278.P8990971648851060191.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022278

/-! ## A022278.P510746813675498005

`ogf((10x+11x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022278.P510746813675498005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 11] [1, -3, 3, -1] n

end

end A022278.P510746813675498005

namespace A022278

/-- `ogf((10x+11x^2)/(1-3x+3x^2-x^3))` -/
def P510746813675498005.Spec : Prop :=
  ∀ n, P510746813675498005.a n = A022278 n

/-- Found by the tactic `generating_function`. -/
theorem P510746813675498005.correct : P510746813675498005.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022278, Nat.add_sub_cancel, A022278.P510746813675498005.a, A022278.P8990971648851060191.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022278

/-! ## A022278.P8990971648851060191

`21*n+a(n-1)-11` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022278

/-- `21*n+a(n-1)-11` -/
def P8990971648851060191.Spec : Prop :=
  ∀ n, P8990971648851060191.a n = A022278 n

theorem P8990971648851060191.correct : P8990971648851060191.Spec := by
  intro n
  simp only [A022278]

end A022278

/-! ## A022278.P14408998770624648605

`C(21*n, 2)/21`
-/

namespace A022278.P14408998770624648605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (21 * n) 2 : ℚ) / 21

end

end A022278.P14408998770624648605

namespace A022278

/-- `C(21*n, 2)/21` -/
def P14408998770624648605.Spec : Prop :=
  ∀ n, P14408998770624648605.a n = (A022278 n : ℚ)

end A022278

/-! ## A022278.P8110082914434284211

`10*n²+C(n, 2)`
-/

namespace A022278.P8110082914434284211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 * n ^ 2 + Nat.choose n 2

end

end A022278.P8110082914434284211

namespace A022278

/-- `10*n²+C(n, 2)` -/
def P8110082914434284211.Spec : Prop :=
  ∀ n, (P8110082914434284211.a n : ℤ) = A022278 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8110082914434284211.correct : P8110082914434284211.Spec := by
  sequence_tactic Tactics.keepers_merged [A022278] [A022278.P8110082914434284211.a, A022278.P8990971648851060191.a] []

end A022278

/-! ## A022278.P17900936970935149467

`∑[21+a(n-1)]` with `a(0)=0, a(1)=10`
-/

namespace A022278.P17900936970935149467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 10] fun n f1 =>
  21 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022278.P17900936970935149467

namespace A022278

/-- `∑[21+a(n-1)]` -/
def P17900936970935149467.Spec : Prop :=
  ∀ n, (P17900936970935149467.a n : ℤ) = A022278 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17900936970935149467.correct : P17900936970935149467.Spec := by
  sequence_tactic Tactics.keepers_merged [A022278] [A022278.P17900936970935149467.f1, A022278.P17900936970935149467.a, A022278.P8990971648851060191.a] []

end A022278

/-! ## A022278.P11345718303918701327

`C(n, 2)+10*n*n`
-/

namespace A022278.P11345718303918701327
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 10 * n * n

end

end A022278.P11345718303918701327

namespace A022278

/-- `C(n, 2)+10*n*n` -/
def P11345718303918701327.Spec : Prop :=
  ∀ n, (P11345718303918701327.a n : ℤ) = A022278 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11345718303918701327.correct : P11345718303918701327.Spec := by
  sequence_tactic Tactics.keepers_merged [A022278] [A022278.P11345718303918701327.a, A022278.P8990971648851060191.a] []

end A022278

/-! ## A022278.P14543214546651405312

`A022279(n)-n`
-/

namespace A022278.P14543214546651405312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022279 n - (n : ℤ)

end

end A022278.P14543214546651405312

namespace A022278

/-- `A022279(n)-n` -/
def P14543214546651405312.Spec : Prop :=
  ∀ n, P14543214546651405312.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14543214546651405312.correct : P14543214546651405312.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P14543214546651405312.a, A022278.P8990971648851060191.a] [A022279, A022279.P6909010909644651453.a]

end A022278

/-! ## A022278.P2428887351041267731

`A022276(n)+n²`
-/

namespace A022278.P2428887351041267731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n + (n ^ 2 : ℤ)

end

end A022278.P2428887351041267731

namespace A022278

/-- `A022276(n)+n²` -/
def P2428887351041267731.Spec : Prop :=
  ∀ n, P2428887351041267731.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2428887351041267731.correct : P2428887351041267731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P2428887351041267731.a, A022278.P8990971648851060191.a] [A022276, A022276.P2397352583262610903.a]

end A022278

/-! ## A022278.P11269027129216269970

`A022280(n)-n²`
-/

namespace A022278.P11269027129216269970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n - (n ^ 2 : ℤ)

end

end A022278.P11269027129216269970

namespace A022278

/-- `A022280(n)-n²` -/
def P11269027129216269970.Spec : Prop :=
  ∀ n, P11269027129216269970.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11269027129216269970.correct : P11269027129216269970.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P11269027129216269970.a, A022278.P8990971648851060191.a] [A022280, A022280.P3236419375464080213.a]

end A022278

/-! ## A022278.P17158620007507222595

`A033584(n)-∑[n]`
-/

namespace A022278.P17158620007507222595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033584 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022278.P17158620007507222595

namespace A022278

/-- `A033584(n)-∑[n]` -/
def P17158620007507222595.Spec : Prop :=
  ∀ n, P17158620007507222595.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17158620007507222595.correct : P17158620007507222595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P17158620007507222595.f1, A022278.P17158620007507222595.a, A022278.P8990971648851060191.a] [A033584, A033584.P5749212620470657919.a]

end A022278

/-! ## A022278.P4552443385577101617

`3*A022264(n)+n`
-/

namespace A022278.P4552443385577101617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A022264 n + (n : ℤ)

end

end A022278.P4552443385577101617

namespace A022278

/-- `3*A022264(n)+n` -/
def P4552443385577101617.Spec : Prop :=
  ∀ n, P4552443385577101617.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4552443385577101617.correct : P4552443385577101617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P4552443385577101617.a, A022278.P8990971648851060191.a] [A022264, A022264.P2699644023608496467.a]

end A022278

/-! ## A022278.P17900640981119774834

`A152744(n)+3*n`
-/

namespace A022278.P17900640981119774834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152744 n + (3 * n : ℤ)

end

end A022278.P17900640981119774834

namespace A022278

/-- `A152744(n)+3*n` -/
def P17900640981119774834.Spec : Prop :=
  ∀ n, P17900640981119774834.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17900640981119774834.correct : P17900640981119774834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P17900640981119774834.a, A022278.P8990971648851060191.a] [A152744, A152744.P4318296641254821672.a]

end A022278

/-! ## A022278.P13740307015664452599

`11*n²-A000217(n)`
-/

namespace A022278.P13740307015664452599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * n ^ 2 : ℤ) - A000217 n

end

end A022278.P13740307015664452599

namespace A022278

/-- `11*n²-A000217(n)` -/
def P13740307015664452599.Spec : Prop :=
  ∀ n, P13740307015664452599.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13740307015664452599.correct : P13740307015664452599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P13740307015664452599.a, A022278.P8990971648851060191.a] [A000217, A000217.P10269402890581615239.a]

end A022278

/-! ## A022278.P13407883597294836474

`A022281(n)-(n²+n)`
-/

namespace A022278.P13407883597294836474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022281 n - (n ^ 2 + n : ℤ)

end

end A022278.P13407883597294836474

namespace A022278

/-- `A022281(n)-(n²+n)` -/
def P13407883597294836474.Spec : Prop :=
  ∀ n, P13407883597294836474.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13407883597294836474.correct : P13407883597294836474.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P13407883597294836474.a, A022278.P8990971648851060191.a] [A022281, A022281.P7341575850234213743.a]

end A022278

/-! ## A022278.P6707391586389783981

`abs(∑[7*n]-A195025(n))`
-/

namespace A022278.P6707391586389783981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A195025 n|

end

end A022278.P6707391586389783981

namespace A022278

/-- `abs(∑[7*n]-A195025(n))` -/
def P6707391586389783981.Spec : Prop :=
  ∀ n, P6707391586389783981.a n = A022278 n

end A022278

/-! ## A022278.P11317507228500355639

`A045943(n)+n*(9*n-2)`
-/

namespace A022278.P11317507228500355639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 n + (n : ℤ) * ((9 * n : ℤ) - 2)

end

end A022278.P11317507228500355639

namespace A022278

/-- `A045943(n)+n*(9*n-2)` -/
def P11317507228500355639.Spec : Prop :=
  ∀ n, P11317507228500355639.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11317507228500355639.correct : P11317507228500355639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P11317507228500355639.a, A022278.P8990971648851060191.a] [A045943, A045943.P17051650107671239344.a]

end A022278

/-! ## A022278.P7550359925738309779

`ceil(∑[n-1]+A158558(n)/3)`
-/

namespace A022278.P7550359925738309779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) + (A158558 n : ℚ) / 3⌉

end

end A022278.P7550359925738309779

namespace A022278

/-- `ceil(∑[n-1]+A158558(n)/3)` -/
def P7550359925738309779.Spec : Prop :=
  ∀ n, P7550359925738309779.a n = A022278 n

end A022278

/-! ## A022278.P12518148810972535566

`∑[A008585(n)]+n*(9*n-2)`
-/

namespace A022278.P12518148810972535566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) * ((9 * n : ℤ) - 2)

end

end A022278.P12518148810972535566

namespace A022278

/-- `∑[A008585(n)]+n*(9*n-2)` -/
def P12518148810972535566.Spec : Prop :=
  ∀ n, P12518148810972535566.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12518148810972535566.correct : P12518148810972535566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P12518148810972535566.f1, A022278.P12518148810972535566.a, A022278.P8990971648851060191.a] [A008585, A008585.P13732812384316341435.a]

end A022278

/-! ## A022278.P577323778008747236

`A016766(n)+A000326(n)`
-/

namespace A022278.P577323778008747236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + A000326 n

end

end A022278.P577323778008747236

namespace A022278

/-- `A016766(n)+A000326(n)` -/
def P577323778008747236.Spec : Prop :=
  ∀ n, P577323778008747236.a n = A022278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P577323778008747236.correct : P577323778008747236.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022278] [A022278.P577323778008747236.a, A022278.P8990971648851060191.a] [A000326, A000326.P15785277619453972366.a, A016766, A016766.P3834823630241441293.a]

end A022278

/-!
# A022279: a(n) = n*(21*n + 1)/2.

The programs for A022279, the canonical program `A022279.P6909010909644651453` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022279 has offset 0).

The definition of A022279 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(21*n+1)/2` (program `A022279.P13433673048192519757`, by `A022279.P13433673048192519757.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022279.P13433673048192519757

`n*(21*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022279.P13433673048192519757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (21 * n + 1) : ℚ) / 2

end

end A022279.P13433673048192519757

namespace A022279

/-- `n*(21*n+1)/2` -/
def P13433673048192519757.Spec : Prop :=
  ∀ n, P13433673048192519757.a n = (A022279 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P13433673048192519757.correct : P13433673048192519757.Spec := by
  intro n
  induction n with
  | zero => simp [A022279, A022279.P13433673048192519757.a, A022279.P6909010909644651453.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022279, Nat.add_sub_cancel, A022279.P13433673048192519757.a, A022279.P6909010909644651453.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022279

/-! ## A022279.P3324996193723895064

`ogf((11x+10x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022279.P3324996193723895064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 10] [1, -3, 3, -1] n

end

end A022279.P3324996193723895064

namespace A022279

/-- `ogf((11x+10x^2)/(1-3x+3x^2-x^3))` -/
def P3324996193723895064.Spec : Prop :=
  ∀ n, P3324996193723895064.a n = A022279 n

/-- Found by the tactic `generating_function`. -/
theorem P3324996193723895064.correct : P3324996193723895064.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022279, Nat.add_sub_cancel, A022279.P3324996193723895064.a, A022279.P6909010909644651453.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022279

/-! ## A022279.P6909010909644651453

`21*n+a(n-1)-10` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022279

/-- `21*n+a(n-1)-10` -/
def P6909010909644651453.Spec : Prop :=
  ∀ n, P6909010909644651453.a n = A022279 n

theorem P6909010909644651453.correct : P6909010909644651453.Spec := by
  intro n
  simp only [A022279]

end A022279

/-! ## A022279.P6957585183539485182

`A000217(11*n)-A000217(10*n)`
-/

namespace A022279.P6957585183539485182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (11 * n) - A000217 (10 * n)

end

end A022279.P6957585183539485182

namespace A022279

/-- `A000217(11*n)-A000217(10*n)` -/
def P6957585183539485182.Spec : Prop :=
  ∀ n, P6957585183539485182.a n = A022279 n

end A022279

/-! ## A022279.P12000037299418161011

`11*n²-C(n, 2)`
-/

namespace A022279.P12000037299418161011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022279.P12000037299418161011

namespace A022279

/-- `11*n²-C(n, 2)` -/
def P12000037299418161011.Spec : Prop :=
  ∀ n, P12000037299418161011.a n = A022279 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12000037299418161011.correct : P12000037299418161011.Spec := by
  sequence_tactic Tactics.keepers_merged [A022279] [A022279.P12000037299418161011.a, A022279.P6909010909644651453.a] []

end A022279

/-! ## A022279.P3112522573364162904

`∑[21+a(n-1)]` with `a(0)=0, a(1)=11`
-/

namespace A022279.P3112522573364162904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 11] fun n f1 =>
  21 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022279.P3112522573364162904

namespace A022279

/-- `∑[21+a(n-1)]` -/
def P3112522573364162904.Spec : Prop :=
  ∀ n, (P3112522573364162904.a n : ℤ) = A022279 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3112522573364162904.correct : P3112522573364162904.Spec := by
  sequence_tactic Tactics.keepers_merged [A022279] [A022279.P3112522573364162904.f1, A022279.P3112522573364162904.a, A022279.P6909010909644651453.a] []

end A022279

/-! ## A022279.P15433354194591314576

`2*C(4*n, 2)-(11*C(n, 2)+n)`
-/

namespace A022279.P15433354194591314576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (4 * n) 2 : ℤ) - (11 * Nat.choose n 2 + n : ℤ)

end

end A022279.P15433354194591314576

namespace A022279

/-- `2*C(4*n, 2)-(11*C(n, 2)+n)` -/
def P15433354194591314576.Spec : Prop :=
  ∀ n, P15433354194591314576.a n = A022279 n

end A022279

/-! ## A022279.P14326208272289520809

`A022278(n)+n`
-/

namespace A022279.P14326208272289520809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n + (n : ℤ)

end

end A022279.P14326208272289520809

namespace A022279

/-- `A022278(n)+n` -/
def P14326208272289520809.Spec : Prop :=
  ∀ n, P14326208272289520809.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14326208272289520809.correct : P14326208272289520809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P14326208272289520809.a, A022279.P6909010909644651453.a] [A022278, A022278.P8990971648851060191.a]

end A022279

/-! ## A022279.P420440894942325292

`A022277(n)+n²`
-/

namespace A022279.P420440894942325292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022277 n + (n ^ 2 : ℤ)

end

end A022279.P420440894942325292

namespace A022279

/-- `A022277(n)+n²` -/
def P420440894942325292.Spec : Prop :=
  ∀ n, P420440894942325292.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P420440894942325292.correct : P420440894942325292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P420440894942325292.a, A022279.P6909010909644651453.a] [A022277, A022277.P4963988917551077895.a]

end A022279

/-! ## A022279.P6257643483296842401

`A022281(n)-n²`
-/

namespace A022279.P6257643483296842401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022281 n - (n ^ 2 : ℤ)

end

end A022279.P6257643483296842401

namespace A022279

/-- `A022281(n)-n²` -/
def P6257643483296842401.Spec : Prop :=
  ∀ n, P6257643483296842401.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6257643483296842401.correct : P6257643483296842401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P6257643483296842401.a, A022279.P6909010909644651453.a] [A022281, A022281.P7341575850234213743.a]

end A022279

/-! ## A022279.P12778527265271410869

`A033583(n)+∑[n]`
-/

namespace A022279.P12778527265271410869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022279.P12778527265271410869

namespace A022279

/-- `A033583(n)+∑[n]` -/
def P12778527265271410869.Spec : Prop :=
  ∀ n, P12778527265271410869.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12778527265271410869.correct : P12778527265271410869.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P12778527265271410869.f1, A022279.P12778527265271410869.a, A022279.P6909010909644651453.a] [A033583, A033583.P12285480609414282410.a]

end A022279

/-! ## A022279.P297447204583458872

`3*A022265(n)-n`
-/

namespace A022279.P297447204583458872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A022265 n - (n : ℤ)

end

end A022279.P297447204583458872

namespace A022279

/-- `3*A022265(n)-n` -/
def P297447204583458872.Spec : Prop :=
  ∀ n, P297447204583458872.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P297447204583458872.correct : P297447204583458872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P297447204583458872.a, A022279.P6909010909644651453.a] [A022265, A022265.P16574911985288338222.a]

end A022279

/-! ## A022279.P12464064873317892154

`A152744(n)+4*n`
-/

namespace A022279.P12464064873317892154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152744 n + (4 * n : ℤ)

end

end A022279.P12464064873317892154

namespace A022279

/-- `A152744(n)+4*n` -/
def P12464064873317892154.Spec : Prop :=
  ∀ n, P12464064873317892154.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12464064873317892154.correct : P12464064873317892154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P12464064873317892154.a, A022279.P6909010909644651453.a] [A152744, A152744.P4318296641254821672.a]

end A022279

/-! ## A022279.P9324030138413598270

`n/2*A215146(n)`
-/

namespace A022279.P9324030138413598270
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A215146 n : ℚ)

end

end A022279.P9324030138413598270

namespace A022279

/-- `n/2*A215146(n)` -/
def P9324030138413598270.Spec : Prop :=
  ∀ n, P9324030138413598270.a n = (A022279 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P9324030138413598270.correct : P9324030138413598270.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022279, Nat.add_sub_cancel, A022279.P9324030138413598270.a, A022279.P6909010909644651453.a, A215146, A215146.P15413588575788200673.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022279, Nat.add_sub_cancel, A022279.P9324030138413598270.a, A022279.P6909010909644651453.a, A215146, A215146.P15413588575788200673.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022279

/-! ## A022279.P6595929370321920401

`A022276(n)+n²+n`
-/

namespace A022279.P6595929370321920401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n + (n ^ 2 + n : ℤ)

end

end A022279.P6595929370321920401

namespace A022279

/-- `A022276(n)+n²+n` -/
def P6595929370321920401.Spec : Prop :=
  ∀ n, P6595929370321920401.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6595929370321920401.correct : P6595929370321920401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P6595929370321920401.a, A022279.P6909010909644651453.a] [A022276, A022276.P2397352583262610903.a]

end A022279

/-! ## A022279.P1339449480983897993

`A016766(n)+A005449(n)`
-/

namespace A022279.P1339449480983897993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + A005449 n

end

end A022279.P1339449480983897993

namespace A022279

/-- `A016766(n)+A005449(n)` -/
def P1339449480983897993.Spec : Prop :=
  ∀ n, P1339449480983897993.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1339449480983897993.correct : P1339449480983897993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P1339449480983897993.a, A022279.P6909010909644651453.a] [A005449, A005449.P12864083839943164145.a, A016766, A016766.P3834823630241441293.a]

end A022279

/-! ## A022279.P11201272402893343965

`A022275(n)+A001105(n)`
-/

namespace A022279.P11201272402893343965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022275 n + A001105 n

end

end A022279.P11201272402893343965

namespace A022279

/-- `A022275(n)+A001105(n)` -/
def P11201272402893343965.Spec : Prop :=
  ∀ n, P11201272402893343965.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11201272402893343965.correct : P11201272402893343965.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P11201272402893343965.a, A022279.P6909010909644651453.a] [A001105, A001105.P6098599260439307493.a, A022275, A022275.P3271719630850696146.a]

end A022279

/-! ## A022279.P9391536333960963904

`A022270(n)+A007742(n)`
-/

namespace A022279.P9391536333960963904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022270 n + A007742 n

end

end A022279.P9391536333960963904

namespace A022279

/-- `A022270(n)+A007742(n)` -/
def P9391536333960963904.Spec : Prop :=
  ∀ n, P9391536333960963904.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9391536333960963904.correct : P9391536333960963904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P9391536333960963904.a, A022279.P6909010909644651453.a] [A007742, A007742.P14173437786459717136.a, A022270, A022270.P2547502979335075585.a]

end A022279

/-! ## A022279.P16880854107086924775

`A033585(n)+A000566(n)`
-/

namespace A022279.P16880854107086924775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033585 n + A000566 n

end

end A022279.P16880854107086924775

namespace A022279

/-- `A033585(n)+A000566(n)` -/
def P16880854107086924775.Spec : Prop :=
  ∀ n, P16880854107086924775.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16880854107086924775.correct : P16880854107086924775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P16880854107086924775.a, A022279.P6909010909644651453.a] [A000566, A000566.P16729495925051193587.a, A033585, A033585.P9867637388797284521.a]

end A022279

/-! ## A022279.P15319345538442700739

`A022274(n)+A014105(n)`
-/

namespace A022279.P15319345538442700739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022274 n + A014105 n

end

end A022279.P15319345538442700739

namespace A022279

/-- `A022274(n)+A014105(n)` -/
def P15319345538442700739.Spec : Prop :=
  ∀ n, P15319345538442700739.a n = A022279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15319345538442700739.correct : P15319345538442700739.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022279] [A022279.P15319345538442700739.a, A022279.P6909010909644651453.a] [A014105, A014105.P182524374866796289.a, A022274, A022274.P1294137991941262979.a]

end A022279

/-!
# A022280: a(n) = n*(23*n - 1)/2.

The programs for A022280, the canonical program `A022280.P3236419375464080213` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022280 has offset 0).

The definition of A022280 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(23*n-1)/2` (program `A022280.P1370197309672196721`, by `A022280.P1370197309672196721.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022280.P1370197309672196721

`n*(23*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022280.P1370197309672196721
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((23 * n : ℤ) - 1) : ℚ) / 2

end

end A022280.P1370197309672196721

namespace A022280

/-- `n*(23*n-1)/2` -/
def P1370197309672196721.Spec : Prop :=
  ∀ n, P1370197309672196721.a n = (A022280 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P1370197309672196721.correct : P1370197309672196721.Spec := by
  intro n
  induction n with
  | zero => simp [A022280, A022280.P1370197309672196721.a, A022280.P3236419375464080213.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022280, Nat.add_sub_cancel, A022280.P1370197309672196721.a, A022280.P3236419375464080213.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022280

/-! ## A022280.P3588579803602683455

`ogf((11x+12x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022280.P3588579803602683455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 11, 12] [1, -3, 3, -1] n

end

end A022280.P3588579803602683455

namespace A022280

/-- `ogf((11x+12x^2)/(1-3x+3x^2-x^3))` -/
def P3588579803602683455.Spec : Prop :=
  ∀ n, P3588579803602683455.a n = A022280 n

/-- Found by the tactic `generating_function`. -/
theorem P3588579803602683455.correct : P3588579803602683455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022280, Nat.add_sub_cancel, A022280.P3588579803602683455.a, A022280.P3236419375464080213.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022280

/-! ## A022280.P3236419375464080213

`23*n+a(n-1)-12` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022280

/-- `23*n+a(n-1)-12` -/
def P3236419375464080213.Spec : Prop :=
  ∀ n, P3236419375464080213.a n = A022280 n

theorem P3236419375464080213.correct : P3236419375464080213.Spec := by
  intro n
  simp only [A022280]

end A022280

/-! ## A022280.P16871542151416693895

`C(n, 2)+11*n²`
-/

namespace A022280.P16871542151416693895
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 11 * n ^ 2

end

end A022280.P16871542151416693895

namespace A022280

/-- `C(n, 2)+11*n²` -/
def P16871542151416693895.Spec : Prop :=
  ∀ n, (P16871542151416693895.a n : ℤ) = A022280 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16871542151416693895.correct : P16871542151416693895.Spec := by
  sequence_tactic Tactics.keepers_merged [A022280] [A022280.P16871542151416693895.a, A022280.P3236419375464080213.a] []

end A022280

/-! ## A022280.P8167196632516698339

`∑[23+a(n-1)]` with `a(0)=0, a(1)=11`
-/

namespace A022280.P8167196632516698339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 11] fun n f1 =>
  23 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022280.P8167196632516698339

namespace A022280

/-- `∑[23+a(n-1)]` -/
def P8167196632516698339.Spec : Prop :=
  ∀ n, (P8167196632516698339.a n : ℤ) = A022280 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8167196632516698339.correct : P8167196632516698339.Spec := by
  sequence_tactic Tactics.keepers_merged [A022280] [A022280.P8167196632516698339.f1, A022280.P8167196632516698339.a, A022280.P3236419375464080213.a] []

end A022280

/-! ## A022280.P12256082155582467657

`2*C(4*n, 2)-(9*C(n, 2)+n)`
-/

namespace A022280.P12256082155582467657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (4 * n) 2 : ℤ) - (9 * Nat.choose n 2 + n : ℤ)

end

end A022280.P12256082155582467657

namespace A022280

/-- `2*C(4*n, 2)-(9*C(n, 2)+n)` -/
def P12256082155582467657.Spec : Prop :=
  ∀ n, P12256082155582467657.a n = A022280 n

end A022280

/-! ## A022280.P6725924889417201428

`A022281(n)-n`
-/

namespace A022280.P6725924889417201428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022281 n - (n : ℤ)

end

end A022280.P6725924889417201428

namespace A022280

/-- `A022281(n)-n` -/
def P6725924889417201428.Spec : Prop :=
  ∀ n, P6725924889417201428.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6725924889417201428.correct : P6725924889417201428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P6725924889417201428.a, A022280.P3236419375464080213.a] [A022281, A022281.P7341575850234213743.a]

end A022280

/-! ## A022280.P15668954862354284535

`A022278(n)+n²`
-/

namespace A022280.P15668954862354284535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n + (n ^ 2 : ℤ)

end

end A022280.P15668954862354284535

namespace A022280

/-- `A022278(n)+n²` -/
def P15668954862354284535.Spec : Prop :=
  ∀ n, P15668954862354284535.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15668954862354284535.correct : P15668954862354284535.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P15668954862354284535.a, A022280.P3236419375464080213.a] [A022278, A022278.P8990971648851060191.a]

end A022280

/-! ## A022280.P12428715855021575375

`A022282(n)-n²`
-/

namespace A022280.P12428715855021575375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022282 n - (n ^ 2 : ℤ)

end

end A022280.P12428715855021575375

namespace A022280

/-- `A022282(n)-n²` -/
def P12428715855021575375.Spec : Prop :=
  ∀ n, P12428715855021575375.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12428715855021575375.correct : P12428715855021575375.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P12428715855021575375.a, A022280.P3236419375464080213.a] [A022282, A022282.P2071212844594503722.a]

end A022280

/-! ## A022280.P17277717181306599069

`A135453(n)-∑[n]`
-/

namespace A022280.P17277717181306599069
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135453 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022280.P17277717181306599069

namespace A022280

/-- `A135453(n)-∑[n]` -/
def P17277717181306599069.Spec : Prop :=
  ∀ n, P17277717181306599069.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17277717181306599069.correct : P17277717181306599069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P17277717181306599069.f1, A022280.P17277717181306599069.a, A022280.P3236419375464080213.a] [A135453, A135453.P11012822800042862878.a]

end A022280

/-! ## A022280.P1411686187702578529

`A022283(n)-(n²+n)`
-/

namespace A022280.P1411686187702578529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022283 n - (n ^ 2 + n : ℤ)

end

end A022280.P1411686187702578529

namespace A022280

/-- `A022283(n)-(n²+n)` -/
def P1411686187702578529.Spec : Prop :=
  ∀ n, P1411686187702578529.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1411686187702578529.correct : P1411686187702578529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P1411686187702578529.a, A022280.P3236419375464080213.a] [A022283, A022283.P13514460400141905996.a]

end A022280

/-! ## A022280.P2874313696388843543

`A244804(n+1)-∑[n+1]`
-/

namespace A022280.P2874313696388843543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244804 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022280.P2874313696388843543

namespace A022280

/-- `A244804(n+1)-∑[n+1]` -/
def P2874313696388843543.Spec : Prop :=
  ∀ n, P2874313696388843543.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2874313696388843543.correct : P2874313696388843543.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P2874313696388843543.f1, A022280.P2874313696388843543.a, A022280.P3236419375464080213.a] [A244804, A244804.P18087651801228786928.a]

end A022280

/-! ## A022280.P16333503982591971629

`n*(12*n+1)-A000096(n)`
-/

namespace A022280.P16333503982591971629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (12 * n + 1) : ℤ) - A000096 n

end

end A022280.P16333503982591971629

namespace A022280

/-- `n*(12*n+1)-A000096(n)` -/
def P16333503982591971629.Spec : Prop :=
  ∀ n, P16333503982591971629.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16333503982591971629.correct : P16333503982591971629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P16333503982591971629.a, A022280.P3236419375464080213.a] [A000096, A000096.P6925830517264718723.a]

end A022280

/-! ## A022280.P2003429934988151951

`A033581(n)+∑[11*n-6]+6`
-/

namespace A022280.P2003429934988151951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * n : ℤ) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n + (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A022280.P2003429934988151951

namespace A022280

/-- `A033581(n)+∑[11*n-6]+6` -/
def P2003429934988151951.Spec : Prop :=
  ∀ n, P2003429934988151951.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2003429934988151951.correct : P2003429934988151951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P2003429934988151951.f1, A022280.P2003429934988151951.a, A022280.P3236419375464080213.a] [A033581, A033581.P13583599227635646969.a]

end A022280

/-! ## A022280.P9867216235377176807

`abs(∑[n+1]-ceil(A158591(n)/3)-n)`
-/

namespace A022280.P9867216235377176807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ⌈(A158591 n : ℚ) / 3⌉ - (n : ℤ)|

end

end A022280.P9867216235377176807

namespace A022280

/-- `abs(∑[n+1]-ceil(A158591(n)/3)-n)` -/
def P9867216235377176807.Spec : Prop :=
  ∀ n, P9867216235377176807.a n = A022280 n

end A022280

/-! ## A022280.P16066657823812515874

`A016766(n)+A005476(n)`
-/

namespace A022280.P16066657823812515874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + A005476 n

end

end A022280.P16066657823812515874

namespace A022280

/-- `A016766(n)+A005476(n)` -/
def P16066657823812515874.Spec : Prop :=
  ∀ n, P16066657823812515874.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16066657823812515874.correct : P16066657823812515874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P16066657823812515874.a, A022280.P3236419375464080213.a] [A005476, A005476.P15608745038286327048.a, A016766, A016766.P3834823630241441293.a]

end A022280

/-! ## A022280.P11643849340576711051

`A022277(n)+A000384(n)`
-/

namespace A022280.P11643849340576711051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022277 n + A000384 n

end

end A022280.P11643849340576711051

namespace A022280

/-- `A022277(n)+A000384(n)` -/
def P11643849340576711051.Spec : Prop :=
  ∀ n, P11643849340576711051.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11643849340576711051.correct : P11643849340576711051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P11643849340576711051.a, A022280.P3236419375464080213.a] [A000384, A000384.P5392390561999168282.a, A022277, A022277.P4963988917551077895.a]

end A022280

/-! ## A022280.P5420706186510327941

`A022276(n)+A001105(n)`
-/

namespace A022280.P5420706186510327941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n + A001105 n

end

end A022280.P5420706186510327941

namespace A022280

/-- `A022276(n)+A001105(n)` -/
def P5420706186510327941.Spec : Prop :=
  ∀ n, P5420706186510327941.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5420706186510327941.correct : P5420706186510327941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P5420706186510327941.a, A022280.P3236419375464080213.a] [A001105, A001105.P6098599260439307493.a, A022276, A022276.P2397352583262610903.a]

end A022280

/-! ## A022280.P17488703156222081914

`A033583(n)+A000326(n)`
-/

namespace A022280.P17488703156222081914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n + A000326 n

end

end A022280.P17488703156222081914

namespace A022280

/-- `A033583(n)+A000326(n)` -/
def P17488703156222081914.Spec : Prop :=
  ∀ n, P17488703156222081914.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17488703156222081914.correct : P17488703156222081914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P17488703156222081914.a, A022280.P3236419375464080213.a] [A000326, A000326.P15785277619453972366.a, A033583, A033583.P12285480609414282410.a]

end A022280

/-! ## A022280.P14061299167504964333

`A033585(n)+A001106(n)`
-/

namespace A022280.P14061299167504964333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033585 n + A001106 n

end

end A022280.P14061299167504964333

namespace A022280

/-- `A033585(n)+A001106(n)` -/
def P14061299167504964333.Spec : Prop :=
  ∀ n, P14061299167504964333.a n = A022280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14061299167504964333.correct : P14061299167504964333.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022280] [A022280.P14061299167504964333.a, A022280.P3236419375464080213.a] [A001106, A001106.P14394773760670510598.a, A033585, A033585.P9867637388797284521.a]

end A022280

/-!
# A022281: a(n) = n*(23*n + 1)/2.

The programs for A022281, the canonical program `A022281.P7341575850234213743` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022281 has offset 0).

The definition of A022281 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(23*n+1)/2` (program `A022281.P4168727921484237583`, by `A022281.P4168727921484237583.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022281.P4168727921484237583

`n*(23*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022281.P4168727921484237583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (23 * n + 1) : ℚ) / 2

end

end A022281.P4168727921484237583

namespace A022281

/-- `n*(23*n+1)/2` -/
def P4168727921484237583.Spec : Prop :=
  ∀ n, P4168727921484237583.a n = (A022281 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P4168727921484237583.correct : P4168727921484237583.Spec := by
  intro n
  induction n with
  | zero => simp [A022281, A022281.P4168727921484237583.a, A022281.P7341575850234213743.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022281, Nat.add_sub_cancel, A022281.P4168727921484237583.a, A022281.P7341575850234213743.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022281

/-! ## A022281.P5042496261846487771

`ogf((12x+11x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022281.P5042496261846487771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, 11] [1, -3, 3, -1] n

end

end A022281.P5042496261846487771

namespace A022281

/-- `ogf((12x+11x^2)/(1-3x+3x^2-x^3))` -/
def P5042496261846487771.Spec : Prop :=
  ∀ n, P5042496261846487771.a n = A022281 n

/-- Found by the tactic `generating_function`. -/
theorem P5042496261846487771.correct : P5042496261846487771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022281, Nat.add_sub_cancel, A022281.P5042496261846487771.a, A022281.P7341575850234213743.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022281

/-! ## A022281.P7341575850234213743

`23*n+a(n-1)-11` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022281

/-- `23*n+a(n-1)-11` -/
def P7341575850234213743.Spec : Prop :=
  ∀ n, P7341575850234213743.a n = A022281 n

theorem P7341575850234213743.correct : P7341575850234213743.Spec := by
  intro n
  simp only [A022281]

end A022281

/-! ## A022281.P8509240952762605387

`A000217(12*n)-A000217(11*n)`
-/

namespace A022281.P8509240952762605387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (12 * n) - A000217 (11 * n)

end

end A022281.P8509240952762605387

namespace A022281

/-- `A000217(12*n)-A000217(11*n)` -/
def P8509240952762605387.Spec : Prop :=
  ∀ n, P8509240952762605387.a n = A022281 n

end A022281

/-! ## A022281.P3701204264471039716

`12*n²-C(n, 2)`
-/

namespace A022281.P3701204264471039716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022281.P3701204264471039716

namespace A022281

/-- `12*n²-C(n, 2)` -/
def P3701204264471039716.Spec : Prop :=
  ∀ n, P3701204264471039716.a n = A022281 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3701204264471039716.correct : P3701204264471039716.Spec := by
  sequence_tactic Tactics.keepers_merged [A022281] [A022281.P3701204264471039716.a, A022281.P7341575850234213743.a] []

end A022281

/-! ## A022281.P4125922505110527987

`∑[a(n-1)+23]` with `a(0)=0, a(1)=12`
-/

namespace A022281.P4125922505110527987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 12] fun n f1 =>
  f1 (n - 1) + 23

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022281.P4125922505110527987

namespace A022281

/-- `∑[a(n-1)+23]` -/
def P4125922505110527987.Spec : Prop :=
  ∀ n, (P4125922505110527987.a n : ℤ) = A022281 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4125922505110527987.correct : P4125922505110527987.Spec := by
  sequence_tactic Tactics.keepers_merged [A022281] [A022281.P4125922505110527987.f1, A022281.P4125922505110527987.a, A022281.P7341575850234213743.a] []

end A022281

/-! ## A022281.P4257714852587785937

`A022280(n)+n`
-/

namespace A022281.P4257714852587785937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n + (n : ℤ)

end

end A022281.P4257714852587785937

namespace A022281

/-- `A022280(n)+n` -/
def P4257714852587785937.Spec : Prop :=
  ∀ n, P4257714852587785937.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4257714852587785937.correct : P4257714852587785937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P4257714852587785937.a, A022281.P7341575850234213743.a] [A022280, A022280.P3236419375464080213.a]

end A022281

/-! ## A022281.P10241414341274563995

`A022279(n)+n²`
-/

namespace A022281.P10241414341274563995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022279 n + (n ^ 2 : ℤ)

end

end A022281.P10241414341274563995

namespace A022281

/-- `A022279(n)+n²` -/
def P10241414341274563995.Spec : Prop :=
  ∀ n, P10241414341274563995.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10241414341274563995.correct : P10241414341274563995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P10241414341274563995.a, A022281.P7341575850234213743.a] [A022279, A022279.P6909010909644651453.a]

end A022281

/-! ## A022281.P15981684296691209293

`A022283(n)-n²`
-/

namespace A022281.P15981684296691209293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022283 n - (n ^ 2 : ℤ)

end

end A022281.P15981684296691209293

namespace A022281

/-- `A022283(n)-n²` -/
def P15981684296691209293.Spec : Prop :=
  ∀ n, P15981684296691209293.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15981684296691209293.correct : P15981684296691209293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P15981684296691209293.a, A022281.P7341575850234213743.a] [A022283, A022283.P13514460400141905996.a]

end A022281

/-! ## A022281.P11689675795764960775

`A033584(n)+∑[n]`
-/

namespace A022281.P11689675795764960775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033584 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022281.P11689675795764960775

namespace A022281

/-- `A033584(n)+∑[n]` -/
def P11689675795764960775.Spec : Prop :=
  ∀ n, P11689675795764960775.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11689675795764960775.correct : P11689675795764960775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P11689675795764960775.f1, A022281.P11689675795764960775.a, A022281.P7341575850234213743.a] [A033584, A033584.P5749212620470657919.a]

end A022281

/-! ## A022281.P6911294272687819716

`A396289(n)-∑[n]`
-/

namespace A022281.P6911294272687819716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396289 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022281.P6911294272687819716

namespace A022281

/-- `A396289(n)-∑[n]` -/
def P6911294272687819716.Spec : Prop :=
  ∀ n, P6911294272687819716.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6911294272687819716.correct : P6911294272687819716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P6911294272687819716.f1, A022281.P6911294272687819716.a, A022281.P7341575850234213743.a] [A396289, A396289.P3873563288867245151.a]

end A022281

/-! ## A022281.P16089519271915088475

`n/2*A215148(n)`
-/

namespace A022281.P16089519271915088475
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A215148 n : ℚ)

end

end A022281.P16089519271915088475

namespace A022281

/-- `n/2*A215148(n)` -/
def P16089519271915088475.Spec : Prop :=
  ∀ n, P16089519271915088475.a n = (A022281 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P16089519271915088475.correct : P16089519271915088475.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022281, Nat.add_sub_cancel, A022281.P16089519271915088475.a, A022281.P7341575850234213743.a, A215148, A215148.P1570187051508562333.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022281, Nat.add_sub_cancel, A022281.P16089519271915088475.a, A022281.P7341575850234213743.a, A215148, A215148.P1570187051508562333.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022281

/-! ## A022281.P5231506887548659335

`A194454(n)-∑[n+1]`
-/

namespace A022281.P5231506887548659335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194454 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022281.P5231506887548659335

namespace A022281

/-- `A194454(n)-∑[n+1]` -/
def P5231506887548659335.Spec : Prop :=
  ∀ n, P5231506887548659335.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5231506887548659335.correct : P5231506887548659335.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P5231506887548659335.f1, A022281.P5231506887548659335.a, A022281.P7341575850234213743.a] [A194454, A194454.P11085170661089486753.a]

end A022281

/-! ## A022281.P18745986438222727

`A022278(n)+n²+n`
-/

namespace A022281.P18745986438222727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n + (n ^ 2 + n : ℤ)

end

end A022281.P18745986438222727

namespace A022281

/-- `A022278(n)+n²+n` -/
def P18745986438222727.Spec : Prop :=
  ∀ n, P18745986438222727.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18745986438222727.correct : P18745986438222727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P18745986438222727.a, A022281.P7341575850234213743.a] [A022278, A022278.P8990971648851060191.a]

end A022281

/-! ## A022281.P8794154787020592013

`12*n²+1-A152947(n+1)`
-/

namespace A022281.P8794154787020592013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n ^ 2 + 1 : ℤ) - A152947 (n + 1)

end

end A022281.P8794154787020592013

namespace A022281

/-- `12*n²+1-A152947(n+1)` -/
def P8794154787020592013.Spec : Prop :=
  ∀ n, P8794154787020592013.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8794154787020592013.correct : P8794154787020592013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P8794154787020592013.a, A022281.P7341575850234213743.a] [A152947, A152947.P16367813442806996368.a]

end A022281

/-! ## A022281.P16276785878233856128

`abs((2*n)²-∑[3*n]-A195024(n))`
-/

namespace A022281.P16276785878233856128
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((2 * n) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A195024 n|

end

end A022281.P16276785878233856128

namespace A022281

/-- `abs((2*n)²-∑[3*n]-A195024(n))` -/
def P16276785878233856128.Spec : Prop :=
  ∀ n, P16276785878233856128.a n = A022281 n

end A022281

/-! ## A022281.P16407482310981221526

`A016766(n)+A005475(n)`
-/

namespace A022281.P16407482310981221526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + A005475 n

end

end A022281.P16407482310981221526

namespace A022281

/-- `A016766(n)+A005475(n)` -/
def P16407482310981221526.Spec : Prop :=
  ∀ n, P16407482310981221526.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16407482310981221526.correct : P16407482310981221526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P16407482310981221526.a, A022281.P7341575850234213743.a] [A005475, A005475.P15184904620928258333.a, A016766, A016766.P3834823630241441293.a]

end A022281

/-! ## A022281.P14985461960429056679

`A022277(n)+A001105(n)`
-/

namespace A022281.P14985461960429056679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022277 n + A001105 n

end

end A022281.P14985461960429056679

namespace A022281

/-- `A022277(n)+A001105(n)` -/
def P14985461960429056679.Spec : Prop :=
  ∀ n, P14985461960429056679.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14985461960429056679.correct : P14985461960429056679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P14985461960429056679.a, A022281.P7341575850234213743.a] [A001105, A001105.P6098599260439307493.a, A022277, A022277.P4963988917551077895.a]

end A022281

/-! ## A022281.P14238714048040186751

`A022272(n)+A007742(n)`
-/

namespace A022281.P14238714048040186751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022272 n + A007742 n

end

end A022281.P14238714048040186751

namespace A022281

/-- `A022272(n)+A007742(n)` -/
def P14238714048040186751.Spec : Prop :=
  ∀ n, P14238714048040186751.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14238714048040186751.correct : P14238714048040186751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P14238714048040186751.a, A022281.P7341575850234213743.a] [A007742, A007742.P14173437786459717136.a, A022272, A022272.P12488576985694989628.a]

end A022281

/-! ## A022281.P9367346545187009204

`A022276(n)+A014105(n)`
-/

namespace A022281.P9367346545187009204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n + A014105 n

end

end A022281.P9367346545187009204

namespace A022281

/-- `A022276(n)+A014105(n)` -/
def P9367346545187009204.Spec : Prop :=
  ∀ n, P9367346545187009204.a n = A022281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9367346545187009204.correct : P9367346545187009204.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022281] [A022281.P9367346545187009204.a, A022281.P7341575850234213743.a] [A014105, A014105.P182524374866796289.a, A022276, A022276.P2397352583262610903.a]

end A022281

/-!
# A022282: a(n) = n*(25*n - 1)/2.

The programs for A022282, the canonical program `A022282.P2071212844594503722` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022282 has offset 0).

The definition of A022282 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(25*n-1)/2` (program `A022282.P3057263557412375344`, by `A022282.P3057263557412375344.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022282.P3057263557412375344

`n*(25*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022282.P3057263557412375344
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((25 * n : ℤ) - 1) : ℚ) / 2

end

end A022282.P3057263557412375344

namespace A022282

/-- `n*(25*n-1)/2` -/
def P3057263557412375344.Spec : Prop :=
  ∀ n, P3057263557412375344.a n = (A022282 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P3057263557412375344.correct : P3057263557412375344.Spec := by
  intro n
  induction n with
  | zero => simp [A022282, A022282.P3057263557412375344.a, A022282.P2071212844594503722.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022282, Nat.add_sub_cancel, A022282.P3057263557412375344.a, A022282.P2071212844594503722.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022282

/-! ## A022282.P14002950351007374054

`ogf((12x+13x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022282.P14002950351007374054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, 13] [1, -3, 3, -1] n

end

end A022282.P14002950351007374054

namespace A022282

/-- `ogf((12x+13x^2)/(1-3x+3x^2-x^3))` -/
def P14002950351007374054.Spec : Prop :=
  ∀ n, P14002950351007374054.a n = A022282 n

/-- Found by the tactic `generating_function`. -/
theorem P14002950351007374054.correct : P14002950351007374054.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022282, Nat.add_sub_cancel, A022282.P14002950351007374054.a, A022282.P2071212844594503722.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022282

/-! ## A022282.P2071212844594503722

`25*n+a(n-1)-13` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022282

/-- `25*n+a(n-1)-13` -/
def P2071212844594503722.Spec : Prop :=
  ∀ n, P2071212844594503722.a n = A022282 n

theorem P2071212844594503722.correct : P2071212844594503722.Spec := by
  intro n
  simp only [A022282]

end A022282

/-! ## A022282.P4496034795211212228

`C(n, 2)+12*n²`
-/

namespace A022282.P4496034795211212228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 12 * n ^ 2

end

end A022282.P4496034795211212228

namespace A022282

/-- `C(n, 2)+12*n²` -/
def P4496034795211212228.Spec : Prop :=
  ∀ n, (P4496034795211212228.a n : ℤ) = A022282 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4496034795211212228.correct : P4496034795211212228.Spec := by
  sequence_tactic Tactics.keepers_merged [A022282] [A022282.P4496034795211212228.a, A022282.P2071212844594503722.a] []

end A022282

/-! ## A022282.P10117516285228875941

`∑[25+a(n-1)]` with `a(0)=0, a(1)=12`
-/

namespace A022282.P10117516285228875941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 12] fun n f1 =>
  25 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022282.P10117516285228875941

namespace A022282

/-- `∑[25+a(n-1)]` -/
def P10117516285228875941.Spec : Prop :=
  ∀ n, (P10117516285228875941.a n : ℤ) = A022282 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10117516285228875941.correct : P10117516285228875941.Spec := by
  sequence_tactic Tactics.keepers_merged [A022282] [A022282.P10117516285228875941.f1, A022282.P10117516285228875941.a, A022282.P2071212844594503722.a] []

end A022282

/-! ## A022282.P7408047975621931594

`A022283(n)-n`
-/

namespace A022282.P7408047975621931594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022283 n - (n : ℤ)

end

end A022282.P7408047975621931594

namespace A022282

/-- `A022283(n)-n` -/
def P7408047975621931594.Spec : Prop :=
  ∀ n, P7408047975621931594.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7408047975621931594.correct : P7408047975621931594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P7408047975621931594.a, A022282.P2071212844594503722.a] [A022283, A022283.P13514460400141905996.a]

end A022282

/-! ## A022282.P12275903983665248025

`A022280(n)+n²`
-/

namespace A022282.P12275903983665248025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n + (n ^ 2 : ℤ)

end

end A022282.P12275903983665248025

namespace A022282

/-- `A022280(n)+n²` -/
def P12275903983665248025.Spec : Prop :=
  ∀ n, P12275903983665248025.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12275903983665248025.correct : P12275903983665248025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P12275903983665248025.a, A022282.P2071212844594503722.a] [A022280, A022280.P3236419375464080213.a]

end A022282

/-! ## A022282.P6626836705803305101

`A022284(n)-n²`
-/

namespace A022282.P6626836705803305101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022284 n - (n ^ 2 : ℤ)

end

end A022282.P6626836705803305101

namespace A022282

/-- `A022284(n)-n²` -/
def P6626836705803305101.Spec : Prop :=
  ∀ n, P6626836705803305101.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6626836705803305101.correct : P6626836705803305101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P6626836705803305101.a, A022282.P2071212844594503722.a] [A022284, A022284.P5848921645264670450.a]

end A022282

/-! ## A022282.P14971600009514602271

`A396288(n)+∑[n]`
-/

namespace A022282.P14971600009514602271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396288 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022282.P14971600009514602271

namespace A022282

/-- `A396288(n)+∑[n]` -/
def P14971600009514602271.Spec : Prop :=
  ∀ n, P14971600009514602271.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14971600009514602271.correct : P14971600009514602271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P14971600009514602271.f1, A022282.P14971600009514602271.a, A022282.P2071212844594503722.a] [A396288, A396288.P9785100004130404729.a]

end A022282

/-! ## A022282.P17177935084069445688

`A152742(n)-∑[n]`
-/

namespace A022282.P17177935084069445688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152742 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022282.P17177935084069445688

namespace A022282

/-- `A152742(n)-∑[n]` -/
def P17177935084069445688.Spec : Prop :=
  ∀ n, P17177935084069445688.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17177935084069445688.correct : P17177935084069445688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P17177935084069445688.f1, A022282.P17177935084069445688.a, A022282.P2071212844594503722.a] [A152742, A152742.P4687310680346739208.a]

end A022282

/-! ## A022282.P12623167603466219143

`A144312(n)-3*n`
-/

namespace A022282.P12623167603466219143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144312 n - (3 * n : ℤ)

end

end A022282.P12623167603466219143

namespace A022282

/-- `A144312(n)-3*n` -/
def P12623167603466219143.Spec : Prop :=
  ∀ n, P12623167603466219143.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12623167603466219143.correct : P12623167603466219143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P12623167603466219143.a, A022282.P2071212844594503722.a] [A144312, A144312.P14308186421867435590.a]

end A022282

/-! ## A022282.P4404238318839405549

`A185918(n)+∑[n+1]`
-/

namespace A022282.P4404238318839405549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185918 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022282.P4404238318839405549

namespace A022282

/-- `A185918(n)+∑[n+1]` -/
def P4404238318839405549.Spec : Prop :=
  ∀ n, P4404238318839405549.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4404238318839405549.correct : P4404238318839405549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P4404238318839405549.f1, A022282.P4404238318839405549.a, A022282.P2071212844594503722.a] [A185918, A185918.P12744030162887049850.a]

end A022282

/-! ## A022282.P6622394729301697059

`A022285(n)-(n²+n)`
-/

namespace A022282.P6622394729301697059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022285 n - (n ^ 2 + n : ℤ)

end

end A022282.P6622394729301697059

namespace A022282

/-- `A022285(n)-(n²+n)` -/
def P6622394729301697059.Spec : Prop :=
  ∀ n, P6622394729301697059.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6622394729301697059.correct : P6622394729301697059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P6622394729301697059.a, A022282.P2071212844594503722.a] [A022285, A022285.P14339001223144028744.a]

end A022282

/-! ## A022282.P6249898774242581416

`A022279(n)+A000384(n)`
-/

namespace A022282.P6249898774242581416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022279 n + A000384 n

end

end A022282.P6249898774242581416

namespace A022282

/-- `A022279(n)+A000384(n)` -/
def P6249898774242581416.Spec : Prop :=
  ∀ n, P6249898774242581416.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6249898774242581416.correct : P6249898774242581416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P6249898774242581416.a, A022282.P2071212844594503722.a] [A000384, A000384.P5392390561999168282.a, A022279, A022279.P6909010909644651453.a]

end A022282

/-! ## A022282.P11366920027782002499

`A022278(n)+A001105(n)`
-/

namespace A022282.P11366920027782002499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n + A001105 n

end

end A022282.P11366920027782002499

namespace A022282

/-- `A022278(n)+A001105(n)` -/
def P11366920027782002499.Spec : Prop :=
  ∀ n, P11366920027782002499.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11366920027782002499.correct : P11366920027782002499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P11366920027782002499.a, A022282.P2071212844594503722.a] [A001105, A001105.P6098599260439307493.a, A022278, A022278.P8990971648851060191.a]

end A022282

/-! ## A022282.P6380673493995184769

`A033584(n)+A000326(n)`
-/

namespace A022282.P6380673493995184769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033584 n + A000326 n

end

end A022282.P6380673493995184769

namespace A022282

/-- `A033584(n)+A000326(n)` -/
def P6380673493995184769.Spec : Prop :=
  ∀ n, P6380673493995184769.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6380673493995184769.correct : P6380673493995184769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P6380673493995184769.a, A022282.P2071212844594503722.a] [A000326, A000326.P15785277619453972366.a, A033584, A033584.P5749212620470657919.a]

end A022282

/-! ## A022282.P7534092437311848427

`A022274(n)+A016742(n)`
-/

namespace A022282.P7534092437311848427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022274 n + A016742 n

end

end A022282.P7534092437311848427

namespace A022282

/-- `A022274(n)+A016742(n)` -/
def P7534092437311848427.Spec : Prop :=
  ∀ n, P7534092437311848427.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7534092437311848427.correct : P7534092437311848427.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P7534092437311848427.a, A022282.P2071212844594503722.a] [A016742, A016742.P17821809754172938154.a, A022274, A022274.P1294137991941262979.a]

end A022282

/-! ## A022282.P17178516218219191227

`A022264(n)+A016766(n)`
-/

namespace A022282.P17178516218219191227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022264 n + A016766 n

end

end A022282.P17178516218219191227

namespace A022282

/-- `A022264(n)+A016766(n)` -/
def P17178516218219191227.Spec : Prop :=
  ∀ n, P17178516218219191227.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17178516218219191227.correct : P17178516218219191227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P17178516218219191227.a, A022282.P2071212844594503722.a] [A016766, A016766.P3834823630241441293.a, A022264, A022264.P2699644023608496467.a]

end A022282

/-! ## A022282.P12933711855719623734

`A033583(n)+A005476(n)`
-/

namespace A022282.P12933711855719623734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n + A005476 n

end

end A022282.P12933711855719623734

namespace A022282

/-- `A033583(n)+A005476(n)` -/
def P12933711855719623734.Spec : Prop :=
  ∀ n, P12933711855719623734.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12933711855719623734.correct : P12933711855719623734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P12933711855719623734.a, A022282.P2071212844594503722.a] [A005476, A005476.P15608745038286327048.a, A033583, A033583.P12285480609414282410.a]

end A022282

/-! ## A022282.P16783844030885489669

`A033429(n)+A022272(n)`
-/

namespace A022282.P16783844030885489669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033429 n + A022272 n

end

end A022282.P16783844030885489669

namespace A022282

/-- `A033429(n)+A022272(n)` -/
def P16783844030885489669.Spec : Prop :=
  ∀ n, P16783844030885489669.a n = A022282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16783844030885489669.correct : P16783844030885489669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022282] [A022282.P16783844030885489669.a, A022282.P2071212844594503722.a] [A022272, A022272.P12488576985694989628.a, A033429, A033429.P6959806467874002675.a]

end A022282

/-!
# A022283: a(n) = n*(25*n + 1)/2.

The programs for A022283, the canonical program `A022283.P13514460400141905996` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022283 has offset 0).

The definition of A022283 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(25*n+1)/2` (program `A022283.P11422991688035960726`, by `A022283.P11422991688035960726.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022283.P13407672752622067773

`n/2*(25*n+1)`
-/

namespace A022283.P13407672752622067773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (25 * n + 1 : ℚ)

end

end A022283.P13407672752622067773

namespace A022283

/-- `n/2*(25*n+1)` -/
def P13407672752622067773.Spec : Prop :=
  ∀ n, P13407672752622067773.a n = (A022283 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P13407672752622067773.correct : P13407672752622067773.Spec := by
  intro n
  induction n with
  | zero => simp [A022283, A022283.P13407672752622067773.a, A022283.P13514460400141905996.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022283, Nat.add_sub_cancel, A022283.P13407672752622067773.a, A022283.P13514460400141905996.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022283

/-! ## A022283.P11422991688035960726

`n*(25*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022283.P11422991688035960726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (25 * n + 1) : ℚ) / 2

end

end A022283.P11422991688035960726

namespace A022283

/-- `n*(25*n+1)/2` -/
def P11422991688035960726.Spec : Prop :=
  ∀ n, P11422991688035960726.a n = (A022283 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P11422991688035960726.correct : P11422991688035960726.Spec := by
  intro n
  induction n with
  | zero => simp [A022283, A022283.P11422991688035960726.a, A022283.P13514460400141905996.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022283, Nat.add_sub_cancel, A022283.P11422991688035960726.a, A022283.P13514460400141905996.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022283

/-! ## A022283.P17729063671882907042

`ogf((13x+12x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022283.P17729063671882907042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 13, 12] [1, -3, 3, -1] n

end

end A022283.P17729063671882907042

namespace A022283

/-- `ogf((13x+12x^2)/(1-3x+3x^2-x^3))` -/
def P17729063671882907042.Spec : Prop :=
  ∀ n, P17729063671882907042.a n = A022283 n

/-- Found by the tactic `generating_function`. -/
theorem P17729063671882907042.correct : P17729063671882907042.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022283, Nat.add_sub_cancel, A022283.P17729063671882907042.a, A022283.P13514460400141905996.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022283

/-! ## A022283.P13514460400141905996

`a(n-1)+25*n-12` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022283

/-- `a(n-1)+25*n-12` -/
def P13514460400141905996.Spec : Prop :=
  ∀ n, P13514460400141905996.a n = A022283 n

theorem P13514460400141905996.correct : P13514460400141905996.Spec := by
  intro n
  simp only [A022283]

end A022283

/-! ## A022283.P9000263920372375130

`A000217(13*n)-A000217(12*n)`
-/

namespace A022283.P9000263920372375130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (13 * n) - A000217 (12 * n)

end

end A022283.P9000263920372375130

namespace A022283

/-- `A000217(13*n)-A000217(12*n)` -/
def P9000263920372375130.Spec : Prop :=
  ∀ n, P9000263920372375130.a n = A022283 n

end A022283

/-! ## A022283.P1261397987629681093

`∑[a(n-1)+25]` with `a(0)=0, a(1)=13`
-/

namespace A022283.P1261397987629681093
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 13] fun n f1 =>
  f1 (n - 1) + 25

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022283.P1261397987629681093

namespace A022283

/-- `∑[a(n-1)+25]` -/
def P1261397987629681093.Spec : Prop :=
  ∀ n, (P1261397987629681093.a n : ℤ) = A022283 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1261397987629681093.correct : P1261397987629681093.Spec := by
  sequence_tactic Tactics.keepers_merged [A022283] [A022283.P1261397987629681093.f1, A022283.P1261397987629681093.a, A022283.P13514460400141905996.a] []

end A022283

/-! ## A022283.P15867547537937153673

`C(n+1, 2)+3*(2*n)²`
-/

namespace A022283.P15867547537937153673
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) 2 + 3 * (2 * n) ^ 2

end

end A022283.P15867547537937153673

namespace A022283

/-- `C(n+1, 2)+3*(2*n)²` -/
def P15867547537937153673.Spec : Prop :=
  ∀ n, (P15867547537937153673.a n : ℤ) = A022283 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15867547537937153673.correct : P15867547537937153673.Spec := by
  sequence_tactic Tactics.keepers_merged [A022283] [A022283.P15867547537937153673.a, A022283.P13514460400141905996.a] []

end A022283

/-! ## A022283.P6446370577494146587

`abs(2*n-C(5*n+1, 2))`
-/

namespace A022283.P6446370577494146587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - (Nat.choose (5 * n + 1) 2 : ℤ)|

end

end A022283.P6446370577494146587

namespace A022283

/-- `abs(2*n-C(5*n+1, 2))` -/
def P6446370577494146587.Spec : Prop :=
  ∀ n, P6446370577494146587.a n = A022283 n

end A022283

/-! ## A022283.P1904984254892574102

`(29*n²-n)/2-C(2*n, 2)`
-/

namespace A022283.P1904984254892574102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((29 * n ^ 2 : ℤ) - (n : ℤ) : ℚ) / 2 - (Nat.choose (2 * n) 2 : ℚ)

end

end A022283.P1904984254892574102

namespace A022283

/-- `(29*n²-n)/2-C(2*n, 2)` -/
def P1904984254892574102.Spec : Prop :=
  ∀ n, P1904984254892574102.a n = (A022283 n : ℚ)

end A022283

/-! ## A022283.P3239534787838387125

`A022282(n)+n`
-/

namespace A022283.P3239534787838387125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022282 n + (n : ℤ)

end

end A022283.P3239534787838387125

namespace A022283

/-- `A022282(n)+n` -/
def P3239534787838387125.Spec : Prop :=
  ∀ n, P3239534787838387125.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3239534787838387125.correct : P3239534787838387125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P3239534787838387125.a, A022283.P13514460400141905996.a] [A022282, A022282.P2071212844594503722.a]

end A022283

/-! ## A022283.P13529817728600122438

`A022281(n)+n²`
-/

namespace A022283.P13529817728600122438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022281 n + (n ^ 2 : ℤ)

end

end A022283.P13529817728600122438

namespace A022283

/-- `A022281(n)+n²` -/
def P13529817728600122438.Spec : Prop :=
  ∀ n, P13529817728600122438.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13529817728600122438.correct : P13529817728600122438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P13529817728600122438.a, A022283.P13514460400141905996.a] [A022281, A022281.P7341575850234213743.a]

end A022283

/-! ## A022283.P15897727264192040736

`A022285(n)-n²`
-/

namespace A022283.P15897727264192040736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022285 n - (n ^ 2 : ℤ)

end

end A022283.P15897727264192040736

namespace A022283

/-- `A022285(n)-n²` -/
def P15897727264192040736.Spec : Prop :=
  ∀ n, P15897727264192040736.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15897727264192040736.correct : P15897727264192040736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P15897727264192040736.a, A022283.P13514460400141905996.a] [A022285, A022285.P14339001223144028744.a]

end A022283

/-! ## A022283.P16600096117996593070

`A135453(n)+∑[n]`
-/

namespace A022283.P16600096117996593070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135453 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022283.P16600096117996593070

namespace A022283

/-- `A135453(n)+∑[n]` -/
def P16600096117996593070.Spec : Prop :=
  ∀ n, P16600096117996593070.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16600096117996593070.correct : P16600096117996593070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P16600096117996593070.f1, A022283.P16600096117996593070.a, A022283.P13514460400141905996.a] [A135453, A135453.P11012822800042862878.a]

end A022283

/-! ## A022283.P14213228211828707702

`A144312(n)-2*n`
-/

namespace A022283.P14213228211828707702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144312 n - (2 * n : ℤ)

end

end A022283.P14213228211828707702

namespace A022283

/-- `A144312(n)-2*n` -/
def P14213228211828707702.Spec : Prop :=
  ∀ n, P14213228211828707702.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14213228211828707702.correct : P14213228211828707702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P14213228211828707702.a, A022283.P13514460400141905996.a] [A144312, A144312.P14308186421867435590.a]

end A022283

/-! ## A022283.P16417170227533090389

`A022280(n)+n²+n`
-/

namespace A022283.P16417170227533090389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n + (n ^ 2 + n : ℤ)

end

end A022283.P16417170227533090389

namespace A022283

/-- `A022280(n)+n²+n` -/
def P16417170227533090389.Spec : Prop :=
  ∀ n, P16417170227533090389.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16417170227533090389.correct : P16417170227533090389.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P16417170227533090389.a, A022283.P13514460400141905996.a] [A022280, A022280.P3236419375464080213.a]

end A022283

/-! ## A022283.P16458839703089330528

`A022279(n)+A001105(n)`
-/

namespace A022283.P16458839703089330528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022279 n + A001105 n

end

end A022283.P16458839703089330528

namespace A022283

/-- `A022279(n)+A001105(n)` -/
def P16458839703089330528.Spec : Prop :=
  ∀ n, P16458839703089330528.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16458839703089330528.correct : P16458839703089330528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P16458839703089330528.a, A022283.P13514460400141905996.a] [A001105, A001105.P6098599260439307493.a, A022279, A022279.P6909010909644651453.a]

end A022283

/-! ## A022283.P8014061570310980586

`A022274(n)+A007742(n)`
-/

namespace A022283.P8014061570310980586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022274 n + A007742 n

end

end A022283.P8014061570310980586

namespace A022283

/-- `A022274(n)+A007742(n)` -/
def P8014061570310980586.Spec : Prop :=
  ∀ n, P8014061570310980586.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8014061570310980586.correct : P8014061570310980586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P8014061570310980586.a, A022283.P13514460400141905996.a] [A007742, A007742.P14173437786459717136.a, A022274, A022274.P1294137991941262979.a]

end A022283

/-! ## A022283.P17684400666963250381

`A022278(n)+A014105(n)`
-/

namespace A022283.P17684400666963250381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n + A014105 n

end

end A022283.P17684400666963250381

namespace A022283

/-- `A022278(n)+A014105(n)` -/
def P17684400666963250381.Spec : Prop :=
  ∀ n, P17684400666963250381.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17684400666963250381.correct : P17684400666963250381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P17684400666963250381.a, A022283.P13514460400141905996.a] [A014105, A014105.P182524374866796289.a, A022278, A022278.P8990971648851060191.a]

end A022283

/-! ## A022283.P17396933799989016676

`A022275(n)+A016742(n)`
-/

namespace A022283.P17396933799989016676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022275 n + A016742 n

end

end A022283.P17396933799989016676

namespace A022283

/-- `A022275(n)+A016742(n)` -/
def P17396933799989016676.Spec : Prop :=
  ∀ n, P17396933799989016676.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17396933799989016676.correct : P17396933799989016676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P17396933799989016676.a, A022283.P13514460400141905996.a] [A016742, A016742.P17821809754172938154.a, A022275, A022275.P3271719630850696146.a]

end A022283

/-! ## A022283.P13407399228453612521

`A022265(n)+A016766(n)`
-/

namespace A022283.P13407399228453612521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022265 n + A016766 n

end

end A022283.P13407399228453612521

namespace A022283

/-- `A022265(n)+A016766(n)` -/
def P13407399228453612521.Spec : Prop :=
  ∀ n, P13407399228453612521.a n = A022283 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13407399228453612521.correct : P13407399228453612521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022283] [A022283.P13407399228453612521.a, A022283.P13514460400141905996.a] [A016766, A016766.P3834823630241441293.a, A022265, A022265.P16574911985288338222.a]

end A022283

/-!
# A022284: a(n) = n*(27*n - 1)/2.

The programs for A022284, the canonical program `A022284.P5848921645264670450` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022284 has offset 0).

The definition of A022284 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(27*n-1)/2` (program `A022284.P200623792041465354`, by `A022284.P200623792041465354.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022284.P200623792041465354

`n*(27*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022284.P200623792041465354
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((27 * n : ℤ) - 1) : ℚ) / 2

end

end A022284.P200623792041465354

namespace A022284

/-- `n*(27*n-1)/2` -/
def P200623792041465354.Spec : Prop :=
  ∀ n, P200623792041465354.a n = (A022284 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P200623792041465354.correct : P200623792041465354.Spec := by
  intro n
  induction n with
  | zero => simp [A022284, A022284.P200623792041465354.a, A022284.P5848921645264670450.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022284, Nat.add_sub_cancel, A022284.P200623792041465354.a, A022284.P5848921645264670450.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022284

/-! ## A022284.P7926367178449725272

`ogf((13x+14x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022284.P7926367178449725272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 13, 14] [1, -3, 3, -1] n

end

end A022284.P7926367178449725272

namespace A022284

/-- `ogf((13x+14x^2)/(1-3x+3x^2-x^3))` -/
def P7926367178449725272.Spec : Prop :=
  ∀ n, P7926367178449725272.a n = A022284 n

/-- Found by the tactic `generating_function`. -/
theorem P7926367178449725272.correct : P7926367178449725272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022284, Nat.add_sub_cancel, A022284.P7926367178449725272.a, A022284.P5848921645264670450.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022284

/-! ## A022284.P5848921645264670450

`a(n-1)+27*n-14` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022284

/-- `a(n-1)+27*n-14` -/
def P5848921645264670450.Spec : Prop :=
  ∀ n, P5848921645264670450.a n = A022284 n

theorem P5848921645264670450.correct : P5848921645264670450.Spec := by
  intro n
  simp only [A022284]

end A022284

/-! ## A022284.P13361292508842993443

`C(n, 2)+13*n²`
-/

namespace A022284.P13361292508842993443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 13 * n ^ 2

end

end A022284.P13361292508842993443

namespace A022284

/-- `C(n, 2)+13*n²` -/
def P13361292508842993443.Spec : Prop :=
  ∀ n, (P13361292508842993443.a n : ℤ) = A022284 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13361292508842993443.correct : P13361292508842993443.Spec := by
  sequence_tactic Tactics.keepers_merged [A022284] [A022284.P13361292508842993443.a, A022284.P5848921645264670450.a] []

end A022284

/-! ## A022284.P4247295325349375570

`∑[a(n-1)+27]` with `a(0)=0, a(1)=13`
-/

namespace A022284.P4247295325349375570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 13] fun n f1 =>
  f1 (n - 1) + 27

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022284.P4247295325349375570

namespace A022284

/-- `∑[a(n-1)+27]` -/
def P4247295325349375570.Spec : Prop :=
  ∀ n, (P4247295325349375570.a n : ℤ) = A022284 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4247295325349375570.correct : P4247295325349375570.Spec := by
  sequence_tactic Tactics.keepers_merged [A022284] [A022284.P4247295325349375570.f1, A022284.P4247295325349375570.a, A022284.P5848921645264670450.a] []

end A022284

/-! ## A022284.P12846438603031634156

`C(9*n, 2)/3+n`
-/

namespace A022284.P12846438603031634156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (9 * n) 2 : ℚ) / 3 + (n : ℚ)

end

end A022284.P12846438603031634156

namespace A022284

/-- `C(9*n, 2)/3+n` -/
def P12846438603031634156.Spec : Prop :=
  ∀ n, P12846438603031634156.a n = (A022284 n : ℚ)

end A022284

/-! ## A022284.P8516551529628499218

`A268351(n)+n`
-/

namespace A022284.P8516551529628499218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268351 n + (n : ℤ)

end

end A022284.P8516551529628499218

namespace A022284

/-- `A268351(n)+n` -/
def P8516551529628499218.Spec : Prop :=
  ∀ n, P8516551529628499218.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8516551529628499218.correct : P8516551529628499218.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P8516551529628499218.a, A022284.P5848921645264670450.a] [A268351, A268351.P3116761459007713392.a]

end A022284

/-! ## A022284.P12400923444928482544

`A022285(n)-n`
-/

namespace A022284.P12400923444928482544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022285 n - (n : ℤ)

end

end A022284.P12400923444928482544

namespace A022284

/-- `A022285(n)-n` -/
def P12400923444928482544.Spec : Prop :=
  ∀ n, P12400923444928482544.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12400923444928482544.correct : P12400923444928482544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P12400923444928482544.a, A022284.P5848921645264670450.a] [A022285, A022285.P14339001223144028744.a]

end A022284

/-! ## A022284.P5842097197425889421

`A022282(n)+n²`
-/

namespace A022284.P5842097197425889421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022282 n + (n ^ 2 : ℤ)

end

end A022284.P5842097197425889421

namespace A022284

/-- `A022282(n)+n²` -/
def P5842097197425889421.Spec : Prop :=
  ∀ n, P5842097197425889421.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5842097197425889421.correct : P5842097197425889421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P5842097197425889421.a, A022284.P5848921645264670450.a] [A022282, A022282.P2071212844594503722.a]

end A022284

/-! ## A022284.P8793875494755071147

`A022286(n)-n²`
-/

namespace A022284.P8793875494755071147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022286 n - (n ^ 2 : ℤ)

end

end A022284.P8793875494755071147

namespace A022284

/-- `A022286(n)-n²` -/
def P8793875494755071147.Spec : Prop :=
  ∀ n, P8793875494755071147.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8793875494755071147.correct : P8793875494755071147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P8793875494755071147.a, A022284.P5848921645264670450.a] [A022286, A022286.P13810764852926588905.a]

end A022284

/-! ## A022284.P11908042700378044296

`A144555(n)-∑[n]`
-/

namespace A022284.P11908042700378044296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144555 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022284.P11908042700378044296

namespace A022284

/-- `A144555(n)-∑[n]` -/
def P11908042700378044296.Spec : Prop :=
  ∀ n, P11908042700378044296.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11908042700378044296.correct : P11908042700378044296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P11908042700378044296.f1, A022284.P11908042700378044296.a, A022284.P5848921645264670450.a] [A144555, A144555.P7867283677367482726.a]

end A022284

/-! ## A022284.P2256878474049354576

`3*A022266(n)+n`
-/

namespace A022284.P2256878474049354576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A022266 n + (n : ℤ)

end

end A022284.P2256878474049354576

namespace A022284

/-- `3*A022266(n)+n` -/
def P2256878474049354576.Spec : Prop :=
  ∀ n, P2256878474049354576.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2256878474049354576.correct : P2256878474049354576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P2256878474049354576.a, A022284.P5848921645264670450.a] [A022266, A022266.P7379945511447748601.a]

end A022284

/-! ## A022284.P2002042303719257907

`A152996(n)+4*n`
-/

namespace A022284.P2002042303719257907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152996 n + (4 * n : ℤ)

end

end A022284.P2002042303719257907

namespace A022284

/-- `A152996(n)+4*n` -/
def P2002042303719257907.Spec : Prop :=
  ∀ n, P2002042303719257907.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2002042303719257907.correct : P2002042303719257907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P2002042303719257907.a, A022284.P5848921645264670450.a] [A152996, A152996.P7906038724210804391.a]

end A022284

/-! ## A022284.P4380560566018514159

`A022287(n)-(n²+n)`
-/

namespace A022284.P4380560566018514159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022287 n - (n ^ 2 + n : ℤ)

end

end A022284.P4380560566018514159

namespace A022284

/-- `A022287(n)-(n²+n)` -/
def P4380560566018514159.Spec : Prop :=
  ∀ n, P4380560566018514159.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4380560566018514159.correct : P4380560566018514159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P4380560566018514159.a, A022284.P5848921645264670450.a] [A022287, A022287.P13536557937169718289.a]

end A022284

/-! ## A022284.P16866281966920817811

`7*n*A004277(n)-∑[n]`
-/

namespace A022284.P16866281966920817811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * n : ℤ) * A004277 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022284.P16866281966920817811

namespace A022284

/-- `7*n*A004277(n)-∑[n]` -/
def P16866281966920817811.Spec : Prop :=
  ∀ n, P16866281966920817811.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16866281966920817811.correct : P16866281966920817811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P16866281966920817811.f1, A022284.P16866281966920817811.a, A022284.P5848921645264670450.a] [A004277, A004277.P16884561295845951342.a]

end A022284

/-! ## A022284.P7678837796045942725

`A022281(n)+A000384(n)`
-/

namespace A022284.P7678837796045942725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022281 n + A000384 n

end

end A022284.P7678837796045942725

namespace A022284

/-- `A022281(n)+A000384(n)` -/
def P7678837796045942725.Spec : Prop :=
  ∀ n, P7678837796045942725.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7678837796045942725.correct : P7678837796045942725.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P7678837796045942725.a, A022284.P5848921645264670450.a] [A000384, A000384.P5392390561999168282.a, A022281, A022281.P7341575850234213743.a]

end A022284

/-! ## A022284.P8679836613233200575

`A022280(n)+A001105(n)`
-/

namespace A022284.P8679836613233200575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n + A001105 n

end

end A022284.P8679836613233200575

namespace A022284

/-- `A022280(n)+A001105(n)` -/
def P8679836613233200575.Spec : Prop :=
  ∀ n, P8679836613233200575.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8679836613233200575.correct : P8679836613233200575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P8679836613233200575.a, A022284.P5848921645264670450.a] [A001105, A001105.P6098599260439307493.a, A022280, A022280.P3236419375464080213.a]

end A022284

/-! ## A022284.P707645016278270182

`A022276(n)+A016742(n)`
-/

namespace A022284.P707645016278270182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n + A016742 n

end

end A022284.P707645016278270182

namespace A022284

/-- `A022276(n)+A016742(n)` -/
def P707645016278270182.Spec : Prop :=
  ∀ n, P707645016278270182.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P707645016278270182.correct : P707645016278270182.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P707645016278270182.a, A022284.P5848921645264670450.a] [A016742, A016742.P17821809754172938154.a, A022276, A022276.P2397352583262610903.a]

end A022284

/-! ## A022284.P16372484567574858713

`A022266(n)+A016766(n)`
-/

namespace A022284.P16372484567574858713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022266 n + A016766 n

end

end A022284.P16372484567574858713

namespace A022284

/-- `A022266(n)+A016766(n)` -/
def P16372484567574858713.Spec : Prop :=
  ∀ n, P16372484567574858713.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16372484567574858713.correct : P16372484567574858713.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P16372484567574858713.a, A022284.P5848921645264670450.a] [A016766, A016766.P3834823630241441293.a, A022266, A022266.P7379945511447748601.a]

end A022284

/-! ## A022284.P6630976079008270273

`A033584(n)+A005476(n)`
-/

namespace A022284.P6630976079008270273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033584 n + A005476 n

end

end A022284.P6630976079008270273

namespace A022284

/-- `A033584(n)+A005476(n)` -/
def P6630976079008270273.Spec : Prop :=
  ∀ n, P6630976079008270273.a n = A022284 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6630976079008270273.correct : P6630976079008270273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022284] [A022284.P6630976079008270273.a, A022284.P5848921645264670450.a] [A005476, A005476.P15608745038286327048.a, A033584, A033584.P5749212620470657919.a]

end A022284

/-!
# A022285: a(n) = n*(27*n + 1)/2.

The programs for A022285, the canonical program `A022285.P14339001223144028744` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022285 has offset 0).

The definition of A022285 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(27*n+1)/2` (program `A022285.P12328792017841170149`, by `A022285.P12328792017841170149.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022285.P12328792017841170149

`n*(27*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022285.P12328792017841170149
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (27 * n + 1) : ℚ) / 2

end

end A022285.P12328792017841170149

namespace A022285

/-- `n*(27*n+1)/2` -/
def P12328792017841170149.Spec : Prop :=
  ∀ n, P12328792017841170149.a n = (A022285 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P12328792017841170149.correct : P12328792017841170149.Spec := by
  intro n
  induction n with
  | zero => simp [A022285, A022285.P12328792017841170149.a, A022285.P14339001223144028744.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022285, Nat.add_sub_cancel, A022285.P12328792017841170149.a, A022285.P14339001223144028744.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022285

/-! ## A022285.P8523400112369724917

`ogf((14x+13x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022285.P8523400112369724917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 14, 13] [1, -3, 3, -1] n

end

end A022285.P8523400112369724917

namespace A022285

/-- `ogf((14x+13x^2)/(1-3x+3x^2-x^3))` -/
def P8523400112369724917.Spec : Prop :=
  ∀ n, P8523400112369724917.a n = A022285 n

/-- Found by the tactic `generating_function`. -/
theorem P8523400112369724917.correct : P8523400112369724917.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022285, Nat.add_sub_cancel, A022285.P8523400112369724917.a, A022285.P14339001223144028744.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022285

/-! ## A022285.P14339001223144028744

`a(n-1)+27*n-13` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022285

/-- `a(n-1)+27*n-13` -/
def P14339001223144028744.Spec : Prop :=
  ∀ n, P14339001223144028744.a n = A022285 n

theorem P14339001223144028744.correct : P14339001223144028744.Spec := by
  intro n
  simp only [A022285]

end A022285

/-! ## A022285.P3824198373850231869

`A000217(14*n)-A000217(13*n)`
-/

namespace A022285.P3824198373850231869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (14 * n) - A000217 (13 * n)

end

end A022285.P3824198373850231869

namespace A022285

/-- `A000217(14*n)-A000217(13*n)` -/
def P3824198373850231869.Spec : Prop :=
  ∀ n, P3824198373850231869.a n = A022285 n

end A022285

/-! ## A022285.P1812633710149661531

`14*n²-C(n, 2)`
-/

namespace A022285.P1812633710149661531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (14 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022285.P1812633710149661531

namespace A022285

/-- `14*n²-C(n, 2)` -/
def P1812633710149661531.Spec : Prop :=
  ∀ n, P1812633710149661531.a n = A022285 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1812633710149661531.correct : P1812633710149661531.Spec := by
  sequence_tactic Tactics.keepers_merged [A022285] [A022285.P1812633710149661531.a, A022285.P14339001223144028744.a] []

end A022285

/-! ## A022285.P7883214548190035156

`∑[a(n-1)+27]` with `a(0)=0, a(1)=14`
-/

namespace A022285.P7883214548190035156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 14] fun n f1 =>
  f1 (n - 1) + 27

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022285.P7883214548190035156

namespace A022285

/-- `∑[a(n-1)+27]` -/
def P7883214548190035156.Spec : Prop :=
  ∀ n, (P7883214548190035156.a n : ℤ) = A022285 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7883214548190035156.correct : P7883214548190035156.Spec := by
  sequence_tactic Tactics.keepers_merged [A022285] [A022285.P7883214548190035156.f1, A022285.P7883214548190035156.a, A022285.P14339001223144028744.a] []

end A022285

/-! ## A022285.P6785047615125815212

`A022284(n)+n`
-/

namespace A022285.P6785047615125815212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022284 n + (n : ℤ)

end

end A022285.P6785047615125815212

namespace A022285

/-- `A022284(n)+n` -/
def P6785047615125815212.Spec : Prop :=
  ∀ n, P6785047615125815212.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6785047615125815212.correct : P6785047615125815212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P6785047615125815212.a, A022285.P14339001223144028744.a] [A022284, A022284.P5848921645264670450.a]

end A022285

/-! ## A022285.P12817787618710034905

`A022283(n)+n²`
-/

namespace A022285.P12817787618710034905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022283 n + (n ^ 2 : ℤ)

end

end A022285.P12817787618710034905

namespace A022285

/-- `A022283(n)+n²` -/
def P12817787618710034905.Spec : Prop :=
  ∀ n, P12817787618710034905.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12817787618710034905.correct : P12817787618710034905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P12817787618710034905.a, A022285.P14339001223144028744.a] [A022283, A022283.P13514460400141905996.a]

end A022285

/-! ## A022285.P13884797526884688997

`A022287(n)-n²`
-/

namespace A022285.P13884797526884688997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022287 n - (n ^ 2 : ℤ)

end

end A022285.P13884797526884688997

namespace A022285

/-- `A022287(n)-n²` -/
def P13884797526884688997.Spec : Prop :=
  ∀ n, P13884797526884688997.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13884797526884688997.correct : P13884797526884688997.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P13884797526884688997.a, A022285.P14339001223144028744.a] [A022287, A022287.P13536557937169718289.a]

end A022285

/-! ## A022285.P1041562080754024073

`A152742(n)+∑[n]`
-/

namespace A022285.P1041562080754024073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152742 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022285.P1041562080754024073

namespace A022285

/-- `A152742(n)+∑[n]` -/
def P1041562080754024073.Spec : Prop :=
  ∀ n, P1041562080754024073.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1041562080754024073.correct : P1041562080754024073.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P1041562080754024073.f1, A022285.P1041562080754024073.a, A022285.P14339001223144028744.a] [A152742, A152742.P4687310680346739208.a]

end A022285

/-! ## A022285.P13682239461423003850

`A268351(n)+2*n`
-/

namespace A022285.P13682239461423003850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268351 n + (2 * n : ℤ)

end

end A022285.P13682239461423003850

namespace A022285

/-- `A268351(n)+2*n` -/
def P13682239461423003850.Spec : Prop :=
  ∀ n, P13682239461423003850.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13682239461423003850.correct : P13682239461423003850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P13682239461423003850.a, A022285.P14339001223144028744.a] [A268351, A268351.P3116761459007713392.a]

end A022285

/-! ## A022285.P15804248451633021346

`3*A022267(n)-n`
-/

namespace A022285.P15804248451633021346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A022267 n - (n : ℤ)

end

end A022285.P15804248451633021346

namespace A022285

/-- `3*A022267(n)-n` -/
def P15804248451633021346.Spec : Prop :=
  ∀ n, P15804248451633021346.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15804248451633021346.correct : P15804248451633021346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P15804248451633021346.a, A022285.P14339001223144028744.a] [A022267, A022267.P13664173545083149253.a]

end A022285

/-! ## A022285.P12957474023553284394

`A152996(n)+5*n`
-/

namespace A022285.P12957474023553284394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152996 n + (5 * n : ℤ)

end

end A022285.P12957474023553284394

namespace A022285

/-- `A152996(n)+5*n` -/
def P12957474023553284394.Spec : Prop :=
  ∀ n, P12957474023553284394.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12957474023553284394.correct : P12957474023553284394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P12957474023553284394.a, A022285.P14339001223144028744.a] [A152996, A152996.P7906038724210804391.a]

end A022285

/-! ## A022285.P16025165864974807778

`A277990(n)/4-n`
-/

namespace A022285.P16025165864974807778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277990 n : ℚ) / 4 - (n : ℚ)

end

end A022285.P16025165864974807778

namespace A022285

/-- `A277990(n)/4-n` -/
def P16025165864974807778.Spec : Prop :=
  ∀ n, P16025165864974807778.a n = (A022285 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P16025165864974807778.correct : P16025165864974807778.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022285, Nat.add_sub_cancel, A022285.P16025165864974807778.a, A022285.P14339001223144028744.a, A277990, A277990.P6687017974836704064.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022285, Nat.add_sub_cancel, A022285.P16025165864974807778.a, A022285.P14339001223144028744.a, A277990, A277990.P6687017974836704064.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022285

/-! ## A022285.P688516964937655046

`A022282(n)+n²+n`
-/

namespace A022285.P688516964937655046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022282 n + (n ^ 2 + n : ℤ)

end

end A022285.P688516964937655046

namespace A022285

/-- `A022282(n)+n²+n` -/
def P688516964937655046.Spec : Prop :=
  ∀ n, P688516964937655046.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P688516964937655046.correct : P688516964937655046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P688516964937655046.a, A022285.P14339001223144028744.a] [A022282, A022282.P2071212844594503722.a]

end A022285

/-! ## A022285.P6646985557971135065

`A304836(n+1)/2-n`
-/

namespace A022285.P6646985557971135065
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A304836 (n + 1) : ℚ) / 2 - (n : ℚ)

end

end A022285.P6646985557971135065

namespace A022285

/-- `A304836(n+1)/2-n` -/
def P6646985557971135065.Spec : Prop :=
  ∀ n, P6646985557971135065.a n = (A022285 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P6646985557971135065.correct : P6646985557971135065.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022285, Nat.add_sub_cancel, A022285.P6646985557971135065.a, A022285.P14339001223144028744.a, A304836, A304836.P466003782404073489.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022285, Nat.add_sub_cancel, A022285.P6646985557971135065.a, A022285.P14339001223144028744.a, A304836, A304836.P466003782404073489.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022285

/-! ## A022285.P2393984609011701070

`A022281(n)+A001105(n)`
-/

namespace A022285.P2393984609011701070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022281 n + A001105 n

end

end A022285.P2393984609011701070

namespace A022285

/-- `A022281(n)+A001105(n)` -/
def P2393984609011701070.Spec : Prop :=
  ∀ n, P2393984609011701070.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2393984609011701070.correct : P2393984609011701070.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P2393984609011701070.a, A022285.P14339001223144028744.a] [A001105, A001105.P6098599260439307493.a, A022281, A022281.P7341575850234213743.a]

end A022285

/-! ## A022285.P14953705497445780402

`A022276(n)+A007742(n)`
-/

namespace A022285.P14953705497445780402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022276 n + A007742 n

end

end A022285.P14953705497445780402

namespace A022285

/-- `A022276(n)+A007742(n)` -/
def P14953705497445780402.Spec : Prop :=
  ∀ n, P14953705497445780402.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14953705497445780402.correct : P14953705497445780402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P14953705497445780402.a, A022285.P14339001223144028744.a] [A007742, A007742.P14173437786459717136.a, A022276, A022276.P2397352583262610903.a]

end A022285

/-! ## A022285.P11581295284654501950

`A022280(n)+A014105(n)`
-/

namespace A022285.P11581295284654501950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n + A014105 n

end

end A022285.P11581295284654501950

namespace A022285

/-- `A022280(n)+A014105(n)` -/
def P11581295284654501950.Spec : Prop :=
  ∀ n, P11581295284654501950.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11581295284654501950.correct : P11581295284654501950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P11581295284654501950.a, A022285.P14339001223144028744.a] [A014105, A014105.P182524374866796289.a, A022280, A022280.P3236419375464080213.a]

end A022285

/-! ## A022285.P18445335086542472458

`A022277(n)+A016742(n)`
-/

namespace A022285.P18445335086542472458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022277 n + A016742 n

end

end A022285.P18445335086542472458

namespace A022285

/-- `A022277(n)+A016742(n)` -/
def P18445335086542472458.Spec : Prop :=
  ∀ n, P18445335086542472458.a n = A022285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18445335086542472458.correct : P18445335086542472458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022285] [A022285.P18445335086542472458.a, A022285.P14339001223144028744.a] [A016742, A016742.P17821809754172938154.a, A022277, A022277.P4963988917551077895.a]

end A022285

/-!
# A022286: a(n) = n*(29*n - 1)/2.

The programs for A022286, the canonical program `A022286.P13810764852926588905` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022286 has offset 0).

The definition of A022286 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(29*n-1)/2` (program `A022286.P1875822301550364981`, by `A022286.P1875822301550364981.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022286.P1875822301550364981

`n*(29*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022286.P1875822301550364981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((29 * n : ℤ) - 1) : ℚ) / 2

end

end A022286.P1875822301550364981

namespace A022286

/-- `n*(29*n-1)/2` -/
def P1875822301550364981.Spec : Prop :=
  ∀ n, P1875822301550364981.a n = (A022286 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P1875822301550364981.correct : P1875822301550364981.Spec := by
  intro n
  induction n with
  | zero => simp [A022286, A022286.P1875822301550364981.a, A022286.P13810764852926588905.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022286, Nat.add_sub_cancel, A022286.P1875822301550364981.a, A022286.P13810764852926588905.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022286

/-! ## A022286.P13942752275835981239

`ogf((14x+15x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022286.P13942752275835981239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 14, 15] [1, -3, 3, -1] n

end

end A022286.P13942752275835981239

namespace A022286

/-- `ogf((14x+15x^2)/(1-3x+3x^2-x^3))` -/
def P13942752275835981239.Spec : Prop :=
  ∀ n, P13942752275835981239.a n = A022286 n

/-- Found by the tactic `generating_function`. -/
theorem P13942752275835981239.correct : P13942752275835981239.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022286, Nat.add_sub_cancel, A022286.P13942752275835981239.a, A022286.P13810764852926588905.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022286

/-! ## A022286.P13810764852926588905

`29*n+a(n-1)-15` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022286

/-- `29*n+a(n-1)-15` -/
def P13810764852926588905.Spec : Prop :=
  ∀ n, P13810764852926588905.a n = A022286 n

theorem P13810764852926588905.correct : P13810764852926588905.Spec := by
  intro n
  simp only [A022286]

end A022286

/-! ## A022286.P8758217855217869427

`C(29*n, 2)/29`
-/

namespace A022286.P8758217855217869427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (29 * n) 2 : ℚ) / 29

end

end A022286.P8758217855217869427

namespace A022286

/-- `C(29*n, 2)/29` -/
def P8758217855217869427.Spec : Prop :=
  ∀ n, P8758217855217869427.a n = (A022286 n : ℚ)

end A022286

/-! ## A022286.P15754465198115967548

`C(n, 2)+14*n²`
-/

namespace A022286.P15754465198115967548
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 14 * n ^ 2

end

end A022286.P15754465198115967548

namespace A022286

/-- `C(n, 2)+14*n²` -/
def P15754465198115967548.Spec : Prop :=
  ∀ n, (P15754465198115967548.a n : ℤ) = A022286 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15754465198115967548.correct : P15754465198115967548.Spec := by
  sequence_tactic Tactics.keepers_merged [A022286] [A022286.P15754465198115967548.a, A022286.P13810764852926588905.a] []

end A022286

/-! ## A022286.P5004217567825734116

`∑[a(n-1)+29]` with `a(0)=0, a(1)=14`
-/

namespace A022286.P5004217567825734116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 14] fun n f1 =>
  f1 (n - 1) + 29

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022286.P5004217567825734116

namespace A022286

/-- `∑[a(n-1)+29]` -/
def P5004217567825734116.Spec : Prop :=
  ∀ n, (P5004217567825734116.a n : ℤ) = A022286 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5004217567825734116.correct : P5004217567825734116.Spec := by
  sequence_tactic Tactics.keepers_merged [A022286] [A022286.P5004217567825734116.f1, A022286.P5004217567825734116.a, A022286.P13810764852926588905.a] []

end A022286

/-! ## A022286.P15401729137578617298

`A022287(n)-n`
-/

namespace A022286.P15401729137578617298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022287 n - (n : ℤ)

end

end A022286.P15401729137578617298

namespace A022286

/-- `A022287(n)-n` -/
def P15401729137578617298.Spec : Prop :=
  ∀ n, P15401729137578617298.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15401729137578617298.correct : P15401729137578617298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P15401729137578617298.a, A022286.P13810764852926588905.a] [A022287, A022287.P13536557937169718289.a]

end A022286

/-! ## A022286.P13509700266900391090

`A022284(n)+n²`
-/

namespace A022286.P13509700266900391090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022284 n + (n ^ 2 : ℤ)

end

end A022286.P13509700266900391090

namespace A022286

/-- `A022284(n)+n²` -/
def P13509700266900391090.Spec : Prop :=
  ∀ n, P13509700266900391090.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13509700266900391090.correct : P13509700266900391090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P13509700266900391090.a, A022286.P13810764852926588905.a] [A022284, A022284.P5848921645264670450.a]

end A022286

/-! ## A022286.P16992785977535510109

`A022288(n)-n²`
-/

namespace A022286.P16992785977535510109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022288 n - (n ^ 2 : ℤ)

end

end A022286.P16992785977535510109

namespace A022286

/-- `A022288(n)-n²` -/
def P16992785977535510109.Spec : Prop :=
  ∀ n, P16992785977535510109.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16992785977535510109.correct : P16992785977535510109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P16992785977535510109.a, A022286.P13810764852926588905.a] [A022288, A022288.P13295920499512593523.a]

end A022286

/-! ## A022286.P13059683623843396953

`A195024(n)+∑[n]`
-/

namespace A022286.P13059683623843396953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195024 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022286.P13059683623843396953

namespace A022286

/-- `A195024(n)+∑[n]` -/
def P13059683623843396953.Spec : Prop :=
  ∀ n, P13059683623843396953.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13059683623843396953.correct : P13059683623843396953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P13059683623843396953.f1, A022286.P13059683623843396953.a, A022286.P13810764852926588905.a] [A195024, A195024.P14352591559818533670.a]

end A022286

/-! ## A022286.P16061503524627199132

`A064761(n)-∑[n]`
-/

namespace A022286.P16061503524627199132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064761 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022286.P16061503524627199132

namespace A022286

/-- `A064761(n)-∑[n]` -/
def P16061503524627199132.Spec : Prop :=
  ∀ n, P16061503524627199132.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16061503524627199132.correct : P16061503524627199132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P16061503524627199132.f1, A022286.P16061503524627199132.a, A022286.P13810764852926588905.a] [A064761, A064761.P5984238371699821623.a]

end A022286

/-! ## A022286.P11685772023234075398

`15*n²-A000217(n)`
-/

namespace A022286.P11685772023234075398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (15 * n ^ 2 : ℤ) - A000217 n

end

end A022286.P11685772023234075398

namespace A022286

/-- `15*n²-A000217(n)` -/
def P11685772023234075398.Spec : Prop :=
  ∀ n, P11685772023234075398.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11685772023234075398.correct : P11685772023234075398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P11685772023234075398.a, A022286.P13810764852926588905.a] [A000217, A000217.P10269402890581615239.a]

end A022286

/-! ## A022286.P6596018612231028868

`A144314(n)-∑[7*n]`
-/

namespace A022286.P6596018612231028868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144314 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022286.P6596018612231028868

namespace A022286

/-- `A144314(n)-∑[7*n]` -/
def P6596018612231028868.Spec : Prop :=
  ∀ n, P6596018612231028868.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6596018612231028868.correct : P6596018612231028868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P6596018612231028868.f1, A022286.P6596018612231028868.a, A022286.P13810764852926588905.a] [A144314, A144314.P8498779635623249334.a]

end A022286

/-! ## A022286.P983741733145538141

`∑[15*A004273(n)-n]`
-/

namespace A022286.P983741733145538141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A004273 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022286.P983741733145538141

namespace A022286

/-- `∑[15*A004273(n)-n]` -/
def P983741733145538141.Spec : Prop :=
  ∀ n, P983741733145538141.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P983741733145538141.correct : P983741733145538141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P983741733145538141.f1, A022286.P983741733145538141.a, A022286.P13810764852926588905.a] [A004273, A004273.P9524693812682207658.a]

end A022286

/-! ## A022286.P3011858504763225193

`A268351(n)+n²+n`
-/

namespace A022286.P3011858504763225193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268351 n + (n ^ 2 + n : ℤ)

end

end A022286.P3011858504763225193

namespace A022286

/-- `A268351(n)+n²+n` -/
def P3011858504763225193.Spec : Prop :=
  ∀ n, P3011858504763225193.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3011858504763225193.correct : P3011858504763225193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P3011858504763225193.a, A022286.P13810764852926588905.a] [A268351, A268351.P3116761459007713392.a]

end A022286

/-! ## A022286.P14324744633057113213

`A022289(n)-(n²+n)`
-/

namespace A022286.P14324744633057113213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022289 n - (n ^ 2 + n : ℤ)

end

end A022286.P14324744633057113213

namespace A022286

/-- `A022289(n)-(n²+n)` -/
def P14324744633057113213.Spec : Prop :=
  ∀ n, P14324744633057113213.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14324744633057113213.correct : P14324744633057113213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P14324744633057113213.a, A022286.P13810764852926588905.a] [A022289, A022289.P6025374686438642448.a]

end A022286

/-! ## A022286.P458353496900641675

`A263231(n)+n*(2*n+19)`
-/

namespace A022286.P458353496900641675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263231 n + (n * (2 * n + 19) : ℤ)

end

end A022286.P458353496900641675

namespace A022286

/-- `A263231(n)+n*(2*n+19)` -/
def P458353496900641675.Spec : Prop :=
  ∀ n, P458353496900641675.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P458353496900641675.correct : P458353496900641675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P458353496900641675.a, A022286.P13810764852926588905.a] [A263231, A263231.P18029044682470281833.a]

end A022286

/-! ## A022286.P16099713585548770916

`A022283(n)+A000384(n)`
-/

namespace A022286.P16099713585548770916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022283 n + A000384 n

end

end A022286.P16099713585548770916

namespace A022286

/-- `A022283(n)+A000384(n)` -/
def P16099713585548770916.Spec : Prop :=
  ∀ n, P16099713585548770916.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16099713585548770916.correct : P16099713585548770916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P16099713585548770916.a, A022286.P13810764852926588905.a] [A000384, A000384.P5392390561999168282.a, A022283, A022283.P13514460400141905996.a]

end A022286

/-! ## A022286.P17537677831630289552

`A022282(n)+A001105(n)`
-/

namespace A022286.P17537677831630289552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022282 n + A001105 n

end

end A022286.P17537677831630289552

namespace A022286

/-- `A022282(n)+A001105(n)` -/
def P17537677831630289552.Spec : Prop :=
  ∀ n, P17537677831630289552.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17537677831630289552.correct : P17537677831630289552.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P17537677831630289552.a, A022286.P13810764852926588905.a] [A001105, A001105.P6098599260439307493.a, A022282, A022282.P2071212844594503722.a]

end A022286

/-! ## A022286.P4007624340368043784

`A022278(n)+A016742(n)`
-/

namespace A022286.P4007624340368043784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n + A016742 n

end

end A022286.P4007624340368043784

namespace A022286

/-- `A022278(n)+A016742(n)` -/
def P4007624340368043784.Spec : Prop :=
  ∀ n, P4007624340368043784.a n = A022286 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4007624340368043784.correct : P4007624340368043784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022286] [A022286.P4007624340368043784.a, A022286.P13810764852926588905.a] [A016742, A016742.P17821809754172938154.a, A022278, A022278.P8990971648851060191.a]

end A022286

/-!
# A022287: a(n) = n*(29*n + 1)/2.

The programs for A022287, the canonical program `A022287.P13536557937169718289` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022287 has offset 0).

The definition of A022287 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(29*n+1)/2` (program `A022287.P5542879897073286136`, by `A022287.P5542879897073286136.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022287.P5542879897073286136

`n*(29*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022287.P5542879897073286136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (29 * n + 1) : ℚ) / 2

end

end A022287.P5542879897073286136

namespace A022287

/-- `n*(29*n+1)/2` -/
def P5542879897073286136.Spec : Prop :=
  ∀ n, P5542879897073286136.a n = (A022287 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P5542879897073286136.correct : P5542879897073286136.Spec := by
  intro n
  induction n with
  | zero => simp [A022287, A022287.P5542879897073286136.a, A022287.P13536557937169718289.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022287, Nat.add_sub_cancel, A022287.P5542879897073286136.a, A022287.P13536557937169718289.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022287

/-! ## A022287.P18369722403730800747

`ogf((15x+14x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022287.P18369722403730800747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, 14] [1, -3, 3, -1] n

end

end A022287.P18369722403730800747

namespace A022287

/-- `ogf((15x+14x^2)/(1-3x+3x^2-x^3))` -/
def P18369722403730800747.Spec : Prop :=
  ∀ n, P18369722403730800747.a n = A022287 n

/-- Found by the tactic `generating_function`. -/
theorem P18369722403730800747.correct : P18369722403730800747.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022287, Nat.add_sub_cancel, A022287.P18369722403730800747.a, A022287.P13536557937169718289.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022287

/-! ## A022287.P13536557937169718289

`29*n+a(n-1)-14` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022287

/-- `29*n+a(n-1)-14` -/
def P13536557937169718289.Spec : Prop :=
  ∀ n, P13536557937169718289.a n = A022287 n

theorem P13536557937169718289.correct : P13536557937169718289.Spec := by
  intro n
  simp only [A022287]

end A022287

/-! ## A022287.P17089174220680208024

`A000217(15*n)-A000217(14*n)`
-/

namespace A022287.P17089174220680208024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (15 * n) - A000217 (14 * n)

end

end A022287.P17089174220680208024

namespace A022287

/-- `A000217(15*n)-A000217(14*n)` -/
def P17089174220680208024.Spec : Prop :=
  ∀ n, P17089174220680208024.a n = A022287 n

end A022287

/-! ## A022287.P16270373773410361721

`15*n²-C(n, 2)`
-/

namespace A022287.P16270373773410361721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (15 * n ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022287.P16270373773410361721

namespace A022287

/-- `15*n²-C(n, 2)` -/
def P16270373773410361721.Spec : Prop :=
  ∀ n, P16270373773410361721.a n = A022287 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16270373773410361721.correct : P16270373773410361721.Spec := by
  sequence_tactic Tactics.keepers_merged [A022287] [A022287.P16270373773410361721.a, A022287.P13536557937169718289.a] []

end A022287

/-! ## A022287.P16419488879201381236

`∑[a(n-1)+29]` with `a(0)=0, a(1)=15`
-/

namespace A022287.P16419488879201381236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 15] fun n f1 =>
  f1 (n - 1) + 29

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022287.P16419488879201381236

namespace A022287

/-- `∑[a(n-1)+29]` -/
def P16419488879201381236.Spec : Prop :=
  ∀ n, (P16419488879201381236.a n : ℤ) = A022287 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16419488879201381236.correct : P16419488879201381236.Spec := by
  sequence_tactic Tactics.keepers_merged [A022287] [A022287.P16419488879201381236.f1, A022287.P16419488879201381236.a, A022287.P13536557937169718289.a] []

end A022287

/-! ## A022287.P4667893555231366295

`7*C(2*n, 2)+∑[n+7]-7`
-/

namespace A022287.P4667893555231366295
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * Nat.choose (2 * n) 2 : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 7)

end

end A022287.P4667893555231366295

namespace A022287

/-- `7*C(2*n, 2)+∑[n+7]-7` -/
def P4667893555231366295.Spec : Prop :=
  ∀ n, P4667893555231366295.a n = A022287 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4667893555231366295.correct : P4667893555231366295.Spec := by
  sequence_tactic Tactics.keepers_merged [A022287] [A022287.P4667893555231366295.f1, A022287.P4667893555231366295.a, A022287.P13536557937169718289.a] []

end A022287

/-! ## A022287.P18183708389010410254

`A022286(n)+n`
-/

namespace A022287.P18183708389010410254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022286 n + (n : ℤ)

end

end A022287.P18183708389010410254

namespace A022287

/-- `A022286(n)+n` -/
def P18183708389010410254.Spec : Prop :=
  ∀ n, P18183708389010410254.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18183708389010410254.correct : P18183708389010410254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P18183708389010410254.a, A022287.P13536557937169718289.a] [A022286, A022286.P13810764852926588905.a]

end A022287

/-! ## A022287.P18158756538700620297

`A022285(n)+n²`
-/

namespace A022287.P18158756538700620297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022285 n + (n ^ 2 : ℤ)

end

end A022287.P18158756538700620297

namespace A022287

/-- `A022285(n)+n²` -/
def P18158756538700620297.Spec : Prop :=
  ∀ n, P18158756538700620297.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18158756538700620297.correct : P18158756538700620297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P18158756538700620297.a, A022287.P13536557937169718289.a] [A022285, A022285.P14339001223144028744.a]

end A022287

/-! ## A022287.P10920927954340139005

`A022289(n)-n²`
-/

namespace A022287.P10920927954340139005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022289 n - (n ^ 2 : ℤ)

end

end A022287.P10920927954340139005

namespace A022287

/-- `A022289(n)-n²` -/
def P10920927954340139005.Spec : Prop :=
  ∀ n, P10920927954340139005.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10920927954340139005.correct : P10920927954340139005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P10920927954340139005.a, A022287.P13536557937169718289.a] [A022289, A022289.P6025374686438642448.a]

end A022287

/-! ## A022287.P3270918337184916979

`A144555(n)+∑[n]`
-/

namespace A022287.P3270918337184916979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144555 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022287.P3270918337184916979

namespace A022287

/-- `A144555(n)+∑[n]` -/
def P3270918337184916979.Spec : Prop :=
  ∀ n, P3270918337184916979.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3270918337184916979.correct : P3270918337184916979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P3270918337184916979.f1, A022287.P3270918337184916979.a, A022287.P13536557937169718289.a] [A144555, A144555.P7867283677367482726.a]

end A022287

/-! ## A022287.P7946667802832027841

`n/2*A248572(n)`
-/

namespace A022287.P7946667802832027841
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A248572 n : ℚ)

end

end A022287.P7946667802832027841

namespace A022287

/-- `n/2*A248572(n)` -/
def P7946667802832027841.Spec : Prop :=
  ∀ n, P7946667802832027841.a n = (A022287 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7946667802832027841.correct : P7946667802832027841.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A022287, Nat.add_sub_cancel, A022287.P7946667802832027841.a, A022287.P13536557937169718289.a, A248572, A248572.P122617447327759137.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A022287, Nat.add_sub_cancel, A022287.P7946667802832027841.a, A022287.P13536557937169718289.a, A248572, A248572.P122617447327759137.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A022287

/-! ## A022287.P873322359452106184

`A022284(n)+n²+n`
-/

namespace A022287.P873322359452106184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022284 n + (n ^ 2 + n : ℤ)

end

end A022287.P873322359452106184

namespace A022287

/-- `A022284(n)+n²+n` -/
def P873322359452106184.Spec : Prop :=
  ∀ n, P873322359452106184.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P873322359452106184.correct : P873322359452106184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P873322359452106184.a, A022287.P13536557937169718289.a] [A022284, A022284.P5848921645264670450.a]

end A022287

/-! ## A022287.P17369937003321988141

`A195321(n)-C(7*n, 2)/7`
-/

namespace A022287.P17369937003321988141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195321 n : ℚ) - (Nat.choose (7 * n) 2 : ℚ) / 7

end

end A022287.P17369937003321988141

namespace A022287

/-- `A195321(n)-C(7*n, 2)/7` -/
def P17369937003321988141.Spec : Prop :=
  ∀ n, P17369937003321988141.a n = (A022287 n : ℚ)

end A022287

/-! ## A022287.P11164937059160950354

`∑[2*record[7*A006257(n)]+n]`
-/

namespace A022287.P11164937059160950354
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A006257 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022287.P11164937059160950354

namespace A022287

/-- `∑[2*record[7*A006257(n)]+n]` -/
def P11164937059160950354.Spec : Prop :=
  ∀ n, P11164937059160950354.a n = A022287 n

end A022287

/-! ## A022287.P7080208098984542116

`A022283(n)+A001105(n)`
-/

namespace A022287.P7080208098984542116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022283 n + A001105 n

end

end A022287.P7080208098984542116

namespace A022287

/-- `A022283(n)+A001105(n)` -/
def P7080208098984542116.Spec : Prop :=
  ∀ n, P7080208098984542116.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7080208098984542116.correct : P7080208098984542116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P7080208098984542116.a, A022287.P13536557937169718289.a] [A001105, A001105.P6098599260439307493.a, A022283, A022283.P13514460400141905996.a]

end A022287

/-! ## A022287.P8393678163614183608

`A022278(n)+A007742(n)`
-/

namespace A022287.P8393678163614183608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022278 n + A007742 n

end

end A022287.P8393678163614183608

namespace A022287

/-- `A022278(n)+A007742(n)` -/
def P8393678163614183608.Spec : Prop :=
  ∀ n, P8393678163614183608.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8393678163614183608.correct : P8393678163614183608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P8393678163614183608.a, A022287.P13536557937169718289.a] [A007742, A007742.P14173437786459717136.a, A022278, A022278.P8990971648851060191.a]

end A022287

/-! ## A022287.P17432676496172215893

`A022282(n)+A014105(n)`
-/

namespace A022287.P17432676496172215893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022282 n + A014105 n

end

end A022287.P17432676496172215893

namespace A022287

/-- `A022282(n)+A014105(n)` -/
def P17432676496172215893.Spec : Prop :=
  ∀ n, P17432676496172215893.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17432676496172215893.correct : P17432676496172215893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P17432676496172215893.a, A022287.P13536557937169718289.a] [A014105, A014105.P182524374866796289.a, A022282, A022282.P2071212844594503722.a]

end A022287

/-! ## A022287.P10042982525896529808

`A022279(n)+A016742(n)`
-/

namespace A022287.P10042982525896529808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022279 n + A016742 n

end

end A022287.P10042982525896529808

namespace A022287

/-- `A022279(n)+A016742(n)` -/
def P10042982525896529808.Spec : Prop :=
  ∀ n, P10042982525896529808.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10042982525896529808.correct : P10042982525896529808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P10042982525896529808.a, A022287.P13536557937169718289.a] [A016742, A016742.P17821809754172938154.a, A022279, A022279.P6909010909644651453.a]

end A022287

/-! ## A022287.P3013916985114769770

`A022269(n)+A016766(n)`
-/

namespace A022287.P3013916985114769770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022269 n + A016766 n

end

end A022287.P3013916985114769770

namespace A022287

/-- `A022269(n)+A016766(n)` -/
def P3013916985114769770.Spec : Prop :=
  ∀ n, P3013916985114769770.a n = A022287 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3013916985114769770.correct : P3013916985114769770.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022287] [A022287.P3013916985114769770.a, A022287.P13536557937169718289.a] [A016766, A016766.P3834823630241441293.a, A022269, A022269.P5798965338642264025.a]

end A022287

/-!
# A022288: a(n) = n*(31*n-1)/2.

The programs for A022288, the canonical program `A022288.P13295920499512593523` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022288 has offset 0).

The definition of A022288 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(31*n-1)/2` (program `A022288.P5282505221814007540`, by `A022288.P5282505221814007540.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022288.P5282505221814007540

`n*(31*n-1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022288.P5282505221814007540
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((31 * n : ℤ) - 1) : ℚ) / 2

end

end A022288.P5282505221814007540

namespace A022288

/-- `n*(31*n-1)/2` -/
def P5282505221814007540.Spec : Prop :=
  ∀ n, P5282505221814007540.a n = (A022288 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P5282505221814007540.correct : P5282505221814007540.Spec := by
  intro n
  induction n with
  | zero => simp [A022288, A022288.P5282505221814007540.a, A022288.P13295920499512593523.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022288, Nat.add_sub_cancel, A022288.P5282505221814007540.a, A022288.P13295920499512593523.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022288

/-! ## A022288.P1977928594836726681

`ogf((15x+16x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022288.P1977928594836726681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 15, 16] [1, -3, 3, -1] n

end

end A022288.P1977928594836726681

namespace A022288

/-- `ogf((15x+16x^2)/(1-3x+3x^2-x^3))` -/
def P1977928594836726681.Spec : Prop :=
  ∀ n, P1977928594836726681.a n = A022288 n

/-- Found by the tactic `generating_function`. -/
theorem P1977928594836726681.correct : P1977928594836726681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022288, Nat.add_sub_cancel, A022288.P1977928594836726681.a, A022288.P13295920499512593523.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022288

/-! ## A022288.P13295920499512593523

`31*n+a(n-1)-16` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022288

/-- `31*n+a(n-1)-16` -/
def P13295920499512593523.Spec : Prop :=
  ∀ n, P13295920499512593523.a n = A022288 n

theorem P13295920499512593523.correct : P13295920499512593523.Spec := by
  intro n
  simp only [A022288]

end A022288

/-! ## A022288.P7000975350501383480

`C(n, 2)+15*n²`
-/

namespace A022288.P7000975350501383480
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 15 * n ^ 2

end

end A022288.P7000975350501383480

namespace A022288

/-- `C(n, 2)+15*n²` -/
def P7000975350501383480.Spec : Prop :=
  ∀ n, (P7000975350501383480.a n : ℤ) = A022288 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7000975350501383480.correct : P7000975350501383480.Spec := by
  sequence_tactic Tactics.keepers_merged [A022288] [A022288.P7000975350501383480.a, A022288.P13295920499512593523.a] []

end A022288

/-! ## A022288.P10261968562922607035

`∑[a(n-1)+31]` with `a(0)=0, a(1)=15`
-/

namespace A022288.P10261968562922607035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 15] fun n f1 =>
  f1 (n - 1) + 31

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022288.P10261968562922607035

namespace A022288

/-- `∑[a(n-1)+31]` -/
def P10261968562922607035.Spec : Prop :=
  ∀ n, (P10261968562922607035.a n : ℤ) = A022288 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10261968562922607035.correct : P10261968562922607035.Spec := by
  sequence_tactic Tactics.keepers_merged [A022288] [A022288.P10261968562922607035.f1, A022288.P10261968562922607035.a, A022288.P13295920499512593523.a] []

end A022288

/-! ## A022288.P14021368792420935789

`5*C(2*n, 2)+∑[11*n]-n`
-/

namespace A022288.P14021368792420935789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * Nat.choose (2 * n) 2 : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ))

end

end A022288.P14021368792420935789

namespace A022288

/-- `5*C(2*n, 2)+∑[11*n]-n` -/
def P14021368792420935789.Spec : Prop :=
  ∀ n, P14021368792420935789.a n = A022288 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P14021368792420935789.correct : P14021368792420935789.Spec := by
  sequence_tactic Tactics.offset_window_closers [A022288] [A022288.P14021368792420935789.f1, A022288.P14021368792420935789.a, A022288.P13295920499512593523.a] []

end A022288

/-! ## A022288.P14310232572230752145

`abs(abs((2*n)%2-2*n*8*n)-∑[n])`
-/

namespace A022288.P14310232572230752145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(|((2 * n % 2 : ℕ) : ℤ) - (2 * n * (8 * n) : ℤ)| - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ))|

end

end A022288.P14310232572230752145

namespace A022288

/-- `abs(abs((2*n)%2-2*n*8*n)-∑[n])` -/
def P14310232572230752145.Spec : Prop :=
  ∀ n, P14310232572230752145.a n = A022288 n

end A022288

/-! ## A022288.P16055015144064840316

`A022289(n)-n`
-/

namespace A022288.P16055015144064840316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022289 n - (n : ℤ)

end

end A022288.P16055015144064840316

namespace A022288

/-- `A022289(n)-n` -/
def P16055015144064840316.Spec : Prop :=
  ∀ n, P16055015144064840316.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16055015144064840316.correct : P16055015144064840316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P16055015144064840316.a, A022288.P13295920499512593523.a] [A022289, A022289.P6025374686438642448.a]

end A022288

/-! ## A022288.P15163719587671566130

`A022286(n)+n²`
-/

namespace A022288.P15163719587671566130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022286 n + (n ^ 2 : ℤ)

end

end A022288.P15163719587671566130

namespace A022288

/-- `A022286(n)+n²` -/
def P15163719587671566130.Spec : Prop :=
  ∀ n, P15163719587671566130.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15163719587671566130.correct : P15163719587671566130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P15163719587671566130.a, A022288.P13295920499512593523.a] [A022286, A022286.P13810764852926588905.a]

end A022288

/-! ## A022288.P2704337069951728101

`A016802(n)-∑[n]`
-/

namespace A022288.P2704337069951728101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016802 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022288.P2704337069951728101

namespace A022288

/-- `A016802(n)-∑[n]` -/
def P2704337069951728101.Spec : Prop :=
  ∀ n, P2704337069951728101.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2704337069951728101.correct : P2704337069951728101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P2704337069951728101.f1, A022288.P2704337069951728101.a, A022288.P13295920499512593523.a] [A016802, A016802.P8146297889048034948.a]

end A022288

/-! ## A022288.P6428197503528625985

`A008586(n)²-∑[n]`
-/

namespace A022288.P6428197503528625985
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 n ^ 2 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022288.P6428197503528625985

namespace A022288

/-- `A008586(n)²-∑[n]` -/
def P6428197503528625985.Spec : Prop :=
  ∀ n, P6428197503528625985.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6428197503528625985.correct : P6428197503528625985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P6428197503528625985.f1, A022288.P6428197503528625985.a, A022288.P13295920499512593523.a] [A008586, A008586.P15642444062404201100.a]

end A022288

/-! ## A022288.P6677720670505129341

`(4*n)²-A000217(n)`
-/

namespace A022288.P6677720670505129341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n) ^ 2 : ℤ) - A000217 n

end

end A022288.P6677720670505129341

namespace A022288

/-- `(4*n)²-A000217(n)` -/
def P6677720670505129341.Spec : Prop :=
  ∀ n, P6677720670505129341.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6677720670505129341.correct : P6677720670505129341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P6677720670505129341.a, A022288.P13295920499512593523.a] [A000217, A000217.P10269402890581615239.a]

end A022288

/-! ## A022288.P4735493561108105811

`A143859(n+1)-∑[n+1]`
-/

namespace A022288.P4735493561108105811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143859 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022288.P4735493561108105811

namespace A022288

/-- `A143859(n+1)-∑[n+1]` -/
def P4735493561108105811.Spec : Prop :=
  ∀ n, P4735493561108105811.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4735493561108105811.correct : P4735493561108105811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P4735493561108105811.f1, A022288.P4735493561108105811.a, A022288.P13295920499512593523.a] [A143859, A143859.P17999720371320463927.a]

end A022288

/-! ## A022288.P18012833392281355989

`8*n*A004277(n)-∑[n]`
-/

namespace A022288.P18012833392281355989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) * A004277 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022288.P18012833392281355989

namespace A022288

/-- `8*n*A004277(n)-∑[n]` -/
def P18012833392281355989.Spec : Prop :=
  ∀ n, P18012833392281355989.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18012833392281355989.correct : P18012833392281355989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P18012833392281355989.f1, A022288.P18012833392281355989.a, A022288.P13295920499512593523.a] [A004277, A004277.P16884561295845951342.a]

end A022288

/-! ## A022288.P644907225413445623

`abs(∑[n]-(A008590(n)/2)²)`
-/

namespace A022288.P644907225413445623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - ((A008590 n : ℚ) / 2) ^ 2|

end

end A022288.P644907225413445623

namespace A022288

/-- `abs(∑[n]-(A008590(n)/2)²)` -/
def P644907225413445623.Spec : Prop :=
  ∀ n, P644907225413445623.a n = (A022288 n : ℚ)

end A022288

/-! ## A022288.P13819009682703018035

`∑[abs(record[16*A006257(n)]+1-n)-1]`
-/

namespace A022288.P13819009682703018035
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  16 * A006257 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) + 1 - (n : ℤ)| - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022288.P13819009682703018035

namespace A022288

/-- `∑[abs(record[16*A006257(n)]+1-n)-1]` -/
def P13819009682703018035.Spec : Prop :=
  ∀ n, P13819009682703018035.a n = A022288 n

end A022288

/-! ## A022288.P8151680049144174041

`A022285(n)+A000384(n)`
-/

namespace A022288.P8151680049144174041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022285 n + A000384 n

end

end A022288.P8151680049144174041

namespace A022288

/-- `A022285(n)+A000384(n)` -/
def P8151680049144174041.Spec : Prop :=
  ∀ n, P8151680049144174041.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8151680049144174041.correct : P8151680049144174041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P8151680049144174041.a, A022288.P13295920499512593523.a] [A000384, A000384.P5392390561999168282.a, A022285, A022285.P14339001223144028744.a]

end A022288

/-! ## A022288.P14298252013482243973

`A022284(n)+A001105(n)`
-/

namespace A022288.P14298252013482243973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022284 n + A001105 n

end

end A022288.P14298252013482243973

namespace A022288

/-- `A022284(n)+A001105(n)` -/
def P14298252013482243973.Spec : Prop :=
  ∀ n, P14298252013482243973.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14298252013482243973.correct : P14298252013482243973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P14298252013482243973.a, A022288.P13295920499512593523.a] [A001105, A001105.P6098599260439307493.a, A022284, A022284.P5848921645264670450.a]

end A022288

/-! ## A022288.P16403636756774057314

`A022280(n)+A016742(n)`
-/

namespace A022288.P16403636756774057314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n + A016742 n

end

end A022288.P16403636756774057314

namespace A022288

/-- `A022280(n)+A016742(n)` -/
def P16403636756774057314.Spec : Prop :=
  ∀ n, P16403636756774057314.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16403636756774057314.correct : P16403636756774057314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P16403636756774057314.a, A022288.P13295920499512593523.a] [A016742, A016742.P17821809754172938154.a, A022280, A022280.P3236419375464080213.a]

end A022288

/-! ## A022288.P13511973192876935135

`A022270(n)+A016766(n)`
-/

namespace A022288.P13511973192876935135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022270 n + A016766 n

end

end A022288.P13511973192876935135

namespace A022288

/-- `A022270(n)+A016766(n)` -/
def P13511973192876935135.Spec : Prop :=
  ∀ n, P13511973192876935135.a n = A022288 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13511973192876935135.correct : P13511973192876935135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022288] [A022288.P13511973192876935135.a, A022288.P13295920499512593523.a] [A016766, A016766.P3834823630241441293.a, A022270, A022270.P2547502979335075585.a]

end A022288

/-!
# A022289: a(n) = n*(31*n + 1)/2.

The programs for A022289, the canonical program `A022289.P6025374686438642448` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022289 has offset 0).

The definition of A022289 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(31*n+1)/2` (program `A022289.P9576105718924798539`, by `A022289.P9576105718924798539.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022289.P9576105718924798539

`n*(31*n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A022289.P9576105718924798539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (31 * n + 1) : ℚ) / 2

end

end A022289.P9576105718924798539

namespace A022289

/-- `n*(31*n+1)/2` -/
def P9576105718924798539.Spec : Prop :=
  ∀ n, P9576105718924798539.a n = (A022289 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P9576105718924798539.correct : P9576105718924798539.Spec := by
  intro n
  induction n with
  | zero => simp [A022289, A022289.P9576105718924798539.a, A022289.P6025374686438642448.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A022289, Nat.add_sub_cancel, A022289.P9576105718924798539.a, A022289.P6025374686438642448.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A022289

/-! ## A022289.P17769134577145753603

`ogf((16x+15x^2)/(1-3x+3x^2-x^3))`
-/

namespace A022289.P17769134577145753603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 16, 15] [1, -3, 3, -1] n

end

end A022289.P17769134577145753603

namespace A022289

/-- `ogf((16x+15x^2)/(1-3x+3x^2-x^3))` -/
def P17769134577145753603.Spec : Prop :=
  ∀ n, P17769134577145753603.a n = A022289 n

/-- Found by the tactic `generating_function`. -/
theorem P17769134577145753603.correct : P17769134577145753603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022289, Nat.add_sub_cancel, A022289.P17769134577145753603.a, A022289.P6025374686438642448.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A022289

/-! ## A022289.P6025374686438642448

`31*n+a(n-1)-15` with `a(0)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022289

/-- `31*n+a(n-1)-15` -/
def P6025374686438642448.Spec : Prop :=
  ∀ n, P6025374686438642448.a n = A022289 n

theorem P6025374686438642448.correct : P6025374686438642448.Spec := by
  intro n
  simp only [A022289]

end A022289

/-! ## A022289.P16093374204960344993

`A000217(16*n)-A000217(15*n)`
-/

namespace A022289.P16093374204960344993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (16 * n) - A000217 (15 * n)

end

end A022289.P16093374204960344993

namespace A022289

/-- `A000217(16*n)-A000217(15*n)` -/
def P16093374204960344993.Spec : Prop :=
  ∀ n, P16093374204960344993.a n = A022289 n

end A022289

/-! ## A022289.P15304467608744854918

`(4*n)²-C(n, 2)`
-/

namespace A022289.P15304467608744854918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n) ^ 2 : ℤ) - (Nat.choose n 2 : ℤ)

end

end A022289.P15304467608744854918

namespace A022289

/-- `(4*n)²-C(n, 2)` -/
def P15304467608744854918.Spec : Prop :=
  ∀ n, P15304467608744854918.a n = A022289 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15304467608744854918.correct : P15304467608744854918.Spec := by
  sequence_tactic Tactics.keepers_merged [A022289] [A022289.P15304467608744854918.a, A022289.P6025374686438642448.a] []

end A022289

/-! ## A022289.P268578560187109269

`∑[a(n-1)+31]` with `a(0)=0, a(1)=16`
-/

namespace A022289.P268578560187109269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 16] fun n f1 =>
  f1 (n - 1) + 31

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022289.P268578560187109269

namespace A022289

/-- `∑[a(n-1)+31]` -/
def P268578560187109269.Spec : Prop :=
  ∀ n, (P268578560187109269.a n : ℤ) = A022289 n

/-- Found by the tactic `keepers_merged`. -/
theorem P268578560187109269.correct : P268578560187109269.Spec := by
  sequence_tactic Tactics.keepers_merged [A022289] [A022289.P268578560187109269.f1, A022289.P268578560187109269.a, A022289.P6025374686438642448.a] []

end A022289

/-! ## A022289.P13027061990112147889

`A022288(n)+n`
-/

namespace A022289.P13027061990112147889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022288 n + (n : ℤ)

end

end A022289.P13027061990112147889

namespace A022289

/-- `A022288(n)+n` -/
def P13027061990112147889.Spec : Prop :=
  ∀ n, P13027061990112147889.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13027061990112147889.correct : P13027061990112147889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P13027061990112147889.a, A022289.P6025374686438642448.a] [A022288, A022288.P13295920499512593523.a]

end A022289

/-! ## A022289.P8262193152777425617

`A022287(n)+n²`
-/

namespace A022289.P8262193152777425617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022287 n + (n ^ 2 : ℤ)

end

end A022289.P8262193152777425617

namespace A022289

/-- `A022287(n)+n²` -/
def P8262193152777425617.Spec : Prop :=
  ∀ n, P8262193152777425617.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8262193152777425617.correct : P8262193152777425617.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P8262193152777425617.a, A022289.P6025374686438642448.a] [A022287, A022287.P13536557937169718289.a]

end A022289

/-! ## A022289.P9200956962726273553

`A064761(n)+∑[n]`
-/

namespace A022289.P9200956962726273553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064761 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022289.P9200956962726273553

namespace A022289

/-- `A064761(n)+∑[n]` -/
def P9200956962726273553.Spec : Prop :=
  ∀ n, P9200956962726273553.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9200956962726273553.correct : P9200956962726273553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P9200956962726273553.f1, A022289.P9200956962726273553.a, A022289.P6025374686438642448.a] [A064761, A064761.P5984238371699821623.a]

end A022289

/-! ## A022289.P7152739765546069303

`A204675(n)-∑[n+1]`
-/

namespace A022289.P7152739765546069303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204675 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022289.P7152739765546069303

namespace A022289

/-- `A204675(n)-∑[n+1]` -/
def P7152739765546069303.Spec : Prop :=
  ∀ n, P7152739765546069303.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7152739765546069303.correct : P7152739765546069303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P7152739765546069303.f1, A022289.P7152739765546069303.a, A022289.P6025374686438642448.a] [A204675, A204675.P17697239893123849999.a]

end A022289

/-! ## A022289.P4741040824900449384

`∑[15*A004273(n)+n]`
-/

namespace A022289.P4741040824900449384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  15 * A004273 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022289.P4741040824900449384

namespace A022289

/-- `∑[15*A004273(n)+n]` -/
def P4741040824900449384.Spec : Prop :=
  ∀ n, P4741040824900449384.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4741040824900449384.correct : P4741040824900449384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P4741040824900449384.f1, A022289.P4741040824900449384.a, A022289.P6025374686438642448.a] [A004273, A004273.P9524693812682207658.a]

end A022289

/-! ## A022289.P3269821334502210102

`A022286(n)+n²+n`
-/

namespace A022289.P3269821334502210102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022286 n + (n ^ 2 + n : ℤ)

end

end A022289.P3269821334502210102

namespace A022289

/-- `A022286(n)+n²+n` -/
def P3269821334502210102.Spec : Prop :=
  ∀ n, P3269821334502210102.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3269821334502210102.correct : P3269821334502210102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P3269821334502210102.a, A022289.P6025374686438642448.a] [A022286, A022286.P13810764852926588905.a]

end A022289

/-! ## A022289.P5447009107284643240

`abs(∑[5*n]-A144314(n))`
-/

namespace A022289.P5447009107284643240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A144314 n|

end

end A022289.P5447009107284643240

namespace A022289

/-- `abs(∑[5*n]-A144314(n))` -/
def P5447009107284643240.Spec : Prop :=
  ∀ n, P5447009107284643240.a n = A022289 n

end A022289

/-! ## A022289.P8065380115060224802

`(4*n)²+n+1-A000124(n)`
-/

namespace A022289.P8065380115060224802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 * n) ^ 2 + n + 1 : ℤ) - A000124 n

end

end A022289.P8065380115060224802

namespace A022289

/-- `(4*n)²+n+1-A000124(n)` -/
def P8065380115060224802.Spec : Prop :=
  ∀ n, P8065380115060224802.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8065380115060224802.correct : P8065380115060224802.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P8065380115060224802.a, A022289.P6025374686438642448.a] [A000124, A000124.P675563980313077261.a]

end A022289

/-! ## A022289.P16077887415609222198

`8*n*A004277(n)+n-∑[n]`
-/

namespace A022289.P16077887415609222198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) * A004277 n + (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A022289.P16077887415609222198

namespace A022289

/-- `8*n*A004277(n)+n-∑[n]` -/
def P16077887415609222198.Spec : Prop :=
  ∀ n, P16077887415609222198.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16077887415609222198.correct : P16077887415609222198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P16077887415609222198.f1, A022289.P16077887415609222198.a, A022289.P6025374686438642448.a] [A004277, A004277.P16884561295845951342.a]

end A022289

/-! ## A022289.P15291264464438688486

`A022285(n)+A001105(n)`
-/

namespace A022289.P15291264464438688486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022285 n + A001105 n

end

end A022289.P15291264464438688486

namespace A022289

/-- `A022285(n)+A001105(n)` -/
def P15291264464438688486.Spec : Prop :=
  ∀ n, P15291264464438688486.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15291264464438688486.correct : P15291264464438688486.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P15291264464438688486.a, A022289.P6025374686438642448.a] [A001105, A001105.P6098599260439307493.a, A022285, A022285.P14339001223144028744.a]

end A022289

/-! ## A022289.P452173029179586838

`A022280(n)+A007742(n)`
-/

namespace A022289.P452173029179586838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022280 n + A007742 n

end

end A022289.P452173029179586838

namespace A022289

/-- `A022280(n)+A007742(n)` -/
def P452173029179586838.Spec : Prop :=
  ∀ n, P452173029179586838.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P452173029179586838.correct : P452173029179586838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P452173029179586838.a, A022289.P6025374686438642448.a] [A007742, A007742.P14173437786459717136.a, A022280, A022280.P3236419375464080213.a]

end A022289

/-! ## A022289.P16243658819560676704

`A022284(n)+A014105(n)`
-/

namespace A022289.P16243658819560676704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022284 n + A014105 n

end

end A022289.P16243658819560676704

namespace A022289

/-- `A022284(n)+A014105(n)` -/
def P16243658819560676704.Spec : Prop :=
  ∀ n, P16243658819560676704.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16243658819560676704.correct : P16243658819560676704.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P16243658819560676704.a, A022289.P6025374686438642448.a] [A014105, A014105.P182524374866796289.a, A022284, A022284.P5848921645264670450.a]

end A022289

/-! ## A022289.P6237013478415214589

`A022281(n)+A016742(n)`
-/

namespace A022289.P6237013478415214589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022281 n + A016742 n

end

end A022289.P6237013478415214589

namespace A022289

/-- `A022281(n)+A016742(n)` -/
def P6237013478415214589.Spec : Prop :=
  ∀ n, P6237013478415214589.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6237013478415214589.correct : P6237013478415214589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P6237013478415214589.a, A022289.P6025374686438642448.a] [A016742, A016742.P17821809754172938154.a, A022281, A022281.P7341575850234213743.a]

end A022289

/-! ## A022289.P5203511040751074565

`A022271(n)+A016766(n)`
-/

namespace A022289.P5203511040751074565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022271 n + A016766 n

end

end A022289.P5203511040751074565

namespace A022289

/-- `A022271(n)+A016766(n)` -/
def P5203511040751074565.Spec : Prop :=
  ∀ n, P5203511040751074565.a n = A022289 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5203511040751074565.correct : P5203511040751074565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A022289] [A022289.P5203511040751074565.a, A022289.P6025374686438642448.a] [A016766, A016766.P3834823630241441293.a, A022271, A022271.P11082766484875666443.a]

end A022289

/-!
# A022290: Replace 2^k in binary expansion of n with Fibonacci(k+2).

The programs for A022290, the canonical program `A022290.P8838379397811908335` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022290 has offset 0).

The definition of A022290 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022290.P8838379397811908335

`n-∑[A000071(val(A288534(n), 2)+1)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A022290

/-- `n-∑[A000071(val(A288534(n), 2)+1)]` -/
def P8838379397811908335.Spec : Prop :=
  ∀ n, P8838379397811908335.a n = A022290 n

theorem P8838379397811908335.correct : P8838379397811908335.Spec := by
  intro n
  simp only [A022290]

end A022290

/-! ## A022290.P4223389715549533091

`A356874(A004526(n))+A356874(n)`
-/

namespace A022290.P4223389715549533091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356874 (A004526 n).toNat + A356874 n

end

end A022290.P4223389715549533091

namespace A022290

/-- `A356874(A004526(n))+A356874(n)` -/
def P4223389715549533091.Spec : Prop :=
  ∀ n, P4223389715549533091.a n = A022290 n

end A022290

/-! ## A022290.P1143177933661970620

`A345290(n)-2*A345290(A063694(n))`
-/

namespace A022290.P1143177933661970620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345290 n - 2 * A345290 (A063694 n).toNat

end

end A022290.P1143177933661970620

namespace A022290

/-- `A345290(n)-2*A345290(A063694(n))` -/
def P1143177933661970620.Spec : Prop :=
  ∀ n, P1143177933661970620.a n = A022290 n

end A022290

/-! ## A022290.P7590807168493793338

`2*A345290(A063695(n))-A345290(n)`
-/

namespace A022290.P7590807168493793338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A345290 (A063695 n).toNat - A345290 n

end

end A022290.P7590807168493793338

namespace A022290

/-- `2*A345290(A063695(n))-A345290(n)` -/
def P7590807168493793338.Spec : Prop :=
  ∀ n, P7590807168493793338.a n = A022290 n

end A022290

/-! ## A022290.P6083229522421913163

`A356874(2*n)`
-/

namespace A022290.P6083229522421913163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356874 (2 * n)

end

end A022290.P6083229522421913163

namespace A022290

/-- `A356874(2*n)` -/
def P6083229522421913163.Spec : Prop :=
  ∀ n, P6083229522421913163.a n = A022290 n

end A022290

/-! ## A022290.P2663335759962074408

`A356874(Δ[n²])-1`
-/

namespace A022290.P2663335759962074408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356874 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A022290.P2663335759962074408

namespace A022290

/-- `A356874(Δ[n²])-1` -/
def P2663335759962074408.Spec : Prop :=
  ∀ n, P2663335759962074408.a n = A022290 n

end A022290

/-! ## A022290.P6098613495689622209

`∑{digits}[A048794(n), A042581(#)]%A042581(n+1)`
-/

namespace A022290.P6098613495689622209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048794 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A042581 x).sum (A042581 (n + 1))

end

end A022290.P6098613495689622209

namespace A022290

/-- `∑{digits}[A048794(n), A042581(#)]%A042581(n+1)` -/
def P6098613495689622209.Spec : Prop :=
  ∀ n, P6098613495689622209.a n = A022290 n

end A022290

/-! ## A022290.P6127886673490649535

`∑{digits}[A063013(2*n), A000045(#)]`
-/

namespace A022290.P6127886673490649535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063013 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000045 x).sum

end

end A022290.P6127886673490649535

namespace A022290

/-- `∑{digits}[A063013(2*n), A000045(#)]` -/
def P6127886673490649535.Spec : Prop :=
  ∀ n, P6127886673490649535.a n = A022290 n

end A022290

/-! ## A022290.P10143998880147879973

`∑{digits}[A086068(4*n+1), A000045(#)]`
-/

namespace A022290.P10143998880147879973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086068 (4 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000045 x).sum

end

end A022290.P10143998880147879973

namespace A022290

/-- `∑{digits}[A086068(4*n+1), A000045(#)]` -/
def P10143998880147879973.Spec : Prop :=
  ∀ n, P10143998880147879973.a n = A022290 n

end A022290

/-! ## A022290.P4937589610280810932

`∑[2-A000045(A000005(gcd(n, 4^(n+1))))]`
-/

namespace A022290.P4937589610280810932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000045 (A000005 (Nat.gcd n (4 ^ (n + 1)))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022290.P4937589610280810932

namespace A022290

/-- `∑[2-A000045(A000005(gcd(n, 4^(n+1))))]` -/
def P4937589610280810932.Spec : Prop :=
  ∀ n, P4937589610280810932.a n = A022290 n

end A022290

/-!
# A022291: Expansion of 1/((1-x)*(1-5*x)*(1-6*x)*(1-9*x)).

The programs for A022291, the canonical program `A022291.P1429993790806348704` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022291 has offset 0).

The definition of A022291 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+149x^2-399x^3+270x^4))` (program `A022291.P1429993790806348704`, by `A022291.P1429993790806348704.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A022291.P1429993790806348704

`ogf(1/(1-21x+149x^2-399x^3+270x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A022291

/-- `ogf(1/(1-21x+149x^2-399x^3+270x^4))` -/
def P1429993790806348704.Spec : Prop :=
  ∀ n, P1429993790806348704.a n = A022291 n

theorem P1429993790806348704.correct : P1429993790806348704.Spec := by
  intro n
  simp only [A022291]

end A022291

/-! ## A022291.P468708583788065104

`(5*9^(n+3)-32*6^(n+3)+30*5^(n+3)-3)/480`
-/

namespace A022291.P468708583788065104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 9 ^ (n + 3) : ℤ) - (32 * 6 ^ (n + 3) : ℤ) + (30 * 5 ^ (n + 3) : ℤ) - 3 : ℚ) / 480

end

end A022291.P468708583788065104

namespace A022291

/-- `(5*9^(n+3)-32*6^(n+3)+30*5^(n+3)-3)/480` -/
def P468708583788065104.Spec : Prop :=
  ∀ n, P468708583788065104.a n = (A022291 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P468708583788065104.correct : P468708583788065104.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022291, Nat.add_sub_cancel, A022291.P468708583788065104.a, A022291.P1429993790806348704.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A022291

/-! ## A022291.P1045641629765098147

`∑[A019793(n)]`
-/

namespace A022291.P1045641629765098147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022291.P1045641629765098147

namespace A022291

/-- `∑[A019793(n)]` -/
def P1045641629765098147.Spec : Prop :=
  ∀ n, P1045641629765098147.a n = A022291 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1045641629765098147.correct : P1045641629765098147.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022291, Nat.add_sub_cancel, A022291.P1045641629765098147.f1, A022291.P1045641629765098147.a, A022291.P1429993790806348704.a, A019793, A019793.P7884215763445598210.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 149, -399, 270] [1] [1, -21, 149, -399, 270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 129, -270] [1] [1, -20, 129, -270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A022291

/-! ## A022291.P15310109405637086221

`2*A021454(n)-A021414(n)`
-/

namespace A022291.P15310109405637086221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021454 n - A021414 n

end

end A022291.P15310109405637086221

namespace A022291

/-- `2*A021454(n)-A021414(n)` -/
def P15310109405637086221.Spec : Prop :=
  ∀ n, P15310109405637086221.a n = A022291 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15310109405637086221.correct : P15310109405637086221.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022291, Nat.add_sub_cancel, A022291.P15310109405637086221.a, A022291.P1429993790806348704.a, A021414, A021414.P12530873902836268994.a, A021454, A021454.P13458891443214044424.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 149, -399, 270] [1, -15, 77, -153, 90] [1, -36, 541, -4404, 21031, -59460, 95247, -77220, 24300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 104, -222, 135] [1, -18, 113, -276, 180] [1, -36, 541, -4404, 21031, -59460, 95247, -77220, 24300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 77, -153, 90] [1, -21, 149, -399, 270] [1, -36, 541, -4404, 21031, -59460, 95247, -77220, 24300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A022291

/-! ## A022291.P8209032511316980764

`2*A021824(n)-A021772(n)`
-/

namespace A022291.P8209032511316980764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021824 n - A021772 n

end

end A022291.P8209032511316980764

namespace A022291

/-- `2*A021824(n)-A021772(n)` -/
def P8209032511316980764.Spec : Prop :=
  ∀ n, P8209032511316980764.a n = A022291 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8209032511316980764.correct : P8209032511316980764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022291, Nat.add_sub_cancel, A022291.P8209032511316980764.a, A022291.P1429993790806348704.a, A021772, A021772.P6663284415815659963.a, A021824, A021824.P16481986653914597002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 149, -399, 270] [1, -19, 119, -281, 180] [1, -40, 667, -6010, 31663, -98260, 171069, -147690, 48600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 133, -330, 216] [1, -20, 134, -340, 225] [1, -40, 667, -6010, 31663, -98260, 171069, -147690, 48600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 119, -281, 180] [1, -21, 149, -399, 270] [1, -40, 667, -6010, 31663, -98260, 171069, -147690, 48600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A022291

/-! ## A022291.P11079432033905984432

`A019793(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A022291.P11079432033905984432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A019793 n + a (A023443 n).toNat

end

end A022291.P11079432033905984432

namespace A022291

/-- `A019793(n)+a(A023443(n))` -/
def P11079432033905984432.Spec : Prop :=
  ∀ n, P11079432033905984432.a n = A022291 n

end A022291

/-! ## A022291.P12508351317425172646

`A016244(n+1)-A016234(n+1)`
-/

namespace A022291.P12508351317425172646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016244 (n + 1) - A016234 (n + 1)

end

end A022291.P12508351317425172646

namespace A022291

/-- `A016244(n+1)-A016234(n+1)` -/
def P12508351317425172646.Spec : Prop :=
  ∀ n, P12508351317425172646.a n = A022291 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12508351317425172646.correct : P12508351317425172646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A022291, Nat.add_sub_cancel, A022291.P12508351317425172646.a, A022291.P1429993790806348704.a, A016234, A016234.P12440857085412846442.a, A016244, A016244.P1915842618435308891.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -21, 149, -399, 270] [1] [1, -21, 149, -399, 270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -16, 69, -54] [1, -5] [1, -21, 149, -399, 270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -15, 59, -45] [1, -6] [1, -21, 149, -399, 270] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A022291

/-! ## A022291.P15394695289660660353

`A021694(n)+A028060(n)-A028077(n)`
-/

namespace A022291.P15394695289660660353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021694 n + (A028060 n - A028077 n)

end

end A022291.P15394695289660660353

namespace A022291

/-- `A021694(n)+A028060(n)-A028077(n)` -/
def P15394695289660660353.Spec : Prop :=
  ∀ n, P15394695289660660353.a n = A022291 n

end A022291

/-!
# A022292: Exactly half of first a(n) terms of Kolakoski sequence A000002 are 1's (not known to be infinite).

The programs for A022292, the canonical program `A022292.P4350502724997210221` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022292 has offset 0).

The definition of A022292 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 659 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022292.P11120352618955958862

`record[(n+1)*(1-A088568(n+1)²)]`
-/

namespace A022292.P11120352618955958862
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (1 - A088568 (n + 1) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022292.P11120352618955958862

namespace A022292

/-- `record[(n+1)*(1-A088568(n+1)²)]` -/
def P11120352618955958862.Spec : Prop :=
  ∀ n, P11120352618955958862.a n = A022292 n

end A022292

/-! ## A022292.P4350502724997210221

`eq[A071054(n), A216345(n+1)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A022292

/-- `eq[A071054(n), A216345(n+1)]` -/
def P4350502724997210221.Spec : Prop :=
  ∀ n, (P4350502724997210221.a n : ℤ) = A022292 n

theorem P4350502724997210221.correct : P4350502724997210221.Spec := by
  intro n
  simp only [A022292]

end A022292

/-! ## A022292.P52005132510088671

`eq[A165367(n), A216345(n+1)]`
-/

namespace A022292.P52005132510088671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165367 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P52005132510088671

namespace A022292

/-- `eq[A165367(n), A216345(n+1)]` -/
def P52005132510088671.Spec : Prop :=
  ∀ n, (P52005132510088671.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P11063553647050405819

`eq[comp[A078649(n+1)], A074306(n)]`
-/

namespace A022292.P11063553647050405819
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078649 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074306 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A022292.P11063553647050405819

namespace A022292

/-- `eq[comp[A078649(n+1)], A074306(n)]` -/
def P11063553647050405819.Spec : Prop :=
  ∀ n, (P11063553647050405819.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P8985119743577728351

`eq[A071045(n)+1, A216345(n+1)]`
-/

namespace A022292.P8985119743577728351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071045 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P8985119743577728351

namespace A022292

/-- `eq[A071045(n)+1, A216345(n+1)]` -/
def P8985119743577728351.Spec : Prop :=
  ∀ n, (P8985119743577728351.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P12727299359563761450

`eq[A123684(n+1), A216345(n+1)]`
-/

namespace A022292.P12727299359563761450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123684 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P12727299359563761450

namespace A022292

/-- `eq[A123684(n+1), A216345(n+1)]` -/
def P12727299359563761450.Spec : Prop :=
  ∀ n, (P12727299359563761450.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P8590531783855234421

`eq[A165351(n)+1, A216345(n+1)]`
-/

namespace A022292.P8590531783855234421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165351 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P8590531783855234421

namespace A022292

/-- `eq[A165351(n)+1, A216345(n+1)]` -/
def P8590531783855234421.Spec : Prop :=
  ∀ n, (P8590531783855234421.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P15320033047110175977

`eq[A174012(n)+1, A216345(n+1)]`
-/

namespace A022292.P15320033047110175977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174012 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P15320033047110175977

namespace A022292

/-- `eq[A174012(n)+1, A216345(n+1)]` -/
def P15320033047110175977.Spec : Prop :=
  ∀ n, (P15320033047110175977.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P2752656431006971712

`eq[A216345(n+1), A319556(n+1)]`
-/

namespace A022292.P2752656431006971712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319556 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P2752656431006971712

namespace A022292

/-- `eq[A216345(n+1), A319556(n+1)]` -/
def P2752656431006971712.Spec : Prop :=
  ∀ n, (P2752656431006971712.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P5097466337783723852

`record[gcd(2*A074286(n+1), A014681(n))]`
-/

namespace A022292.P5097466337783723852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (2 * A074286 (n + 1)) (A014681 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022292.P5097466337783723852

namespace A022292

/-- `record[gcd(2*A074286(n+1), A014681(n))]` -/
def P5097466337783723852.Spec : Prop :=
  ∀ n, (P5097466337783723852.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P13458468671719891518

`eq[A000007(n), A088568(A028310(n))]`
-/

namespace A022292.P13458468671719891518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P13458468671719891518

namespace A022292

/-- `eq[A000007(n), A088568(A028310(n))]` -/
def P13458468671719891518.Spec : Prop :=
  ∀ n, (P13458468671719891518.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P5659838190923438364

`eq[A074286(A028310(n)), A078898(n)]`
-/

namespace A022292.P5659838190923438364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P5659838190923438364

namespace A022292

/-- `eq[A074286(A028310(n)), A078898(n)]` -/
def P5659838190923438364.Spec : Prop :=
  ∀ n, (P5659838190923438364.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P8452295085431718154

`eq[A000007(n), A088568(A000007(n)+n)]`
-/

namespace A022292.P8452295085431718154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P8452295085431718154

namespace A022292

/-- `eq[A000007(n), A088568(A000007(n)+n)]` -/
def P8452295085431718154.Spec : Prop :=
  ∀ n, (P8452295085431718154.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P12459765228136711431

`eq[A054354(n+1), A074272(A156351(n+1))]`
-/

namespace A022292.P12459765228136711431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054354 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074272 (A156351 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P12459765228136711431

namespace A022292

/-- `eq[A054354(n+1), A074272(A156351(n+1))]` -/
def P12459765228136711431.Spec : Prop :=
  ∀ n, (P12459765228136711431.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P5796923875092069787

`eq[A168233(A000265(n+1)), A216345(n+1)]`
-/

namespace A022292.P5796923875092069787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168233 (A000265 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P5796923875092069787

namespace A022292

/-- `eq[A168233(A000265(n+1)), A216345(n+1)]` -/
def P5796923875092069787.Spec : Prop :=
  ∀ n, (P5796923875092069787.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P6170380464666774531

`eq[A168233(A060819(n+1)), A216345(n+1)]`
-/

namespace A022292.P6170380464666774531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168233 (A060819 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P6170380464666774531

namespace A022292

/-- `eq[A168233(A060819(n+1)), A216345(n+1)]` -/
def P6170380464666774531.Spec : Prop :=
  ∀ n, (P6170380464666774531.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P13442729409601396080

`eq[A033999(A156253(n+1)), A294448(n+1)]`
-/

namespace A022292.P13442729409601396080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (A156253 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P13442729409601396080

namespace A022292

/-- `eq[A033999(A156253(n+1)), A294448(n+1)]` -/
def P13442729409601396080.Spec : Prop :=
  ∀ n, (P13442729409601396080.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P15235474004896812230

`eq[A054354(n+1), A074272(A156253(n+2)-1)]`
-/

namespace A022292.P15235474004896812230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054354 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074272 (A156253 (n + 2) - 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P15235474004896812230

namespace A022292

/-- `eq[A054354(n+1), A074272(A156253(n+2)-1)]` -/
def P15235474004896812230.Spec : Prop :=
  ∀ n, (P15235474004896812230.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P18120973224713775758

`eq[A340717(A216345(n+1)-(n+1)), A340717(n)]`
-/

namespace A022292.P18120973224713775758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340717 (A216345 (n + 1) - (n + 1 : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340717 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P18120973224713775758

namespace A022292

/-- `eq[A340717(A216345(n+1)-(n+1)), A340717(n)]` -/
def P18120973224713775758.Spec : Prop :=
  ∀ n, (P18120973224713775758.a n : ℤ) = A022292 n

end A022292

/-! ## A022292.P968091294744768031

`eq[A003963(3*n+2), A003963(A216345(n+1))]`
-/

namespace A022292.P968091294744768031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A216345 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022292.P968091294744768031

namespace A022292

/-- `eq[A003963(3*n+2), A003963(A216345(n+1))]` -/
def P968091294744768031.Spec : Prop :=
  ∀ n, (P968091294744768031.a n : ℤ) = A022292 n

end A022292

/-!
# A022293: Sequence A022292 divided by 2.

The programs for A022293, the canonical program `A022293.P3061892328888859652` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022293 has offset 0).

The definition of A022293 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022293.P3061892328888859652

`A022292(1+n)/2`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A022293

/-- `A022292(1+n)/2` -/
def P3061892328888859652.Spec : Prop :=
  ∀ n, P3061892328888859652.a n = (A022293 n : ℚ)

end A022293

/-! ## A022293.P4749933901057186754

`Δ[∑[A022292(n)]/2]`
-/

namespace A022293.P4749933901057186754
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022292 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A022293.P4749933901057186754

namespace A022293

/-- `Δ[∑[A022292(n)]/2]` -/
def P4749933901057186754.Spec : Prop :=
  ∀ n, P4749933901057186754.a n = (A022293 n : ℚ)

end A022293

/-! ## A022293.P3711039724356133063

`A014682(A022292(n+1))`
-/

namespace A022293.P3711039724356133063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A022292 (n + 1)).toNat

end

end A022293.P3711039724356133063

namespace A022293

/-- `A014682(A022292(n+1))` -/
def P3711039724356133063.Spec : Prop :=
  ∀ n, P3711039724356133063.a n = A022293 n

end A022293

/-! ## A022293.P9200207857004005243

`eq[1, A074298(n+1)]+1`
-/

namespace A022293.P9200207857004005243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074298 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A022293.P9200207857004005243

namespace A022293

/-- `eq[1, A074298(n+1)]+1` -/
def P9200207857004005243.Spec : Prop :=
  ∀ n, (P9200207857004005243.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P14968035103192290302

`record[gcd(n+1, A156242(n+1))]`
-/

namespace A022293.P14968035103192290302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A156242 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022293.P14968035103192290302

namespace A022293

/-- `record[gcd(n+1, A156242(n+1))]` -/
def P14968035103192290302.Spec : Prop :=
  ∀ n, (P14968035103192290302.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P1310669546256460382

`∑[A001281(Δ[A022292(n)])]`
-/

namespace A022293.P1310669546256460382
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022292 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022293.P1310669546256460382

namespace A022293

/-- `∑[A001281(Δ[A022292(n)])]` -/
def P1310669546256460382.Spec : Prop :=
  ∀ n, P1310669546256460382.a n = A022293 n

end A022293

/-! ## A022293.P3898624764700227713

`∑[A004525(Δ[A022292(n)])]`
-/

namespace A022293.P3898624764700227713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022292 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022293.P3898624764700227713

namespace A022293

/-- `∑[A004525(Δ[A022292(n)])]` -/
def P3898624764700227713.Spec : Prop :=
  ∀ n, P3898624764700227713.a n = A022293 n

end A022293

/-! ## A022293.P123486566951672516

`∑[A004526(Δ[A022292(n)])]`
-/

namespace A022293.P123486566951672516
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022292 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A022293.P123486566951672516

namespace A022293

/-- `∑[A004526(Δ[A022292(n)])]` -/
def P123486566951672516.Spec : Prop :=
  ∀ n, P123486566951672516.a n = A022293 n

end A022293

/-! ## A022293.P12864430715696429014

`lt[A074298(n+1), A074264(n+1)]+1`
-/

namespace A022293.P12864430715696429014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074298 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074264 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A022293.P12864430715696429014

namespace A022293

/-- `lt[A074298(n+1), A074264(n+1)]+1` -/
def P12864430715696429014.Spec : Prop :=
  ∀ n, (P12864430715696429014.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P8924714835218785909

`eq[0, A088568(2*(n+1))]+1`
-/

namespace A022293.P8924714835218785909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A022293.P8924714835218785909

namespace A022293

/-- `eq[0, A088568(2*(n+1))]+1` -/
def P8924714835218785909.Spec : Prop :=
  ∀ n, (P8924714835218785909.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P3571489402560699942

`record[gcd((n+1)², A074286(n+1))]`
-/

namespace A022293.P3571489402560699942
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n + 1) ^ 2 : ℤ) (A074286 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022293.P3571489402560699942

namespace A022293

/-- `record[gcd((n+1)², A074286(n+1))]` -/
def P3571489402560699942.Spec : Prop :=
  ∀ n, (P3571489402560699942.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P12667356612657699647

`record[gcd(floor((n+1)/2), A088568(n+1))]`
-/

namespace A022293.P12667356612657699647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌊(n + 1 : ℚ) / 2⌋ (A088568 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022293.P12667356612657699647

namespace A022293

/-- `record[gcd(floor((n+1)/2), A088568(n+1))]` -/
def P12667356612657699647.Spec : Prop :=
  ∀ n, (P12667356612657699647.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P16387110030224059882

`A001281(A022292(n+1))`
-/

namespace A022293.P16387110030224059882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A022292 (n + 1)).toNat

end

end A022293.P16387110030224059882

namespace A022293

/-- `A001281(A022292(n+1))` -/
def P16387110030224059882.Spec : Prop :=
  ∀ n, P16387110030224059882.a n = A022293 n

end A022293

/-! ## A022293.P8903144401390183002

`eq[0, A294448(A004277(n))]`
-/

namespace A022293.P8903144401390183002
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 (A004277 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022293.P8903144401390183002

namespace A022293

/-- `eq[0, A294448(A004277(n))]` -/
def P8903144401390183002.Spec : Prop :=
  ∀ n, (P8903144401390183002.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P15662405148637499943

`A004526(A022292(n+1)+1)`
-/

namespace A022293.P15662405148637499943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A022292 (n + 1) + 1).toNat

end

end A022293.P15662405148637499943

namespace A022293

/-- `A004526(A022292(n+1)+1)` -/
def P15662405148637499943.Spec : Prop :=
  ∀ n, P15662405148637499943.a n = A022293 n

end A022293

/-! ## A022293.P5670385522455200495

`lt[A088568(A028310(2*n))², 1]`
-/

namespace A022293.P5670385522455200495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (A028310 (2 * n)).toNat ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A022293.P5670385522455200495

namespace A022293

/-- `lt[A088568(A028310(2*n))², 1]` -/
def P5670385522455200495.Spec : Prop :=
  ∀ n, (P5670385522455200495.a n : ℤ) = A022293 n

end A022293

/-! ## A022293.P7723934385917592739

`A004525(A022292(n)+Δ[A022292(n)])`
-/

namespace A022293.P7723934385917592739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022292 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A022292 n + (f1 (n + 1) - f1 n)).toNat

end

end A022293.P7723934385917592739

namespace A022293

/-- `A004525(A022292(n)+Δ[A022292(n)])` -/
def P7723934385917592739.Spec : Prop :=
  ∀ n, P7723934385917592739.a n = A022293 n

end A022293

/-! ## A022293.P4371729061998265961

`A027656(eq[A027656(n), A074286(n+2)])`
-/

namespace A022293.P4371729061998265961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A022293.P4371729061998265961

namespace A022293

/-- `A027656(eq[A027656(n), A074286(n+2)])` -/
def P4371729061998265961.Spec : Prop :=
  ∀ n, P4371729061998265961.a n = A022293 n

end A022293

/-! ## A022293.P18388429579836370294

`A110514(eq[A074286(n+2), A110514(n)])`
-/

namespace A022293.P18388429579836370294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A022293.P18388429579836370294

namespace A022293

/-- `A110514(eq[A074286(n+2), A110514(n)])` -/
def P18388429579836370294.Spec : Prop :=
  ∀ n, P18388429579836370294.a n = A022293 n

end A022293

/-! ## A022293.P17546423538694136555

`A131732(eq[A074286(n+2), A131732(n)])`
-/

namespace A022293.P17546423538694136555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131732 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131732 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A022293.P17546423538694136555

namespace A022293

/-- `A131732(eq[A074286(n+2), A131732(n)])` -/
def P17546423538694136555.Spec : Prop :=
  ∀ n, P17546423538694136555.a n = A022293 n

end A022293

/-!
# A022294: a(n) is the least k>1 such that first n terms of Kolakoski sequence A000002 repeat beginning at k-th term.

The programs for A022294, there is no canonical definition to state claims against.
-/

/-! ## A022294.P12961394520433392628

`fp[A249093(n+2)]+2`
-/

namespace A022294.P12961394520433392628
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249093 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 2

end

end A022294.P12961394520433392628

/-! ## A022294.P10705471718864455039

`A214036(a(A348526(n)))` with `a(0)=4`
-/

namespace A022294.P10705471718864455039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A214036 (a (A348526 n).toNat).toNat

end

end A022294.P10705471718864455039

/-!
# A022297: Index of n-th 1 in A006928.

The programs for A022297, the canonical program `A022297.P13831019223360445474` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A022297 has offset 1).

The definition of A022297 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A022297.P11394328999666302262

`A327239(n)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A022297.P11394328999666302262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A327239 n + a (n - 1)

end

end A022297.P11394328999666302262

namespace A022297

/-- `A327239(n)+a(n-1)` -/
def P11394328999666302262.Spec : Prop :=
  ∀ n, P11394328999666302262.a n = A022297 (n + 1)

end A022297

/-! ## A022297.P15460794759730792991

`A013947(n+1)-ceil(abs(sin(n)))`
-/

namespace A022297.P15460794759730792991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1) - ⌈|Real.sin (n : ℝ)|⌉

end

end A022297.P15460794759730792991

namespace A022297

/-- `A013947(n+1)-ceil(abs(sin(n)))` -/
def P15460794759730792991.Spec : Prop :=
  ∀ n, P15460794759730792991.a n = A022297 (n + 1)

end A022297

/-! ## A022297.P12736084716536837236

`eq[2, 3-runs[lcm(4, A249507(n+3))]]+1`
-/

namespace A022297.P12736084716536837236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A249507 (n + 3))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A022297.P12736084716536837236

namespace A022297

/-- `eq[2, 3-runs[lcm(4, A249507(n+3))]]+1` -/
def P12736084716536837236.Spec : Prop :=
  ∀ n, (P12736084716536837236.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P16895836967348643140

`lt[1, 3-runs[gcd(17, A249093(n+3))]]+1`
-/

namespace A022297.P16895836967348643140
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 17 (A249093 (n + 3))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ((SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A022297.P16895836967348643140

namespace A022297

/-- `lt[1, 3-runs[gcd(17, A249093(n+3))]]+1` -/
def P16895836967348643140.Spec : Prop :=
  ∀ n, (P16895836967348643140.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P13831019223360445474

`A057428(n)+A013947(n+1)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A022297

/-- `A057428(n)+A013947(n+1)` -/
def P13831019223360445474.Spec : Prop :=
  ∀ n, P13831019223360445474.a n = A022297 (n + 1)

theorem P13831019223360445474.correct : P13831019223360445474.Spec := by
  intro n
  simp only [A022297, Nat.add_sub_cancel]

end A022297

/-! ## A022297.P6188130296255915683

`A013947(n+1)-A057427(n)`
-/

namespace A022297.P6188130296255915683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1) - A057427 n

end

end A022297.P6188130296255915683

namespace A022297

/-- `A013947(n+1)-A057427(n)` -/
def P6188130296255915683.Spec : Prop :=
  ∀ n, P6188130296255915683.a n = A022297 (n + 1)

end A022297

/-! ## A022297.P2651059307303746879

`A013947(n+1)-abs(A062157(n))`
-/

namespace A022297.P2651059307303746879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1) - |A062157 n|

end

end A022297.P2651059307303746879

namespace A022297

/-- `A013947(n+1)-abs(A062157(n))` -/
def P2651059307303746879.Spec : Prop :=
  ∀ n, P2651059307303746879.a n = A022297 (n + 1)

end A022297

/-! ## A022297.P4680781073298037493

`A013947(n+1)-n/A028310(n)`
-/

namespace A022297.P4680781073298037493
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A013947 (n + 1) : ℚ) - (n : ℚ) / (A028310 n : ℚ)

end

end A022297.P4680781073298037493

namespace A022297

/-- `A013947(n+1)-n/A028310(n)` -/
def P4680781073298037493.Spec : Prop :=
  ∀ n, P4680781073298037493.a n = (A022297 (n + 1) : ℚ)

end A022297

/-! ## A022297.P15000920073664022874

`A013947(n+1)-log2(A040001(2*n))`
-/

namespace A022297.P15000920073664022874
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A013947 (n + 1) : ℝ) - Real.logb 2 (A040001 (2 * n) : ℝ)

end

end A022297.P15000920073664022874

namespace A022297

/-- `A013947(n+1)-log2(A040001(2*n))` -/
def P15000920073664022874.Spec : Prop :=
  ∀ n, P15000920073664022874.a n = (A022297 (n + 1) : ℝ)

end A022297

/-! ## A022297.P2953468247628078648

`A013947(n+1)+2-A157532(n+1)`
-/

namespace A022297.P2953468247628078648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013947 (n + 1) + (2 - A157532 (n + 1))

end

end A022297.P2953468247628078648

namespace A022297

/-- `A013947(n+1)+2-A157532(n+1)` -/
def P2953468247628078648.Spec : Prop :=
  ∀ n, P2953468247628078648.a n = A022297 (n + 1)

end A022297

/-! ## A022297.P7509867045682681935

`comp[A025505(n+1)-1]+1`
-/

namespace A022297.P7509867045682681935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025505 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A022297.P7509867045682681935

namespace A022297

/-- `comp[A025505(n+1)-1]+1` -/
def P7509867045682681935.Spec : Prop :=
  ∀ n, (P7509867045682681935.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P8699582129863627579

`comp[A013948(n+2)-2]+1`
-/

namespace A022297.P8699582129863627579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013948 (n + 2) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A022297.P8699582129863627579

namespace A022297

/-- `comp[A013948(n+2)-2]+1` -/
def P8699582129863627579.Spec : Prop :=
  ∀ n, (P8699582129863627579.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P9664589800741244566

`record[(n+2)/A000002(n+3)]`
-/

namespace A022297.P9664589800741244566
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / (A000002 (n + 3) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A022297.P9664589800741244566

namespace A022297

/-- `record[(n+2)/A000002(n+3)]` -/
def P9664589800741244566.Spec : Prop :=
  ∀ n, P9664589800741244566.a n = (A022297 (n + 1) : ℚ)

end A022297

/-! ## A022297.P6153078940369457186

`eq[ceil(2*acot(n)), A000002(n+1)]`
-/

namespace A022297.P6153078940369457186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * SequenceMachineLib.acot (n : ℝ)⌉

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022297.P6153078940369457186

namespace A022297

/-- `eq[ceil(2*acot(n)), A000002(n+1)]` -/
def P6153078940369457186.Spec : Prop :=
  ∀ n, (P6153078940369457186.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P13662010754022264963

`A000007(n)+eq[1, A000002(n+1)]`
-/

namespace A022297.P13662010754022264963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A022297.P13662010754022264963

namespace A022297

/-- `A000007(n)+eq[1, A000002(n+1)]` -/
def P13662010754022264963.Spec : Prop :=
  ∀ n, P13662010754022264963.a n = A022297 (n + 1)

end A022297

/-! ## A022297.P17615398818331336231

`eq[1, A000010(a(n-1))*A000002(n+1)]` with `a(0)=0, a(1)=1`
-/

namespace A022297.P17615398818331336231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  A000010 (f2 (n - 1)).toNat * A000002 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022297.P17615398818331336231

namespace A022297

/-- `eq[1, A000010(a(n-1))*A000002(n+1)]` -/
def P17615398818331336231.Spec : Prop :=
  ∀ n, (P17615398818331336231.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P5439991960510531751

`eq[A000002(n+1), A019426(A000010(n+1))]`
-/

namespace A022297.P5439991960510531751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000002 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 (A000010 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022297.P5439991960510531751

namespace A022297

/-- `eq[A000002(n+1), A019426(A000010(n+1))]` -/
def P5439991960510531751.Spec : Prop :=
  ∀ n, (P5439991960510531751.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P4136152661621167551

`eq[1, A006928(n+1)]+1`
-/

namespace A022297.P4136152661621167551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006928 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A022297.P4136152661621167551

namespace A022297

/-- `eq[1, A006928(n+1)]+1` -/
def P4136152661621167551.Spec : Prop :=
  ∀ n, (P4136152661621167551.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P10392560414119846574

`lt[1, A049710(n+1)]+1`
-/

namespace A022297.P10392560414119846574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049710 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A022297.P10392560414119846574

namespace A022297

/-- `lt[1, A049710(n+1)]+1` -/
def P10392560414119846574.Spec : Prop :=
  ∀ n, (P10392560414119846574.a n : ℤ) = A022297 (n + 1)

end A022297

/-! ## A022297.P1895047846007144406

`lt[1, 2-a(log2(A006928(n)))]` with `a(0)=0`
-/

namespace A022297.P1895047846007144406
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  2 - f2 (SequenceMachineLib.roundAway (Real.logb 2 (A006928 n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A022297.P1895047846007144406

namespace A022297

/-- `lt[1, 2-a(log2(A006928(n)))]` -/
def P1895047846007144406.Spec : Prop :=
  ∀ n, (P1895047846007144406.a n : ℤ) = A022297 (n + 1)

end A022297

/-!
# A022298: Exactly half of first n terms of A006928 are 1's (not known to be infinite).

The programs for A022298, there is no canonical definition to state claims against.
-/

/-! ## A022298.P5078640606643561231

`2*A022299(n)`
-/

namespace A022298.P5078640606643561231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022299 n

end

end A022298.P5078640606643561231

/-! ## A022298.P13435532429363967549

`A004277(A022299(n))`
-/

namespace A022298.P13435532429363967549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A022299 n).toNat

end

end A022298.P13435532429363967549

/-! ## A022298.P14007876549317765087

`A004275(A022299(n)+1)`
-/

namespace A022298.P14007876549317765087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (A022299 n + 1).toNat

end

end A022298.P14007876549317765087

/-! ## A022298.P15037040929545000880

`A005843(A022299(n)+1)-2`
-/

namespace A022298.P15037040929545000880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A022299 n + 1).toNat - 2

end

end A022298.P15037040929545000880

/-! ## A022298.P18331999751632542087

`2*eq[A141809(3*n+2), A141809(A156243(n+1))]`
-/

namespace A022298.P18331999751632542087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141809 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141809 (A156243 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P18331999751632542087

/-! ## A022298.P1989118238085936516

`eq[1, A294448(n+1)]`
-/

namespace A022298.P1989118238085936516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022298.P1989118238085936516

/-! ## A022298.P689052780566386620

`eq[-1, A088568(n+1)]`
-/

namespace A022298.P689052780566386620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P689052780566386620

/-! ## A022298.P13456442942384335448

`eq[2, n/A156077(n+1)]`
-/

namespace A022298.P13456442942384335448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A156077 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A022298.P13456442942384335448

/-! ## A022298.P13756417899348410200

`eq[1, A074286(n+1)-n/2]`
-/

namespace A022298.P13756417899348410200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074286 (n + 1) : ℚ) - (n : ℚ) / 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A022298.P13756417899348410200

/-! ## A022298.P11880893260129180966

`eq[1, -∑[and(2, -(A000002(n+1)+1))-1]]`
-/

namespace A022298.P11880893260129180966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (-(A000002 (n + 1) + 1)) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f3 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022298.P11880893260129180966

/-! ## A022298.P2440448626373865450

`eq[A027656(n), A074286(n+1)]`
-/

namespace A022298.P2440448626373865450
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P2440448626373865450

/-! ## A022298.P2312483080426909219

`eq[A001281(n), A156077(n+1)]`
-/

namespace A022298.P2312483080426909219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P2312483080426909219

/-! ## A022298.P17210691651350377786

`eq[A006370(n), A156077(n+1)]`
-/

namespace A022298.P17210691651350377786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P17210691651350377786

/-! ## A022298.P6529659348128501778

`eq[A014682(n), A156077(n+1)]`
-/

namespace A022298.P6529659348128501778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P6529659348128501778

/-! ## A022298.P16638880826715237856

`eq[A025480(n), A156077(n+1)]`
-/

namespace A022298.P16638880826715237856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P16638880826715237856

/-! ## A022298.P12978330793705749645

`eq[A074286(n+1), A110514(n)]`
-/

namespace A022298.P12978330793705749645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P12978330793705749645

/-! ## A022298.P13868273482930023208

`eq[A074286(n+1), A131732(n)]`
-/

namespace A022298.P13868273482930023208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131732 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P13868273482930023208

/-! ## A022298.P15082874158583407295

`eq[A064680(n), A156077(n+1)]`
-/

namespace A022298.P15082874158583407295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064680 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P15082874158583407295

/-! ## A022298.P11394737710332616850

`eq[A082010(n), A156077(n+1)]`
-/

namespace A022298.P11394737710332616850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082010 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P11394737710332616850

/-! ## A022298.P7276411146106393201

`eq[A074286(n+1), A176743(n)]`
-/

namespace A022298.P7276411146106393201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176743 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022298.P7276411146106393201

/-!
# A022299: Sequence A022298 divided by 2.

The programs for A022299, there is no canonical definition to state claims against.
-/

/-! ## A022299.P18093560494806666197

`A022298(n)/2`
-/

namespace A022299.P18093560494806666197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022298 n : ℚ) / 2

end

end A022299.P18093560494806666197

/-! ## A022299.P1708183720036045228

`A014682(A022298(n))`
-/

namespace A022299.P1708183720036045228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A022298 n).toNat

end

end A022299.P1708183720036045228

/-! ## A022299.P6067256523934666995

`eq[A141809(3*n+2), A141809(A156243(n+1))]`
-/

namespace A022299.P6067256523934666995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141809 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141809 (A156243 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022299.P6067256523934666995

/-! ## A022299.P5945633318826927876

`eq[1, A294448(Δ[n²])]`
-/

namespace A022299.P5945633318826927876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022299.P5945633318826927876

/-! ## A022299.P4855762054662240757

`eq[1, A294448(n+1)]/2`
-/

namespace A022299.P4855762054662240757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℚ) / 2

end

end A022299.P4855762054662240757

/-! ## A022299.P3054876543286267562

`eq[1, -A088568(2*n+1)]`
-/

namespace A022299.P3054876543286267562
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A088568 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022299.P3054876543286267562

/-! ## A022299.P7532124987856008466

`eq[2, A294448(2*n+1)+1]`
-/

namespace A022299.P7532124987856008466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294448 (2 * n + 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022299.P7532124987856008466

/-! ## A022299.P848437571632271931

`eq[1, A074286(2*n+1)-n]`
-/

namespace A022299.P848437571632271931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (2 * n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022299.P848437571632271931

/-! ## A022299.P10757428721935083589

`eq[2, A216345(2*(n+1))-(3*n+1)]`
-/

namespace A022299.P10757428721935083589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216345 (2 * (n + 1)) - (3 * n + 1 : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A022299.P10757428721935083589

/-! ## A022299.P8060074774170811709

`A001281(A022298(n))`
-/

namespace A022299.P8060074774170811709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A022298 n).toNat

end

end A022299.P8060074774170811709

/-! ## A022299.P1886304888382643919

`eq[A057428(n), A088568(2*n+1)]`
-/

namespace A022299.P1886304888382643919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A022299.P1886304888382643919

/-! ## A022299.P18219537008495939438

`eq[A027656(n), A074286(n+1)]/2`
-/

namespace A022299.P18219537008495939438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P18219537008495939438

/-! ## A022299.P7556385939862430091

`eq[A057428(n), A088568(n+1)]/2`
-/

namespace A022299.P7556385939862430091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P7556385939862430091

/-! ## A022299.P15159095967770409996

`eq[A062157(n), A088568(n+1)]/2`
-/

namespace A022299.P15159095967770409996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088568 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P15159095967770409996

/-! ## A022299.P2139618705433277647

`eq[A001281(n), A156077(n+1)]/2`
-/

namespace A022299.P2139618705433277647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P2139618705433277647

/-! ## A022299.P14795362841534009155

`eq[A006370(n), A156077(n+1)]/2`
-/

namespace A022299.P14795362841534009155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P14795362841534009155

/-! ## A022299.P3976794556598425671

`eq[A014682(n), A156077(n+1)]/2`
-/

namespace A022299.P3976794556598425671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P3976794556598425671

/-! ## A022299.P3617799620842932176

`eq[A025480(n), A156077(n+1)]/2`
-/

namespace A022299.P3617799620842932176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156077 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P3617799620842932176

/-! ## A022299.P2927621472079006091

`eq[A074286(n+1), A110514(n)]/2`
-/

namespace A022299.P2927621472079006091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110514 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P2927621472079006091

/-! ## A022299.P13472010649788413352

`eq[A074286(n+1), A131732(n)]/2`
-/

namespace A022299.P13472010649788413352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074286 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131732 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℚ) / 2

end

end A022299.P13472010649788413352

