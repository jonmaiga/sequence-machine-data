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
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C051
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
import Seq.B001.C012
import Seq.B001.C013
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
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A219200: Number of partitions of n into 6 distinct primes.

The programs for A219200, there is no canonical definition to state claims against.
-/

/-! ## A219200.P16872916845994524695

`A341978(n)-A326291(A311176(n))`
-/

namespace A219200.P16872916845994524695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341978 (n + 42) - A326291 (A311176 n).toNat

end

end A219200.P16872916845994524695

/-! ## A219200.P11313003774600107383

`A071662(A341978(n)%A049344(n+5))`
-/

namespace A219200.P11313003774600107383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071662 (Int.tmod (A341978 (n + 42)) (A049344 (n + 5))).toNat

end

end A219200.P11313003774600107383

/-! ## A219200.P8938517510093925882

`A072796(A341978(n))-A185284(A341950(n+7))`
-/

namespace A219200.P8938517510093925882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072796 (A341978 (n + 42)).toNat - A185284 (A341950 (n + 7)).toNat

end

end A219200.P8938517510093925882

/-! ## A219200.P3931921167387948729

`A348616(A085593(n+4))`
-/

namespace A219200.P3931921167387948729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348616 (A085593 (n + 4)).toNat

end

end A219200.P3931921167387948729

/-!
# A219201: Number of partitions of n into 7 distinct primes.

The programs for A219201, there is no canonical definition to state claims against.
-/

/-! ## A219201.P5993049295725621185

`A145569(A341979(n))-A025469(A157278(n))`
-/

namespace A219201.P5993049295725621185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145569 (A341979 (n + 59)).toNat - A025469 (A157278 n).toNat

end

end A219201.P5993049295725621185

/-! ## A219201.P6834765920999934218

`A341979(n)-A156776(A331927(n+2))`
-/

namespace A219201.P6834765920999934218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341979 (n + 59) - A156776 (A331927 (n + 2)).toNat

end

end A219201.P6834765920999934218

/-! ## A219201.P12734736025216751682

`A341979(n)-A025466(A107862(n))`
-/

namespace A219201.P12734736025216751682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341979 (n + 59) - A025466 (A107862 n).toNat

end

end A219201.P12734736025216751682

/-! ## A219201.P2821129694717706579

`A341979(A055645(n))`
-/

namespace A219201.P2821129694717706579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341979 ((A055645 n).toNat + 59)

end

end A219201.P2821129694717706579

/-!
# A219202: Number of partitions of n into 8 distinct primes.

The programs for A219202, there is no canonical definition to state claims against.
-/

/-! ## A219202.P2337524589220635063

`A341980(n)-A341995(A031125(n))`
-/

namespace A219202.P2337524589220635063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341980 (n + 78) - A341995 (A031125 n).toNat

end

end A219202.P2337524589220635063

/-! ## A219202.P1429577786786393759

`A341980(n)-A341995(A001296(n))`
-/

namespace A219202.P1429577786786393759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341980 (n + 78) - A341995 (A001296 n).toNat

end

end A219202.P1429577786786393759

/-! ## A219202.P11633911753266637891

`A341980(n)-A267142(A270613(n+1))`
-/

namespace A219202.P11633911753266637891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341980 (n + 78) - A267142 (A270613 (n + 1)).toNat

end

end A219202.P11633911753266637891

/-! ## A219202.P3911791634216720670

`A341980(n)-A341995(A220527(n))`
-/

namespace A219202.P3911791634216720670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341980 (n + 78) - A341995 (A220527 n).toNat

end

end A219202.P3911791634216720670

/-! ## A219202.P15833052421412725970

`A258198(A341980(n)^4)`
-/

namespace A219202.P15833052421412725970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258198 (A341980 (n + 78) ^ 4).toNat

end

end A219202.P15833052421412725970

/-!
# A219203: Number of partitions of n into 9 distinct primes.

The programs for A219203, there is no canonical definition to state claims against.
-/

/-! ## A219203.P1696588577745173506

`A341981(n)-A080339(A252278(n+1))`
-/

namespace A219203.P1696588577745173506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341981 (n + 101) - A080339 (A252278 (n + 1)).toNat

end

end A219203.P1696588577745173506

/-! ## A219203.P4603103845757451586

`A341981(n)-A185284(A072796(n))`
-/

namespace A219203.P4603103845757451586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341981 (n + 101) - A185284 (A072796 n).toNat

end

end A219203.P4603103845757451586

/-! ## A219203.P13396592683934655879

`A341981(n)-A185284(A219199(2*n+1))`
-/

namespace A219203.P13396592683934655879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341981 (n + 101) - A185284 (A219199 (2 * n + 1 + 28)).toNat

end

end A219203.P13396592683934655879

/-! ## A219203.P2896792620237427181

`A333816(A281366(n+1))`
-/

namespace A219203.P2896792620237427181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333816 (A281366 (n + 1)).toNat

end

end A219203.P2896792620237427181

/-!
# A219204: Number of partitions of n into 10 distinct primes.

The programs for A219204, there is no canonical definition to state claims against.
-/

/-! ## A219204.P1613632126633330192

`and(A037393(n+1), A386585(A337603(n)))`
-/

namespace A219204.P1613632126633330192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A037393 (n + 1)) (A386585 (A337603 n).toNat)

end

end A219204.P1613632126633330192

/-! ## A219204.P16676228656951579563

`A355836(A355798(n+1))%A034444(3*n+4)`
-/

namespace A219204.P16676228656951579563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A355836 (A355798 (n + 1)).toNat) (A034444 (3 * n + 4))

end

end A219204.P16676228656951579563

/-! ## A219204.P2805124553561531847

`A269248(A035263(3*n+5)*A140113(2*n+5))`
-/

namespace A219204.P2805124553561531847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269248 (A035263 (3 * n + 5) * A140113 (2 * n + 5)).toNat

end

end A219204.P2805124553561531847

/-! ## A219204.P3510742141842065961

`val(A050360(A184284(n+1)), A067824(n+5))`
-/

namespace A219204.P3510742141842065961
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A050360 (A184284 (n + 1)).toNat).toNat (A067824 (n + 5)).toNat

end

end A219204.P3510742141842065961

/-! ## A219204.P17032272903617939398

`val(A181819(A239405(n+1)), A000005(n+5))`
-/

namespace A219204.P17032272903617939398
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A181819 (A239405 (n + 1)).toNat).toNat (A000005 (n + 5)).toNat

end

end A219204.P17032272903617939398

/-!
# A219205: a(n) = 3^(n-1)*(3^n - 1), n >= 0.

The programs for A219205, the canonical program `A219205.P207959306587260918` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219205 has offset 0).

The definition of A219205 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^(n-1)*(3^n-1)` (program `A219205.P4294908918251166056`, by `A219205.P4294908918251166056.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219205.P1658422433601163296

`ogf(2x/(1-12x+27x^2))`
-/

namespace A219205.P1658422433601163296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -12, 27] n

end

end A219205.P1658422433601163296

namespace A219205

/-- `ogf(2x/(1-12x+27x^2))` -/
def P1658422433601163296.Spec : Prop :=
  ∀ n, P1658422433601163296.a n = A219205 n

/-- Found by the tactic `generating_function`. -/
theorem P1658422433601163296.correct : P1658422433601163296.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219205, Nat.add_sub_cancel, A219205.P1658422433601163296.a, A219205.P207959306587260918.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A219205

/-! ## A219205.P4294908918251166056

`3^(n-1)*(3^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A219205.P4294908918251166056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((3 ^ n : ℤ) - 1 : ℚ)

end

end A219205.P4294908918251166056

namespace A219205

/-- `3^(n-1)*(3^n-1)` -/
def P4294908918251166056.Spec : Prop :=
  ∀ n, P4294908918251166056.a n = (A219205 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P4294908918251166056.correct : P4294908918251166056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A219205, Nat.add_sub_cancel, A219205.P4294908918251166056.a, A219205.P207959306587260918.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A219205, Nat.add_sub_cancel, A219205.P4294908918251166056.a, A219205.P207959306587260918.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A219205

/-! ## A219205.P207959306587260918

`12*a(n-1)-27*a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219205

/-- `12*a(n-1)-27*a(n-2)` -/
def P207959306587260918.Spec : Prop :=
  ∀ n, P207959306587260918.a n = A219205 n

theorem P207959306587260918.correct : P207959306587260918.Spec := by
  intro n
  simp only [A219205]

end A219205

/-! ## A219205.P8191045697024097903

`lcm(3^n-1, floor(3^(n-1)))`
-/

namespace A219205.P8191045697024097903
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((3 ^ n : ℤ) - 1) ⌊(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A219205.P8191045697024097903

namespace A219205

/-- `lcm(3^n-1, floor(3^(n-1)))` -/
def P8191045697024097903.Spec : Prop :=
  ∀ n, (P8191045697024097903.a n : ℤ) = A219205 n

end A219205

/-! ## A219205.P2799749264359836485

`abs(record[-(-3)^n])-ceil(3^(n-1))`
-/

namespace A219205.P2799749264359836485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((-3) ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)| - ⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉

end

end A219205.P2799749264359836485

namespace A219205

/-- `abs(record[-(-3)^n])-ceil(3^(n-1))` -/
def P2799749264359836485.Spec : Prop :=
  ∀ n, P2799749264359836485.a n = A219205 n

end A219205

/-! ## A219205.P4987656583985701095

`sqrt(3)^record[lcm(2, n)]-ceil(3^(n-1))`
-/

namespace A219205.P4987656583985701095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 : ℝ) ^ f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (⌈(3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ)

end

end A219205.P4987656583985701095

namespace A219205

/-- `sqrt(3)^record[lcm(2, n)]-ceil(3^(n-1))` -/
def P4987656583985701095.Spec : Prop :=
  ∀ n, P4987656583985701095.a n = (A219205 n : ℝ)

end A219205

/-! ## A219205.P14091081670006397150

`A122006(Δ[n²])`
-/

namespace A219205.P14091081670006397150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122006 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A219205.P14091081670006397150

namespace A219205

/-- `A122006(Δ[n²])` -/
def P14091081670006397150.Spec : Prop :=
  ∀ n, P14091081670006397150.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14091081670006397150.correct : P14091081670006397150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P14091081670006397150.f1, A219205.P14091081670006397150.a, A219205.P207959306587260918.a] [A122006, A122006.P8887755279537965619.a]

end A219205

/-! ## A219205.P15175669842111065649

`A122007(Δ[n²])`
-/

namespace A219205.P15175669842111065649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122007 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A219205.P15175669842111065649

namespace A219205

/-- `A122007(Δ[n²])` -/
def P15175669842111065649.Spec : Prop :=
  ∀ n, P15175669842111065649.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15175669842111065649.correct : P15175669842111065649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P15175669842111065649.f1, A219205.P15175669842111065649.a, A219205.P207959306587260918.a] [A122007, A122007.P7515375071099048773.a]

end A219205

/-! ## A219205.P18039940767658438938

`A094388(2*n)-A094388(n)`
-/

namespace A219205.P18039940767658438938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 (2 * n) - A094388 n

end

end A219205.P18039940767658438938

namespace A219205

/-- `A094388(2*n)-A094388(n)` -/
def P18039940767658438938.Spec : Prop :=
  ∀ n, P18039940767658438938.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18039940767658438938.correct : P18039940767658438938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P18039940767658438938.a, A219205.P207959306587260918.a] [A094388, A094388.P16914362371361978954.a]

end A219205

/-! ## A219205.P380464985400867183

`A133494(2*n)-A133494(n)`
-/

namespace A219205.P380464985400867183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133494 (2 * n) - A133494 n

end

end A219205.P380464985400867183

namespace A219205

/-- `A133494(2*n)-A133494(n)` -/
def P380464985400867183.Spec : Prop :=
  ∀ n, P380464985400867183.a n = A219205 n

end A219205

/-! ## A219205.P9162193301400277920

`A140429(2*n)-A140429(n)`
-/

namespace A219205.P9162193301400277920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140429 (2 * n) - A140429 n

end

end A219205.P9162193301400277920

namespace A219205

/-- `A140429(2*n)-A140429(n)` -/
def P9162193301400277920.Spec : Prop :=
  ∀ n, P9162193301400277920.a n = A219205 n

end A219205

/-! ## A219205.P1405472613293422675

`A155734(2*n)-A155734(n)`
-/

namespace A219205.P1405472613293422675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155734 (2 * n) - A155734 n

end

end A219205.P1405472613293422675

namespace A219205

/-- `A155734(2*n)-A155734(n)` -/
def P1405472613293422675.Spec : Prop :=
  ∀ n, P1405472613293422675.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1405472613293422675.correct : P1405472613293422675.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P1405472613293422675.a, A219205.P207959306587260918.a] [A155734, A155734.P8046281951794478413.a]

end A219205

/-! ## A219205.P16782352699185455043

`A122008(2*n+1)-A000244(n)`
-/

namespace A219205.P16782352699185455043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122008 (2 * n + 1) - A000244 n

end

end A219205.P16782352699185455043

namespace A219205

/-- `A122008(2*n+1)-A000244(n)` -/
def P16782352699185455043.Spec : Prop :=
  ∀ n, P16782352699185455043.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16782352699185455043.correct : P16782352699185455043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P16782352699185455043.a, A219205.P207959306587260918.a] [A000244, A000244.P17162167222172810417.a, A122008, A122008.P7682969925366346587.a]

end A219205

/-! ## A219205.P639395575484776089

`A167993(2*n)+A167993(2*n)`
-/

namespace A219205.P639395575484776089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167993 (2 * n) + A167993 (2 * n)

end

end A219205.P639395575484776089

namespace A219205

/-- `A167993(2*n)+A167993(2*n)` -/
def P639395575484776089.Spec : Prop :=
  ∀ n, P639395575484776089.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P639395575484776089.correct : P639395575484776089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P639395575484776089.a, A219205.P207959306587260918.a] [A167993, A167993.P5991641104029034736.a]

end A219205

/-! ## A219205.P13358989632622912004

`A122008(2*n+1)-A038754(2*n)`
-/

namespace A219205.P13358989632622912004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122008 (2 * n + 1) - A038754 (2 * n)

end

end A219205.P13358989632622912004

namespace A219205

/-- `A122008(2*n+1)-A038754(2*n)` -/
def P13358989632622912004.Spec : Prop :=
  ∀ n, P13358989632622912004.a n = A219205 n

end A219205

/-! ## A219205.P13310515678783203239

`A122008(2*n+1)-A254006(2*n)`
-/

namespace A219205.P13310515678783203239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122008 (2 * n + 1) - A254006 (2 * n)

end

end A219205.P13310515678783203239

namespace A219205

/-- `A122008(2*n+1)-A254006(2*n)` -/
def P13310515678783203239.Spec : Prop :=
  ∀ n, P13310515678783203239.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13310515678783203239.correct : P13310515678783203239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P13310515678783203239.a, A219205.P207959306587260918.a] [A122008, A122008.P7682969925366346587.a, A254006, A254006.P8582869198979241148.a]

end A219205

/-! ## A219205.P2861748324710486914

`A122008(2*n+1)-A182522(2*n+1)`
-/

namespace A219205.P2861748324710486914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122008 (2 * n + 1) - A182522 (2 * n + 1)

end

end A219205.P2861748324710486914

namespace A219205

/-- `A122008(2*n+1)-A182522(2*n+1)` -/
def P2861748324710486914.Spec : Prop :=
  ∀ n, P2861748324710486914.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2861748324710486914.correct : P2861748324710486914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P2861748324710486914.a, A219205.P207959306587260918.a] [A122008, A122008.P7682969925366346587.a, A182522, A182522.P14682687547002529594.a]

end A219205

/-! ## A219205.P4345772519576581539

`A102518(n)-(A094556(n)+A094554(n))`
-/

namespace A219205.P4345772519576581539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102518 n - (A094556 n + A094554 n)

end

end A219205.P4345772519576581539

namespace A219205

/-- `A102518(n)-(A094556(n)+A094554(n))` -/
def P4345772519576581539.Spec : Prop :=
  ∀ n, P4345772519576581539.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4345772519576581539.correct : P4345772519576581539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P4345772519576581539.a, A219205.P207959306587260918.a] [A094554, A094554.P7525047639029798190.a, A094556, A094556.P13218273102776200029.a, A102518, A102518.P534865779481100969.a]

end A219205

/-! ## A219205.P15127688002820596187

`A003462(n)+A003462(n)*A154992(n+1)`
-/

namespace A219205.P15127688002820596187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + A003462 n * A154992 (n + 1)

end

end A219205.P15127688002820596187

namespace A219205

/-- `A003462(n)+A003462(n)*A154992(n+1)` -/
def P15127688002820596187.Spec : Prop :=
  ∀ n, P15127688002820596187.a n = A219205 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15127688002820596187.correct : P15127688002820596187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219205] [A219205.P15127688002820596187.a, A219205.P207959306587260918.a] [A003462, A003462.P13985754852886705544.a, A154992, A154992.P16188601840061605728.a]

end A219205

/-! ## A219205.P15140199008695093725

`A102518(n)-A102518(n)/A140429(n+1)`
-/

namespace A219205.P15140199008695093725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102518 n : ℚ) - (A102518 n : ℚ) / (A140429 (n + 1) : ℚ)

end

end A219205.P15140199008695093725

namespace A219205

/-- `A102518(n)-A102518(n)/A140429(n+1)` -/
def P15140199008695093725.Spec : Prop :=
  ∀ n, P15140199008695093725.a n = (A219205 n : ℚ)

end A219205

/-!
# A219206: Triangle, read by rows, where T(n,k) = binomial(n,k)^k for n>=0, k=0..n.

The programs for A219206, the canonical program `A219206.P11912106487676912625` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219206 has offset 0).

The definition of A219206 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))^col(n)` (program `A219206.P11912106487676912625`, by `A219206.P11912106487676912625.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219206.P11912106487676912625

`C(row(n), col(n))^col(n)`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219206

/-- `C(row(n), col(n))^col(n)` -/
def P11912106487676912625.Spec : Prop :=
  ∀ n, (P11912106487676912625.a n : ℤ) = A219206 n

theorem P11912106487676912625.correct : P11912106487676912625.Spec := by
  intro n
  simp only [A219206]

end A219206

/-! ## A219206.P3827672330558126836

`Δ[T(n-1,k)-T(n-1,k-1)]^col(n)` with `a(0)=1, a(1)=0`
-/

namespace A219206.P3827672330558126836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  SequenceMachineLib.triUp f1 n - SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ SequenceMachineLib.triCol n

end

end A219206.P3827672330558126836

namespace A219206

/-- `Δ[T(n-1,k)-T(n-1,k-1)]^col(n)` -/
def P3827672330558126836.Spec : Prop :=
  ∀ n, P3827672330558126836.a n = A219206 n

end A219206

/-! ## A219206.P4954497210491915055

`A007318(n)^col(n)`
-/

namespace A219206.P4954497210491915055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n ^ SequenceMachineLib.triCol n

end

end A219206.P4954497210491915055

namespace A219206

/-- `A007318(n)^col(n)` -/
def P4954497210491915055.Spec : Prop :=
  ∀ n, P4954497210491915055.a n = A219206 n

/-- Found by the tactic `unfold_references`. -/
theorem P4954497210491915055.correct : P4954497210491915055.Spec := by
  intro n
  simp only [A219206, Nat.add_sub_cancel, A219206.P4954497210491915055.a, A219206.P11912106487676912625.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A219206

/-! ## A219206.P1003144901354950279

`A091918(n)^col(n)`
-/

namespace A219206.P1003144901354950279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091918 n ^ SequenceMachineLib.triCol n

end

end A219206.P1003144901354950279

namespace A219206

/-- `A091918(n)^col(n)` -/
def P1003144901354950279.Spec : Prop :=
  ∀ n, P1003144901354950279.a n = A219206 n

end A219206

/-! ## A219206.P4513297020843655290

`A132749(n)^col(n)`
-/

namespace A219206.P4513297020843655290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132749 n ^ SequenceMachineLib.triCol n

end

end A219206.P4513297020843655290

namespace A219206

/-- `A132749(n)^col(n)` -/
def P4513297020843655290.Spec : Prop :=
  ∀ n, P4513297020843655290.a n = A219206 n

end A219206

/-! ## A219206.P12621050320874920812

`A135227(n)^col(n)`
-/

namespace A219206.P12621050320874920812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135227 n ^ SequenceMachineLib.triCol n

end

end A219206.P12621050320874920812

namespace A219206

/-- `A135227(n)^col(n)` -/
def P12621050320874920812.Spec : Prop :=
  ∀ n, P12621050320874920812.a n = A219206 n

end A219206

/-! ## A219206.P8708704151876987894

`A183154(n)^col(n)`
-/

namespace A219206.P8708704151876987894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183154 n ^ SequenceMachineLib.triCol n

end

end A219206.P8708704151876987894

namespace A219206

/-- `A183154(n)^col(n)` -/
def P8708704151876987894.Spec : Prop :=
  ∀ n, P8708704151876987894.a n = A219206 n

end A219206

/-! ## A219206.P16714799133040086112

`A206735(n)^col(n)`
-/

namespace A219206.P16714799133040086112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206735 n ^ SequenceMachineLib.triCol n

end

end A219206.P16714799133040086112

namespace A219206

/-- `A206735(n)^col(n)` -/
def P16714799133040086112.Spec : Prop :=
  ∀ n, P16714799133040086112.a n = A219206 n

end A219206

/-! ## A219206.P4125462733352409077

`abs(A117440(n))^col(n)`
-/

namespace A219206.P4125462733352409077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n| ^ SequenceMachineLib.triCol n

end

end A219206.P4125462733352409077

namespace A219206

/-- `abs(A117440(n))^col(n)` -/
def P4125462733352409077.Spec : Prop :=
  ∀ n, P4125462733352409077.a n = A219206 n

end A219206

/-! ## A219206.P14968302611154988538

`abs(A130595(n))^col(n)`
-/

namespace A219206.P14968302611154988538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| ^ SequenceMachineLib.triCol n

end

end A219206.P14968302611154988538

namespace A219206

/-- `abs(A130595(n))^col(n)` -/
def P14968302611154988538.Spec : Prop :=
  ∀ n, P14968302611154988538.a n = A219206 n

end A219206

/-! ## A219206.P17489657156554417796

`Δ[A102363(n)]^col(n)`
-/

namespace A219206.P17489657156554417796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ SequenceMachineLib.triCol n

end

end A219206.P17489657156554417796

namespace A219206

/-- `Δ[A102363(n)]^col(n)` -/
def P17489657156554417796.Spec : Prop :=
  ∀ n, P17489657156554417796.a n = A219206 n

end A219206

/-! ## A219206.P4080760995879832209

`(A014473(n)+1)^col(n)`
-/

namespace A219206.P4080760995879832209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) ^ SequenceMachineLib.triCol n

end

end A219206.P4080760995879832209

namespace A219206

/-- `(A014473(n)+1)^col(n)` -/
def P4080760995879832209.Spec : Prop :=
  ∀ n, P4080760995879832209.a n = A219206 n

end A219206

/-! ## A219206.P14277994273608306367

`abs(A154926(n+1))^col(n)`
-/

namespace A219206.P14277994273608306367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A154926 (n + 1)| ^ SequenceMachineLib.triCol n

end

end A219206.P14277994273608306367

namespace A219206

/-- `abs(A154926(n+1))^col(n)` -/
def P14277994273608306367.Spec : Prop :=
  ∀ n, P14277994273608306367.a n = A219206 n

end A219206

/-! ## A219206.P14828510720811584132

`abs(2-A173740(n))^col(n)`
-/

namespace A219206.P14828510720811584132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A173740 n| ^ SequenceMachineLib.triCol n

end

end A219206.P14828510720811584132

namespace A219206

/-- `abs(2-A173740(n))^col(n)` -/
def P14828510720811584132.Spec : Prop :=
  ∀ n, P14828510720811584132.a n = A219206 n

end A219206

/-! ## A219206.P10901169306540035016

`A007318(n)*A102480(n)`
-/

namespace A219206.P10901169306540035016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A102480 n

end

end A219206.P10901169306540035016

namespace A219206

/-- `A007318(n)*A102480(n)` -/
def P10901169306540035016.Spec : Prop :=
  ∀ n, P10901169306540035016.a n = A219206 n

end A219206

/-! ## A219206.P9369159291926362693

`A007318(n)^A002262(n)`
-/

namespace A219206.P9369159291926362693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) ^ (A002262 n : ℤ)

end

end A219206.P9369159291926362693

namespace A219206

/-- `A007318(n)^A002262(n)` -/
def P9369159291926362693.Spec : Prop :=
  ∀ n, P9369159291926362693.a n = (A219206 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9369159291926362693.correct : P9369159291926362693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219206] [A219206.P9369159291926362693.a, A219206.P11912106487676912625.a] [A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a]

end A219206

/-! ## A219206.P14761110655007860271

`A007318(n)^A191532(n)`
-/

namespace A219206.P14761110655007860271
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) ^ (A191532 n : ℤ)

end

end A219206.P14761110655007860271

namespace A219206

/-- `A007318(n)^A191532(n)` -/
def P14761110655007860271.Spec : Prop :=
  ∀ n, P14761110655007860271.a n = (A219206 n : ℚ)

end A219206

/-! ## A219206.P7987912508800153612

`abs(A102480(n)*A108086(n))`
-/

namespace A219206.P7987912508800153612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A102480 n * A108086 n|

end

end A219206.P7987912508800153612

namespace A219206

/-- `abs(A102480(n)*A108086(n))` -/
def P7987912508800153612.Spec : Prop :=
  ∀ n, P7987912508800153612.a n = A219206 n

end A219206

/-! ## A219206.P11263152437276714821

`abs(A102480(n)*A130595(n))`
-/

namespace A219206.P11263152437276714821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A102480 n * A130595 n|

end

end A219206.P11263152437276714821

namespace A219206

/-- `abs(A102480(n)*A130595(n))` -/
def P11263152437276714821.Spec : Prop :=
  ∀ n, P11263152437276714821.a n = A219206 n

end A219206

/-! ## A219206.P13403376026579239765

`abs(A091917(n)^A002262(n))`
-/

namespace A219206.P13403376026579239765
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A091917 n : ℚ) ^ (A002262 n : ℤ)|

end

end A219206.P13403376026579239765

namespace A219206

/-- `abs(A091917(n)^A002262(n))` -/
def P13403376026579239765.Spec : Prop :=
  ∀ n, P13403376026579239765.a n = (A219206 n : ℚ)

end A219206

/-!
# A219207: Triangle, read by rows, where T(n,k) = binomial(n,k)^(k+1) for n>=0, k=0..n.

The programs for A219207, the canonical program `A219207.P10531584612181586956` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219207 has offset 0).

The definition of A219207 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))^(col(n)+1)` (program `A219207.P10531584612181586956`, by `A219207.P10531584612181586956.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A219207.P10531584612181586956

`C(row(n), col(n))^(col(n)+1)`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219207

/-- `C(row(n), col(n))^(col(n)+1)` -/
def P10531584612181586956.Spec : Prop :=
  ∀ n, (P10531584612181586956.a n : ℤ) = A219207 n

theorem P10531584612181586956.correct : P10531584612181586956.Spec := by
  intro n
  simp only [A219207]

end A219207

/-! ## A219207.P12539105735452949475

`C(row(n), col(n))^col(1+n)`
-/

namespace A219207.P12539105735452949475
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) ^ SequenceMachineLib.triCol (1 + n)

end

end A219207.P12539105735452949475

namespace A219207

/-- `C(row(n), col(n))^col(1+n)` -/
def P12539105735452949475.Spec : Prop :=
  ∀ n, (P12539105735452949475.a n : ℤ) = A219207 n

end A219207

/-! ## A219207.P15002033665312407433

`C(row(n), col(n))^col(n)*C(row(n), col(n))`
-/

namespace A219207.P15002033665312407433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) ^ SequenceMachineLib.triCol n * Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n)

end

end A219207.P15002033665312407433

namespace A219207

/-- `C(row(n), col(n))^col(n)*C(row(n), col(n))` -/
def P15002033665312407433.Spec : Prop :=
  ∀ n, (P15002033665312407433.a n : ℤ) = A219207 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15002033665312407433.correct : P15002033665312407433.Spec := by
  intro n
  simp only [A219207, Nat.add_sub_cancel, A219207.P15002033665312407433.a, A219207.P10531584612181586956.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A219207

/-! ## A219207.P2850193804005176196

`A007318(n)^col(1+n)`
-/

namespace A219207.P2850193804005176196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n ^ SequenceMachineLib.triCol (1 + n)

end

end A219207.P2850193804005176196

namespace A219207

/-- `A007318(n)^col(1+n)` -/
def P2850193804005176196.Spec : Prop :=
  ∀ n, P2850193804005176196.a n = A219207 n

end A219207

/-! ## A219207.P5981234931941816348

`abs(A108086(n))^(col(n)+1)`
-/

namespace A219207.P5981234931941816348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n| ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P5981234931941816348

namespace A219207

/-- `abs(A108086(n))^(col(n)+1)` -/
def P5981234931941816348.Spec : Prop :=
  ∀ n, P5981234931941816348.a n = A219207 n

end A219207

/-! ## A219207.P1868079777629214521

`abs(A117440(n))^(col(n)+1)`
-/

namespace A219207.P1868079777629214521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117440 n| ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P1868079777629214521

namespace A219207

/-- `abs(A117440(n))^(col(n)+1)` -/
def P1868079777629214521.Spec : Prop :=
  ∀ n, P1868079777629214521.a n = A219207 n

end A219207

/-! ## A219207.P6622659874600541466

`abs(A130595(n)^(col(n)+1))`
-/

namespace A219207.P6622659874600541466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n ^ (SequenceMachineLib.triCol n + 1)|

end

end A219207.P6622659874600541466

namespace A219207

/-- `abs(A130595(n)^(col(n)+1))` -/
def P6622659874600541466.Spec : Prop :=
  ∀ n, P6622659874600541466.a n = A219207 n

end A219207

/-! ## A219207.P5470061067094342867

`sqrt(A008459(n))^col(n+1)`
-/

namespace A219207.P5470061067094342867
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) ^ SequenceMachineLib.triCol (n + 1)

end

end A219207.P5470061067094342867

namespace A219207

/-- `sqrt(A008459(n))^col(n+1)` -/
def P5470061067094342867.Spec : Prop :=
  ∀ n, P5470061067094342867.a n = (A219207 n : ℝ)

end A219207

/-! ## A219207.P8827735527160298764

`Δ[A102363(n)]^(col(n)+1)`
-/

namespace A219207.P8827735527160298764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P8827735527160298764

namespace A219207

/-- `Δ[A102363(n)]^(col(n)+1)` -/
def P8827735527160298764.Spec : Prop :=
  ∀ n, P8827735527160298764.a n = A219207 n

end A219207

/-! ## A219207.P13536269037619131300

`(A014473(n)+1)^(col(n)+1)`
-/

namespace A219207.P13536269037619131300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014473 n + 1) ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P13536269037619131300

namespace A219207

/-- `(A014473(n)+1)^(col(n)+1)` -/
def P13536269037619131300.Spec : Prop :=
  ∀ n, P13536269037619131300.a n = A219207 n

end A219207

/-! ## A219207.P11726065086009160328

`A097805(comp[∑[n]])^(col(n)+1)`
-/

namespace A219207.P11726065086009160328
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P11726065086009160328

namespace A219207

/-- `A097805(comp[∑[n]])^(col(n)+1)` -/
def P11726065086009160328.Spec : Prop :=
  ∀ n, P11726065086009160328.a n = A219207 n

end A219207

/-! ## A219207.P10984334934663126908

`A135225(comp[∑[n]])^(col(n)+1)`
-/

namespace A219207.P10984334934663126908
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135225 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P10984334934663126908

namespace A219207

/-- `A135225(comp[∑[n]])^(col(n)+1)` -/
def P10984334934663126908.Spec : Prop :=
  ∀ n, P10984334934663126908.a n = A219207 n

end A219207

/-! ## A219207.P8198290337701892985

`abs(A154926(n+1))^(col(n)+1)`
-/

namespace A219207.P8198290337701892985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A154926 (n + 1)| ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P8198290337701892985

namespace A219207

/-- `abs(A154926(n+1))^(col(n)+1)` -/
def P8198290337701892985.Spec : Prop :=
  ∀ n, P8198290337701892985.a n = A219207 n

end A219207

/-! ## A219207.P10656895411613772218

`ceil(A124927(n)/2)^(col(n)+1)`
-/

namespace A219207.P10656895411613772218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A124927 n : ℚ) / 2⌉ ^ (SequenceMachineLib.triCol n + 1)

end

end A219207.P10656895411613772218

namespace A219207

/-- `ceil(A124927(n)/2)^(col(n)+1)` -/
def P10656895411613772218.Spec : Prop :=
  ∀ n, P10656895411613772218.a n = A219207 n

end A219207

/-! ## A219207.P12490393207679744017

`A008459(n)*A102480(n)`
-/

namespace A219207.P12490393207679744017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008459 n * A102480 n

end

end A219207.P12490393207679744017

namespace A219207

/-- `A008459(n)*A102480(n)` -/
def P12490393207679744017.Spec : Prop :=
  ∀ n, P12490393207679744017.a n = A219207 n

end A219207

/-! ## A219207.P5206171407310489641

`A007318(n)*A219206(n)`
-/

namespace A219207.P5206171407310489641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A219206 n

end

end A219207.P5206171407310489641

namespace A219207

/-- `A007318(n)*A219206(n)` -/
def P5206171407310489641.Spec : Prop :=
  ∀ n, P5206171407310489641.a n = A219207 n

/-- Found by the tactic `unfold_references`. -/
theorem P5206171407310489641.correct : P5206171407310489641.Spec := by
  intro n
  simp only [A219207, Nat.add_sub_cancel, A219207.P5206171407310489641.a, A219207.P10531584612181586956.a, A007318, A007318.P11755526479805562006.a, A219206, A219206.P11912106487676912625.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A219207

/-! ## A219207.P10966727029946990141

`A007318(n)^A128227(n)`
-/

namespace A219207.P10966727029946990141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007318 n : ℚ) ^ (A128227 n : ℤ)

end

end A219207.P10966727029946990141

namespace A219207

/-- `A007318(n)^A128227(n)` -/
def P10966727029946990141.Spec : Prop :=
  ∀ n, P10966727029946990141.a n = (A219207 n : ℚ)

end A219207

/-! ## A219207.P10846361416752949614

`A007318(n)²*A102480(n)`
-/

namespace A219207.P10846361416752949614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n ^ 2 * A102480 n

end

end A219207.P10846361416752949614

namespace A219207

/-- `A007318(n)²*A102480(n)` -/
def P10846361416752949614.Spec : Prop :=
  ∀ n, P10846361416752949614.a n = A219207 n

end A219207

/-! ## A219207.P15508360226586125181

`A108086(n)²*A102480(n)`
-/

namespace A219207.P15508360226586125181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108086 n ^ 2 * A102480 n

end

end A219207.P15508360226586125181

namespace A219207

/-- `A108086(n)²*A102480(n)` -/
def P15508360226586125181.Spec : Prop :=
  ∀ n, P15508360226586125181.a n = A219207 n

end A219207

/-! ## A219207.P13986002649555457475

`A130595(n)²*A102480(n)`
-/

namespace A219207.P13986002649555457475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n ^ 2 * A102480 n

end

end A219207.P13986002649555457475

namespace A219207

/-- `A130595(n)²*A102480(n)` -/
def P13986002649555457475.Spec : Prop :=
  ∀ n, P13986002649555457475.a n = A219207 n

end A219207

/-!
# A219208: Number of distinct products of all parts of all partitions of n into distinct divisors of n.

The programs for A219208, there is no canonical definition to state claims against.
-/

/-! ## A219208.P2330709108912555483

`gcd(A033630(n), A334887(n))`
-/

namespace A219208.P2330709108912555483
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A033630 n) (A334887 n)

end

end A219208.P2330709108912555483

/-! ## A219208.P5798459425728948825

`A033630(n+(A096693(n+1)*(n+1))²)`
-/

namespace A219208.P5798459425728948825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033630 ((n : ℤ) + (A096693 (n + 1) * (n + 1 : ℤ)) ^ 2).toNat

end

end A219208.P5798459425728948825

/-! ## A219208.P2603379627960667022

`C(A033630(n), A348248(3*(n+1)/2^val(n+1, 2)))`
-/

namespace A219208.P2603379627960667022
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A033630 n).toNat (A348248 (SequenceMachineLib.roundAway (3 * ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)))).toNat).toNat

end

end A219208.P2603379627960667022

/-! ## A219208.P11175765397069947928

`A033630(n)-A302047(A293569(n))`
-/

namespace A219208.P11175765397069947928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033630 n - A302047 (A293569 n).toNat

end

end A219208.P11175765397069947928

/-! ## A219208.P4121553516554652674

`A331958(A033630(n)^A331958(n))`
-/

namespace A219208.P4121553516554652674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331958 (SequenceMachineLib.roundAway ((A033630 n : ℚ) ^ (A331958 n : ℤ))).toNat

end

end A219208.P4121553516554652674

/-!
# A219209: Maximal product of all parts of a partition of n into distinct divisors of n.

The programs for A219209, there is no canonical definition to state claims against.
-/

/-! ## A219209.P12715057890461710550

`n*A323719(a(n-1)+1)²` with `a(0)=1`
-/

namespace A219209.P12715057890461710550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A323719 (a (n - 1) + 1).toNat ^ 2

end

end A219209.P12715057890461710550

/-! ## A219209.P15047533602148142078

`n*A146879(a(n-1))²` with `a(0)=1`
-/

namespace A219209.P15047533602148142078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A146879 (a (n - 1)).toNat ^ 2

end

end A219209.P15047533602148142078

/-! ## A219209.P12671792971417196490

`n*A147080(a(n-1))²` with `a(0)=1`
-/

namespace A219209.P12671792971417196490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A147080 (a (n - 1)).toNat ^ 2

end

end A219209.P12671792971417196490

/-! ## A219209.P11062444695657133440

`n*A147457(a(n-1))²` with `a(0)=1`
-/

namespace A219209.P11062444695657133440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A147457 (a (n - 1)).toNat ^ 2

end

end A219209.P11062444695657133440

/-! ## A219209.P13518173759459499708

`n*A194673(a(n-1))²` with `a(0)=1`
-/

namespace A219209.P13518173759459499708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * A194673 (a (n - 1)).toNat ^ 2

end

end A219209.P13518173759459499708

/-!
# A219210: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 n X n array.

The programs for A219210, there is no canonical definition to state claims against.
-/

/-! ## A219210.P17529041037593057979

`A219217(∑[4*n]+1)`
-/

namespace A219210.P17529041037593057979
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219210.P17529041037593057979

/-!
# A219211: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 n X 2 array.

The programs for A219211, the canonical program `A219211.P9765662742609415063` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219211 has offset 1).

The definition of A219211 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219211.P7396055043715216040

`ogf((3-12x+22x^2-23x^3+16x^4-8x^5+4x^6-x^7)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219211.P7396055043715216040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -12, 22, -23, 16, -8, 4, -1] [1, -5, 10, -10, 5, -1] n

end

end A219211.P7396055043715216040

namespace A219211

/-- `ogf((3-12x+22x^2-23x^3+16x^4-8x^5+4x^6-x^7)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P7396055043715216040.Spec : Prop :=
  ∀ n, P7396055043715216040.a n = A219211 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7396055043715216040.correct : P7396055043715216040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219211, Nat.add_sub_cancel, A219211.P7396055043715216040.a, A219211.P9765662742609415063.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show m + 3 < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219211

/-! ## A219211.P9765662742609415063

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=3, a(2)=7, a(3)=12, a(4)=21, a(5)=35, a(6)=57, a(7)=91`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219211

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P9765662742609415063.Spec : Prop :=
  ∀ n, P9765662742609415063.a n = A219211 (n + 1)

theorem P9765662742609415063.correct : P9765662742609415063.Spec := by
  intro n
  simp only [A219211, Nat.add_sub_cancel]

end A219211

/-! ## A219211.P8163358485097371546

`A219217(∑[n+1]+2)`
-/

namespace A219211.P8163358485097371546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A219211.P8163358485097371546

namespace A219211

/-- `A219217(∑[n+1]+2)` -/
def P8163358485097371546.Spec : Prop :=
  ∀ n, P8163358485097371546.a n = A219211 (n + 1)

end A219211

/-! ## A219211.P7487415969771621648

`A219915(∑[n+2])`
-/

namespace A219211.P7487415969771621648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219915 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219211.P7487415969771621648

namespace A219211

/-- `A219915(∑[n+2])` -/
def P7487415969771621648.Spec : Prop :=
  ∀ n, P7487415969771621648.a n = A219211 (n + 1)

end A219211

/-!
# A219212: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 n X 3 array.

The programs for A219212, there is no canonical definition to state claims against.
-/

/-! ## A219212.P15469712821727077383

`A219217(∑[n+2]+4)`
-/

namespace A219212.P15469712821727077383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A219212.P15469712821727077383

/-! ## A219212.P3623260746798343553

`record[A219217(n+4)/A060923(n)]`
-/

namespace A219212.P3623260746798343553
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219217 (n + 4) : ℚ) / (A060923 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219212.P3623260746798343553

/-! ## A219212.P9391456133655354587

`record[A133566(n+1)*A219217(n+4)]`
-/

namespace A219212.P9391456133655354587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133566 (n + 1) * A219217 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219212.P9391456133655354587

/-!
# A219213: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX4 array.

The programs for A219213, there is no canonical definition to state claims against.
-/

/-! ## A219213.P9139816762757539529

`A219217(∑[n+3]+7)`
-/

namespace A219213.P9139816762757539529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A219213.P9139816762757539529

/-!
# A219214: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX5 array.

The programs for A219214, there is no canonical definition to state claims against.
-/

/-! ## A219214.P16681083935363046626

`A219217(∑[round(1/acot(n))+4]+10)`
-/

namespace A219214.P16681083935363046626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)) + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (∑ j ∈ Finset.range (n + 1), f1 j + 10).toNat

end

end A219214.P16681083935363046626

/-!
# A219215: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX6 array.

The programs for A219215, there is no canonical definition to state claims against.
-/

/-! ## A219215.P1210518064643793161

`A219217(A166136(n+4))`
-/

namespace A219215.P1210518064643793161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (A166136 (n + 4)).toNat

end

end A219215.P1210518064643793161

/-! ## A219215.P10126484387768920247

`A219217(A374007(n+1))`
-/

namespace A219215.P10126484387768920247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (A374007 (n + 1)).toNat

end

end A219215.P10126484387768920247

/-!
# A219216: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal, vertical, diagonal or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX7 array.

The programs for A219216, there is no canonical definition to state claims against.
-/

/-! ## A219216.P11264517554647088905

`A219217(∑[n+7]+21-n)`
-/

namespace A219216.P11264517554647088905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219217 (∑ j ∈ Finset.range (n + 1), f1 j + 21 - n)

end

end A219216.P11264517554647088905

/-!
# A219219: Numbers k such that 2^k (mod k^2) is prime.

The programs for A219219, there is no canonical definition to state claims against.
-/

/-! ## A219219.P14636911235665280129

`eq[1, A074206(A066606(n+1))]+1`
-/

namespace A219219.P14636911235665280129
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074206 (A066606 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A219219.P14636911235665280129

/-!
# A219220: O.g.f. satisfies: A(x) = Sum_{n>=0} (n+1)^(n-1) * (n*x)^n * A(n*x)^(2*n)/n! * exp(-(n+1)*n*x*A(n*x)^2).

The programs for A219220, there is no canonical definition to state claims against.
-/

/-! ## A219220.P15530202859322786958

`A287004(A124432(n))-1`
-/

namespace A219220.P15530202859322786958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287004 (A124432 n).toNat - 1

end

end A219220.P15530202859322786958

/-!
# A219222: Numbers that can be expressed as the sum of 2 positive squares but not as the sum of 3 positive squares.

The programs for A219222, the canonical program `A219222.P15624543749608905266` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219222 has offset 1).

The definition of A219222 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1472 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219222.P15624543749608905266

`ogf((2+5x+8x^2+10x^3+13x^4+20x^5+25x^6+32x^7+37x^8+32x^9+32x^10+26x^11+40x^12+33x^13+20x^14+28x^15+2x^16)/(1-4x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219222

/-- `ogf((2+5x+8x^2+10x^3+13x^4+20x^5+25x^6+32x^7+37x^8+32x^9+32x^10+26x^11+40x^12+33x^13+20x^14+28x^15+2x^16)/(1-4x^9))` -/
def P15624543749608905266.Spec : Prop :=
  ∀ n, P15624543749608905266.a n = A219222 (n + 1)

theorem P15624543749608905266.correct : P15624543749608905266.Spec := by
  intro n
  simp only [A219222, Nat.add_sub_cancel]

end A219222

/-! ## A219222.P7455195834189354953

`∩[A000404(n+1), A000549(n+1)]`
-/

namespace A219222.P7455195834189354953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000549 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219222.P7455195834189354953

namespace A219222

/-- `∩[A000404(n+1), A000549(n+1)]` -/
def P7455195834189354953.Spec : Prop :=
  ∀ n, (P7455195834189354953.a n : ℤ) = A219222 (n + 1)

end A219222

/-! ## A219222.P17924841561154400217

`∩[A000404(n+1), A004214(n+1)]`
-/

namespace A219222.P17924841561154400217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000404 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004214 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219222.P17924841561154400217

namespace A219222

/-- `∩[A000404(n+1), A004214(n+1)]` -/
def P17924841561154400217.Spec : Prop :=
  ∀ n, (P17924841561154400217.a n : ℤ) = A219222 (n + 1)

end A219222

/-! ## A219222.P13190023398311499501

`∩[A000549(n+1), A268272(n)]`
-/

namespace A219222.P13190023398311499501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268272 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219222.P13190023398311499501

namespace A219222

/-- `∩[A000549(n+1), A268272(n)]` -/
def P13190023398311499501.Spec : Prop :=
  ∀ n, (P13190023398311499501.a n : ℤ) = A219222 (n + 1)

end A219222

/-! ## A219222.P16463507452187997477

`∩[A000549(n+1), A047222(n+1)]`
-/

namespace A219222.P16463507452187997477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000549 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047222 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A219222.P16463507452187997477

namespace A219222

/-- `∩[A000549(n+1), A047222(n+1)]` -/
def P16463507452187997477.Spec : Prop :=
  ∀ n, (P16463507452187997477.a n : ℤ) = A219222 (n + 1)

end A219222

/-!
# A219224: G.f.: exp( Sum_{n>=1} A005063(n)*x^n/n ), where A005063(n) = sum of squares of primes dividing n.

The programs for A219224, there is no canonical definition to state claims against.
-/

/-! ## A219224.P3172500350971582300

`A088370(A000110(n))+A010892(2*(n+1))`
-/

namespace A219224.P3172500350971582300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088370 (A000110 n).toNat + A010892 (2 * (n + 1))

end

end A219224.P3172500350971582300

/-!
# A219226: Number of rooted unlabeled ordered (plane) trees with 2n leaves such that i) every internal node has an even number of children and ii) every path from the root to a leaf is the same length.

The programs for A219226, there is no canonical definition to state claims against.
-/

/-! ## A219226.P9092424429245442709

`A000267(C(round(ϕ*a(n-1)), 2))` with `a(0)=0`
-/

namespace A219226.P9092424429245442709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A000267 (Nat.choose (SequenceMachineLib.roundAway (Real.goldenRatio * (a (n - 1) : ℝ))).toNat 2)

end

end A219226.P9092424429245442709

/-! ## A219226.P13737314823122381290

`∑{e}[A167747(n), A167750(#-1)]`
-/

namespace A219226.P13737314823122381290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A167750 (Nat.factorization (f1 n).natAbs p - 1)

end

end A219226.P13737314823122381290

/-! ## A219226.P7677789063113223195

`Δ[A055679(Δ[A005207(n+1)])]`
-/

namespace A219226.P7677789063113223195
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005207 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055679 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219226.P7677789063113223195

/-! ## A219226.P10759329946527864769

`A184414(a(n-1))-A250484(n)` with `a(0)=0, a(1)=1`
-/

namespace A219226.P10759329946527864769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A184414 (a (n - 1)).toNat - A250484 n

end

end A219226.P10759329946527864769

/-! ## A219226.P9740353146219090383

`A008619(A304969(n))%A051236(n+2)`
-/

namespace A219226.P9740353146219090383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008619 (A304969 n).toNat) (A051236 (n + 2))

end

end A219226.P9740353146219090383

/-!
# A219227: a(n) is the sum of n addends nested as follows: floor(f(floor(f(...(n)...)))) where f(x) = x^(1/3).

The programs for A219227, there is no canonical definition to state claims against.
-/

/-! ## A219227.P13919160252774984393

`floor(root(1+n, 3)+n)`
-/

namespace A219227.P13919160252774984393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℝ) ^ (1 / (3 : ℝ)) + (n : ℝ)⌋

end

end A219227.P13919160252774984393

/-! ## A219227.P3704513931980213557

`comp[lcm(n²+1, n)-2]`
-/

namespace A219227.P3704513931980213557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n ^ 2 + 1) n : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219227.P3704513931980213557

/-! ## A219227.P9840747085557902847

`comp[xor(1, (1+n)^3+n)]`
-/

namespace A219227.P9840747085557902847
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((1 + n) ^ 3 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A219227.P9840747085557902847

/-! ## A219227.P15982272410016089809

`fp[(n+1)^3-1]+n`
-/

namespace A219227.P15982272410016089809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + n

end

end A219227.P15982272410016089809

/-! ## A219227.P14745510095727620772

`∑[∏{e}[n+1, val(#, 3)]]+n`
-/

namespace A219227.P14745510095727620772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation (Nat.factorization (f2 n) p) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A219227.P14745510095727620772

/-! ## A219227.P15562841573475487712

`comp[Δ[C(n, 2)²]-2+n]`
-/

namespace A219227.P15562841573475487712
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - 2 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219227.P15562841573475487712

/-! ## A219227.P1167741714731477190

`comp[∑[record[∑{p}[n, #]]]*n-2]`
-/

namespace A219227.P1167741714731477190
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), p

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f2 j) * n : ℕ) : ℤ) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219227.P1167741714731477190

/-! ## A219227.P3021838540194532275

`comp[xor(n+1, n*n²)-3]`
-/

namespace A219227.P3021838540194532275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor (n + 1) (n * n ^ 2) : ℤ) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219227.P3021838540194532275

/-! ## A219227.P8463446544073724479

`∑[char[Δ[C(n, 2)²]-1]]+n`
-/

namespace A219227.P8463446544073724479
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A219227.P8463446544073724479

/-!
# A219229: G.f.: exp( Sum_{n>=1} x^n/n * Product_{k>=1} (1 + x^(n*k)*(1 + x^n)^k) ).

The programs for A219229, there is no canonical definition to state claims against.
-/

/-! ## A219229.P4852994209199768506

`A115060(A052962(n))-A300252(n+1)`
-/

namespace A219229.P4852994209199768506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115060 (A052962 n).toNat - A300252 (n + 1)

end

end A219229.P4852994209199768506

/-!
# A219230: G.f.: exp( Sum_{n>=1} x^n/n * Product_{k>=1} 1/(1 - x^(n*k)*(1 + x^n)^k) ).

The programs for A219230, there is no canonical definition to state claims against.
-/

/-! ## A219230.P8600063789306988446

`A026819(A149614(n))`
-/

namespace A219230.P8600063789306988446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026819 (A149614 n).toNat

end

end A219230.P8600063789306988446

/-! ## A219230.P6714316922223259371

`A243283(A385975(n))`
-/

namespace A219230.P6714316922223259371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (A385975 n).toNat

end

end A219230.P6714316922223259371

/-! ## A219230.P823846554640318560

`A046155(A149614(n)+1)`
-/

namespace A219230.P823846554640318560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046155 (A149614 n + 1).toNat

end

end A219230.P823846554640318560

/-!
# A219231: G.f. satisfies: A(x) = exp( Sum_{n>=1} x^n/n * Product_{k>=1} 1/(1 - x^(n*k)*A(x^n)^k) ).

The programs for A219231, there is no canonical definition to state claims against.
-/

/-! ## A219231.P10270990745128504406

`A022290(A097147(n+1))-A069787(2*n)`
-/

namespace A219231.P10270990745128504406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022290 (A097147 (n + 1)).toNat - A069787 (2 * n)

end

end A219231.P10270990745128504406

/-! ## A219231.P18303652882711512873

`A087836(A005700(n))`
-/

namespace A219231.P18303652882711512873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087836 (A005700 n).toNat

end

end A219231.P18303652882711512873

/-! ## A219231.P8718391628790504893

`A135646(A049162(n))`
-/

namespace A219231.P8718391628790504893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135646 (A049162 n).toNat

end

end A219231.P8718391628790504893

/-!
# A219232: G.f. satisfies: A(x) = exp( Sum_{n>=1} x^n/n * Product_{k>=1} (1 + x^(n*k)*A(x^n)^k) ).

The programs for A219232, there is no canonical definition to state claims against.
-/

/-! ## A219232.P11930256262637504025

`A023193(A149319(n))`
-/

namespace A219232.P11930256262637504025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023193 (A149319 n).toNat

end

end A219232.P11930256262637504025

/-! ## A219232.P1389956679269814077

`A226190(A115254(n)+1)`
-/

namespace A219232.P1389956679269814077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226190 (A115254 n + 1).toNat

end

end A219232.P1389956679269814077

/-! ## A219232.P7523668244332823502

`A092184(A130520(n))+A023193(A149878(n)-n)`
-/

namespace A219232.P7523668244332823502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092184 (A130520 n).toNat + A023193 (A149878 n - (n : ℤ)).toNat

end

end A219232.P7523668244332823502

/-!
# A219233: Alternating row sums of Riordan triangle A110162.

The programs for A219233, the canonical program `A219233.P7939076587805273033` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219233 has offset 0).

The definition of A219233 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219233.P7939076587805273033

`ogf((1-x^2)/(1+3x+x^2))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219233

/-- `ogf((1-x^2)/(1+3x+x^2))` -/
def P7939076587805273033.Spec : Prop :=
  ∀ n, P7939076587805273033.a n = A219233 n

theorem P7939076587805273033.correct : P7939076587805273033.Spec := by
  intro n
  simp only [A219233]

end A219233

/-! ## A219233.P2300097377215623333

`round((-ϕ²)^n)`
-/

namespace A219233.P2300097377215623333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((-(Real.goldenRatio ^ 2)) ^ n)

end

end A219233.P2300097377215623333

namespace A219233

/-- `round((-ϕ²)^n)` -/
def P2300097377215623333.Spec : Prop :=
  ∀ n, P2300097377215623333.a n = A219233 n

end A219233

/-! ## A219233.P9710007152520063521

`ceil((ϕ^n)²)*A033999(n)`
-/

namespace A219233.P9710007152520063521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.goldenRatio ^ n) ^ 2⌉ * A033999 n

end

end A219233.P9710007152520063521

namespace A219233

/-- `ceil((ϕ^n)²)*A033999(n)` -/
def P9710007152520063521.Spec : Prop :=
  ∀ n, P9710007152520063521.a n = A219233 n

end A219233

/-! ## A219233.P13707349836967480966

`(-1)^n*A000032(comp[2*(n+1)]+1)`
-/

namespace A219233.P13707349836967480966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A000032 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1)

end

end A219233.P13707349836967480966

namespace A219233

/-- `(-1)^n*A000032(comp[2*(n+1)]+1)` -/
def P13707349836967480966.Spec : Prop :=
  ∀ n, P13707349836967480966.a n = A219233 n

end A219233

/-! ## A219233.P6254029968940581919

`∑{#}[n, (-1)^(n-#)*C(n, #)*A355021(#)]`
-/

namespace A219233.P6254029968940581919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A355021 k : ℚ)

end

end A219233.P6254029968940581919

namespace A219233

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A355021(#)]` -/
def P6254029968940581919.Spec : Prop :=
  ∀ n, P6254029968940581919.a n = (A219233 n : ℚ)

end A219233

/-! ## A219233.P13218442385058103780

`A128052(n)*A281727(n)`
-/

namespace A219233.P13218442385058103780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128052 n * A281727 n

end

end A219233.P13218442385058103780

namespace A219233

/-- `A128052(n)*A281727(n)` -/
def P13218442385058103780.Spec : Prop :=
  ∀ n, P13218442385058103780.a n = A219233 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13218442385058103780.correct : P13218442385058103780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219233] [A219233.P13218442385058103780.a, A219233.P7939076587805273033.a] [A128052, A128052.P5404848554641062887.a, A281727, A281727.P15629082218726189506.a]

end A219233

/-! ## A219233.P7906269420644127997

`A000032(A004277(n))/(-1)^n`
-/

namespace A219233.P7906269420644127997
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (A004277 n).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A219233.P7906269420644127997

namespace A219233

/-- `A000032(A004277(n))/(-1)^n` -/
def P7906269420644127997.Spec : Prop :=
  ∀ n, P7906269420644127997.a n = (A219233 n : ℚ)

end A219233

/-! ## A219233.P9488896733890539041

`A000032(A028310(2*n))/(-1)^n`
-/

namespace A219233.P9488896733890539041
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (A028310 (2 * n)).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A219233.P9488896733890539041

namespace A219233

/-- `A000032(A028310(2*n))/(-1)^n` -/
def P9488896733890539041.Spec : Prop :=
  ∀ n, P9488896733890539041.a n = (A219233 n : ℚ)

end A219233

/-! ## A219233.P2421974532003811611

`A000032(A028310(n)+n)/(-1)^n`
-/

namespace A219233.P2421974532003811611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (A028310 n + (n : ℤ)).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A219233.P2421974532003811611

namespace A219233

/-- `A000032(A028310(n)+n)/(-1)^n` -/
def P2421974532003811611.Spec : Prop :=
  ∀ n, P2421974532003811611.a n = (A219233 n : ℚ)

end A219233

/-! ## A219233.P4214520360388606707

`A000032(2*n)/2*A176742(2*n)`
-/

namespace A219233.P4214520360388606707
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (2 * n) : ℚ) / 2 * (A176742 (2 * n) : ℚ)

end

end A219233.P4214520360388606707

namespace A219233

/-- `A000032(2*n)/2*A176742(2*n)` -/
def P4214520360388606707.Spec : Prop :=
  ∀ n, P4214520360388606707.a n = (A219233 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4214520360388606707.correct : P4214520360388606707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219233] [A219233.P4214520360388606707.a, A219233.P7939076587805273033.a] [A000032, A000032.P8352177345629330861.a, A176742, A176742.P13679403702882205445.a]

end A219233

/-! ## A219233.P257152630124624575

`A000032(2*n)/2*A100051(3*n)`
-/

namespace A219233.P257152630124624575
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000032 (2 * n) : ℚ) / 2 * (A100051 (3 * n) : ℚ)

end

end A219233.P257152630124624575

namespace A219233

/-- `A000032(2*n)/2*A100051(3*n)` -/
def P257152630124624575.Spec : Prop :=
  ∀ n, P257152630124624575.a n = (A219233 n : ℚ)

end A219233

/-! ## A219233.P16821359693856122848

`A075150(n)-A020639(A008864(n+1))`
-/

namespace A219233.P16821359693856122848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075150 n - A020639 (A008864 (n + 1)).toNat

end

end A219233.P16821359693856122848

namespace A219233

/-- `A075150(n)-A020639(A008864(n+1))` -/
def P16821359693856122848.Spec : Prop :=
  ∀ n, P16821359693856122848.a n = A219233 n

end A219233

/-! ## A219233.P7466570153064255149

`A075150(n)-A020639(A031166(n+1))`
-/

namespace A219233.P7466570153064255149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075150 n - A020639 (A031166 (n + 1)).toNat

end

end A219233.P7466570153064255149

namespace A219233

/-- `A075150(n)-A020639(A031166(n+1))` -/
def P7466570153064255149.Spec : Prop :=
  ∀ n, P7466570153064255149.a n = A219233 n

end A219233

/-! ## A219233.P1389639647751404779

`A075150(n)-A092067(A151799(n+3))`
-/

namespace A219233.P1389639647751404779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075150 n - A092067 (A151799 (n + 3)).toNat

end

end A219233.P1389639647751404779

namespace A219233

/-- `A075150(n)-A092067(A151799(n+3))` -/
def P1389639647751404779.Spec : Prop :=
  ∀ n, P1389639647751404779.a n = A219233 n

end A219233

/-! ## A219233.P15355954258500227395

`(A000035(n+1)-A000035(n))*A169985(2*n)`
-/

namespace A219233.P15355954258500227395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 (n + 1) - A000035 n) * A169985 (2 * n)

end

end A219233.P15355954258500227395

namespace A219233

/-- `(A000035(n+1)-A000035(n))*A169985(2*n)` -/
def P15355954258500227395.Spec : Prop :=
  ∀ n, P15355954258500227395.a n = A219233 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15355954258500227395.correct : P15355954258500227395.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219233] [A219233.P15355954258500227395.a, A219233.P7939076587805273033.a] [A000035, A000035.P2023072528413494694.a, A169985, A169985.P6149354836751180711.a]

end A219233

/-! ## A219233.P4417271251867941425

`(A000035(n+1)-A000035(n))*A169986(2*n)`
-/

namespace A219233.P4417271251867941425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 (n + 1) - A000035 n) * A169986 (2 * n)

end

end A219233.P4417271251867941425

namespace A219233

/-- `(A000035(n+1)-A000035(n))*A169986(2*n)` -/
def P4417271251867941425.Spec : Prop :=
  ∀ n, P4417271251867941425.a n = A219233 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4417271251867941425.correct : P4417271251867941425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219233] [A219233.P4417271251867941425.a, A219233.P7939076587805273033.a] [A000035, A000035.P2023072528413494694.a, A169986, A169986.P10622536737824008834.a]

end A219233

/-! ## A219233.P11797495262359830836

`(A163805(2*n)-A000032(2*n))*A163805(2*n+1)`
-/

namespace A219233.P11797495262359830836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A163805 (2 * n) - A000032 (2 * n)) * A163805 (2 * n + 1)

end

end A219233.P11797495262359830836

namespace A219233

/-- `(A163805(2*n)-A000032(2*n))*A163805(2*n+1)` -/
def P11797495262359830836.Spec : Prop :=
  ∀ n, P11797495262359830836.a n = A219233 n

end A219233

/-! ## A219233.P11650283859188924463

`A110168(∑[n])`
-/

namespace A219233.P11650283859188924463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110168 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219233.P11650283859188924463

namespace A219233

/-- `A110168(∑[n])` -/
def P11650283859188924463.Spec : Prop :=
  ∀ n, P11650283859188924463.a n = A219233 n

end A219233

/-! ## A219233.P1818107966130872213

`A075150(n)-A178815(n+1)`
-/

namespace A219233.P1818107966130872213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075150 n - A178815 (n + 1)

end

end A219233.P1818107966130872213

namespace A219233

/-- `A075150(n)-A178815(n+1)` -/
def P1818107966130872213.Spec : Prop :=
  ∀ n, P1818107966130872213.a n = A219233 n

end A219233

/-!
# A219238: Coefficient table for the first differences of table A047971: Coefficients of the difference of Gauss polynomials [n+3,3]_q - [n+2,3]_q.

The programs for A219238, the canonical program `A219238.P3363625506201266281` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219238 has offset 0).

The definition of A219238 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 117 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219238.P3363625506201266281

`ceil(A178952(3*(n+1))/6)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A219238

/-- `ceil(A178952(3*(n+1))/6)` -/
def P3363625506201266281.Spec : Prop :=
  ∀ n, P3363625506201266281.a n = A219238 n

theorem P3363625506201266281.correct : P3363625506201266281.Spec := by
  intro n
  simp only [A219238]

end A219238

/-! ## A219238.P11812853824684968044

`A203905(record[A211343(2*n+1)])`
-/

namespace A219238.P11812853824684968044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211343 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203905 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A219238.P11812853824684968044

namespace A219238

/-- `A203905(record[A211343(2*n+1)])` -/
def P11812853824684968044.Spec : Prop :=
  ∀ n, P11812853824684968044.a n = A219238 n

end A219238

/-! ## A219238.P5130192498809295463

`A198293(A301739(2*(n+4))+6*n)%A019303(A025147(n))`
-/

namespace A219238.P5130192498809295463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A198293 (A301739 (2 * (n + 4)) + (6 * n : ℤ)).toNat) (A019303 (A025147 n).toNat)

end

end A219238.P5130192498809295463

namespace A219238

/-- `A198293(A301739(2*(n+4))+6*n)%A019303(A025147(n))` -/
def P5130192498809295463.Spec : Prop :=
  ∀ n, P5130192498809295463.a n = A219238 n

end A219238

/-! ## A219238.P15358238833421043406

`A327103(A144385(n))`
-/

namespace A219238.P15358238833421043406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327103 (A144385 n).toNat

end

end A219238.P15358238833421043406

namespace A219238

/-- `A327103(A144385(n))` -/
def P15358238833421043406.Spec : Prop :=
  ∀ n, P15358238833421043406.a n = A219238 n

end A219238

/-!
# A219239: Double magic numbers (in physics).

The programs for A219239, there is no canonical definition to state claims against.
-/

/-! ## A219239.P2658667178459958107

`A097603(n+1)-A000122(A319766(n))`
-/

namespace A219239.P2658667178459958107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097603 (n + 1) - A000122 (A319766 n).toNat

end

end A219239.P2658667178459958107

/-! ## A219239.P12046427584363334197

`A000966(n+1)-A113407(A052501(n))`
-/

namespace A219239.P12046427584363334197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000966 (n + 1) - A113407 (A052501 n).toNat

end

end A219239.P12046427584363334197

/-! ## A219239.P11217312827776013965

`eq[A000005(n+1), A304465(A101240(n+1))]`
-/

namespace A219239.P11217312827776013965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304465 (A101240 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A219239.P11217312827776013965

/-! ## A219239.P11061735986304666233

`A081874(3*n+2)-gcd(3, A146367(3*n+5))`
-/

namespace A219239.P11061735986304666233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081874 (3 * n + 2) - (Int.gcd 3 (A146367 (3 * n + 5)) : ℤ)

end

end A219239.P11061735986304666233

/-!
# A219240: Coefficient array for the cube of Chebyshev's S polynomials.

The programs for A219240, there is no canonical definition to state claims against.
-/

/-! ## A219240.P8927829219406204821

`Δ[A005811(A208910(n+1)%A208941(n+1))]`
-/

namespace A219240.P8927829219406204821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005811 (Int.tmod (A208910 (n + 1)) (A208941 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A219240.P8927829219406204821

/-!
# A219244: Differences of two consecutive primes which both equal 1 modulo 3, divided by 6.

The programs for A219244, the canonical program `A219244.P3664238137770529904` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219244 has offset 1).

The definition of A219244 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219244.P12455361367701666405

`(A217659(n+1)-A185934(n+1))/6`
-/

namespace A219244.P12455361367701666405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217659 (n + 1) - A185934 (n + 1) : ℚ) / 6

end

end A219244.P12455361367701666405

namespace A219244

/-- `(A217659(n+1)-A185934(n+1))/6` -/
def P12455361367701666405.Spec : Prop :=
  ∀ n, P12455361367701666405.a n = (A219244 (n + 1) : ℚ)

end A219244

/-! ## A219244.P7740634844287953547

`A001223(A000720(A185934(n+1)))/6`
-/

namespace A219244.P7740634844287953547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001223 (A000720 (A185934 (n + 1)).toNat).toNat : ℚ) / 6

end

end A219244.P7740634844287953547

namespace A219244

/-- `A001223(A000720(A185934(n+1)))/6` -/
def P7740634844287953547.Spec : Prop :=
  ∀ n, P7740634844287953547.a n = (A219244 (n + 1) : ℚ)

end A219244

/-! ## A219244.P3664238137770529904

`A152467(A217659(n+1)-A185934(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A219244

/-- `A152467(A217659(n+1)-A185934(n+1))` -/
def P3664238137770529904.Spec : Prop :=
  ∀ n, P3664238137770529904.a n = A219244 (n + 1)

theorem P3664238137770529904.correct : P3664238137770529904.Spec := by
  intro n
  simp only [A219244, Nat.add_sub_cancel]

end A219244

/-! ## A219244.P3489942032043527342

`A151898(A072918(A185934(n+1)))`
-/

namespace A219244.P3489942032043527342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151898 (A072918 (A185934 (n + 1)).toNat).toNat

end

end A219244.P3489942032043527342

namespace A219244

/-- `A151898(A072918(A185934(n+1)))` -/
def P3489942032043527342.Spec : Prop :=
  ∀ n, P3489942032043527342.a n = A219244 (n + 1)

end A219244

/-!
# A219247: Denominators of poly-Cauchy numbers of the second kind hat c_n^(2).

The programs for A219247, there is no canonical definition to state claims against.
-/

/-! ## A219247.P6079153373522715233

`A224096(n)/A000027(A109935(n+1))`
-/

namespace A219247.P6079153373522715233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A224096 n : ℚ) / (A000027 (A109935 (n + 1)).toNat : ℚ)

end

end A219247.P6079153373522715233

/-! ## A219247.P13024090926402581321

`sqrt(A224096(n)*A290318(∑[n]))`
-/

namespace A219247.P13024090926402581321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A224096 n * A290318 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ)

end

end A219247.P13024090926402581321

/-! ## A219247.P13504513900858305088

`A003418(n+1)*A290318(∑[n])`
-/

namespace A219247.P13504513900858305088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (n + 1) * A290318 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219247.P13504513900858305088

/-! ## A219247.P1505385983543461994

`A109935(n+1)*A290318(∑[n])`
-/

namespace A219247.P1505385983543461994
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109935 (n + 1) * A290318 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219247.P1505385983543461994

/-! ## A219247.P17923899492586886813

`A003418(n+1)*A006233(A004905(n+1))`
-/

namespace A219247.P17923899492586886813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 (n + 1) * A006233 (A004905 (n + 1)).toNat

end

end A219247.P17923899492586886813

/-!
# A219248: Numbers such that the absolute difference of any two adjacent (decimal) digits is prime.

The programs for A219248, there is no canonical definition to state claims against.
-/

/-! ## A219248.P6354116152284717090

`comp[A219251(1+n)]`
-/

namespace A219248.P6354116152284717090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219251 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219248.P6354116152284717090

/-! ## A219248.P4105222527300647111

`comp[record[A219251(A324347(n))]]`
-/

namespace A219248.P4105222527300647111
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219251 (A324347 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219248.P4105222527300647111

/-! ## A219248.P12364479854960572890

`eq[∑{digits}[n, 10^#]%9, A326843(A151950(n))]`
-/

namespace A219248.P12364479854960572890
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => 10 ^ x).sum % 9

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326843 (A151950 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A219248.P12364479854960572890

/-! ## A219248.P1563841119985923583

`eq[A055642(n), A326843(A151950(n))]`
-/

namespace A219248.P1563841119985923583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326843 (A151950 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A219248.P1563841119985923583

/-!
# A219251: Numbers such that the absolute difference of a pair of adjacent decimal digits is not prime.

The programs for A219251, there is no canonical definition to state claims against.
-/

/-! ## A219251.P1853685608183128088

`comp[A219248(1+n)]`
-/

namespace A219251.P1853685608183128088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219248 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219251.P1853685608183128088

/-! ## A219251.P7059236745917120734

`comp[record[A219248(A324347(n))]]`
-/

namespace A219251.P7059236745917120734
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219248 (A324347 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219251.P7059236745917120734

/-! ## A219251.P9895591377546222044

`eq[char[A219248(n+1)], A000038(n)]`
-/

namespace A219251.P9895591377546222044
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219248 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A219251.P9895591377546222044

/-! ## A219251.P18296614815519477221

`eq[char[A219248(n+2)], A000007(n)]`
-/

namespace A219251.P18296614815519477221
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219248 (n + 2)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A219251.P18296614815519477221

/-! ## A219251.P13446107987182345741

`comp[A219250(A235791(n+1))]`
-/

namespace A219251.P13446107987182345741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219250 (A235791 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A219251.P13446107987182345741

/-!
# A219253: Numbers k such that k = n-th triangular number and last digits of k match n.

The programs for A219253, there is no canonical definition to state claims against.
-/

/-! ## A219253.P12998280888325956069

`C(A067270(n+2)+1, 2)`
-/

namespace A219253.P12998280888325956069
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A067270 (n + 2) + 1).toNat 2

end

end A219253.P12998280888325956069

/-!
# A219254: Number of ways to express 2n+1 as p+4q with p, q primes.

The programs for A219254, there is no canonical definition to state claims against.
-/

/-! ## A219254.P7732013131395050689

`A307598(A155082(n+1)%A000110(n))`
-/

namespace A219254.P7732013131395050689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307598 (Int.tmod (A155082 (n + 1)) (A000110 n)).toNat

end

end A219254.P7732013131395050689

/-! ## A219254.P3542304993371282435

`∑{e}[A232394(A351008(n)), #]`
-/

namespace A219254.P3542304993371282435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232394 (A351008 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A219254.P3542304993371282435

/-! ## A219254.P6599206144661337447

`A355480(A026632(n))-A079872(n+1)`
-/

namespace A219254.P6599206144661337447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355480 (A026632 n).toNat - A079872 (n + 1)

end

end A219254.P6599206144661337447

/-! ## A219254.P3249638869286962682

`A128695(A008062(n+1))%A057475(n+1)`
-/

namespace A219254.P3249638869286962682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A128695 (A008062 (n + 1)).toNat) (A057475 (n + 1))

end

end A219254.P3249638869286962682

/-!
# A219255: Numbers n for which prime(n) divides at least one sum of two consecutive terms in sequence {f_m(k)}, defined in A224523.

The programs for A219255, there is no canonical definition to state claims against.
-/

/-! ## A219255.P1568625434254595194

`∑[runs[A224523(n+1)]]`
-/

namespace A219255.P1568625434254595194
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224523 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219255.P1568625434254595194

/-!
# A219256: Numbers whose base 64 representation does not contain any of the digits 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 24, 25, 32, 34, 36, 40, 44, 48, 50.

The programs for A219256, there is no canonical definition to state claims against.
-/

/-! ## A219256.P14549864873690553544

`lt[Δ[A378885(n+1)], A194443(2*(n+1))]`
-/

namespace A219256.P14549864873690553544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378885 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194443 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A219256.P14549864873690553544

/-! ## A219256.P10468084053647569460

`lt[A043281(A141214(n)), A330956(n)]`
-/

namespace A219256.P10468084053647569460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043281 (A141214 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330956 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A219256.P10468084053647569460

/-! ## A219256.P12325739244587447914

`lt[A069608(A251072(n)), A324343(n)]`
-/

namespace A219256.P12325739244587447914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069608 (A251072 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324343 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A219256.P12325739244587447914

/-!
# A219257: Numbers k such that 11*k+1 is a square.

The programs for A219257, the canonical program `A219257.P5863815064645111101` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219257 has offset 1).

The definition of A219257 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219257.P5863815064645111101

`ogf((9x+4x^2+9x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219257

/-- `ogf((9x+4x^2+9x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P5863815064645111101.Spec : Prop :=
  ∀ n, P5863815064645111101.a n = A219257 (n + 1)

theorem P5863815064645111101.correct : P5863815064645111101.Spec := by
  intro n
  simp only [A219257, Nat.add_sub_cancel]

end A219257

/-! ## A219257.P10055426237460554903

`(22*(n+1)*n+7*(-1)^(n+1)*(2*(n+1)-1)-1)/8+1`
-/

namespace A219257.P10055426237460554903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((22 * (n + 1) * n : ℤ) + 7 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) - 1 : ℚ) / 8 + 1

end

end A219257.P10055426237460554903

namespace A219257

/-- `(22*(n+1)*n+7*(-1)^(n+1)*(2*(n+1)-1)-1)/8+1` -/
def P10055426237460554903.Spec : Prop :=
  ∀ n, P10055426237460554903.a n = (A219257 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10055426237460554903.correct : P10055426237460554903.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219257, Nat.add_sub_cancel, A219257.P10055426237460554903.a, A219257.P5863815064645111101.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219257

/-! ## A219257.P16008572187915186515

`∑[(2+7*n%2)*n]`
-/

namespace A219257.P16008572187915186515
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 + 7 * (n % 2)) * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P16008572187915186515

namespace A219257

/-- `∑[(2+7*n%2)*n]` -/
def P16008572187915186515.Spec : Prop :=
  ∀ n, (P16008572187915186515.a n : ℤ) = A219257 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16008572187915186515.correct : P16008572187915186515.Spec := by
  sequence_tactic Tactics.keepers_merged [A219257] [A219257.P16008572187915186515.f1, A219257.P16008572187915186515.a, A219257.P5863815064645111101.a] []

end A219257

/-! ## A219257.P124762659131347288

`∑[n*(8^and(1, n)+1)]`
-/

namespace A219257.P124762659131347288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (8 ^ Nat.land 1 n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P124762659131347288

namespace A219257

/-- `∑[n*(8^and(1, n)+1)]` -/
def P124762659131347288.Spec : Prop :=
  ∀ n, (P124762659131347288.a n : ℤ) = A219257 (n + 1)

end A219257

/-! ## A219257.P13576647422171845757

`∑[n*(gcd(8, xor(1, n²))+1)]`
-/

namespace A219257.P13576647422171845757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.gcd 8 (Nat.xor 1 (n ^ 2)) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P13576647422171845757

namespace A219257

/-- `∑[n*(gcd(8, xor(1, n²))+1)]` -/
def P13576647422171845757.Spec : Prop :=
  ∀ n, (P13576647422171845757.a n : ℤ) = A219257 (n + 1)

end A219257

/-! ## A219257.P9188088025164863117

`∑[n*(gcd(2, n+1)^3+1)]`
-/

namespace A219257.P9188088025164863117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.gcd 2 (n + 1) ^ 3 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P9188088025164863117

namespace A219257

/-- `∑[n*(gcd(2, n+1)^3+1)]` -/
def P9188088025164863117.Spec : Prop :=
  ∀ n, (P9188088025164863117.a n : ℤ) = A219257 (n + 1)

end A219257

/-! ## A219257.P449046070251684981

`∑[7*n*and(1, n)+2*n]`
-/

namespace A219257.P449046070251684981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n * Nat.land 1 n + 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P449046070251684981

namespace A219257

/-- `∑[7*n*and(1, n)+2*n]` -/
def P449046070251684981.Spec : Prop :=
  ∀ n, (P449046070251684981.a n : ℤ) = A219257 (n + 1)

end A219257

/-! ## A219257.P15257934098666648120

`∑[n*A010699(n)]`
-/

namespace A219257.P15257934098666648120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A010699 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P15257934098666648120

namespace A219257

/-- `∑[n*A010699(n)]` -/
def P15257934098666648120.Spec : Prop :=
  ∀ n, P15257934098666648120.a n = A219257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15257934098666648120.correct : P15257934098666648120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219257] [A219257.P15257934098666648120.f1, A219257.P15257934098666648120.a, A219257.P5863815064645111101.a] [A010699, A010699.P9867133650461346763.a]

end A219257

/-! ## A219257.P16294863599615157135

`floor(A179338(n+1)/10)`
-/

namespace A219257.P16294863599615157135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A179338 (n + 1) : ℚ) / 10⌋

end

end A219257.P16294863599615157135

namespace A219257

/-- `floor(A179338(n+1)/10)` -/
def P16294863599615157135.Spec : Prop :=
  ∀ n, P16294863599615157135.a n = A219257 (n + 1)

end A219257

/-! ## A219257.P8942554262798557708

`∑[n*(A010689(n)+1)]`
-/

namespace A219257.P8942554262798557708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A010689 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P8942554262798557708

namespace A219257

/-- `∑[n*(A010689(n)+1)]` -/
def P8942554262798557708.Spec : Prop :=
  ∀ n, P8942554262798557708.a n = A219257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8942554262798557708.correct : P8942554262798557708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219257] [A219257.P8942554262798557708.f1, A219257.P8942554262798557708.a, A219257.P5863815064645111101.a] [A010689, A010689.P16581438155469219283.a]

end A219257

/-! ## A219257.P11964546510414199113

`∑[n*(A010678(n)+2)]`
-/

namespace A219257.P11964546510414199113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A010678 n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P11964546510414199113

namespace A219257

/-- `∑[n*(A010678(n)+2)]` -/
def P11964546510414199113.Spec : Prop :=
  ∀ n, P11964546510414199113.a n = A219257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11964546510414199113.correct : P11964546510414199113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219257] [A219257.P11964546510414199113.f1, A219257.P11964546510414199113.a, A219257.P5863815064645111101.a] [A010678, A010678.P17666917265848999134.a]

end A219257

/-! ## A219257.P6324553818862639265

`∑[n*(A010708(n)-1)]`
-/

namespace A219257.P6324553818862639265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A010708 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P6324553818862639265

namespace A219257

/-- `∑[n*(A010708(n)-1)]` -/
def P6324553818862639265.Spec : Prop :=
  ∀ n, P6324553818862639265.a n = A219257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6324553818862639265.correct : P6324553818862639265.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219257] [A219257.P6324553818862639265.f1, A219257.P6324553818862639265.a, A219257.P5863815064645111101.a] [A010708, A010708.P3065615525529083594.a]

end A219257

/-! ## A219257.P17034829967288394087

`∑[A008593(n)-2*A195312(n)]`
-/

namespace A219257.P17034829967288394087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008593 n - 2 * A195312 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P17034829967288394087

namespace A219257

/-- `∑[A008593(n)-2*A195312(n)]` -/
def P17034829967288394087.Spec : Prop :=
  ∀ n, P17034829967288394087.a n = A219257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17034829967288394087.correct : P17034829967288394087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219257] [A219257.P17034829967288394087.f1, A219257.P17034829967288394087.a, A219257.P5863815064645111101.a] [A008593, A008593.P2680892499938115192.a, A195312, A195312.P2471572074012127794.a]

end A219257

/-! ## A219257.P3065535193959566964

`∑[A347365(n)+lcm(2, A347365(n))]`
-/

namespace A219257.P3065535193959566964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347365 n + (Int.lcm 2 (A347365 n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219257.P3065535193959566964

namespace A219257

/-- `∑[A347365(n)+lcm(2, A347365(n))]` -/
def P3065535193959566964.Spec : Prop :=
  ∀ n, P3065535193959566964.a n = A219257 (n + 1)

end A219257

/-!
# A219258: Numbers k such that 27*k+1 is a square.

The programs for A219258, the canonical program `A219258.P14108931203772241973` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219258 has offset 1).

The definition of A219258 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219258.P14108931203772241973

`ogf((25x+4x^2+25x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219258

/-- `ogf((25x+4x^2+25x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P14108931203772241973.Spec : Prop :=
  ∀ n, P14108931203772241973.a n = A219258 (n + 1)

theorem P14108931203772241973.correct : P14108931203772241973.Spec := by
  intro n
  simp only [A219258, Nat.add_sub_cancel]

end A219258

/-! ## A219258.P5633013998093676539

`(54*(n+1)*n+23*(-1)^(n+1)*(2*(n+1)-1)-1)/8+3`
-/

namespace A219258.P5633013998093676539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((54 * (n + 1) * n : ℤ) + 23 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) - 1 : ℚ) / 8 + 3

end

end A219258.P5633013998093676539

namespace A219258

/-- `(54*(n+1)*n+23*(-1)^(n+1)*(2*(n+1)-1)-1)/8+3` -/
def P5633013998093676539.Spec : Prop :=
  ∀ n, P5633013998093676539.a n = (A219258 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5633013998093676539.correct : P5633013998093676539.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219258, Nat.add_sub_cancel, A219258.P5633013998093676539.a, A219258.P14108931203772241973.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219258

/-! ## A219258.P734660565961111728

`∑[23*n*n%2+2*n]`
-/

namespace A219258.P734660565961111728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  23 * n * (n % 2) + 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219258.P734660565961111728

namespace A219258

/-- `∑[23*n*n%2+2*n]` -/
def P734660565961111728.Spec : Prop :=
  ∀ n, (P734660565961111728.a n : ℤ) = A219258 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P734660565961111728.correct : P734660565961111728.Spec := by
  sequence_tactic Tactics.keepers_merged [A219258] [A219258.P734660565961111728.f1, A219258.P734660565961111728.a, A219258.P14108931203772241973.a] []

end A219258

/-! ## A219258.P17791914496530538374

`∑[n*(A010685(n)!+1)]`
-/

namespace A219258.P17791914496530538374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (Nat.factorial (A010685 n).toNat + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219258.P17791914496530538374

namespace A219258

/-- `∑[n*(A010685(n)!+1)]` -/
def P17791914496530538374.Spec : Prop :=
  ∀ n, (P17791914496530538374.a n : ℤ) = A219258 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17791914496530538374.correct : P17791914496530538374.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219258] [A219258.P17791914496530538374.f1, A219258.P17791914496530538374.a, A219258.P14108931203772241973.a] [A010685, A010685.P2143068417057673313.a]

end A219258

/-! ## A219258.P318873348995087296

`∑[A276277(3-(-1)^n)*n]`
-/

namespace A219258.P318873348995087296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276277 (3 - (-1) ^ n).toNat * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219258.P318873348995087296

namespace A219258

/-- `∑[A276277(3-(-1)^n)*n]` -/
def P318873348995087296.Spec : Prop :=
  ∀ n, P318873348995087296.a n = A219258 (n + 1)

end A219258

/-! ## A219258.P6719330686038960723

`∑[n*(A040156(n)-A040155(n))]`
-/

namespace A219258.P6719330686038960723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A040156 n - A040155 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219258.P6719330686038960723

namespace A219258

/-- `∑[n*(A040156(n)-A040155(n))]` -/
def P6719330686038960723.Spec : Prop :=
  ∀ n, P6719330686038960723.a n = A219258 (n + 1)

end A219258

/-! ## A219258.P579194598581389221

`∑[n*(A040651(n)-A040649(n))]`
-/

namespace A219258.P579194598581389221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A040651 n - A040649 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219258.P579194598581389221

namespace A219258

/-- `∑[n*(A040651(n)-A040649(n))]` -/
def P579194598581389221.Spec : Prop :=
  ∀ n, P579194598581389221.a n = A219258 (n + 1)

end A219258

/-! ## A219258.P15181382803737867411

`∑[n*xor(A040139(n), A040156(n))]`
-/

namespace A219258.P15181382803737867411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.xor (A040139 n) (A040156 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219258.P15181382803737867411

namespace A219258

/-- `∑[n*xor(A040139(n), A040156(n))]` -/
def P15181382803737867411.Spec : Prop :=
  ∀ n, P15181382803737867411.a n = A219258 (n + 1)

end A219258

/-! ## A219258.P16144371229911422649

`∑[n*A114205(A020639(3*(n+1))+2)]`
-/

namespace A219258.P16144371229911422649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A114205 (A020639 (3 * (n + 1)) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219258.P16144371229911422649

namespace A219258

/-- `∑[n*A114205(A020639(3*(n+1))+2)]` -/
def P16144371229911422649.Spec : Prop :=
  ∀ n, P16144371229911422649.a n = A219258 (n + 1)

end A219258

/-!
# A219259: Numbers k such that 25*k+1 is a square.

The programs for A219259, the canonical program `A219259.P8247281550705964533` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219259 has offset 1).

The definition of A219259 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A219259.P8247281550705964533

`ogf((23x+4x^2+23x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219259

/-- `ogf((23x+4x^2+23x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P8247281550705964533.Spec : Prop :=
  ∀ n, P8247281550705964533.a n = A219259 (n + 1)

theorem P8247281550705964533.correct : P8247281550705964533.Spec := by
  intro n
  simp only [A219259, Nat.add_sub_cancel]

end A219259

/-! ## A219259.P17821658809882263766

`(50*(n+1)*n+21*(-1)^(n+1)*(2*(n+1)-1)+5)/8+2`
-/

namespace A219259.P17821658809882263766
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((50 * (n + 1) * n : ℤ) + 21 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 1) + 5 : ℚ) / 8 + 2

end

end A219259.P17821658809882263766

namespace A219259

/-- `(50*(n+1)*n+21*(-1)^(n+1)*(2*(n+1)-1)+5)/8+2` -/
def P17821658809882263766.Spec : Prop :=
  ∀ n, P17821658809882263766.a n = (A219259 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17821658809882263766.correct : P17821658809882263766.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219259, Nat.add_sub_cancel, A219259.P17821658809882263766.a, A219259.P8247281550705964533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A219259

/-! ## A219259.P10835006711568293813

`∑[22^(n%2)*n+n]`
-/

namespace A219259.P10835006711568293813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  22 ^ (n % 2) * n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219259.P10835006711568293813

namespace A219259

/-- `∑[22^(n%2)*n+n]` -/
def P10835006711568293813.Spec : Prop :=
  ∀ n, (P10835006711568293813.a n : ℤ) = A219259 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10835006711568293813.correct : P10835006711568293813.Spec := by
  sequence_tactic Tactics.keepers_merged [A219259] [A219259.P10835006711568293813.f1, A219259.P10835006711568293813.a, A219259.P8247281550705964533.a] []

end A219259

/-! ## A219259.P9659759675578563573

`∑[3*n*A010689(n)-n]`
-/

namespace A219259.P9659759675578563573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((n : ℤ) * A010689 n) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219259.P9659759675578563573

namespace A219259

/-- `∑[3*n*A010689(n)-n]` -/
def P9659759675578563573.Spec : Prop :=
  ∀ n, P9659759675578563573.a n = A219259 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9659759675578563573.correct : P9659759675578563573.Spec := by
  sequence_tactic Tactics.window7_closers_references [A219259] [A219259.P9659759675578563573.f1, A219259.P9659759675578563573.a, A219259.P8247281550705964533.a] [A010689, A010689.P16581438155469219283.a]

end A219259

/-! ## A219259.P7199192750432461022

`∑[n*A237813(Δ[or(1, n)]+1)]`
-/

namespace A219259.P7199192750432461022
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A237813 ((f2 (n + 1) : ℤ) - (f2 n : ℤ) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219259.P7199192750432461022

namespace A219259

/-- `∑[n*A237813(Δ[or(1, n)]+1)]` -/
def P7199192750432461022.Spec : Prop :=
  ∀ n, P7199192750432461022.a n = A219259 (n + 1)

end A219259

/-! ## A219259.P2332498780494012703

`∑[n*(A040156(n)-A040139(n))]`
-/

namespace A219259.P2332498780494012703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A040156 n - A040139 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219259.P2332498780494012703

namespace A219259

/-- `∑[n*(A040156(n)-A040139(n))]` -/
def P2332498780494012703.Spec : Prop :=
  ∀ n, P2332498780494012703.a n = A219259 (n + 1)

end A219259

/-! ## A219259.P5458889643121966331

`∑[n*A020639(A020639(n+1)+21)]`
-/

namespace A219259.P5458889643121966331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A020639 (A020639 (n + 1) + 21).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219259.P5458889643121966331

namespace A219259

/-- `∑[n*A020639(A020639(n+1)+21)]` -/
def P5458889643121966331.Spec : Prop :=
  ∀ n, P5458889643121966331.a n = A219259 (n + 1)

end A219259

/-! ## A219259.P16195597185523652733

`∑[n*A226490(gcd(n+1, A002522(n)))]`
-/

namespace A219259.P16195597185523652733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A226490 (Int.gcd (n + 1 : ℤ) (A002522 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219259.P16195597185523652733

namespace A219259

/-- `∑[n*A226490(gcd(n+1, A002522(n)))]` -/
def P16195597185523652733.Spec : Prop :=
  ∀ n, P16195597185523652733.a n = A219259 (n + 1)

end A219259

/-! ## A219259.P10855472182857348975

`(A219393(n+1)+A219258(n+1))/2`
-/

namespace A219259.P10855472182857348975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A219393 (n + 1) + A219258 (n + 1) : ℚ) / 2

end

end A219259.P10855472182857348975

namespace A219259

/-- `(A219393(n+1)+A219258(n+1))/2` -/
def P10855472182857348975.Spec : Prop :=
  ∀ n, P10855472182857348975.a n = (A219259 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10855472182857348975.correct : P10855472182857348975.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219259, Nat.add_sub_cancel, A219259.P10855472182857348975.a, A219259.P8247281550705964533.a, A219258, A219258.P14108931203772241973.a, A219393, A219393.P4145778764538041717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 23, 4, 23] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 21, 4, 21] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 25, 4, 25] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A219259

/-!
# A219260: G.f. satisfies: A(x) = exp(Sum_{n>=1} x^n*A(x)^n/n * Product_{k>=1} (1 + x^(n*k)*A(x^k)^n)).

The programs for A219260, there is no canonical definition to state claims against.
-/

/-! ## A219260.P11975507286518852615

`A004525(A347589(n)+A150119(n))`
-/

namespace A219260.P11975507286518852615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A347589 n + A150119 n).toNat

end

end A219260.P11975507286518852615

/-! ## A219260.P17697151038433940243

`floor(A127384(2*n)^γ)`
-/

namespace A219260.P17697151038433940243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A127384 (2 * n) : ℝ) ^ Real.eulerMascheroniConstant⌋

end

end A219260.P17697151038433940243

/-! ## A219260.P185487473168392674

`A138999(A150102(n+1))`
-/

namespace A219260.P185487473168392674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138999 (A150102 (n + 1)).toNat

end

end A219260.P185487473168392674

/-!
# A219261: G.f. satisfies: A(x) = exp( Sum_{n>=1} x^n*A(x^n)/n * Product_{k>=1} (1 + x^(n*k)*A(x^n)^k) ).

The programs for A219261, there is no canonical definition to state claims against.
-/

/-! ## A219261.P7164345003397564310

`A127757(A027109(n)+1)`
-/

namespace A219261.P7164345003397564310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127757 (A027109 n + 1).toNat

end

end A219261.P7164345003397564310

/-! ## A219261.P12345604101397169691

`A157481(A199296(n+1))+1`
-/

namespace A219261.P12345604101397169691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157481 (A199296 (n + 1)).toNat + 1

end

end A219261.P12345604101397169691

/-! ## A219261.P1959418555585573783

`A246261((2*∑{e}[n+1, #])^A004125(n+1))`
-/

namespace A219261.P1959418555585573783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246261 (SequenceMachineLib.roundAway (((2 * (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℕ) : ℚ) ^ (A004125 (n + 1) : ℤ))).toNat

end

end A219261.P1959418555585573783

/-!
# A219262: G.f. satisfies: A(x) = exp( Sum_{n>=1} x^n*A(x)^n/n / Product_{k>=1} (1 - x^(n*k)*A(x^k)^n) ).

The programs for A219262, there is no canonical definition to state claims against.
-/

/-! ## A219262.P15008377938438053662

`A014681(A063895(2*(n+1)))-1`
-/

namespace A219262.P15008377938438053662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A063895 (2 * (n + 1))).toNat - 1

end

end A219262.P15008377938438053662

/-! ## A219262.P18111380528454498977

`A195174(A082307(n)+A076876(n))`
-/

namespace A219262.P18111380528454498977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195174 (A082307 n + A076876 n).toNat

end

end A219262.P18111380528454498977

/-! ## A219262.P8078057571319043298

`A266193(A007226(n)-A003415(n))`
-/

namespace A219262.P8078057571319043298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266193 (A007226 n - A003415 n).toNat

end

end A219262.P8078057571319043298

/-!
# A219263: G.f. satisfies: A(x) = exp( Sum_{n>=1} x^n*A(x^n)/n / Product_{k>=1} (1 - x^(n*k)*A(x^n)^k) ).

The programs for A219263, there is no canonical definition to state claims against.
-/

/-! ## A219263.P16976154712577096377

`A008621(ceil(4^n/2)+n!)`
-/

namespace A219263.P16976154712577096377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (⌈(4 ^ n : ℚ) / 2⌉ + (Nat.factorial n : ℤ)).toNat

end

end A219263.P16976154712577096377

/-! ## A219263.P2542175749326637524

`A085182(A150634(n))`
-/

namespace A219263.P2542175749326637524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085182 (A150634 n).toNat

end

end A219263.P2542175749326637524

/-! ## A219263.P5621887378025412709

`A276218(A200755(n))`
-/

namespace A219263.P5621887378025412709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276218 (A200755 n).toNat

end

end A219263.P5621887378025412709

/-!
# A219264: O.g.f. satisfies: A(x) = Sum_{n>=0} A(n*x)^n * (n^2*x)^n/n! * exp(-n^2*x*A(n*x)).

The programs for A219264, there is no canonical definition to state claims against.
-/

/-! ## A219264.P17749302416044171931

`A366806(A000182(n+1)-1)`
-/

namespace A219264.P17749302416044171931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366806 (A000182 (n + 1) - 1).toNat

end

end A219264.P17749302416044171931

/-!
# A219265: O.g.f. satisfies: A(x) = Sum_{n>=0} A(n^2*x)^n * (n^2*x)^n/n! * exp(-n^2*x*A(n^2*x)).

The programs for A219265, there is no canonical definition to state claims against.
-/

/-! ## A219265.P10250635771289172010

`A164707(A063170(n)-n)`
-/

namespace A219265.P10250635771289172010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164707 (A063170 n - (n : ℤ)).toNat

end

end A219265.P10250635771289172010

/-!
# A219268: Logarithmic derivative of A001142, where A001142(n) = product{k=1..n} k^k/k!.

The programs for A219268, there is no canonical definition to state claims against.
-/

/-! ## A219268.P12384840760521574425

`A214700((2-char[1])^n)+Δ[A240936(n)]`
-/

namespace A219268.P12384840760521574425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240936 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214700 ((2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) ^ n).toNat + (f2 (n + 1) - f2 n)

end

end A219268.P12384840760521574425

/-!
# A219269: G.f. satisfies: A(x) = Sum_{n>=0} x^n/A(x)^n * Product_{k=0..n} k!.

The programs for A219269, there is no canonical definition to state claims against.
-/

/-! ## A219269.P15112987213854032472

`A102551(C(n, 2)!+1)`
-/

namespace A219269.P15112987213854032472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102551 (Nat.factorial (Nat.choose n 2) + 1)

end

end A219269.P15112987213854032472

/-!
# A219270: G.f. satisfies: A(x) = Sum_{n>=0} x^n * A(x)^n * Product_{k=0..n} k!.

The programs for A219270, there is no canonical definition to state claims against.
-/

/-! ## A219270.P15593314371202138881

`A228323(∏[n!])`
-/

namespace A219270.P15593314371202138881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228323 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A219270.P15593314371202138881

/-!
# A219273: Number of standard Young tableaux for all partitions of nonnegative integers into distinct parts with largest part <= n.

The programs for A219273, there is no canonical definition to state claims against.
-/

/-! ## A219273.P17386640341174679684

`∑[A219275(n)]`
-/

namespace A219273.P17386640341174679684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219275 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219273.P17386640341174679684

/-! ## A219273.P15074474298073976582

`a(n-1)+A219275(A000038(n)+n)` with `a(0)=1`
-/

namespace A219273.P15074474298073976582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A219275 (A000038 n + (n : ℤ)).toNat

end

end A219273.P15074474298073976582

/-! ## A219273.P10654604273073826764

`a(n-1)+A219275(n)+A122180(n+1)` with `a(0)=1`
-/

namespace A219273.P10654604273073826764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A219275 n + A122180 (n + 1))

end

end A219273.P10654604273073826764

/-! ## A219273.P18290744783664902558

`a(n-1)+gcd(2, A016813(n))*A219275(n)` with `a(0)=1`
-/

namespace A219273.P18290744783664902558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (Int.gcd 2 (A016813 n) : ℤ) * A219275 n

end

end A219273.P18290744783664902558

/-! ## A219273.P3583777307133547491

`a(n-1)+A219275(n)^A146193(n+1)` with `a(0)=1`
-/

namespace A219273.P3583777307133547491
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A219275 n : ℚ) ^ (A146193 (n + 1) : ℤ)

end

end A219273.P3583777307133547491

/-!
# A219275: Number of standard Young tableaux for partitions of nonnegative integers into distinct parts with largest part n.

The programs for A219275, there is no canonical definition to state claims against.
-/

/-! ## A219275.P1777167258364734010

`A054385((1+a(n-1))²)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A219275.P1777167258364734010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A054385 ((1 + a (n - 1)) ^ 2).toNat

end

end A219275.P1777167258364734010

/-!
# A219276: Numbers n such that T_4(n) is prime, where T_4(x) = 8x^4 - 8x^2 + 1 is the fourth Chebyshev polynomial (of the first kind).

The programs for A219276, there is no canonical definition to state claims against.
-/

/-! ## A219276.P12575289749562169082

`col(col(A144131(n+1))+1)+1`
-/

namespace A219276.P12575289749562169082
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (SequenceMachineLib.triCol (A144131 (n + 1)).toNat + 1) + 1

end

end A219276.P12575289749562169082

/-! ## A219276.P15261404158293146145

`eq[2, A230362(A058331(n))]`
-/

namespace A219276.P15261404158293146145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230362 (A058331 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A219276.P15261404158293146145

/-! ## A219276.P16399858631049602664

`A128227(∩[A066049(n+1), A056220(n)])`
-/

namespace A219276.P16399858631049602664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066049 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056220 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n)

end

end A219276.P16399858631049602664

/-! ## A219276.P2263790734019475335

`∑[A248141(A249751(n+1))]`
-/

namespace A219276.P2263790734019475335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248141 (A249751 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219276.P2263790734019475335

/-! ## A219276.P16569831024508999029

`A328212(n+1)+A088601(A087431(n)/A088601(n+1))`
-/

namespace A219276.P16569831024508999029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328212 (n + 1) + A088601 (SequenceMachineLib.roundAway ((A087431 n : ℚ) / (A088601 (n + 1) : ℚ))).toNat

end

end A219276.P16569831024508999029

/-!
# A219281: Smallest number k such that ChebyshevT[2^n, k] is prime.

The programs for A219281, there is no canonical definition to state claims against.
-/

/-! ## A219281.P5695223413196326747

`A191546(a(n-1)+1)+1` with `a(0)=2, a(1)=2, a(2)=2, a(3)=3, a(4)=2`
-/

namespace A219281.P5695223413196326747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2, 3, 2] fun n a =>
  A191546 (a (n - 1) + 1).toNat + 1

end

end A219281.P5695223413196326747

/-! ## A219281.P4234018663432898673

`A237591(A218374(n)+2)`
-/

namespace A219281.P4234018663432898673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237591 (A218374 n + 2).toNat

end

end A219281.P4234018663432898673

/-! ## A219281.P7937614748490409482

`A393114(A393092(n+1)+A121941(n))`
-/

namespace A219281.P7937614748490409482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393114 (A393092 (n + 1) + A121941 n).toNat

end

end A219281.P7937614748490409482

/-!
# A219282: Number of superdiagonal bargraphs with area n.

The programs for A219282, there is no canonical definition to state claims against.
-/

/-! ## A219282.P11715861355935466769

`abs(Δ[A063978(abs(1-n))])`
-/

namespace A219282.P11715861355935466769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063978 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A219282.P11715861355935466769

/-! ## A219282.P7936990185925012998

`∑[A238874(C(n, n²)+n-1)]`
-/

namespace A219282.P7936990185925012998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238874 ((Nat.choose n (n ^ 2) : ℤ) + ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219282.P7936990185925012998

/-! ## A219282.P7694832306765659540

`A238874(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A219282.P7694832306765659540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A238874 (n - 1) + a (n - 1)

end

end A219282.P7694832306765659540

/-! ## A219282.P4736409553104206190

`∑[A238874(round(A004275(n)/2))]`
-/

namespace A219282.P4736409553104206190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238874 (SequenceMachineLib.roundAway ((A004275 n : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A219282.P4736409553104206190

/-! ## A219282.P851269397897824813

`∑[A238874(n)]-A238874(A028310(n))`
-/

namespace A219282.P851269397897824813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238874 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A238874 (A028310 n).toNat

end

end A219282.P851269397897824813

/-! ## A219282.P1543280231315936929

`Δ[A063978(n)]-A238874(A028310(n))`
-/

namespace A219282.P1543280231315936929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063978 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A238874 (A028310 n).toNat

end

end A219282.P1543280231315936929

/-! ## A219282.P3821477578173639605

`∑[A238874(n)]-A238874(n)%A238859(n)`
-/

namespace A219282.P3821477578173639605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238874 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - Int.tmod (A238874 n) (A238859 n)

end

end A219282.P3821477578173639605

/-! ## A219282.P1631963727375207463

`A352521(∑[n])`
-/

namespace A219282.P1631963727375207463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352521 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219282.P1631963727375207463

/-!
# A219285: Number of n X n arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X n array.

The programs for A219285, there is no canonical definition to state claims against.
-/

/-! ## A219285.P18186790354024218148

`A219291(∑[4*n]+1)`
-/

namespace A219285.P18186790354024218148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219285.P18186790354024218148

/-! ## A219285.P156665356120363240

`∑{digits}[n, A219291(A001844(#))]`
-/

namespace A219285.P156665356120363240
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => A219291 (A001844 x).toNat).sum

end

end A219285.P156665356120363240

/-! ## A219285.P14733161774585388025

`record[A219291(Δ[A235355(n)])]`
-/

namespace A219285.P14733161774585388025
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219285.P14733161774585388025

/-! ## A219285.P7471430852690843866

`record[A219291(A240134(n+1)+1)]`
-/

namespace A219285.P7471430852690843866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (A240134 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219285.P7471430852690843866

/-!
# A219286: Number of n X 3 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 3 array.

The programs for A219286, the canonical program `A219286.P16691458441736972043` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219286 has offset 1).

The definition of A219286 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219286.P1510315725360762632

`ogf((3-9x+19x^2-23x^3+14x^4-2x^5-x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219286.P1510315725360762632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -9, 19, -23, 14, -2, -1] [1, -5, 10, -10, 5, -1] n

end

end A219286.P1510315725360762632

namespace A219286

/-- `ogf((3-9x+19x^2-23x^3+14x^4-2x^5-x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P1510315725360762632.Spec : Prop :=
  ∀ n, P1510315725360762632.a n = A219286 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1510315725360762632.correct : P1510315725360762632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219286, Nat.add_sub_cancel, A219286.P1510315725360762632.a, A219286.P16691458441736972043.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219286

/-! ## A219286.P16691458441736972043

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=6, a(2)=19, a(3)=42, a(4)=79, a(5)=136, a(6)=220`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219286

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P16691458441736972043.Spec : Prop :=
  ∀ n, P16691458441736972043.a n = A219286 (n + 1)

theorem P16691458441736972043.correct : P16691458441736972043.Spec := by
  intro n
  simp only [A219286, Nat.add_sub_cancel]

end A219286

/-! ## A219286.P13520529718911861249

`A051744(1+n)-A102762(n)`
-/

namespace A219286.P13520529718911861249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051744 (1 + n) - A102762 n

end

end A219286.P13520529718911861249

namespace A219286

/-- `A051744(1+n)-A102762(n)` -/
def P13520529718911861249.Spec : Prop :=
  ∀ n, P13520529718911861249.a n = A219286 (n + 1)

end A219286

/-! ## A219286.P10442137604787813431

`A005582(n)+(n+1)*(n+2)-A102762(n)`
-/

namespace A219286.P10442137604787813431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005582 n + ((n + 1) * (n + 2) : ℤ) - A102762 n

end

end A219286.P10442137604787813431

namespace A219286

/-- `A005582(n)+(n+1)*(n+2)-A102762(n)` -/
def P10442137604787813431.Spec : Prop :=
  ∀ n, P10442137604787813431.a n = A219286 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10442137604787813431.correct : P10442137604787813431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A219286] [A219286.P10442137604787813431.a, A219286.P16691458441736972043.a] [A005582, A005582.P2745663949563023269.a, A102762, A102762.P3647434149635671097.a]

end A219286

/-! ## A219286.P10381143125908155170

`A005286(n)+A145126(n)-A102762(n)`
-/

namespace A219286.P10381143125908155170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005286 n + (A145126 n - A102762 n)

end

end A219286.P10381143125908155170

namespace A219286

/-- `A005286(n)+A145126(n)-A102762(n)` -/
def P10381143125908155170.Spec : Prop :=
  ∀ n, P10381143125908155170.a n = A219286 (n + 1)

end A219286

/-! ## A219286.P16367136100070119094

`A051744(n+1)-(A305559(2-A060576(n)+n)-A113679(n+1))`
-/

namespace A219286.P16367136100070119094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051744 (n + 1) - (A305559 (2 - A060576 n + (n : ℤ)).toNat - A113679 (n + 1))

end

end A219286.P16367136100070119094

namespace A219286

/-- `A051744(n+1)-(A305559(2-A060576(n)+n)-A113679(n+1))` -/
def P16367136100070119094.Spec : Prop :=
  ∀ n, P16367136100070119094.a n = A219286 (n + 1)

end A219286

/-! ## A219286.P12985166019885033207

`A051744(n+1)+record[A195159(n)]-A014209(n)`
-/

namespace A219286.P12985166019885033207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195159 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051744 (n + 1) + (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A014209 n)

end

end A219286.P12985166019885033207

namespace A219286

/-- `A051744(n+1)+record[A195159(n)]-A014209(n)` -/
def P12985166019885033207.Spec : Prop :=
  ∀ n, P12985166019885033207.a n = A219286 (n + 1)

end A219286

/-! ## A219286.P10861608286853617392

`A051744(n+1)+A113127(A004273(n))-A028347(n+2)`
-/

namespace A219286.P10861608286853617392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051744 (n + 1) + (A113127 (A004273 n).toNat - A028347 (n + 2))

end

end A219286.P10861608286853617392

namespace A219286

/-- `A051744(n+1)+A113127(A004273(n))-A028347(n+2)` -/
def P10861608286853617392.Spec : Prop :=
  ∀ n, P10861608286853617392.a n = A219286 (n + 1)

end A219286

/-! ## A219286.P10550547394341200097

`A051744(n+1)-or(2, A265410(n²+1)-1)`
-/

namespace A219286.P10550547394341200097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051744 (n + 1) - Int.lor 2 (A265410 (n ^ 2 + 1) - 1)

end

end A219286.P10550547394341200097

namespace A219286

/-- `A051744(n+1)-or(2, A265410(n²+1)-1)` -/
def P10550547394341200097.Spec : Prop :=
  ∀ n, P10550547394341200097.a n = A219286 (n + 1)

end A219286

/-! ## A219286.P3281181651153858905

`A051744(n+1)-or(2, A083479(A083479(n²))-1)`
-/

namespace A219286.P3281181651153858905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051744 (n + 1) - Int.lor 2 (A083479 (A083479 (n ^ 2)).toNat - 1)

end

end A219286.P3281181651153858905

namespace A219286

/-- `A051744(n+1)-or(2, A083479(A083479(n²))-1)` -/
def P3281181651153858905.Spec : Prop :=
  ∀ n, P3281181651153858905.a n = A219286 (n + 1)

end A219286

/-!
# A219287: Number of n X 4 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 n X 4 array.

The programs for A219287, the canonical program `A219287.P11668239445190102360` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219287 has offset 1).

The definition of A219287 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219287.P11668239445190102360

`ogf((4-27x+105x^2-241x^3+342x^4-249x^5+x^6+204x^7-240x^8+223x^9-206x^10+161x^11-76x^12+22x^13-5x^14)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219287

/-- `ogf((4-27x+105x^2-241x^3+342x^4-249x^5+x^6+204x^7-240x^8+223x^9-206x^10+161x^11-76x^12+22x^13-5x^14)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P11668239445190102360.Spec : Prop :=
  ∀ n, P11668239445190102360.a n = A219287 (n + 1)

theorem P11668239445190102360.correct : P11668239445190102360.Spec := by
  intro n
  simp only [A219287, Nat.add_sub_cancel]

end A219287

/-! ## A219287.P11633628843931704514

`A219291(A374004(n+1))`
-/

namespace A219287.P11633628843931704514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (A374004 (n + 1)).toNat

end

end A219287.P11633628843931704514

namespace A219287

/-- `A219291(A374004(n+1))` -/
def P11633628843931704514.Spec : Prop :=
  ∀ n, P11633628843931704514.a n = A219287 (n + 1)

end A219287

/-! ## A219287.P4126921189835497967

`A219291(A141214(n+1))`
-/

namespace A219287.P4126921189835497967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (A141214 (n + 1)).toNat

end

end A219287.P4126921189835497967

namespace A219287

/-- `A219291(A141214(n+1))` -/
def P4126921189835497967.Spec : Prop :=
  ∀ n, P4126921189835497967.a n = A219287 (n + 1)

end A219287

/-!
# A219288: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX5 array.

The programs for A219288, there is no canonical definition to state claims against.
-/

/-! ## A219288.P15801096376247725313

`A219291(A374005(n+1))`
-/

namespace A219288.P15801096376247725313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (A374005 (n + 1)).toNat

end

end A219288.P15801096376247725313

/-!
# A219289: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX6 array.

The programs for A219289, there is no canonical definition to state claims against.
-/

/-! ## A219289.P6946635169532537468

`A219291(A374007(n+1))`
-/

namespace A219289.P6946635169532537468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (A374007 (n + 1)).toNat

end

end A219289.P6946635169532537468

/-!
# A219290: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nX7 array.

The programs for A219290, there is no canonical definition to state claims against.
-/

/-! ## A219290.P4583579771866540873

`A219291(A374008(n+1))`
-/

namespace A219290.P4583579771866540873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219291 (A374008 (n + 1)).toNat

end

end A219290.P4583579771866540873

/-!
# A219291: T(n,k)=Number of nXk arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..1 nXk array.

The programs for A219291, there is no canonical definition to state claims against.
-/

/-! ## A219291.P17926057639652197086

`A117707(A229428(n+1))-A059841(A007318(n))`
-/

namespace A219291.P17926057639652197086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A229428 (n + 1)).toNat - A059841 (A007318 n).toNat

end

end A219291.P17926057639652197086

/-! ## A219291.P5561465926954300615

`A117707(A229428(n+1))-A059841(A132823(n))`
-/

namespace A219291.P5561465926954300615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A229428 (n + 1)).toNat - A059841 (A132823 n).toNat

end

end A219291.P5561465926954300615

/-! ## A219291.P9502835432655788658

`A117707(A229428(n+1))-A059841(A323324(n))`
-/

namespace A219291.P9502835432655788658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A229428 (n + 1)).toNat - A059841 (A323324 n).toNat

end

end A219291.P9502835432655788658

/-! ## A219291.P13056473917938807662

`A117707(A229428(n+1))-A001222(A003989(n+1))`
-/

namespace A219291.P13056473917938807662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A229428 (n + 1)).toNat - A001222 (A003989 (n + 1)).toNat

end

end A219291.P13056473917938807662

/-!
# A219292: Number of n X n arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 n X n array.

The programs for A219292, there is no canonical definition to state claims against.
-/

/-! ## A219292.P7473862796667325995

`A219299(∑[4*n]+1)`
-/

namespace A219292.P7473862796667325995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A219292.P7473862796667325995

/-! ## A219292.P16881269025685708530

`record[gcd(abs(round(sqrt(2*(n+1)))²-(2*n+1)), A219299(n+1))]`
-/

namespace A219292.P16881269025685708530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd |SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)| (A219299 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219292.P16881269025685708530

/-! ## A219292.P10031897117422740330

`record[A219299(Δ[A235355(n)])]`
-/

namespace A219292.P10031897117422740330
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219292.P10031897117422740330

/-!
# A219293: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 n X 2 array.

The programs for A219293, the canonical program `A219293.P6489781556245026246` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A219293 has offset 1).

The definition of A219293 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A219293.P12377057624439619131

`ogf((3-8x+12x^2-10x^3+2x^4+5x^5-2x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A219293.P12377057624439619131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -8, 12, -10, 2, 5, -2] [1, -5, 10, -10, 5, -1] n

end

end A219293.P12377057624439619131

namespace A219293

/-- `ogf((3-8x+12x^2-10x^3+2x^4+5x^5-2x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P12377057624439619131.Spec : Prop :=
  ∀ n, P12377057624439619131.a n = A219293 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12377057624439619131.correct : P12377057624439619131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A219293, Nat.add_sub_cancel, A219293.P12377057624439619131.a, A219293.P6489781556245026246.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A219293

/-! ## A219293.P6489781556245026246

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=3, a(1)=7, a(2)=17, a(3)=35, a(4)=62, a(5)=103, a(6)=165`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A219293

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P6489781556245026246.Spec : Prop :=
  ∀ n, P6489781556245026246.a n = A219293 (n + 1)

theorem P6489781556245026246.correct : P6489781556245026246.Spec := by
  intro n
  simp only [A219293, Nat.add_sub_cancel]

end A219293

/-! ## A219293.P12076859985622429381

`A219299(2+∑[n+1])`
-/

namespace A219293.P12076859985622429381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219293.P12076859985622429381

namespace A219293

/-- `A219299(2+∑[n+1])` -/
def P12076859985622429381.Spec : Prop :=
  ∀ n, P12076859985622429381.a n = A219293 (n + 1)

end A219293

/-!
# A219294: Number of nX3 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX3 array.

The programs for A219294, there is no canonical definition to state claims against.
-/

/-! ## A219294.P434118889224166146

`A219299(4+∑[n+2])`
-/

namespace A219294.P434118889224166146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (4 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A219294.P434118889224166146

/-! ## A219294.P2998513961263784549

`record[A023531(n)*A219299(n+4)]`
-/

namespace A219294.P2998513961263784549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A219299 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A219294.P2998513961263784549

/-!
# A219295: Number of nX4 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX4 array.

The programs for A219295, there is no canonical definition to state claims against.
-/

/-! ## A219295.P17986753415296446276

`A219299(∑[ceil(acot(n))+n+2]+6)`
-/

namespace A219295.P17986753415296446276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (n : ℝ)⌉ + (n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (∑ j ∈ Finset.range (n + 1), f1 j + 6).toNat

end

end A219295.P17986753415296446276

/-!
# A219296: Number of nX5 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX5 array.

The programs for A219296, there is no canonical definition to state claims against.
-/

/-! ## A219296.P100651354484438660

`A219299(C(2*(n+3)-n, 2)-n)`
-/

namespace A219296.P100651354484438660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (Nat.choose ((2 * (n + 3) : ℤ) - (n : ℤ)).toNat 2 - n)

end

end A219296.P100651354484438660

/-!
# A219297: Number of nX6 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX6 array.

The programs for A219297, there is no canonical definition to state claims against.
-/

/-! ## A219297.P4964018710628331526

`A219299(A056115(n)+21)`
-/

namespace A219297.P4964018710628331526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (A056115 n + 21).toNat

end

end A219297.P4964018710628331526

/-! ## A219297.P10582818625631963295

`A219299(A374007(n+1))`
-/

namespace A219297.P10582818625631963295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (A374007 (n + 1)).toNat

end

end A219297.P10582818625631963295

/-!
# A219298: Number of nX7 arrays of the minimum value of corresponding elements and their horizontal, vertical or antidiagonal neighbors in a random, but sorted with lexicographically nondecreasing rows and columns, 0..2 nX7 array.

The programs for A219298, there is no canonical definition to state claims against.
-/

/-! ## A219298.P7975313893531986836

`A219299(A167487(n+5))`
-/

namespace A219298.P7975313893531986836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (A167487 (n + 5)).toNat

end

end A219298.P7975313893531986836

/-! ## A219298.P10879828456788423136

`A219299(A374008(n+1))`
-/

namespace A219298.P10879828456788423136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219299 (A374008 (n + 1)).toNat

end

end A219298.P10879828456788423136

