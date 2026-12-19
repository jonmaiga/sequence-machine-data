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
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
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
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A275900: Following the successive antidiagonals in A065188, let the n-th queen appear in square (x(n),y(n)); sequence gives y(n).

The programs for A275900, there is no canonical definition to state claims against.
-/

/-! ## A275900.P2511493745622977292

`1+A275902(n)`
-/

namespace A275900.P2511493745622977292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A275902 n

end

end A275900.P2511493745622977292

/-! ## A275900.P7238254232052440203

`A065188(A275899(1+n))`
-/

namespace A275900.P7238254232052440203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065188 (A275899 (1 + n)).toNat

end

end A275900.P7238254232052440203

/-! ## A275900.P14049451552575351980

`A275895(A275901(n))+1`
-/

namespace A275900.P14049451552575351980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275895 (A275901 n).toNat + 1

end

end A275900.P14049451552575351980

/-! ## A275900.P8661446451645664986

`A276324(1+n)-A275901(n)`
-/

namespace A275900.P8661446451645664986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276324 (1 + n) - A275901 n

end

end A275900.P8661446451645664986

/-! ## A275900.P1335916504122106290

`n-(A023443(n)-A275902(n))`
-/

namespace A275900.P1335916504122106290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A023443 n - A275902 n)

end

end A275900.P1335916504122106290

/-! ## A275900.P6202739093642729539

`A275895(A275899(n+1)-1)+1`
-/

namespace A275900.P6202739093642729539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275895 (A275899 (n + 1) - 1).toNat + 1

end

end A275900.P6202739093642729539

/-! ## A275900.P10026092473405763850

`A275899(n+1)-A276325(n+1)`
-/

namespace A275900.P10026092473405763850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275899 (n + 1) - A276325 (n + 1)

end

end A275900.P10026092473405763850

/-! ## A275900.P2914748314763163184

`A275901(n)+1-A276325(n+1)`
-/

namespace A275900.P2914748314763163184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275901 n + (1 - A276325 (n + 1))

end

end A275900.P2914748314763163184

/-! ## A275900.P4685745629704687531

`A276324(n+1)+1-A275899(n+1)`
-/

namespace A275900.P4685745629704687531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276324 (n + 1) + (1 - A275899 (n + 1))

end

end A275900.P4685745629704687531

/-! ## A275900.P17200978369343819145

`A276783(n)+1-A275901(n)`
-/

namespace A275900.P17200978369343819145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276783 n + (1 - A275901 n)

end

end A275900.P17200978369343819145

/-!
# A275901: Following the successive antidiagonals in A275895, let the n-th queen appear in square (x(n),y(n)); sequence gives x(n).

The programs for A275901, there is no canonical definition to state claims against.
-/

/-! ## A275901.P2297853980888717596

`col(A275897(1+n))`
-/

namespace A275901.P2297853980888717596
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (A275897 (1 + n)).toNat

end

end A275901.P2297853980888717596

/-! ## A275901.P14645824872205059881

`A276325(n+1)+A275902(n)`
-/

namespace A275901.P14645824872205059881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276325 (n + 1) + A275902 n

end

end A275901.P14645824872205059881

/-! ## A275901.P16574313455918924846

`comp[A276784(n+1)]-A275902(n)`
-/

namespace A275901.P16574313455918924846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276784 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - A275902 n

end

end A275901.P16574313455918924846

/-! ## A275901.P12609743559166439170

`A276324(n+1)-(A275902(n)+1)`
-/

namespace A275901.P12609743559166439170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276324 (n + 1) - (A275902 n + 1)

end

end A275901.P12609743559166439170

/-! ## A275901.P16129957536981349041

`abs(1-A276324(Δ[n²]-n))-A275902(n)`
-/

namespace A275901.P16129957536981349041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A276324 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat| - A275902 n

end

end A275901.P16129957536981349041

/-! ## A275901.P577572150248132730

`round(sqrt(2*A275897(n+1)+1))-1-A275902(n)`
-/

namespace A275901.P577572150248132730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * A275897 (n + 1) + 1 : ℝ)) - 1 - A275902 n

end

end A275901.P577572150248132730

/-! ## A275901.P11178720557249519486

`A275896(A275902(n))`
-/

namespace A275901.P11178720557249519486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275896 (A275902 n).toNat

end

end A275901.P11178720557249519486

/-! ## A275901.P9070490207108441821

`A065189(A275902(n)+1)-1`
-/

namespace A275901.P9070490207108441821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065189 (A275902 n + 1).toNat - 1

end

end A275901.P9070490207108441821

/-! ## A275901.P14925511832776863172

`A023443(A276324(n+1)-A275902(n))`
-/

namespace A275901.P14925511832776863172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A276324 (n + 1) - A275902 n).toNat

end

end A275901.P14925511832776863172

/-! ## A275901.P2609192260154404623

`A275899(1+n)-1`
-/

namespace A275901.P2609192260154404623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275899 (1 + n) - 1

end

end A275901.P2609192260154404623

/-! ## A275901.P18225508903944279760

`A023443(A275899(n+1))`
-/

namespace A275901.P18225508903944279760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A275899 (n + 1)).toNat

end

end A275901.P18225508903944279760

/-! ## A275901.P347983933365213288

`A065189(A275900(n+1))-1`
-/

namespace A275901.P347983933365213288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065189 (A275900 (n + 1)).toNat - 1

end

end A275901.P347983933365213288

/-! ## A275901.P8295281536322462424

`A276324(n+1)-A275900(n+1)`
-/

namespace A275901.P8295281536322462424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276324 (n + 1) - A275900 (n + 1)

end

end A275901.P8295281536322462424

/-! ## A275901.P6133461180237497507

`A275900(n+1)+A276325(n+1)-1`
-/

namespace A275901.P6133461180237497507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275900 (n + 1) + (A276325 (n + 1) - 1)

end

end A275901.P6133461180237497507

/-!
# A275902: Following the successive antidiagonals in A275895, let the n-th queen appear in square (x(n),y(n)); sequence gives y(n).

The programs for A275902, there is no canonical definition to state claims against.
-/

/-! ## A275902.P3838824365557594013

`A275901(n)-A276325(n+1)`
-/

namespace A275902.P3838824365557594013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275901 n - A276325 (n + 1)

end

end A275902.P3838824365557594013

/-! ## A275902.P15268391653384813513

`comp[A276784(n+1)]-A275901(n)`
-/

namespace A275902.P15268391653384813513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276784 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - A275901 n

end

end A275902.P15268391653384813513

/-! ## A275902.P6987172267301170986

`A276324(n+1)-(A275901(n)+1)`
-/

namespace A275902.P6987172267301170986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276324 (n + 1) - (A275901 n + 1)

end

end A275902.P6987172267301170986

/-! ## A275902.P2346064852462817654

`abs(1-A276324(Δ[n²]-n))-A275901(n)`
-/

namespace A275902.P2346064852462817654
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A276324 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat| - A275901 n

end

end A275902.P2346064852462817654

/-! ## A275902.P4097286379586813183

`round(sqrt(2*A275897(n+1)+1))-1-A275901(n)`
-/

namespace A275902.P4097286379586813183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * A275897 (n + 1) + 1 : ℝ)) - 1 - A275901 n

end

end A275902.P4097286379586813183

/-! ## A275902.P12755106642533686800

`A023443(A276324(n+1)-A275901(n))`
-/

namespace A275902.P12755106642533686800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A276324 (n + 1) - A275901 n).toNat

end

end A275902.P12755106642533686800

/-! ## A275902.P17808870130328584563

`A275895(A275901(n))`
-/

namespace A275902.P17808870130328584563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275895 (A275901 n).toNat

end

end A275902.P17808870130328584563

/-! ## A275902.P3011575364115207505

`A065188(A275901(n)+1)-1`
-/

namespace A275902.P3011575364115207505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065188 (A275901 n + 1).toNat - 1

end

end A275902.P3011575364115207505

/-! ## A275902.P10978551168008721617

`A275901(n)+A065185(A275901(n)+1)`
-/

namespace A275902.P10978551168008721617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275901 n + A065185 (A275901 n + 1).toNat

end

end A275902.P10978551168008721617

/-! ## A275902.P10738489167613621029

`A275900(n+1)-1`
-/

namespace A275902.P10738489167613621029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275900 (n + 1) - 1

end

end A275902.P10738489167613621029

/-! ## A275902.P5821595810550668956

`A023443(A275900(n+1))`
-/

namespace A275902.P5821595810550668956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A275900 (n + 1)).toNat

end

end A275902.P5821595810550668956

/-! ## A275902.P3417103386911745586

`A065188(A275899(n+1))-1`
-/

namespace A275902.P3417103386911745586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065188 (A275899 (n + 1)).toNat - 1

end

end A275902.P3417103386911745586

/-! ## A275902.P13674146147569660375

`A276324(n+1)-A275899(n+1)`
-/

namespace A275902.P13674146147569660375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276324 (n + 1) - A275899 (n + 1)

end

end A275902.P13674146147569660375

/-! ## A275902.P13227630310765717458

`A275899(n+1)-(A276325(n+1)+1)`
-/

namespace A275902.P13227630310765717458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275899 (n + 1) - (A276325 (n + 1) + 1)

end

end A275902.P13227630310765717458

/-!
# A275903: Expansion of (1+4*x^2) / (1-5*x+4*x^2-4*x^3).

The programs for A275903, the canonical program `A275903.P8609262099460885234` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275903 has offset 0).

The definition of A275903 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x^2)/(1-5x+4x^2-4x^3))` (program `A275903.P8609262099460885234`, by `A275903.P8609262099460885234.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275903.P8609262099460885234

`ogf((1+4x^2)/(1-5x+4x^2-4x^3))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275903

/-- `ogf((1+4x^2)/(1-5x+4x^2-4x^3))` -/
def P8609262099460885234.Spec : Prop :=
  ∀ n, P8609262099460885234.a n = A275903 n

theorem P8609262099460885234.correct : P8609262099460885234.Spec := by
  intro n
  simp only [A275903]

end A275903

/-! ## A275903.P6458632827351950023

`5*a(n-1)-4*a(n-2)+4*a(n-3)` with `a(0)=1, a(1)=5, a(2)=25`
-/

namespace A275903.P6458632827351950023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 25] fun n a =>
  5 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3)

end

end A275903.P6458632827351950023

namespace A275903

/-- `5*a(n-1)-4*a(n-2)+4*a(n-3)` -/
def P6458632827351950023.Spec : Prop :=
  ∀ n, P6458632827351950023.a n = A275903 n

/-- Found by the tactic `generating_function`. -/
theorem P6458632827351950023.correct : P6458632827351950023.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A275903, Nat.add_sub_cancel, A275903.P6458632827351950023.a, A275903.P8609262099460885234.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A275903

/-!
# A275904: Order of homogeneous linear recurrence satisfied by the Pisot sequence T(n, n^2-n+1).

The programs for A275904, there is no canonical definition to state claims against.
-/

/-! ## A275904.P5661747001630256471

`A344181(∑[n!])`
-/

namespace A275904.P5661747001630256471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344181 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A275904.P5661747001630256471

/-!
# A275905: Expansion of (1-x-2*x^2) / (1-6*x+3*x^2-2*x^3).

The programs for A275905, the canonical program `A275905.P13140588960359052763` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275905 has offset 0).

The definition of A275905 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-2x^2)/(1-6x+3x^2-2x^3))` (program `A275905.P13140588960359052763`, by `A275905.P13140588960359052763.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275905.P13140588960359052763

`ogf((1-x-2x^2)/(1-6x+3x^2-2x^3))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275905

/-- `ogf((1-x-2x^2)/(1-6x+3x^2-2x^3))` -/
def P13140588960359052763.Spec : Prop :=
  ∀ n, P13140588960359052763.a n = A275905 n

theorem P13140588960359052763.correct : P13140588960359052763.Spec := by
  intro n
  simp only [A275905]

end A275905

/-! ## A275905.P17027358346109639525

`6*a(n-1)-3*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=5, a(2)=25`
-/

namespace A275905.P17027358346109639525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 25] fun n a =>
  6 * a (n - 1) - 3 * a (n - 2) + 2 * a (n - 3)

end

end A275905.P17027358346109639525

namespace A275905

/-- `6*a(n-1)-3*a(n-2)+2*a(n-3)` -/
def P17027358346109639525.Spec : Prop :=
  ∀ n, P17027358346109639525.a n = A275905 n

/-- Found by the tactic `generating_function`. -/
theorem P17027358346109639525.correct : P17027358346109639525.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A275905, Nat.add_sub_cancel, A275905.P17027358346109639525.a, A275905.P13140588960359052763.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A275905

/-!
# A275906: Expansion of (1+x+x^2) / (1-4*x-4*x^2-x^3).

The programs for A275906, the canonical program `A275906.P10886345937676994616` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275906 has offset 0).

The definition of A275906 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2)/(1-4x-4x^2-x^3))` (program `A275906.P10886345937676994616`, by `A275906.P10886345937676994616.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275906.P10886345937676994616

`ogf((1+x+x^2)/(1-4x-4x^2-x^3))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275906

/-- `ogf((1+x+x^2)/(1-4x-4x^2-x^3))` -/
def P10886345937676994616.Spec : Prop :=
  ∀ n, P10886345937676994616.a n = A275906 n

theorem P10886345937676994616.correct : P10886345937676994616.Spec := by
  intro n
  simp only [A275906]

end A275906

/-! ## A275906.P13774757180207506296

`4*a(n-1)+4*a(n-2)+a(n-3)` with `a(0)=1, a(1)=5, a(2)=25`
-/

namespace A275906.P13774757180207506296
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 25] fun n a =>
  4 * a (n - 1) + 4 * a (n - 2) + a (n - 3)

end

end A275906.P13774757180207506296

namespace A275906

/-- `4*a(n-1)+4*a(n-2)+a(n-3)` -/
def P13774757180207506296.Spec : Prop :=
  ∀ n, (P13774757180207506296.a n : ℤ) = A275906 n

/-- Found by the tactic `generating_function`. -/
theorem P13774757180207506296.correct : P13774757180207506296.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A275906, Nat.add_sub_cancel, A275906.P13774757180207506296.a, A275906.P10886345937676994616.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A275906

/-! ## A275906.P4189262648958743441

`A285184(2*n)`
-/

namespace A275906.P4189262648958743441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285184 (2 * n)

end

end A275906.P4189262648958743441

namespace A275906

/-- `A285184(2*n)` -/
def P4189262648958743441.Spec : Prop :=
  ∀ n, P4189262648958743441.a n = A275906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4189262648958743441.correct : P4189262648958743441.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275906] [A275906.P4189262648958743441.a, A275906.P10886345937676994616.a] [A285184, A285184.P6384269116124679049.a]

end A275906

/-! ## A275906.P17622735521540666430

`record[A285184(A014681(n))]`
-/

namespace A275906.P17622735521540666430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285184 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275906.P17622735521540666430

namespace A275906

/-- `record[A285184(A014681(n))]` -/
def P17622735521540666430.Spec : Prop :=
  ∀ n, P17622735521540666430.a n = A275906 n

end A275906

/-! ## A275906.P2523015802723641198

`record[A285184(A000265(n+1)-1)]`
-/

namespace A275906.P2523015802723641198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285184 (A000265 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275906.P2523015802723641198

namespace A275906

/-- `record[A285184(A000265(n+1)-1)]` -/
def P2523015802723641198.Spec : Prop :=
  ∀ n, P2523015802723641198.a n = A275906 n

end A275906

/-! ## A275906.P4226712990881267262

`record[gcd(A135523(n+1), A285184(n))]`
-/

namespace A275906.P4226712990881267262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A135523 (n + 1)) (A285184 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275906.P4226712990881267262

namespace A275906

/-- `record[gcd(A135523(n+1), A285184(n))]` -/
def P4226712990881267262.Spec : Prop :=
  ∀ n, (P4226712990881267262.a n : ℤ) = A275906 n

end A275906

/-! ## A275906.P5153702526106779249

`A335242(2*n+1)+A052980(2*n)`
-/

namespace A275906.P5153702526106779249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335242 (2 * n + 1) + A052980 (2 * n)

end

end A275906.P5153702526106779249

namespace A275906

/-- `A335242(2*n+1)+A052980(2*n)` -/
def P5153702526106779249.Spec : Prop :=
  ∀ n, P5153702526106779249.a n = A275906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5153702526106779249.correct : P5153702526106779249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275906] [A275906.P5153702526106779249.a, A275906.P10886345937676994616.a] [A052980, A052980.P17488372593154462851.a, A335242, A335242.P13167726634393333400.a]

end A275906

/-! ## A275906.P1878970313112679044

`A335242(2*n+1)+A110513(2*n)`
-/

namespace A275906.P1878970313112679044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335242 (2 * n + 1) + A110513 (2 * n)

end

end A275906.P1878970313112679044

namespace A275906

/-- `A335242(2*n+1)+A110513(2*n)` -/
def P1878970313112679044.Spec : Prop :=
  ∀ n, P1878970313112679044.a n = A275906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1878970313112679044.correct : P1878970313112679044.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275906] [A275906.P1878970313112679044.a, A275906.P10886345937676994616.a] [A110513, A110513.P513605626266402954.a, A335242, A335242.P13167726634393333400.a]

end A275906

/-! ## A275906.P4861130267433278705

`A052910(2*n+1)-A193641(2*n)`
-/

namespace A275906.P4861130267433278705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052910 (2 * n + 1) - A193641 (2 * n)

end

end A275906.P4861130267433278705

namespace A275906

/-- `A052910(2*n+1)-A193641(2*n)` -/
def P4861130267433278705.Spec : Prop :=
  ∀ n, P4861130267433278705.a n = A275906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4861130267433278705.correct : P4861130267433278705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275906] [A275906.P4861130267433278705.a, A275906.P10886345937676994616.a] [A052910, A052910.P16454518782238249052.a, A193641, A193641.P7593706893453398985.a]

end A275906

/-! ## A275906.P5420430305537355542

`A183304(2*n+1)-A335274(2*n)`
-/

namespace A275906.P5420430305537355542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183304 (2 * n + 1) - A335274 (2 * n)

end

end A275906.P5420430305537355542

namespace A275906

/-- `A183304(2*n+1)-A335274(2*n)` -/
def P5420430305537355542.Spec : Prop :=
  ∀ n, P5420430305537355542.a n = A275906 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5420430305537355542.correct : P5420430305537355542.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275906] [A275906.P5420430305537355542.a, A275906.P10886345937676994616.a] [A183304, A183304.P15615270095175276069.a, A335274, A335274.P16387569500275717687.a]

end A275906

/-! ## A275906.P7530714167325676664

`A335274(2*n+1)-A214260(2*n)`
-/

namespace A275906.P7530714167325676664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335274 (2 * n + 1) - A214260 (2 * n)

end

end A275906.P7530714167325676664

namespace A275906

/-- `A335274(2*n+1)-A214260(2*n)` -/
def P7530714167325676664.Spec : Prop :=
  ∀ n, P7530714167325676664.a n = A275906 n

end A275906

/-! ## A275906.P9746467371345693771

`record[A285184(A117909(A330396(n)))]`
-/

namespace A275906.P9746467371345693771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285184 (A117909 (A330396 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275906.P9746467371345693771

namespace A275906

/-- `record[A285184(A117909(A330396(n)))]` -/
def P9746467371345693771.Spec : Prop :=
  ∀ n, P9746467371345693771.a n = A275906 n

end A275906

/-! ## A275906.P9218688670027906753

`record[A285184(A008611(A000265(n+1)))]`
-/

namespace A275906.P9218688670027906753
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285184 (A008611 (A000265 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275906.P9218688670027906753

namespace A275906

/-- `record[A285184(A008611(A000265(n+1)))]` -/
def P9218688670027906753.Spec : Prop :=
  ∀ n, P9218688670027906753.a n = A275906 n

end A275906

/-! ## A275906.P17304412536013192816

`A110513(2*n+1)+A335274(2*n+1)+A110513(2*n)`
-/

namespace A275906.P17304412536013192816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110513 (2 * n + 1) + (A335274 (2 * n + 1) + A110513 (2 * n))

end

end A275906.P17304412536013192816

namespace A275906

/-- `A110513(2*n+1)+A335274(2*n+1)+A110513(2*n)` -/
def P17304412536013192816.Spec : Prop :=
  ∀ n, P17304412536013192816.a n = A275906 n

end A275906

/-! ## A275906.P3323589698890588551

`A214260(2*n+1)+A008998(2*n)-A052980(2*n+1)`
-/

namespace A275906.P3323589698890588551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214260 (2 * n + 1) + (A008998 (2 * n) - A052980 (2 * n + 1))

end

end A275906.P3323589698890588551

namespace A275906

/-- `A214260(2*n+1)+A008998(2*n)-A052980(2*n+1)` -/
def P3323589698890588551.Spec : Prop :=
  ∀ n, P3323589698890588551.a n = A275906 n

end A275906

/-! ## A275906.P18015549817168970967

`A335274(2*n+1)+A052980(2*n)-A052980(2*n+1)`
-/

namespace A275906.P18015549817168970967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335274 (2 * n + 1) + (A052980 (2 * n) - A052980 (2 * n + 1))

end

end A275906.P18015549817168970967

namespace A275906

/-- `A335274(2*n+1)+A052980(2*n)-A052980(2*n+1)` -/
def P18015549817168970967.Spec : Prop :=
  ∀ n, P18015549817168970967.a n = A275906 n

end A275906

/-! ## A275906.P3978953301046158302

`A335274(2*n+1)+A008998(2*n)-A193641(2*n+1)`
-/

namespace A275906.P3978953301046158302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335274 (2 * n + 1) + (A008998 (2 * n) - A193641 (2 * n + 1))

end

end A275906.P3978953301046158302

namespace A275906

/-- `A335274(2*n+1)+A008998(2*n)-A193641(2*n+1)` -/
def P3978953301046158302.Spec : Prop :=
  ∀ n, P3978953301046158302.a n = A275906 n

end A275906

/-! ## A275906.P167492015681855267

`A190512(2*n+1)+A190512(2*n)-A332647(2*n+1)`
-/

namespace A275906.P167492015681855267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190512 (2 * n + 1) + (A190512 (2 * n) - A332647 (2 * n + 1))

end

end A275906.P167492015681855267

namespace A275906

/-- `A190512(2*n+1)+A190512(2*n)-A332647(2*n+1)` -/
def P167492015681855267.Spec : Prop :=
  ∀ n, P167492015681855267.a n = A275906 n

end A275906

/-! ## A275906.P2036213790654716132

`A008998(2*n+1)+A193641(2*n+1)-A332647(2*n+1)`
-/

namespace A275906.P2036213790654716132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 (2 * n + 1) + (A193641 (2 * n + 1) - A332647 (2 * n + 1))

end

end A275906.P2036213790654716132

namespace A275906

/-- `A008998(2*n+1)+A193641(2*n+1)-A332647(2*n+1)` -/
def P2036213790654716132.Spec : Prop :=
  ∀ n, P2036213790654716132.a n = A275906 n

end A275906

/-! ## A275906.P5370995574471545005

`A008998(2*n+1)+A335242(2*n+1)-A193641(2*n+1)`
-/

namespace A275906.P5370995574471545005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008998 (2 * n + 1) + (A335242 (2 * n + 1) - A193641 (2 * n + 1))

end

end A275906.P5370995574471545005

namespace A275906

/-- `A008998(2*n+1)+A335242(2*n+1)-A193641(2*n+1)` -/
def P5370995574471545005.Spec : Prop :=
  ∀ n, P5370995574471545005.a n = A275906 n

end A275906

/-!
# A275907: Expansion of (1+x-x^3) / (1-4*x-x^4-x^5).

The programs for A275907, the canonical program `A275907.P18310366663331206634` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275907 has offset 0).

The definition of A275907 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x-x^3)/(1-4x-x^4-x^5))` (program `A275907.P18310366663331206634`, by `A275907.P18310366663331206634.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275907.P18310366663331206634

`ogf((1+x-x^3)/(1-4x-x^4-x^5))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275907

/-- `ogf((1+x-x^3)/(1-4x-x^4-x^5))` -/
def P18310366663331206634.Spec : Prop :=
  ∀ n, P18310366663331206634.a n = A275907 n

theorem P18310366663331206634.correct : P18310366663331206634.Spec := by
  intro n
  simp only [A275907]

end A275907

/-! ## A275907.P8753829510258384213

`4*a(n-1)+a(n-4)+a(n-5)` with `a(0)=1, a(1)=5, a(2)=20, a(3)=79, a(4)=317`
-/

namespace A275907.P8753829510258384213
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 20, 79, 317] fun n a =>
  4 * a (n - 1) + a (n - 4) + a (n - 5)

end

end A275907.P8753829510258384213

namespace A275907

/-- `4*a(n-1)+a(n-4)+a(n-5)` -/
def P8753829510258384213.Spec : Prop :=
  ∀ n, (P8753829510258384213.a n : ℤ) = A275907 n

/-- Found by the tactic `generating_function`. -/
theorem P8753829510258384213.correct : P8753829510258384213.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A275907, Nat.add_sub_cancel, A275907.P8753829510258384213.a, A275907.P18310366663331206634.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A275907

/-!
# A275908: Expansion of (1+2*x+4*x^2+4*x^3+6*x^4+4*x^5+x^6) / (1-3*x-x^2-6*x^3-7*x^4-7*x^5-5*x^6-x^7).

The programs for A275908, the canonical program `A275908.P15595987068960126500` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275908 has offset 0).

The definition of A275908 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+2x+4x^2+4x^3+6x^4+4x^5+x^6)/(1-3x-x^2-6x^3-7x^4-7x^5-5x^6-x^7))` (program `A275908.P15595987068960126500`, by `A275908.P15595987068960126500.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275908.P15595987068960126500

`ogf((1+2x+4x^2+4x^3+6x^4+4x^5+x^6)/(1-3x-x^2-6x^3-7x^4-7x^5-5x^6-x^7))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275908

/-- `ogf((1+2x+4x^2+4x^3+6x^4+4x^5+x^6)/(1-3x-x^2-6x^3-7x^4-7x^5-5x^6-x^7))` -/
def P15595987068960126500.Spec : Prop :=
  ∀ n, P15595987068960126500.a n = A275908 n

theorem P15595987068960126500.correct : P15595987068960126500.Spec := by
  intro n
  simp only [A275908]

end A275908

/-! ## A275908.P7718731062070495161

`∑[record[A103221(A215008(n))]]`
-/

namespace A275908.P7718731062070495161
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (A215008 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275908.P7718731062070495161

namespace A275908

/-- `∑[record[A103221(A215008(n))]]` -/
def P7718731062070495161.Spec : Prop :=
  ∀ n, P7718731062070495161.a n = A275908 n

end A275908

/-!
# A275909: Expansion of (1+4*x+8*x^2+8*x^3+7*x^4+4*x^5+2*x^6) / (1-x-7*x^2-12*x^3-6*x^4-7*x^5-4*x^6-2*x^7).

The programs for A275909, the canonical program `A275909.P10810110144280063339` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275909 has offset 0).

The definition of A275909 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+4x+8x^2+8x^3+7x^4+4x^5+2x^6)/(1-x-7x^2-12x^3-6x^4-7x^5-4x^6-2x^7))` (program `A275909.P10810110144280063339`, by `A275909.P10810110144280063339.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275909.P10810110144280063339

`ogf((1+4x+8x^2+8x^3+7x^4+4x^5+2x^6)/(1-x-7x^2-12x^3-6x^4-7x^5-4x^6-2x^7))`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275909

/-- `ogf((1+4x+8x^2+8x^3+7x^4+4x^5+2x^6)/(1-x-7x^2-12x^3-6x^4-7x^5-4x^6-2x^7))` -/
def P10810110144280063339.Spec : Prop :=
  ∀ n, P10810110144280063339.a n = A275909 n

theorem P10810110144280063339.correct : P10810110144280063339.Spec := by
  intro n
  simp only [A275909]

end A275909

/-! ## A275909.P14989033624040736096

`A006861(2*(n+1))-A003987(A064846(n+1))`
-/

namespace A275909.P14989033624040736096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006861 (2 * (n + 1)) - A003987 (A064846 (n + 1)).toNat

end

end A275909.P14989033624040736096

namespace A275909

/-- `A006861(2*(n+1))-A003987(A064846(n+1))` -/
def P14989033624040736096.Spec : Prop :=
  ∀ n, P14989033624040736096.a n = A275909 n

end A275909

/-!
# A275910: Numbers not congruent to 0, 1 or 8 mod 9.

The programs for A275910, the canonical program `A275910.P4936554695765272271` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275910 has offset 1).

The definition of A275910 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A275910.P8682243598024707040

`ogf((2+x+x^2+x^3+x^4+x^5+2x^6)/(1-x-x^6+x^7))`
-/

namespace A275910.P8682243598024707040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1, 2] [1, -1, 0, 0, 0, 0, -1, 1] n

end

end A275910.P8682243598024707040

namespace A275910

/-- `ogf((2+x+x^2+x^3+x^4+x^5+2x^6)/(1-x-x^6+x^7))` -/
def P8682243598024707040.Spec : Prop :=
  ∀ n, P8682243598024707040.a n = A275910 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8682243598024707040.correct : P8682243598024707040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A275910, Nat.add_sub_cancel, A275910.P8682243598024707040.a, A275910.P4936554695765272271.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A275910

/-! ## A275910.P4936554695765272271

`a(n-1)+a(n-6)-a(n-7)` with `a(0)=2, a(1)=3, a(2)=4, a(3)=5, a(4)=6, a(5)=7, a(6)=11`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275910

/-- `a(n-1)+a(n-6)-a(n-7)` -/
def P4936554695765272271.Spec : Prop :=
  ∀ n, P4936554695765272271.a n = A275910 (n + 1)

theorem P4936554695765272271.correct : P4936554695765272271.Spec := by
  intro n
  simp only [A275910, Nat.add_sub_cancel]

end A275910

/-! ## A275910.P15573023229799138927

`comp[6*round(n/3)+n]`
-/

namespace A275910.P15573023229799138927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * SequenceMachineLib.roundAway ((n : ℚ) / 3) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A275910.P15573023229799138927

namespace A275910

/-- `comp[6*round(n/3)+n]` -/
def P15573023229799138927.Spec : Prop :=
  ∀ n, (P15573023229799138927.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P14203600958906744465

`lt[0, n*(dr(n+2)-3)]`
-/

namespace A275910.P14203600958906744465
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((SequenceMachineLib.digitalRoot (n + 2 : ℤ) : ℤ) - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A275910.P14203600958906744465

namespace A275910

/-- `lt[0, n*(dr(n+2)-3)]` -/
def P14203600958906744465.Spec : Prop :=
  ∀ n, (P14203600958906744465.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P13795383700841043130

`lt[n+3, dr(n+2)+n]`
-/

namespace A275910.P13795383700841043130
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n + 2 : ℤ) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A275910.P13795383700841043130

namespace A275910

/-- `lt[n+3, dr(n+2)+n]` -/
def P13795383700841043130.Spec : Prop :=
  ∀ n, (P13795383700841043130.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P15551376786406780243

`lt[n+2, (n+1)%9+n]`
-/

namespace A275910.P15551376786406780243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 9 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A275910.P15551376786406780243

namespace A275910

/-- `lt[n+2, (n+1)%9+n]` -/
def P15551376786406780243.Spec : Prop :=
  ∀ n, (P15551376786406780243.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P3983770427675366070

`lt[(dr(1-n)-5)*(n-2), n]`
-/

namespace A275910.P3983770427675366070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digitalRoot (1 - (n : ℤ)) : ℤ) - 5) * ((n : ℤ) - 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A275910.P3983770427675366070

namespace A275910

/-- `lt[(dr(1-n)-5)*(n-2), n]` -/
def P3983770427675366070.Spec : Prop :=
  ∀ n, (P3983770427675366070.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P3104122762284172054

`floor(∑[A040253(n)/4+1]/2)`
-/

namespace A275910.P3104122762284172054
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A040253 n : ℚ) / 4 + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(∑ j ∈ Finset.range (n + 1), f1 j) / 2⌋

end

end A275910.P3104122762284172054

namespace A275910

/-- `floor(∑[A040253(n)/4+1]/2)` -/
def P3104122762284172054.Spec : Prop :=
  ∀ n, P3104122762284172054.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P182759822263585748

`A097992(n)+A047422(n+1)`
-/

namespace A275910.P182759822263585748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097992 n + A047422 (n + 1)

end

end A275910.P182759822263585748

namespace A275910

/-- `A097992(n)+A047422(n+1)` -/
def P182759822263585748.Spec : Prop :=
  ∀ n, P182759822263585748.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P8517010694518532638

`A152467(n)+A047593(n+1)`
-/

namespace A275910.P8517010694518532638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152467 n + A047593 (n + 1)

end

end A275910.P8517010694518532638

namespace A275910

/-- `A152467(n)+A047593(n+1)` -/
def P8517010694518532638.Spec : Prop :=
  ∀ n, P8517010694518532638.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P17940375432924374212

`∪[A028835(n+1), A350668(n)]`
-/

namespace A275910.P17940375432924374212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028835 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350668 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A275910.P17940375432924374212

namespace A275910

/-- `∪[A028835(n+1), A350668(n)]` -/
def P17940375432924374212.Spec : Prop :=
  ∀ n, (P17940375432924374212.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P9651384719762013694

`∪[A016051(n+1), A056527(n+1)]`
-/

namespace A275910.P9651384719762013694
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016051 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056527 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A275910.P9651384719762013694

namespace A275910

/-- `∪[A016051(n+1), A056527(n+1)]` -/
def P9651384719762013694.Spec : Prop :=
  ∀ n, (P9651384719762013694.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P3720345407300967682

`A168183(A047593(n+1))`
-/

namespace A275910.P3720345407300967682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168183 (A047593 (n + 1)).toNat

end

end A275910.P3720345407300967682

namespace A275910

/-- `A168183(A047593(n+1))` -/
def P3720345407300967682.Spec : Prop :=
  ∀ n, P3720345407300967682.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P5053392484238622573

`A248375(A047602(n+1)+2)`
-/

namespace A275910.P5053392484238622573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248375 (A047602 (n + 1) + 2).toNat

end

end A275910.P5053392484238622573

namespace A275910

/-- `A248375(A047602(n+1)+2)` -/
def P5053392484238622573.Spec : Prop :=
  ∀ n, P5053392484238622573.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P9732791998254190776

`record[A004492(n)-1]`
-/

namespace A275910.P9732791998254190776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004492 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275910.P9732791998254190776

namespace A275910

/-- `record[A004492(n)-1]` -/
def P9732791998254190776.Spec : Prop :=
  ∀ n, P9732791998254190776.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P14603019641250861713

`lt[A004495(n+1), n]`
-/

namespace A275910.P14603019641250861713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004495 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A275910.P14603019641250861713

namespace A275910

/-- `lt[A004495(n+1), n]` -/
def P14603019641250861713.Spec : Prop :=
  ∀ n, (P14603019641250861713.a n : ℤ) = A275910 (n + 1)

end A275910

/-! ## A275910.P5529308017927354003

`lt[A004495(n), n]-1`
-/

namespace A275910.P5529308017927354003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004495 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n : ℤ) - 1

end

end A275910.P5529308017927354003

namespace A275910

/-- `lt[A004495(n), n]-1` -/
def P5529308017927354003.Spec : Prop :=
  ∀ n, P5529308017927354003.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P13289104357612898398

`A028242(A350668(n))`
-/

namespace A275910.P13289104357612898398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (A350668 n).toNat

end

end A275910.P13289104357612898398

namespace A275910

/-- `A028242(A350668(n))` -/
def P13289104357612898398.Spec : Prop :=
  ∀ n, P13289104357612898398.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P12483452015310269976

`A030451(A236348(2*n)+n)`
-/

namespace A275910.P12483452015310269976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030451 (A236348 (2 * n) + (n : ℤ)).toNat

end

end A275910.P12483452015310269976

namespace A275910

/-- `A030451(A236348(2*n)+n)` -/
def P12483452015310269976.Spec : Prop :=
  ∀ n, P12483452015310269976.a n = A275910 (n + 1)

end A275910

/-! ## A275910.P7521519890390410032

`lt[A006369(2*n), A006369(A006369(2*n))]`
-/

namespace A275910.P7521519890390410032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006369 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006369 (A006369 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A275910.P7521519890390410032

namespace A275910

/-- `lt[A006369(2*n), A006369(A006369(2*n))]` -/
def P7521519890390410032.Spec : Prop :=
  ∀ n, (P7521519890390410032.a n : ℤ) = A275910 (n + 1)

end A275910

/-!
# A275911: Intersection of A025487 and A026477.

The programs for A275911, there is no canonical definition to state claims against.
-/

/-! ## A275911.P16826305750573546212

`record[A278266(n+1)]`
-/

namespace A275911.P16826305750573546212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275911.P16826305750573546212

/-! ## A275911.P6528788028260267460

`filter[A026477(n+1), A322585(#)]`
-/

namespace A275911.P6528788028260267460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026477 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A275911.P6528788028260267460

/-! ## A275911.P12111854775717135632

`∩[A025487(n+1), A026477(n+1)]`
-/

namespace A275911.P12111854775717135632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026477 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A275911.P12111854775717135632

/-! ## A275911.P6331577408162149961

`∩[A026477(n+1), A333964(n+1)]`
-/

namespace A275911.P6331577408162149961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026477 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A275911.P6331577408162149961

/-! ## A275911.P16958409036800150341

`∩[A026477(n+1), A178799(n)+a(n-1)]` with `a(0)=1`
-/

namespace A275911.P16958409036800150341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026477 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A178799 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A275911.P16958409036800150341

/-!
# A275912: G.f. is square root of g.f. for A239112.

The programs for A275912, there is no canonical definition to state claims against.
-/

/-! ## A275912.P4295073931857426814

`A337870(n)-A000120(A092721(n))`
-/

namespace A275912.P4295073931857426814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337870 n - A000120 (A092721 n).toNat

end

end A275912.P4295073931857426814

/-! ## A275912.P5319989752967176595

`A337870(A092721(n)+n)`
-/

namespace A275912.P5319989752967176595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337870 (A092721 n + (n : ℤ)).toNat

end

end A275912.P5319989752967176595

/-!
# A275913: A close cousin of A222313 (see Cobeli et al. 2015 for precise definition).

The programs for A275913, there is no canonical definition to state claims against.
-/

/-! ## A275913.P664969697151353057

`∑[A060272(∑[A204064(n)])]`
-/

namespace A275913.P664969697151353057
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204064 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060272 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275913.P664969697151353057

/-! ## A275913.P3653156016089639011

`record[A002487(p?[A063949(n+1)])]`
-/

namespace A275913.P3653156016089639011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063949 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275913.P3653156016089639011

/-! ## A275913.P11953641196071583972

`record[A318509(p?[A063949(n+1)])]`
-/

namespace A275913.P11953641196071583972
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063949 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318509 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275913.P11953641196071583972

/-! ## A275913.P14095664441389373474

`record[and(A104192(n+1), A246497(n+1))]`
-/

namespace A275913.P14095664441389373474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A104192 (n + 1)) (A246497 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275913.P14095664441389373474

/-! ## A275913.P7867290242250153373

`comp[A312894(A310937(n+2))-A312892(3*n)]`
-/

namespace A275913.P7867290242250153373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312894 (A310937 (n + 2)).toNat - A312892 (3 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A275913.P7867290242250153373

/-!
# A275914: A close cousin of A222311 (see Cobeli et al. 2015 for precise definition).

The programs for A275914, there is no canonical definition to state claims against.
-/

/-! ## A275914.P13585055409849470549

`A160756(∑[C(n, 3)])+n`
-/

namespace A275914.P13585055409849470549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160756 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A275914.P13585055409849470549

/-! ## A275914.P10306754308854756096

`A344911(2^n)+char[xor(n, Δ[n²])]`
-/

namespace A275914.P10306754308854756096
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344911 (2 ^ n) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A275914.P10306754308854756096

/-! ## A275914.P2291433650028561787

`A259445((n+1)!)/round(sqrt(2*n))!`
-/

namespace A275914.P2291433650028561787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259445 (Nat.factorial (n + 1)) : ℚ) / (Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat : ℚ)

end

end A275914.P2291433650028561787

/-!
# A275915: First differences of A273059.

The programs for A275915, there is no canonical definition to state claims against.
-/

/-! ## A275915.P10814981903833835181

`Δ[A273059(n)]`
-/

namespace A275915.P10814981903833835181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275915.P10814981903833835181

/-! ## A275915.P5029781857307082925

`A273059(1+n)-A273059(n)`
-/

namespace A275915.P5029781857307082925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (1 + n) - A273059 n

end

end A275915.P5029781857307082925

/-! ## A275915.P14088168203697911476

`record[A273059(A027656(n))]-A273059(n)`
-/

namespace A275915.P14088168203697911476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (A027656 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A273059 n

end

end A275915.P14088168203697911476

/-! ## A275915.P9687604875587876102

`record[A273059(A008611(n))]-A273059(n)`
-/

namespace A275915.P9687604875587876102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (A008611 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A273059 n

end

end A275915.P9687604875587876102

/-! ## A275915.P15446573104258242239

`record[A273059(A286552(n))]-A273059(n)`
-/

namespace A275915.P15446573104258242239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (A286552 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A273059 n

end

end A275915.P15446573104258242239

/-! ## A275915.P14866417665260439626

`record[A273059(A110659(n))]-A273059(n)`
-/

namespace A275915.P14866417665260439626
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (A110659 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A273059 n

end

end A275915.P14866417665260439626

/-! ## A275915.P9477573588864093233

`record[A273059(A274640(n))]-A273059(n)`
-/

namespace A275915.P9477573588864093233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (A274640 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A273059 n

end

end A275915.P9477573588864093233

/-!
# A275916: a(n) = A273059(4n).

The programs for A275916, there is no canonical definition to state claims against.
-/

/-! ## A275916.P6919366036912896061

`A273059(4*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A275916.P6919366036912896061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (4 * n)

end

end A275916.P6919366036912896061

/-! ## A275916.P16883320365192595735

`record[A273059(lcm(2, n+1)-2)]`
-/

namespace A275916.P16883320365192595735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (Nat.lcm 2 (n + 1) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275916.P16883320365192595735

/-! ## A275916.P6367314777876405450

`A273059(A008574(n))%A016756(n)`
-/

namespace A275916.P6367314777876405450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A273059 (A008574 n).toNat) (A016756 n)

end

end A275916.P6367314777876405450

/-! ## A275916.P16298736608733171472

`A275917(n)-A275915(4*n)`
-/

namespace A275916.P16298736608733171472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275917 n - A275915 (4 * n)

end

end A275916.P16298736608733171472

/-! ## A275916.P5788287702149142217

`record[A273059(A066104(n))]`
-/

namespace A275916.P5788287702149142217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (A066104 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275916.P5788287702149142217

/-! ## A275916.P767504887276510625

`record[A273059(and(n, A014681(n)))]`
-/

namespace A275916.P767504887276510625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (Int.land (n : ℤ) (A014681 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275916.P767504887276510625

/-!
# A275917: a(n) = A273059(4n+1).

The programs for A275917, the canonical program `A275917.P15138052319720947312` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275917 has offset 0).

The definition of A275917 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7572 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275917.P3428639946983889587

`A273059(4*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A275917.P3428639946983889587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (4 * n + 1)

end

end A275917.P3428639946983889587

namespace A275917

/-- `A273059(4*n+1)` -/
def P3428639946983889587.Spec : Prop :=
  ∀ n, P3428639946983889587.a n = A275917 n

end A275917

/-! ## A275917.P17193754110578988050

`record[A273059(lcm(2, 1+n)-1)]`
-/

namespace A275917.P17193754110578988050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (Nat.lcm 2 (1 + n) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275917.P17193754110578988050

namespace A275917

/-- `record[A273059(lcm(2, 1+n)-1)]` -/
def P17193754110578988050.Spec : Prop :=
  ∀ n, P17193754110578988050.a n = A275917 n

end A275917

/-! ## A275917.P15138052319720947312

`2*A275918(n)-A275919(n)`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A275917

/-- `2*A275918(n)-A275919(n)` -/
def P15138052319720947312.Spec : Prop :=
  ∀ n, P15138052319720947312.a n = A275917 n

theorem P15138052319720947312.correct : P15138052319720947312.Spec := by
  intro n
  simp only [A275917]

end A275917

/-! ## A275917.P4847231966758127838

`A275918(n)-(A140101(n+1)+A140101(n+1))`
-/

namespace A275917.P4847231966758127838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275918 n - (A140101 (n + 1) + A140101 (n + 1))

end

end A275917.P4847231966758127838

namespace A275917

/-- `A275918(n)-(A140101(n+1)+A140101(n+1))` -/
def P4847231966758127838.Spec : Prop :=
  ∀ n, P4847231966758127838.a n = A275917 n

/-- Found by the tactic `unfold_references`. -/
theorem P4847231966758127838.correct : P4847231966758127838.Spec := by
  intro n
  simp only [A275917, Nat.add_sub_cancel, A275917.P4847231966758127838.a, A275917.P15138052319720947312.a, A140101, A140101.P5429210133000263909.f1, A140101.P5429210133000263909.a, A275918, A275918.P6241858997175305561.a, A275919, A275919.P913546030390113803.a, A003265, A003265.P1824215656796251863.f1, A003265.P1824215656796251863.f2, A003265.P1824215656796251863.a, A140102, A140102.P16844048890590534396.f1, A140102.P16844048890590534396.a, A140103, A140103.P10507657659334909874.a, A140100, A140100.P9463033727352148210.a, A278040, A278040.P10650196326427599491.a, A317193, A317193.P18004838650772544633.a, A003145, A003145.P16204300471705086444.f1, A003145.P16204300471705086444.f2, A003145.P16204300471705086444.a, A057078, A057078.P4951435475119423572.a, A276793, A276793.P6692856727762475709.a, A356898, A356898.P16091136273710875746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275917

/-! ## A275917.P7397907015376586094

`A056847(A275918(n))`
-/

namespace A275917.P7397907015376586094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056847 (A275918 n).toNat

end

end A275917.P7397907015376586094

namespace A275917

/-- `A056847(A275918(n))` -/
def P7397907015376586094.Spec : Prop :=
  ∀ n, P7397907015376586094.a n = A275917 n

end A275917

/-!
# A275918: a(n) = A273059(4n+2).

The programs for A275918, the canonical program `A275918.P6241858997175305561` is in `Seq.B011.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275918 has offset 0).

The definition of A275918 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7572 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275918.P10673371200247422337

`A273059(4*n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A275918.P10673371200247422337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (4 * n + 2)

end

end A275918.P10673371200247422337

namespace A275918

/-- `A273059(4*n+2)` -/
def P10673371200247422337.Spec : Prop :=
  ∀ n, P10673371200247422337.a n = A275918 n

end A275918

/-! ## A275918.P2661526183243556429

`record[A273059(lcm(2, 1+n))]`
-/

namespace A275918.P2661526183243556429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (Nat.lcm 2 (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275918.P2661526183243556429

namespace A275918

/-- `record[A273059(lcm(2, 1+n))]` -/
def P2661526183243556429.Spec : Prop :=
  ∀ n, P2661526183243556429.a n = A275918 n

end A275918

/-! ## A275918.P10534152605639349376

`record[A273059(xor(3, 2*n)-1)]`
-/

namespace A275918.P10534152605639349376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (Nat.xor 3 (2 * n) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275918.P10534152605639349376

namespace A275918

/-- `record[A273059(xor(3, 2*n)-1)]` -/
def P10534152605639349376.Spec : Prop :=
  ∀ n, P10534152605639349376.a n = A275918 n

end A275918

/-! ## A275918.P17623866067889343336

`(A275919(n)+A275917(n))/2`
-/

namespace A275918.P17623866067889343336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275919 n + A275917 n : ℚ) / 2

end

end A275918.P17623866067889343336

namespace A275918

/-- `(A275919(n)+A275917(n))/2` -/
def P17623866067889343336.Spec : Prop :=
  ∀ n, P17623866067889343336.a n = (A275918 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17623866067889343336.correct : P17623866067889343336.Spec := by
  intro n
  simp only [A275918, Nat.add_sub_cancel, A275918.P17623866067889343336.a, A275918.P6241858997175305561.a, A140101, A140101.P5429210133000263909.f1, A140101.P5429210133000263909.a, A275917, A275917.P15138052319720947312.a, A275919, A275919.P913546030390113803.a, A003265, A003265.P1824215656796251863.f1, A003265.P1824215656796251863.f2, A003265.P1824215656796251863.a, A140102, A140102.P16844048890590534396.f1, A140102.P16844048890590534396.a, A140103, A140103.P10507657659334909874.a, A140100, A140100.P9463033727352148210.a, A278040, A278040.P10650196326427599491.a, A317193, A317193.P18004838650772544633.a, A003145, A003145.P16204300471705086444.f1, A003145.P16204300471705086444.f2, A003145.P16204300471705086444.a, A057078, A057078.P4951435475119423572.a, A276793, A276793.P6692856727762475709.a, A356898, A356898.P16091136273710875746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275918

/-! ## A275918.P15820138860399560528

`A275916(n+1)+A275917(n)-A275919(n)`
-/

namespace A275918.P15820138860399560528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275916 (n + 1) + (A275917 n - A275919 n)

end

end A275918.P15820138860399560528

namespace A275918

/-- `A275916(n+1)+A275917(n)-A275919(n)` -/
def P15820138860399560528.Spec : Prop :=
  ∀ n, P15820138860399560528.a n = A275918 n

end A275918

/-! ## A275918.P7286907231377392461

`A140101(n+1)+A275917(n)+A140101(n+1)`
-/

namespace A275918.P7286907231377392461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140101 (n + 1) + (A275917 n + A140101 (n + 1))

end

end A275918.P7286907231377392461

namespace A275918

/-- `A140101(n+1)+A275917(n)+A140101(n+1)` -/
def P7286907231377392461.Spec : Prop :=
  ∀ n, P7286907231377392461.a n = A275918 n

/-- Found by the tactic `unfold_references`. -/
theorem P7286907231377392461.correct : P7286907231377392461.Spec := by
  intro n
  simp only [A275918, Nat.add_sub_cancel, A275918.P7286907231377392461.a, A275918.P6241858997175305561.a, A140101, A140101.P5429210133000263909.f1, A140101.P5429210133000263909.a, A275917, A275917.P15138052319720947312.a, A275919, A275919.P913546030390113803.a, A003265, A003265.P1824215656796251863.f1, A003265.P1824215656796251863.f2, A003265.P1824215656796251863.a, A140102, A140102.P16844048890590534396.f1, A140102.P16844048890590534396.a, A140103, A140103.P10507657659334909874.a, A140100, A140100.P9463033727352148210.a, A278040, A278040.P10650196326427599491.a, A317193, A317193.P18004838650772544633.a, A003145, A003145.P16204300471705086444.f1, A003145.P16204300471705086444.f2, A003145.P16204300471705086444.a, A057078, A057078.P4951435475119423572.a, A276793, A276793.P6692856727762475709.a, A356898, A356898.P16091136273710875746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275918

/-! ## A275918.P6241858997175305561

`A275919(n)-(A140101(n+1)+A140101(n+1))`

The canonical program, it is in `Seq.B011.C000`.
-/

namespace A275918

/-- `A275919(n)-(A140101(n+1)+A140101(n+1))` -/
def P6241858997175305561.Spec : Prop :=
  ∀ n, P6241858997175305561.a n = A275918 n

theorem P6241858997175305561.correct : P6241858997175305561.Spec := by
  intro n
  simp only [A275918]

end A275918

/-! ## A275918.P200832879177799698

`record[A273059(A066104(n)+2)]`
-/

namespace A275918.P200832879177799698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (A066104 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275918.P200832879177799698

namespace A275918

/-- `record[A273059(A066104(n)+2)]` -/
def P200832879177799698.Spec : Prop :=
  ∀ n, P200832879177799698.a n = A275918 n

end A275918

/-!
# A275919: a(n) = A273059(4n+3).

The programs for A275919, the canonical program `A275919.P913546030390113803` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275919 has offset 0).

The definition of A275919 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7572 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275919.P8143249514582351297

`A273059(4*n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A275919.P8143249514582351297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273059 (4 * n + 3)

end

end A275919.P8143249514582351297

namespace A275919

/-- `A273059(4*n+3)` -/
def P8143249514582351297.Spec : Prop :=
  ∀ n, P8143249514582351297.a n = A275919 n

end A275919

/-! ## A275919.P12526545896319903535

`2*A275918(n)-A275917(n)`
-/

namespace A275919.P12526545896319903535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A275918 n - A275917 n

end

end A275919.P12526545896319903535

namespace A275919

/-- `2*A275918(n)-A275917(n)` -/
def P12526545896319903535.Spec : Prop :=
  ∀ n, P12526545896319903535.a n = A275919 n

/-- Found by the tactic `unfold_references`. -/
theorem P12526545896319903535.correct : P12526545896319903535.Spec := by
  intro n
  simp only [A275919, Nat.add_sub_cancel, A275919.P12526545896319903535.a, A275919.P913546030390113803.a, A140102, A140102.P16844048890590534396.f1, A140102.P16844048890590534396.a, A140103, A140103.P10507657659334909874.a, A275917, A275917.P15138052319720947312.a, A275918, A275918.P6241858997175305561.a, A140100, A140100.P9463033727352148210.a, A140101, A140101.P5429210133000263909.f1, A140101.P5429210133000263909.a, A278040, A278040.P10650196326427599491.a, A003145, A003145.P16204300471705086444.f1, A003145.P16204300471705086444.f2, A003145.P16204300471705086444.a, A003265, A003265.P1824215656796251863.f1, A003265.P1824215656796251863.f2, A003265.P1824215656796251863.a, A276793, A276793.P6692856727762475709.a, A080843, A080843.P14729485223719297457.a, A317193, A317193.P18004838650772544633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275919

/-! ## A275919.P4511385873901225437

`A275916(n+1)-2*A140101(n+1)`
-/

namespace A275919.P4511385873901225437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275916 (n + 1) - 2 * A140101 (n + 1)

end

end A275919.P4511385873901225437

namespace A275919

/-- `A275916(n+1)-2*A140101(n+1)` -/
def P4511385873901225437.Spec : Prop :=
  ∀ n, P4511385873901225437.a n = A275919 n

end A275919

/-! ## A275919.P1369236982538972849

`A140101(n+1)+A275918(n)+A140101(n+1)`
-/

namespace A275919.P1369236982538972849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140101 (n + 1) + (A275918 n + A140101 (n + 1))

end

end A275919.P1369236982538972849

namespace A275919

/-- `A140101(n+1)+A275918(n)+A140101(n+1)` -/
def P1369236982538972849.Spec : Prop :=
  ∀ n, P1369236982538972849.a n = A275919 n

/-- Found by the tactic `unfold_references`. -/
theorem P1369236982538972849.correct : P1369236982538972849.Spec := by
  intro n
  simp only [A275919, Nat.add_sub_cancel, A275919.P1369236982538972849.a, A275919.P913546030390113803.a, A140101, A140101.P5429210133000263909.f1, A140101.P5429210133000263909.a, A140102, A140102.P16844048890590534396.f1, A140102.P16844048890590534396.a, A140103, A140103.P10507657659334909874.a, A275918, A275918.P6241858997175305561.a, A003265, A003265.P1824215656796251863.f1, A003265.P1824215656796251863.f2, A003265.P1824215656796251863.a, A140100, A140100.P9463033727352148210.a, A278040, A278040.P10650196326427599491.a, A003145, A003145.P16204300471705086444.f1, A003145.P16204300471705086444.f2, A003145.P16204300471705086444.a, A276793, A276793.P6692856727762475709.a, A317193, A317193.P18004838650772544633.a, A057078, A057078.P4951435475119423572.a, A080843, A080843.P14729485223719297457.a, A356898, A356898.P16091136273710875746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275919

/-! ## A275919.P913546030390113803

`A140102(n+1)+(A140103(n+1)+A140102(n+1))²`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275919

/-- `A140102(n+1)+(A140103(n+1)+A140102(n+1))²` -/
def P913546030390113803.Spec : Prop :=
  ∀ n, P913546030390113803.a n = A275919 n

theorem P913546030390113803.correct : P913546030390113803.Spec := by
  intro n
  simp only [A275919]

end A275919

/-! ## A275919.P8920738615428036336

`∑{#}[A016825(n), A275915(#)]`
-/

namespace A275919.P8920738615428036336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A275915 k

end

end A275919.P8920738615428036336

namespace A275919

/-- `∑{#}[A016825(n), A275915(#)]` -/
def P8920738615428036336.Spec : Prop :=
  ∀ n, P8920738615428036336.a n = A275919 n

end A275919

/-!
# A275920: Primes that don't divide the number of 3-line Latin rectangles.

The programs for A275920, there is no canonical definition to state claims against.
-/

/-! ## A275920.P7532476399507290892

`p?[lt[A225404(n+2), A309601(n)]]`
-/

namespace A275920.P7532476399507290892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225404 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309601 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A275920.P7532476399507290892

/-! ## A275920.P3998747895430643244

`p?[eq[A354806(n+1), A354841(n+1)]]`
-/

namespace A275920.P3998747895430643244
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354806 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354841 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A275920.P3998747895430643244

/-!
# A275921: Number of reduced 5 X n Latin rectangles.

The programs for A275921, there is no canonical definition to state claims against.
-/

/-! ## A275921.P16882991123378666280

`A001009(A056000(n)+15)`
-/

namespace A275921.P16882991123378666280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001009 (A056000 n + 15).toNat

end

end A275921.P16882991123378666280

/-!
# A275922: Number of reduced 6 X n Latin rectangles.

The programs for A275922, there is no canonical definition to state claims against.
-/

/-! ## A275922.P3790887334165913928

`A001009(eq[7, A131818(n+1)])`
-/

namespace A275922.P3790887334165913928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001009 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A275922.P3790887334165913928

/-!
# A275923: Number of connected arrangements of n circles in the affine plane, in the sense that the union of the solid circles is a connected set.

The programs for A275923, there is no canonical definition to state claims against.
-/

/-! ## A275923.P7737624397873864636

`A288560(n)-A015910(A036720(n))`
-/

namespace A275923.P7737624397873864636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288560 n - A015910 (A036720 n).toNat

end

end A275923.P7737624397873864636

/-!
# A275924: Number of connected arrangements of n circles in the affine plane, in the sense that the union of the boundaries of the circles is a connected set.

The programs for A275924, there is no canonical definition to state claims against.
-/

/-! ## A275924.P1993503233329108623

`∏{e}[(1-n)²!, #*sqrt(2)]`
-/

namespace A275924.P1993503233329108623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((1 - (n : ℤ)) ^ 2).toNat

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p : ℝ) * Real.sqrt (2 : ℝ)

end

end A275924.P1993503233329108623

/-!
# A275925: Trajectory of 3 under repeated application of the morphism sigma: 3 -> 3656, 5 -> 365656, 6 -> 3656656.

The programs for A275925, the canonical program `A275925.P1014596103965212206` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275925 has offset 1).

The definition of A275925 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275925.P5059141028487390771

`dr(xor(13, A277745(n+1)))`
-/

namespace A275925.P5059141028487390771
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.xor 13 (A277745 (n + 1)))

end

end A275925.P5059141028487390771

namespace A275925

/-- `dr(xor(13, A277745(n+1)))` -/
def P5059141028487390771.Spec : Prop :=
  ∀ n, (P5059141028487390771.a n : ℤ) = A275925 (n + 1)

end A275925

/-! ## A275925.P1014596103965212206

`7-gcd(4, A003796(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A275925

/-- `7-gcd(4, A003796(n+1))` -/
def P1014596103965212206.Spec : Prop :=
  ∀ n, P1014596103965212206.a n = A275925 (n + 1)

theorem P1014596103965212206.correct : P1014596103965212206.Spec := by
  intro n
  simp only [A275925, Nat.add_sub_cancel]

end A275925

/-! ## A275925.P14109330495876801634

`and(3, 3*A276790(n))+3`
-/

namespace A275925.P14109330495876801634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (3 * A276790 n) + 3

end

end A275925.P14109330495876801634

namespace A275925

/-- `and(3, 3*A276790(n))+3` -/
def P14109330495876801634.Spec : Prop :=
  ∀ n, P14109330495876801634.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P9396815148669990894

`Δ[A140101(A140101(n)+1-n)]`
-/

namespace A275925.P9396815148669990894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140101 (A140101 n + (1 - (n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275925.P9396815148669990894

namespace A275925

/-- `Δ[A140101(A140101(n)+1-n)]` -/
def P9396815148669990894.Spec : Prop :=
  ∀ n, P9396815148669990894.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P2693028612244971149

`Δ[A140101(1-(n-A140101(n)))]`
-/

namespace A275925.P2693028612244971149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140101 (1 - ((n : ℤ) - A140101 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275925.P2693028612244971149

namespace A275925

/-- `Δ[A140101(1-(n-A140101(n)))]` -/
def P2693028612244971149.Spec : Prop :=
  ∀ n, P2693028612244971149.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P5142420604668567322

`Δ[A140101(A278039(n)+A276791(n))]`
-/

namespace A275925.P5142420604668567322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140101 (A278039 n + A276791 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275925.P5142420604668567322

namespace A275925

/-- `Δ[A140101(A278039(n)+A276791(n))]` -/
def P5142420604668567322.Spec : Prop :=
  ∀ n, P5142420604668567322.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P16633950331652481242

`A140100(A003145(n+1))-A305373(n)`
-/

namespace A275925.P16633950331652481242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140100 (A003145 (n + 1)).toNat - A305373 n

end

end A275925.P16633950331652481242

namespace A275925

/-- `A140100(A003145(n+1))-A305373(n)` -/
def P16633950331652481242.Spec : Prop :=
  ∀ n, P16633950331652481242.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P16949245895341654537

`A003144(n+1)+A003145(n+1)-A305373(n)`
-/

namespace A275925.P16949245895341654537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003144 (n + 1) + (A003145 (n + 1) - A305373 n)

end

end A275925.P16949245895341654537

namespace A275925

/-- `A003144(n+1)+A003145(n+1)-A305373(n)` -/
def P16949245895341654537.Spec : Prop :=
  ∀ n, P16949245895341654537.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P15069914268357760490

`Δ[A305373(n)]`
-/

namespace A275925.P15069914268357760490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305373 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275925.P15069914268357760490

namespace A275925

/-- `Δ[A305373(n)]` -/
def P15069914268357760490.Spec : Prop :=
  ∀ n, P15069914268357760490.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P5790871420410596484

`A305373(n+1)-A305373(n)`
-/

namespace A275925.P5790871420410596484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305373 (n + 1) - A305373 n

end

end A275925.P5790871420410596484

namespace A275925

/-- `A305373(n+1)-A305373(n)` -/
def P5790871420410596484.Spec : Prop :=
  ∀ n, P5790871420410596484.a n = A275925 (n + 1)

end A275925

/-! ## A275925.P4916443767172899710

`runs[A276798(n)]-1`
-/

namespace A275925.P4916443767172899710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276798 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℤ) - 1

end

end A275925.P4916443767172899710

namespace A275925

/-- `runs[A276798(n)]-1` -/
def P4916443767172899710.Spec : Prop :=
  ∀ n, P4916443767172899710.a n = A275925 (n + 1)

end A275925

/-!
# A275926: a(n) = A140099(n) - A140101(n).

The programs for A275926, the canonical program `A275926.P14421314080445003667` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275926 has offset 1).

The definition of A275926 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A140099, A140101, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275926.P14421314080445003667

`A140099(n+1)-A140101(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275926

/-- `A140099(n+1)-A140101(n+1)` -/
def P14421314080445003667.Spec : Prop :=
  ∀ n, P14421314080445003667.a n = A275926 (n + 1)

theorem P14421314080445003667.correct : P14421314080445003667.Spec := by
  intro n
  simp only [A275926, Nat.add_sub_cancel]

end A275926

/-! ## A275926.P14225693930831090268

`Δ[fp[A276407(n+1)]]`
-/

namespace A275926.P14225693930831090268
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276407 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A275926.P14225693930831090268

namespace A275926

/-- `Δ[fp[A276407(n+1)]]` -/
def P14225693930831090268.Spec : Prop :=
  ∀ n, P14225693930831090268.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P17417370938112026453

`char[A276407(1+n)-1]`
-/

namespace A275926.P17417370938112026453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276407 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A275926.P17417370938112026453

namespace A275926

/-- `char[A276407(1+n)-1]` -/
def P17417370938112026453.Spec : Prop :=
  ∀ n, (P17417370938112026453.a n : ℤ) = A275926 (n + 1)

end A275926

/-! ## A275926.P15833229630028443219

`A276404(A158919(1+n))`
-/

namespace A275926.P15833229630028443219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276404 (A158919 (1 + n)).toNat

end

end A275926.P15833229630028443219

namespace A275926

/-- `A276404(A158919(1+n))` -/
def P15833229630028443219.Spec : Prop :=
  ∀ n, P15833229630028443219.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P4440625975765387258

`A158919(n+1)-A003144(n+1)`
-/

namespace A275926.P4440625975765387258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158919 (n + 1) - A003144 (n + 1)

end

end A275926.P4440625975765387258

namespace A275926

/-- `A158919(n+1)-A003144(n+1)` -/
def P4440625975765387258.Spec : Prop :=
  ∀ n, P4440625975765387258.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P4377311436110037056

`A276384(n+1)-A003144(n+1)`
-/

namespace A275926.P4377311436110037056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276384 (n + 1) - A003144 (n + 1)

end

end A275926.P4377311436110037056

namespace A275926

/-- `A276384(n+1)-A003144(n+1)` -/
def P4377311436110037056.Spec : Prop :=
  ∀ n, P4377311436110037056.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P15424960914792246769

`A276385(n+1)-A140101(n+1)`
-/

namespace A275926.P15424960914792246769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276385 (n + 1) - A140101 (n + 1)

end

end A275926.P15424960914792246769

namespace A275926

/-- `A276385(n+1)-A140101(n+1)` -/
def P15424960914792246769.Spec : Prop :=
  ∀ n, P15424960914792246769.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P11781752026486677521

`A277727(A140099(n+1)-(A003144(n+1)+n))`
-/

namespace A275926.P11781752026486677521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277727 (A140099 (n + 1) - (A003144 (n + 1) + (n : ℤ))).toNat

end

end A275926.P11781752026486677521

namespace A275926

/-- `A277727(A140099(n+1)-(A003144(n+1)+n))` -/
def P11781752026486677521.Spec : Prop :=
  ∀ n, P11781752026486677521.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P9724380827158299211

`A003145(n+1)+A140099(n+1)-A003146(n+1)`
-/

namespace A275926.P9724380827158299211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003145 (n + 1) + (A140099 (n + 1) - A003146 (n + 1))

end

end A275926.P9724380827158299211

namespace A275926

/-- `A003145(n+1)+A140099(n+1)-A003146(n+1)` -/
def P9724380827158299211.Spec : Prop :=
  ∀ n, P9724380827158299211.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P11926574257595309381

`A140099(n+1)-(A140102(n+1)+A140100(n+1))`
-/

namespace A275926.P11926574257595309381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140099 (n + 1) - (A140102 (n + 1) + A140100 (n + 1))

end

end A275926.P11926574257595309381

namespace A275926

/-- `A140099(n+1)-(A140102(n+1)+A140100(n+1))` -/
def P11926574257595309381.Spec : Prop :=
  ∀ n, P11926574257595309381.a n = A275926 (n + 1)

end A275926

/-! ## A275926.P9869524607268105918

`A140099(n+1)+A140100(n+1)-A140103(n+1)`
-/

namespace A275926.P9869524607268105918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140099 (n + 1) + (A140100 (n + 1) - A140103 (n + 1))

end

end A275926.P9869524607268105918

namespace A275926

/-- `A140099(n+1)+A140100(n+1)-A140103(n+1)` -/
def P9869524607268105918.Spec : Prop :=
  ∀ n, P9869524607268105918.a n = A275926 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9869524607268105918.correct : P9869524607268105918.Spec := by
  intro n
  simp only [A275926, Nat.add_sub_cancel, A275926.P9869524607268105918.a, A275926.P14421314080445003667.a, A140099, A140099.P7008787564706258569.a, A140100, A140100.P9463033727352148210.a, A140101, A140101.P5429210133000263909.f1, A140101.P5429210133000263909.a, A140103, A140103.P10507657659334909874.a, A003265, A003265.P1824215656796251863.f1, A003265.P1824215656796251863.f2, A003265.P1824215656796251863.a, A158919, A158919.P16021391672900457333.a, A276793, A276793.P6692856727762475709.a, A080843, A080843.P14729485223719297457.a, A317193, A317193.P18004838650772544633.a, A057078, A057078.P4951435475119423572.a, A092782, A092782.P12994304615251165252.a, A356898, A356898.P16091136273710875746.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275926

/-!
# A275927: Lengths of successive runs in A275926.

The programs for A275927, the canonical program `A275927.P12891338890571587874` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275927 has offset 1).

The definition of A275927 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275927.P12891338890571587874

`runs[A275926(1+n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275927

/-- `runs[A275926(1+n)]` -/
def P12891338890571587874.Spec : Prop :=
  ∀ n, (P12891338890571587874.a n : ℤ) = A275927 (n + 1)

theorem P12891338890571587874.correct : P12891338890571587874.Spec := by
  intro n
  simp only [A275927, Nat.add_sub_cancel]

end A275927

/-! ## A275927.P8434334871405694064

`runs[A276404(A158919(1+n))]`
-/

namespace A275927.P8434334871405694064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276404 (A158919 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A275927.P8434334871405694064

namespace A275927

/-- `runs[A276404(A158919(1+n))]` -/
def P8434334871405694064.Spec : Prop :=
  ∀ n, (P8434334871405694064.a n : ℤ) = A275927 (n + 1)

end A275927

/-! ## A275927.P16845353288754063670

`runs[A276404(A276384(n+1))]`
-/

namespace A275927.P16845353288754063670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276404 (A276384 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A275927.P16845353288754063670

namespace A275927

/-- `runs[A276404(A276384(n+1))]` -/
def P16845353288754063670.Spec : Prop :=
  ∀ n, (P16845353288754063670.a n : ℤ) = A275927 (n + 1)

end A275927

/-! ## A275927.P11315881161211715863

`runs[A276404(A278039(n+1))]`
-/

namespace A275927.P11315881161211715863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276404 (A278039 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A275927.P11315881161211715863

namespace A275927

/-- `runs[A276404(A278039(n+1))]` -/
def P11315881161211715863.Spec : Prop :=
  ∀ n, (P11315881161211715863.a n : ℤ) = A275927 (n + 1)

end A275927

/-! ## A275927.P14799087946154869881

`runs[A276404(A140099(n+1)-(n+1))]`
-/

namespace A275927.P14799087946154869881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276404 (A140099 (n + 1) - (n + 1 : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A275927.P14799087946154869881

namespace A275927

/-- `runs[A276404(A140099(n+1)-(n+1))]` -/
def P14799087946154869881.Spec : Prop :=
  ∀ n, (P14799087946154869881.a n : ℤ) = A275927 (n + 1)

end A275927

/-!
# A275929: a(n) = 2*(n-1)! + n + 1.

The programs for A275929, the canonical program `A275929.P1178176991040460651` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275929 has offset 1).

The definition of A275929 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n!+n+1+1` (program `A275929.P1178176991040460651`, by `A275929.P1178176991040460651.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275929.P1178176991040460651

`2*n!+n+1+1`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275929

/-- `2*n!+n+1+1` -/
def P1178176991040460651.Spec : Prop :=
  ∀ n, (P1178176991040460651.a n : ℤ) = A275929 (n + 1)

theorem P1178176991040460651.correct : P1178176991040460651.Spec := by
  intro n
  simp only [A275929, Nat.add_sub_cancel]

end A275929

/-! ## A275929.P5633077038625649578

`2*(1+n!)+n`
-/

namespace A275929.P5633077038625649578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + Nat.factorial n) + n

end

end A275929.P5633077038625649578

namespace A275929

/-- `2*(1+n!)+n` -/
def P5633077038625649578.Spec : Prop :=
  ∀ n, (P5633077038625649578.a n : ℤ) = A275929 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P5633077038625649578.correct : P5633077038625649578.Spec := by
  intro n
  simp only [A275929, Nat.add_sub_cancel, A275929.P5633077038625649578.a, A275929.P1178176991040460651.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A275929

/-! ## A275929.P11857650224176985612

`n-2*xor(n!, -1)`
-/

namespace A275929.P11857650224176985612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2 * Int.xor (Nat.factorial n : ℤ) (-1)

end

end A275929.P11857650224176985612

namespace A275929

/-- `n-2*xor(n!, -1)` -/
def P11857650224176985612.Spec : Prop :=
  ∀ n, P11857650224176985612.a n = A275929 (n + 1)

end A275929

/-! ## A275929.P9073362051482094356

`2+n+n!+n!`
-/

namespace A275929.P9073362051482094356
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n + Nat.factorial n + Nat.factorial n

end

end A275929.P9073362051482094356

namespace A275929

/-- `2+n+n!+n!` -/
def P9073362051482094356.Spec : Prop :=
  ∀ n, (P9073362051482094356.a n : ℤ) = A275929 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P9073362051482094356.correct : P9073362051482094356.Spec := by
  intro n
  simp only [A275929, Nat.add_sub_cancel, A275929.P9073362051482094356.a, A275929.P1178176991040460651.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A275929

/-! ## A275929.P6184157650246152178

`2+(a(n-1)-n)*n` with `a(0)=4`
-/

namespace A275929.P6184157650246152178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  2 + (a (n - 1) - (n : ℤ)) * (n : ℤ)

end

end A275929.P6184157650246152178

namespace A275929

/-- `2+(a(n-1)-n)*n` -/
def P6184157650246152178.Spec : Prop :=
  ∀ n, P6184157650246152178.a n = A275929 (n + 1)

end A275929

/-! ## A275929.P4931611942863349922

`2-n*(n-a(n-1))` with `a(0)=4`
-/

namespace A275929.P4931611942863349922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  2 - (n : ℤ) * ((n : ℤ) - a (n - 1))

end

end A275929.P4931611942863349922

namespace A275929

/-- `2-n*(n-a(n-1))` -/
def P4931611942863349922.Spec : Prop :=
  ∀ n, P4931611942863349922.a n = A275929 (n + 1)

end A275929

/-! ## A275929.P17822171604297204816

`∏[abs(1-n)+1]+2+n`
-/

namespace A275929.P17822171604297204816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + 2 + (n : ℤ)

end

end A275929.P17822171604297204816

namespace A275929

/-- `∏[abs(1-n)+1]+2+n` -/
def P17822171604297204816.Spec : Prop :=
  ∀ n, P17822171604297204816.a n = A275929 (n + 1)

end A275929

/-! ## A275929.P16557027128217388668

`lcm(n, a(n-1)-n)+2` with `a(0)=4`
-/

namespace A275929.P16557027128217388668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  Int.lcm (n : ℤ) ((a (n - 1) : ℤ) - (n : ℤ)) + 2

end

end A275929.P16557027128217388668

namespace A275929

/-- `lcm(n, a(n-1)-n)+2` -/
def P16557027128217388668.Spec : Prop :=
  ∀ n, (P16557027128217388668.a n : ℤ) = A275929 (n + 1)

end A275929

/-! ## A275929.P17179835462391710081

`∏[a(n-1)+1]+n+2` with `a(0)=2, a(1)=1`
-/

namespace A275929.P17179835462391710081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j + (n + 2)

end

end A275929.P17179835462391710081

namespace A275929

/-- `∏[a(n-1)+1]+n+2` -/
def P17179835462391710081.Spec : Prop :=
  ∀ n, (P17179835462391710081.a n : ℤ) = A275929 (n + 1)

end A275929

/-!
# A275930: a(n) = F(n+5)*F(n+2)^5, where F = Fibonacci (A000045).

The programs for A275930, the canonical program `A275930.P15687314291077338652` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275930 has offset 0).

The definition of A275930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n+5)*A000045(n+2)^5` (program `A275930.P15687314291077338652`, by `A275930.P15687314291077338652.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275930.P6216505241874394082

`ogf((5+191x-689x^2-766x^3+311x^4+39x^5-3x^6)/(1-13x-104x^2+260x^3+260x^4-104x^5-13x^6+x^7))`
-/

namespace A275930.P6216505241874394082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 191, -689, -766, 311, 39, -3] [1, -13, -104, 260, 260, -104, -13, 1] n

end

end A275930.P6216505241874394082

namespace A275930

/-- `ogf((5+191x-689x^2-766x^3+311x^4+39x^5-3x^6)/(1-13x-104x^2+260x^3+260x^4-104x^5-13x^6+x^7))` -/
def P6216505241874394082.Spec : Prop :=
  ∀ n, P6216505241874394082.a n = A275930 n

end A275930

/-! ## A275930.P15687314291077338652

`A000045(n+5)*A000045(n+2)^5`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A275930

/-- `A000045(n+5)*A000045(n+2)^5` -/
def P15687314291077338652.Spec : Prop :=
  ∀ n, P15687314291077338652.a n = A275930 n

theorem P15687314291077338652.correct : P15687314291077338652.Spec := by
  intro n
  simp only [A275930]

end A275930

/-! ## A275930.P10357821860151297219

`A000045(n+5)*A056572(n+2)`
-/

namespace A275930.P10357821860151297219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 5) * A056572 (n + 2)

end

end A275930.P10357821860151297219

namespace A275930

/-- `A000045(n+5)*A056572(n+2)` -/
def P10357821860151297219.Spec : Prop :=
  ∀ n, P10357821860151297219.a n = A275930 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10357821860151297219.correct : P10357821860151297219.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275930] [A275930.P10357821860151297219.a, A275930.P15687314291077338652.a] []

end A275930

/-! ## A275930.P3327657414869568364

`A000045(n+2)²²*Δ[A000045(n+3)²]`
-/

namespace A275930.P3327657414869568364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 3) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 2) ^ 2) ^ 2 * (f1 (n + 1) - f1 n)

end

end A275930.P3327657414869568364

namespace A275930

/-- `A000045(n+2)²²*Δ[A000045(n+3)²]` -/
def P3327657414869568364.Spec : Prop :=
  ∀ n, P3327657414869568364.a n = A275930 n

end A275930

/-! ## A275930.P7419844552077285899

`Δ[A006498(2*(n+2))]*A189145(2*(n+1))`
-/

namespace A275930.P7419844552077285899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006498 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A189145 (2 * (n + 1))

end

end A275930.P7419844552077285899

namespace A275930

/-- `Δ[A006498(2*(n+2))]*A189145(2*(n+1))` -/
def P7419844552077285899.Spec : Prop :=
  ∀ n, P7419844552077285899.a n = A275930 n

end A275930

/-!
# A275931: a(n) = F(2*n+3)*F(2*n+1)^3, where F = Fibonacci (A000045).

The programs for A275931, the canonical program `A275931.P15408982950666767152` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275931 has offset 0).

The definition of A275931 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(2*n+3)*A000045(2*n+1)^3` (program `A275931.P15408982950666767152`, by `A275931.P15408982950666767152.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275931.P2933357616744314700

`ogf((2-70x+195x^2-47x^3+x^4)/(1-55x+385x^2-385x^3+55x^4-x^5))`
-/

namespace A275931.P2933357616744314700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -70, 195, -47, 1] [1, -55, 385, -385, 55, -1] n

end

end A275931.P2933357616744314700

namespace A275931

/-- `ogf((2-70x+195x^2-47x^3+x^4)/(1-55x+385x^2-385x^3+55x^4-x^5))` -/
def P2933357616744314700.Spec : Prop :=
  ∀ n, P2933357616744314700.a n = A275931 n

end A275931

/-! ## A275931.P15408982950666767152

`A000045(2*n+3)*A000045(2*n+1)^3`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A275931

/-- `A000045(2*n+3)*A000045(2*n+1)^3` -/
def P15408982950666767152.Spec : Prop :=
  ∀ n, P15408982950666767152.a n = A275931 n

theorem P15408982950666767152.correct : P15408982950666767152.Spec := by
  intro n
  simp only [A275931]

end A275931

/-! ## A275931.P10549097116132641315

`A064170(3+n)*A081068(n)`
-/

namespace A275931.P10549097116132641315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064170 (3 + n) * A081068 n

end

end A275931.P10549097116132641315

namespace A275931

/-- `A064170(3+n)*A081068(n)` -/
def P10549097116132641315.Spec : Prop :=
  ∀ n, P10549097116132641315.a n = A275931 n

end A275931

/-! ## A275931.P5346687881456020884

`A122367(n)^3*A048575(n)`
-/

namespace A275931.P5346687881456020884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 n ^ 3 * A048575 n

end

end A275931.P5346687881456020884

namespace A275931

/-- `A122367(n)^3*A048575(n)` -/
def P5346687881456020884.Spec : Prop :=
  ∀ n, P5346687881456020884.a n = A275931 n

end A275931

/-! ## A275931.P1404890734712867079

`∑[A033891(n)]+A003482(n)²`
-/

namespace A275931.P1404890734712867079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033891 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A003482 n ^ 2

end

end A275931.P1404890734712867079

namespace A275931

/-- `∑[A033891(n)]+A003482(n)²` -/
def P1404890734712867079.Spec : Prop :=
  ∀ n, P1404890734712867079.a n = A275931 n

end A275931

/-! ## A275931.P13529147808232824342

`A081018(n+1)+A003482(n)²`
-/

namespace A275931.P13529147808232824342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081018 (n + 1) + A003482 n ^ 2

end

end A275931.P13529147808232824342

namespace A275931

/-- `A081018(n+1)+A003482(n)²` -/
def P13529147808232824342.Spec : Prop :=
  ∀ n, P13529147808232824342.a n = A275931 n

end A275931

/-! ## A275931.P9281898473217844769

`(A081016(n)+1)²-A081004(n)`
-/

namespace A275931.P9281898473217844769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A081016 n + 1) ^ 2 - A081004 n

end

end A275931.P9281898473217844769

namespace A275931

/-- `(A081016(n)+1)²-A081004(n)` -/
def P9281898473217844769.Spec : Prop :=
  ∀ n, P9281898473217844769.a n = A275931 n

end A275931

/-! ## A275931.P17974783810607455096

`A007598(2*n+1)+A081016(n)²`
-/

namespace A275931.P17974783810607455096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007598 (2 * n + 1) + A081016 n ^ 2

end

end A275931.P17974783810607455096

namespace A275931

/-- `A007598(2*n+1)+A081016(n)²` -/
def P17974783810607455096.Spec : Prop :=
  ∀ n, P17974783810607455096.a n = A275931 n

end A275931

/-! ## A275931.P6018662512894832831

`A099496(n)²*A059929(2*n+1)`
-/

namespace A275931.P6018662512894832831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099496 n ^ 2 * A059929 (2 * n + 1)

end

end A275931.P6018662512894832831

namespace A275931

/-- `A099496(n)²*A059929(2*n+1)` -/
def P6018662512894832831.Spec : Prop :=
  ∀ n, P6018662512894832831.a n = A275931 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6018662512894832831.correct : P6018662512894832831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275931] [A275931.P6018662512894832831.a, A275931.P15408982950666767152.a] [A000045, A000045.P11838749114346432762.a, A059929, A059929.P14941979031348209831.a, A099496, A099496.P9995660212830348643.a]

end A275931

/-! ## A275931.P11371869383020375925

`A059929(2*n+1)*A208176(2*n)`
-/

namespace A275931.P11371869383020375925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059929 (2 * n + 1) * A208176 (2 * n)

end

end A275931.P11371869383020375925

namespace A275931

/-- `A059929(2*n+1)*A208176(2*n)` -/
def P11371869383020375925.Spec : Prop :=
  ∀ n, P11371869383020375925.a n = A275931 n

end A275931

/-!
# A275932: a(n) = F(2*n+6)*F(2*n+2)^3, where F = Fibonacci (A000045).

The programs for A275932, the canonical program `A275932.P8321670049961542837` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275932 has offset 0).

The definition of A275932 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(2*n+6)*A000045(2*n+2)^3` (program `A275932.P8321670049961542837`, by `A275932.P8321670049961542837.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275932.P17637573554322081548

`ogf((8+127x+55x^2-x^3)/(1-55x+385x^2-385x^3+55x^4-x^5))`
-/

namespace A275932.P17637573554322081548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 127, 55, -1] [1, -55, 385, -385, 55, -1] n

end

end A275932.P17637573554322081548

namespace A275932

/-- `ogf((8+127x+55x^2-x^3)/(1-55x+385x^2-385x^3+55x^4-x^5))` -/
def P17637573554322081548.Spec : Prop :=
  ∀ n, P17637573554322081548.a n = A275932 n

end A275932

/-! ## A275932.P8321670049961542837

`A000045(2*n+6)*A000045(2*n+2)^3`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A275932

/-- `A000045(2*n+6)*A000045(2*n+2)^3` -/
def P8321670049961542837.Spec : Prop :=
  ∀ n, P8321670049961542837.a n = A275932 n

theorem P8321670049961542837.correct : P8321670049961542837.Spec := by
  intro n
  simp only [A275932]

end A275932

/-! ## A275932.P10233015932014858068

`Δ[A163198(n)]*A001906(n+3)`
-/

namespace A275932.P10233015932014858068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163198 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A001906 (n + 3)

end

end A275932.P10233015932014858068

namespace A275932

/-- `Δ[A163198(n)]*A001906(n+3)` -/
def P10233015932014858068.Spec : Prop :=
  ∀ n, P10233015932014858068.a n = A275932 n

end A275932

/-! ## A275932.P15563664772805637649

`A001906(n+3)*A215039(n+1)`
-/

namespace A275932.P15563664772805637649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 3) * A215039 (n + 1)

end

end A275932.P15563664772805637649

namespace A275932

/-- `A001906(n+3)*A215039(n+1)` -/
def P15563664772805637649.Spec : Prop :=
  ∀ n, P15563664772805637649.a n = A275932 n

end A275932

/-! ## A275932.P9098576663554653041

`∑[A033890(n+1)]*∑[A033890(n)]`
-/

namespace A275932.P9098576663554653041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033890 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033890 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A275932.P9098576663554653041

namespace A275932

/-- `∑[A033890(n+1)]*∑[A033890(n)]` -/
def P9098576663554653041.Spec : Prop :=
  ∀ n, P9098576663554653041.a n = A275932 n

end A275932

/-! ## A275932.P6704076325305970760

`A058038(n+1)²-A049684(n+1)`
-/

namespace A275932.P6704076325305970760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058038 (n + 1) ^ 2 - A049684 (n + 1)

end

end A275932.P6704076325305970760

namespace A275932

/-- `A058038(n+1)²-A049684(n+1)` -/
def P6704076325305970760.Spec : Prop :=
  ∀ n, P6704076325305970760.a n = A275932 n

end A275932

/-! ## A275932.P13268298000720805091

`Δ[A027941(n+2)]*A215039(n+1)`
-/

namespace A275932.P13268298000720805091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027941 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A215039 (n + 1)

end

end A275932.P13268298000720805091

namespace A275932

/-- `Δ[A027941(n+2)]*A215039(n+1)` -/
def P13268298000720805091.Spec : Prop :=
  ∀ n, P13268298000720805091.a n = A275932 n

end A275932

/-! ## A275932.P18049935222192719527

`A001906(n+3)*A056570(2*(n+1))`
-/

namespace A275932.P18049935222192719527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (n + 3) * A056570 (2 * (n + 1))

end

end A275932.P18049935222192719527

namespace A275932

/-- `A001906(n+3)*A056570(2*(n+1))` -/
def P18049935222192719527.Spec : Prop :=
  ∀ n, P18049935222192719527.a n = A275932 n

end A275932

/-! ## A275932.P8708072314442932274

`A064831(2*n+1)*A080097(2*(n+1))`
-/

namespace A275932.P8708072314442932274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064831 (2 * n + 1) * A080097 (2 * (n + 1))

end

end A275932.P8708072314442932274

namespace A275932

/-- `A064831(2*n+1)*A080097(2*(n+1))` -/
def P8708072314442932274.Spec : Prop :=
  ∀ n, P8708072314442932274.a n = A275932 n

end A275932

/-! ## A275932.P18186493276242007051

`A064831(2*n+1)*A080144(2*n+1)`
-/

namespace A275932.P18186493276242007051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064831 (2 * n + 1) * A080144 (2 * n + 1)

end

end A275932.P18186493276242007051

namespace A275932

/-- `A064831(2*n+1)*A080144(2*n+1)` -/
def P18186493276242007051.Spec : Prop :=
  ∀ n, P18186493276242007051.a n = A275932 n

end A275932

/-!
# A275935: Shifts 5 places left under binomial transform.

The programs for A275935, there is no canonical definition to state claims against.
-/

/-! ## A275935.P3085653322934875625

`C(A082853(n+4), A010710(A011782(n+1)))`
-/

namespace A275935.P3085653322934875625
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A082853 (n + 4)).toNat (A010710 (A011782 (n + 1)).toNat).toNat

end

end A275935.P3085653322934875625

/-! ## A275935.P9319652662964713387

`C(A082853(n+4), A163868(A023927(2*n)))`
-/

namespace A275935.P9319652662964713387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A082853 (n + 4)).toNat (A163868 (A023927 (2 * n)).toNat).toNat

end

end A275935.P9319652662964713387

/-! ## A275935.P8747957143460392013

`C(A000030(A325903(n+1)), 4)`
-/

namespace A275935.P8747957143460392013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000030 (A325903 (n + 1)).toNat).toNat 4

end

end A275935.P8747957143460392013

/-! ## A275935.P10517283217890527630

`C(A082853(n+4), A010710(A003945(n)))`
-/

namespace A275935.P10517283217890527630
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A082853 (n + 4)).toNat (A010710 (A003945 n).toNat).toNat

end

end A275935.P10517283217890527630

/-! ## A275935.P4362083612077671610

`A000332(A114734(n+1)%A093185(n+1))`
-/

namespace A275935.P4362083612077671610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000332 (Int.tmod (A114734 (n + 1)) (A093185 (n + 1))).toNat

end

end A275935.P4362083612077671610

/-!
# A275938: Numbers m such that d(m) is prime while sigma(m) is not prime (where d(m) = A000005(m) and sigma(m) = A000203(m)).

The programs for A275938, there is no canonical definition to state claims against.
-/

/-! ## A275938.P12959998595173702859

`∪[A065091(n+1), A286095(n+1)]`
-/

namespace A275938.P12959998595173702859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286095 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A275938.P12959998595173702859

/-! ## A275938.P16111431774165855200

`∪[A286095(n+1), A000040(n+2)]`
-/

namespace A275938.P16111431774165855200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286095 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A275938.P16111431774165855200

/-! ## A275938.P7591936797254010107

`filter[A163162(n+2), A355937(#)]`
-/

namespace A275938.P7591936797254010107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163162 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355937 (f1 j).toNat = 1) n)

end

end A275938.P7591936797254010107

/-! ## A275938.P15684234353273596762

`∩[A009087(n+1), A163162(n+1)]`
-/

namespace A275938.P15684234353273596762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163162 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A275938.P15684234353273596762

/-! ## A275938.P14326279180580924692

`∪[A030142(A174008(n+1)), A360006(2*(n+2))]`
-/

namespace A275938.P14326279180580924692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030142 (A174008 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360006 (2 * (n + 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A275938.P14326279180580924692

/-!
# A275940: a(n) = A000005(A023194(n)).

The programs for A275940, there is no canonical definition to state claims against.
-/

/-! ## A275940.P12337179202525392973

`A000005(A023194(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A275940.P12337179202525392973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A023194 (n + 1)).toNat

end

end A275940.P12337179202525392973

/-! ## A275940.P7374087660021103814

`∑{e}[A023194(n+1), #+1]`
-/

namespace A275940.P7374087660021103814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023194 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A275940.P7374087660021103814

/-! ## A275940.P1088260925515593259

`∑{e}[A325436(n+2), #+1]`
-/

namespace A275940.P1088260925515593259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325436 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A275940.P1088260925515593259

/-! ## A275940.P14569067669459330457

`∑{e}[A270413(n+1)-1, #+1]`
-/

namespace A275940.P14569067669459330457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270413 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A275940.P14569067669459330457

/-! ## A275940.P2151223824483033365

`∑{e}[ceil(A292446(n+1)/2), #]+1`
-/

namespace A275940.P2151223824483033365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A292446 (n + 1) : ℚ) / 2⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p + 1

end

end A275940.P2151223824483033365

/-!
# A275943: Number of prefix-closed polyominoes of area n.

The programs for A275943, there is no canonical definition to state claims against.
-/

/-! ## A275943.P11935773113549390513

`A276798(A212348(n+3))`
-/

namespace A275943.P11935773113549390513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276798 (A212348 (n + 3)).toNat

end

end A275943.P11935773113549390513

/-! ## A275943.P13824748470017001347

`A124763(A000704(n))+A052975(n)`
-/

namespace A275943.P13824748470017001347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124763 (A000704 n).toNat + A052975 n

end

end A275943.P13824748470017001347

/-! ## A275943.P14812622315549615161

`A332671(A120588(n))+A052975(n)`
-/

namespace A275943.P14812622315549615161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332671 (A120588 n).toNat + A052975 n

end

end A275943.P14812622315549615161

/-!
# A275944: Gaussian binomial coefficient [n,3] for q = 10.

The programs for A275944, there is no canonical definition to state claims against.
-/

/-! ## A275944.P13067889078860056152

`A022174(eq[3, col(n)])`
-/

namespace A275944.P13067889078860056152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022174 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A275944.P13067889078860056152

/-!
# A275945: Numbers n such that the average of different permutations of digits of n is an integer.

The programs for A275945, there is no canonical definition to state claims against.
-/

/-! ## A275945.P1263658333688000743

`record[gcd(n+1, A045876(n+1)%A047726(n+1))]`
-/

namespace A275945.P1263658333688000743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (Int.tmod (A045876 (n + 1)) (A047726 (n + 1)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275945.P1263658333688000743

/-! ## A275945.P9706411166817210687

`comp[A273492(n+1)-1]+1`
-/

namespace A275945.P9706411166817210687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273492 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A275945.P9706411166817210687

/-! ## A275945.P6678598388196082704

`eq[A000188(A073053(n)), A178334(n)]`
-/

namespace A275945.P6678598388196082704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000188 (A073053 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A275945.P6678598388196082704

/-! ## A275945.P8082736610306719572

`eq[A072345(A307629(n)), A178334(n)]`
-/

namespace A275945.P8082736610306719572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072345 (A307629 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178334 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A275945.P8082736610306719572

/-! ## A275945.P502588405842544715

`comp[A059995(A030147(n+1))]`
-/

namespace A275945.P502588405842544715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059995 (A030147 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A275945.P502588405842544715

/-! ## A275945.P17261669207150741967

`comp[eq[A059717(n), A307629(n)]]`
-/

namespace A275945.P17261669207150741967
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059717 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307629 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A275945.P17261669207150741967

/-!
# A275946: Number of nonzero digits that are the sole occupants of their slope in factorial base representation: a(n) = A056169(A275734(n)). (See comments for more exact definition.)

The programs for A275946, the canonical program `A275946.P6747962798530484741` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275946 has offset 0).

The definition of A275946 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275734, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275946.P10125276418138602113

`A275948(A225901(n))`
-/

namespace A275946.P10125276418138602113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275948 (A225901 n).toNat

end

end A275946.P10125276418138602113

namespace A275946

/-- `A275948(A225901(n))` -/
def P10125276418138602113.Spec : Prop :=
  ∀ n, P10125276418138602113.a n = A275946 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P10125276418138602113.correct : P10125276418138602113.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275946] [A275946.P10125276418138602113.a, A275946.P6747962798530484741.a] []

end A275946

/-! ## A275946.P6747962798530484741

`A056169(A275734(n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275946

/-- `A056169(A275734(n))` -/
def P6747962798530484741.Spec : Prop :=
  ∀ n, P6747962798530484741.a n = A275946 n

theorem P6747962798530484741.correct : P6747962798530484741.Spec := by
  intro n
  simp only [A275946]

end A275946

/-! ## A275946.P650451501740767506

`A060130(n)-A275962(n)`
-/

namespace A275946.P650451501740767506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275962 n

end

end A275946.P650451501740767506

namespace A275946

/-- `A060130(n)-A275962(n)` -/
def P650451501740767506.Spec : Prop :=
  ∀ n, P650451501740767506.a n = A275946 n

end A275946

/-! ## A275946.P10255439364345111717

`A060502(n)-A275947(n)`
-/

namespace A275946.P10255439364345111717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A275947 n

end

end A275946.P10255439364345111717

namespace A275946

/-- `A060502(n)-A275947(n)` -/
def P10255439364345111717.Spec : Prop :=
  ∀ n, P10255439364345111717.a n = A275946 n

end A275946

/-! ## A275946.P15045270752118115069

`A275948(n)+A275964(n)-A275962(n)`
-/

namespace A275946.P15045270752118115069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275948 n + (A275964 n - A275962 n)

end

end A275946.P15045270752118115069

namespace A275946

/-- `A275948(n)+A275964(n)-A275962(n)` -/
def P15045270752118115069.Spec : Prop :=
  ∀ n, P15045270752118115069.a n = A275946 n

end A275946

/-! ## A275946.P13159656922434927653

`A001221(A275734(n))-A275947(n)`
-/

namespace A275946.P13159656922434927653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A275734 n).toNat - A275947 n

end

end A275946.P13159656922434927653

namespace A275946

/-- `A001221(A275734(n))-A275947(n)` -/
def P13159656922434927653.Spec : Prop :=
  ∀ n, P13159656922434927653.a n = A275946 n

/-- Found by the tactic `unfold_references`. -/
theorem P13159656922434927653.correct : P13159656922434927653.Spec := by
  intro n
  simp only [A275946, Nat.add_sub_cancel, A275946.P13159656922434927653.a, A275946.P6747962798530484741.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A056169, A056169.P17430176249366647977.a, A275734, A275734.P4231877627435016018.a, A275947, A275947.P4061834796242950663.a, A055231, A055231.P8962300905713718501.a, A056170, A056170.P910878729848546389.a, A225901, A225901.P12643003353699511436.a, A275735, A275735.P13123651452498445677.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A071773, A071773.P10551485978970375506.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A181819, A181819.P15090535388863431201.a, A255411, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A276076, A276076.P9396357468648609114.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001511, A001511.P17146462531039486101.a, A008578, A008578.P3639467937083264764.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A073575, A073575.P7103665367580094078.a, A084558, A084558.P8374569854218058976.a, A099563, A099563.P5019841788924108469.f2, A099563.P5019841788924108469.f1, A099563.P5019841788924108469.f4, A099563.P5019841788924108469.f3, A099563.P5019841788924108469.a, A257687, A257687.P7012285749589745258.a, A275736, A275736.P7348986673966991856.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A275946

/-! ## A275946.P12126870978727935407

`A060130(n)-A275964(A225901(n))`
-/

namespace A275946.P12126870978727935407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275964 (A225901 n).toNat

end

end A275946.P12126870978727935407

namespace A275946

/-- `A060130(n)-A275964(A225901(n))` -/
def P12126870978727935407.Spec : Prop :=
  ∀ n, P12126870978727935407.a n = A275946 n

end A275946

/-! ## A275946.P5563433612277602199

`A060502(n)-A275949(A225901(n))`
-/

namespace A275946.P5563433612277602199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A275949 (A225901 n).toNat

end

end A275946.P5563433612277602199

namespace A275946

/-- `A060502(n)-A275949(A225901(n))` -/
def P5563433612277602199.Spec : Prop :=
  ∀ n, P5563433612277602199.a n = A275946 n

end A275946

/-! ## A275946.P12480731425917975728

`A275806(A225901(n))-A275947(n)`
-/

namespace A275946.P12480731425917975728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A225901 n).toNat - A275947 n

end

end A275946.P12480731425917975728

namespace A275946

/-- `A275806(A225901(n))-A275947(n)` -/
def P12480731425917975728.Spec : Prop :=
  ∀ n, P12480731425917975728.a n = A275946 n

/-- Found by the tactic `unfold_references`. -/
theorem P12480731425917975728.correct : P12480731425917975728.Spec := by
  intro n
  simp only [A275946, Nat.add_sub_cancel, A275946.P12480731425917975728.a, A275946.P6747962798530484741.a, A056169, A056169.P17430176249366647977.a, A225901, A225901.P12643003353699511436.a, A275734, A275734.P4231877627435016018.a, A275806, A275806.P17626317216348421921.a, A275947, A275947.P4061834796242950663.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055231, A055231.P8962300905713718501.a, A056170, A056170.P910878729848546389.a, A153880, A153880.P3482003210963129646.f1, A153880.P3482003210963129646.a, A255411, A255411.P7358390059741772426.f1, A255411.P7358390059741772426.f2, A255411.P7358390059741772426.a, A275735, A275735.P13123651452498445677.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A071773, A071773.P10551485978970375506.a, A073575, A073575.P7103665367580094078.a, A181819, A181819.P15090535388863431201.a, A275736, A275736.P7348986673966991856.a, A276076, A276076.P9396357468648609114.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001511, A001511.P17146462531039486101.a, A007489, A007489.P15792115020538832421.a, A008578, A008578.P3639467937083264764.a, A048675, A048675.P14660327672949980217.a, A055881, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A084558, A084558.P8374569854218058976.a, A099563, A099563.P5019841788924108469.f2, A099563.P5019841788924108469.f1, A099563.P5019841788924108469.f4, A099563.P5019841788924108469.f3, A099563.P5019841788924108469.a, A257687, A257687.P7012285749589745258.a, A275732, A275732.P9609406429267290883.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A275946

/-! ## A275946.P11035177239035441591

`A060130(n)-A275812(A278234(n))`
-/

namespace A275946.P11035177239035441591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275812 (A278234 n).toNat

end

end A275946.P11035177239035441591

namespace A275946

/-- `A060130(n)-A275812(A278234(n))` -/
def P11035177239035441591.Spec : Prop :=
  ∀ n, P11035177239035441591.a n = A275946 n

end A275946

/-! ## A275946.P2872749889065534249

`A060502(n)-A056170(A275734(n))`
-/

namespace A275946.P2872749889065534249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A056170 (A275734 n).toNat

end

end A275946.P2872749889065534249

namespace A275946

/-- `A060502(n)-A056170(A275734(n))` -/
def P2872749889065534249.Spec : Prop :=
  ∀ n, P2872749889065534249.a n = A275946 n

end A275946

/-! ## A275946.P2058292499181353374

`A060130(n)-A275812(A275734(n))`
-/

namespace A275946.P2058292499181353374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275812 (A275734 n).toNat

end

end A275946.P2058292499181353374

namespace A275946

/-- `A060130(n)-A275812(A275734(n))` -/
def P2058292499181353374.Spec : Prop :=
  ∀ n, P2058292499181353374.a n = A275946 n

end A275946

/-!
# A275947: Number of distinct slopes with multiple nonzero digits in factorial base representation of n: a(n) = A056170(A275734(n)). (See comments for more exact definition).

The programs for A275947, the canonical program `A275947.P4061834796242950663` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275947 has offset 0).

The definition of A275947 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275734, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275947.P2052237266790496049

`A275949(A225901(n))`
-/

namespace A275947.P2052237266790496049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275949 (A225901 n).toNat

end

end A275947.P2052237266790496049

namespace A275947

/-- `A275949(A225901(n))` -/
def P2052237266790496049.Spec : Prop :=
  ∀ n, P2052237266790496049.a n = A275947 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2052237266790496049.correct : P2052237266790496049.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275947] [A275947.P2052237266790496049.a, A275947.P4061834796242950663.a] []

end A275947

/-! ## A275947.P4061834796242950663

`A056170(A275734(n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275947

/-- `A056170(A275734(n))` -/
def P4061834796242950663.Spec : Prop :=
  ∀ n, P4061834796242950663.a n = A275947 n

theorem P4061834796242950663.correct : P4061834796242950663.Spec := by
  intro n
  simp only [A275947]

end A275947

/-! ## A275947.P16268751440186635880

`A060502(n)-A275946(n)`
-/

namespace A275947.P16268751440186635880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A275946 n

end

end A275947.P16268751440186635880

namespace A275947

/-- `A060502(n)-A275946(n)` -/
def P16268751440186635880.Spec : Prop :=
  ∀ n, P16268751440186635880.a n = A275947 n

end A275947

/-! ## A275947.P11886270588136931619

`∑{e}[A275734(n), A000700(#+1)]`
-/

namespace A275947.P11886270588136931619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A000700 (Nat.factorization (f1 n).natAbs p + 1)

end

end A275947.P11886270588136931619

namespace A275947

/-- `∑{e}[A275734(n), A000700(#+1)]` -/
def P11886270588136931619.Spec : Prop :=
  ∀ n, P11886270588136931619.a n = A275947 n

end A275947

/-! ## A275947.P16912164788983456430

`A001222(∏{e}[A275734(n), A006530(#)])`
-/

namespace A275947.P16912164788983456430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275734 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, A006530 (Nat.factorization (f1 n).natAbs p)).toNat

end

end A275947.P16912164788983456430

namespace A275947

/-- `A001222(∏{e}[A275734(n), A006530(#)])` -/
def P16912164788983456430.Spec : Prop :=
  ∀ n, P16912164788983456430.a n = A275947 n

end A275947

/-! ## A275947.P2711051622500724551

`A060502(n)+A275962(n)-A060130(n)`
-/

namespace A275947.P2711051622500724551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n + (A275962 n - A060130 n)

end

end A275947.P2711051622500724551

namespace A275947

/-- `A060502(n)+A275962(n)-A060130(n)` -/
def P2711051622500724551.Spec : Prop :=
  ∀ n, P2711051622500724551.a n = A275947 n

end A275947

/-! ## A275947.P13207393314542734454

`A001221(A275734(n))-A275946(n)`
-/

namespace A275947.P13207393314542734454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A275734 n).toNat - A275946 n

end

end A275947.P13207393314542734454

namespace A275947

/-- `A001221(A275734(n))-A275946(n)` -/
def P13207393314542734454.Spec : Prop :=
  ∀ n, P13207393314542734454.a n = A275947 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13207393314542734454.correct : P13207393314542734454.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275947] [A275947.P13207393314542734454.a, A275947.P4061834796242950663.a] []

end A275947

/-! ## A275947.P13988978890654220342

`A060502(n)-A275948(A225901(n))`
-/

namespace A275947.P13988978890654220342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A275948 (A225901 n).toNat

end

end A275947.P13988978890654220342

namespace A275947

/-- `A060502(n)-A275948(A225901(n))` -/
def P13988978890654220342.Spec : Prop :=
  ∀ n, P13988978890654220342.a n = A275947 n

end A275947

/-! ## A275947.P13945972728286120112

`A275806(A225901(n))-A275946(n)`
-/

namespace A275947.P13945972728286120112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A225901 n).toNat - A275946 n

end

end A275947.P13945972728286120112

namespace A275947

/-- `A275806(A225901(n))-A275946(n)` -/
def P13945972728286120112.Spec : Prop :=
  ∀ n, P13945972728286120112.a n = A275947 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13945972728286120112.correct : P13945972728286120112.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275947] [A275947.P13945972728286120112.a, A275947.P4061834796242950663.a] []

end A275947

/-! ## A275947.P15955374600123130730

`A060502(n)-A056169(A278234(n))`
-/

namespace A275947.P15955374600123130730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A056169 (A278234 n).toNat

end

end A275947.P15955374600123130730

namespace A275947

/-- `A060502(n)-A056169(A278234(n))` -/
def P15955374600123130730.Spec : Prop :=
  ∀ n, P15955374600123130730.a n = A275947 n

end A275947

/-! ## A275947.P7916291043785332545

`A060502(n)-A056169(A275734(n))`
-/

namespace A275947.P7916291043785332545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n - A056169 (A275734 n).toNat

end

end A275947.P7916291043785332545

namespace A275947

/-- `A060502(n)-A056169(A275734(n))` -/
def P7916291043785332545.Spec : Prop :=
  ∀ n, P7916291043785332545.a n = A275947 n

end A275947

/-! ## A275947.P6113977228166237914

`A295659(A275734(n)²)`
-/

namespace A275947.P6113977228166237914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (A275734 n ^ 2).toNat

end

end A275947.P6113977228166237914

namespace A275947

/-- `A295659(A275734(n)²)` -/
def P6113977228166237914.Spec : Prop :=
  ∀ n, P6113977228166237914.a n = A275947 n

end A275947

/-!
# A275948: Number of nonzero digits that occur only once in factorial base representation of n: a(n) = A056169(A275735(n)).

The programs for A275948, the canonical program `A275948.P4772514057834436111` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275948 has offset 0).

The definition of A275948 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275735, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275948.P1992903595491671331

`A275946(A225901(n))`
-/

namespace A275948.P1992903595491671331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275946 (A225901 n).toNat

end

end A275948.P1992903595491671331

namespace A275948

/-- `A275946(A225901(n))` -/
def P1992903595491671331.Spec : Prop :=
  ∀ n, P1992903595491671331.a n = A275948 n

end A275948

/-! ## A275948.P4772514057834436111

`A056169(A275735(n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A275948

/-- `A056169(A275735(n))` -/
def P4772514057834436111.Spec : Prop :=
  ∀ n, P4772514057834436111.a n = A275948 n

theorem P4772514057834436111.correct : P4772514057834436111.Spec := by
  intro n
  simp only [A275948]

end A275948

/-! ## A275948.P13413028693018019824

`A060130(n)-A275964(n)`
-/

namespace A275948.P13413028693018019824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275964 n

end

end A275948.P13413028693018019824

namespace A275948

/-- `A060130(n)-A275964(n)` -/
def P13413028693018019824.Spec : Prop :=
  ∀ n, P13413028693018019824.a n = A275948 n

end A275948

/-! ## A275948.P1238484619613686379

`A275806(n)-A275949(n)`
-/

namespace A275948.P1238484619613686379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n - A275949 n

end

end A275948.P1238484619613686379

namespace A275948

/-- `A275806(n)-A275949(n)` -/
def P1238484619613686379.Spec : Prop :=
  ∀ n, P1238484619613686379.a n = A275948 n

/-- Found by the tactic `unfold_references`. -/
theorem P1238484619613686379.correct : P1238484619613686379.Spec := by
  intro n
  simp only [A275948, Nat.add_sub_cancel, A275948.P1238484619613686379.a, A275948.P4772514057834436111.a, A056169, A056169.P17430176249366647977.a, A275735, A275735.P13123651452498445677.a, A275806, A275806.P17626317216348421921.a, A275949, A275949.P14527003969059393962.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055231, A055231.P8962300905713718501.a, A056170, A056170.P910878729848546389.a, A181819, A181819.P15090535388863431201.a, A276076, A276076.P9396357468648609114.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001511, A001511.P17146462531039486101.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008578, A008578.P3639467937083264764.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A071773, A071773.P10551485978970375506.a, A084558, A084558.P8374569854218058976.a, A099563, A099563.P5019841788924108469.f2, A099563.P5019841788924108469.f1, A099563.P5019841788924108469.f4, A099563.P5019841788924108469.f3, A099563.P5019841788924108469.a, A257687, A257687.P7012285749589745258.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006519, A006519.P10435570611646570274.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A275948

/-! ## A275948.P12954276266381659811

`A257511(A348138(n))`
-/

namespace A275948.P12954276266381659811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257511 (A348138 n).toNat

end

end A275948.P12954276266381659811

namespace A275948

/-- `A257511(A348138(n))` -/
def P12954276266381659811.Spec : Prop :=
  ∀ n, P12954276266381659811.a n = A275948 n

end A275948

/-! ## A275948.P14638619988222792539

`A060130(n)-A275962(A225901(n))`
-/

namespace A275948.P14638619988222792539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275962 (A225901 n).toNat

end

end A275948.P14638619988222792539

namespace A275948

/-- `A060130(n)-A275962(A225901(n))` -/
def P14638619988222792539.Spec : Prop :=
  ∀ n, P14638619988222792539.a n = A275948 n

end A275948

/-! ## A275948.P4434998095071553071

`A060502(A225901(n))-A275949(n)`
-/

namespace A275948.P4434998095071553071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A225901 n).toNat - A275949 n

end

end A275948.P4434998095071553071

namespace A275948

/-- `A060502(A225901(n))-A275949(n)` -/
def P4434998095071553071.Spec : Prop :=
  ∀ n, P4434998095071553071.a n = A275948 n

end A275948

/-! ## A275948.P10766887411757948998

`A275806(n)-A275947(A225901(n))`
-/

namespace A275948.P10766887411757948998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n - A275947 (A225901 n).toNat

end

end A275948.P10766887411757948998

namespace A275948

/-- `A275806(n)-A275947(A225901(n))` -/
def P10766887411757948998.Spec : Prop :=
  ∀ n, P10766887411757948998.a n = A275948 n

end A275948

/-! ## A275948.P8175647712657111073

`A353484(A278235(n))`
-/

namespace A275948.P8175647712657111073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353484 (A278235 n).toNat

end

end A275948.P8175647712657111073

namespace A275948

/-- `A353484(A278235(n))` -/
def P8175647712657111073.Spec : Prop :=
  ∀ n, P8175647712657111073.a n = A275948 n

end A275948

/-! ## A275948.P6898176215013241016

`A275806(n)-A056170(A278235(n))`
-/

namespace A275948.P6898176215013241016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n - A056170 (A278235 n).toNat

end

end A275948.P6898176215013241016

namespace A275948

/-- `A275806(n)-A056170(A278235(n))` -/
def P6898176215013241016.Spec : Prop :=
  ∀ n, P6898176215013241016.a n = A275948 n

end A275948

/-! ## A275948.P6320951214115667622

`A275806(n)-A056170(A275735(n))`
-/

namespace A275948.P6320951214115667622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n - A056170 (A275735 n).toNat

end

end A275948.P6320951214115667622

namespace A275948

/-- `A275806(n)-A056170(A275735(n))` -/
def P6320951214115667622.Spec : Prop :=
  ∀ n, P6320951214115667622.a n = A275948 n

/-- Found by the tactic `unfold_references`. -/
theorem P6320951214115667622.correct : P6320951214115667622.Spec := by
  intro n
  simp only [A275948, Nat.add_sub_cancel, A275948.P6320951214115667622.a, A275948.P4772514057834436111.a, A056169, A056169.P17430176249366647977.a, A056170, A056170.P910878729848546389.a, A275735, A275735.P13123651452498445677.a, A275806, A275806.P17626317216348421921.a, A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A055231, A055231.P8962300905713718501.a, A181819, A181819.P15090535388863431201.a, A276076, A276076.P9396357468648609114.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001511, A001511.P17146462531039486101.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008578, A008578.P3639467937083264764.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A071773, A071773.P10551485978970375506.a, A084558, A084558.P8374569854218058976.a, A099563, A099563.P5019841788924108469.f2, A099563.P5019841788924108469.f1, A099563.P5019841788924108469.f4, A099563.P5019841788924108469.f3, A099563.P5019841788924108469.a, A257687, A257687.P7012285749589745258.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A006519, A006519.P10435570611646570274.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, A158611, A158611.P9275629407611603775.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A275948

/-! ## A275948.P10456839753619684222

`A056170(A278235(n)²)-A056170(A278235(n))`
-/

namespace A275948.P10456839753619684222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056170 (A278235 n ^ 2).toNat - A056170 (A278235 n).toNat

end

end A275948.P10456839753619684222

namespace A275948

/-- `A056170(A278235(n)²)-A056170(A278235(n))` -/
def P10456839753619684222.Spec : Prop :=
  ∀ n, P10456839753619684222.a n = A275948 n

end A275948

/-!
# A275949: Number of distinct nonzero digits that occur multiple times in factorial base representation of n: a(n) = A056170(A275735(n)).

The programs for A275949, the canonical program `A275949.P14527003969059393962` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275949 has offset 0).

The definition of A275949 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275735, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275949.P13379061478463628748

`A275947(A225901(n))`
-/

namespace A275949.P13379061478463628748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275947 (A225901 n).toNat

end

end A275949.P13379061478463628748

namespace A275949

/-- `A275947(A225901(n))` -/
def P13379061478463628748.Spec : Prop :=
  ∀ n, P13379061478463628748.a n = A275949 n

end A275949

/-! ## A275949.P14527003969059393962

`A056170(A275735(n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A275949

/-- `A056170(A275735(n))` -/
def P14527003969059393962.Spec : Prop :=
  ∀ n, P14527003969059393962.a n = A275949 n

theorem P14527003969059393962.correct : P14527003969059393962.Spec := by
  intro n
  simp only [A275949]

end A275949

/-! ## A275949.P7843826698884148017

`A275806(n)-A275948(n)`
-/

namespace A275949.P7843826698884148017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n - A275948 n

end

end A275949.P7843826698884148017

namespace A275949

/-- `A275806(n)-A275948(n)` -/
def P7843826698884148017.Spec : Prop :=
  ∀ n, P7843826698884148017.a n = A275949 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7843826698884148017.correct : P7843826698884148017.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275949] [A275949.P7843826698884148017.a, A275949.P14527003969059393962.a] []

end A275949

/-! ## A275949.P14983650365189081028

`A060502(A225901(n))-A275948(n)`
-/

namespace A275949.P14983650365189081028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A225901 n).toNat - A275948 n

end

end A275949.P14983650365189081028

namespace A275949

/-- `A060502(A225901(n))-A275948(n)` -/
def P14983650365189081028.Spec : Prop :=
  ∀ n, P14983650365189081028.a n = A275949 n

end A275949

/-! ## A275949.P16888166723200432733

`A275806(n)-A275946(A225901(n))`
-/

namespace A275949.P16888166723200432733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n - A275946 (A225901 n).toNat

end

end A275949.P16888166723200432733

namespace A275949

/-- `A275806(n)-A275946(A225901(n))` -/
def P16888166723200432733.Spec : Prop :=
  ∀ n, P16888166723200432733.a n = A275949 n

end A275949

/-! ## A275949.P2393303373514629716

`A275806(n)-A056169(A275735(n))`
-/

namespace A275949.P2393303373514629716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n - A056169 (A275735 n).toNat

end

end A275949.P2393303373514629716

namespace A275949

/-- `A275806(n)-A056169(A275735(n))` -/
def P2393303373514629716.Spec : Prop :=
  ∀ n, P2393303373514629716.a n = A275949 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P2393303373514629716.correct : P2393303373514629716.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275949] [A275949.P2393303373514629716.a, A275949.P14527003969059393962.a] []

end A275949

/-! ## A275949.P18333143027343706638

`A351943(A351944(A276076(n)))`
-/

namespace A275949.P18333143027343706638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351943 (A351944 (A276076 n).toNat).toNat

end

end A275949.P18333143027343706638

namespace A275949

/-- `A351943(A351944(A276076(n)))` -/
def P18333143027343706638.Spec : Prop :=
  ∀ n, P18333143027343706638.a n = A275949 n

end A275949

/-!
# A275950: Square array A(1,k) = A265905(k), A(n>1,k) = A(n-1, k+1) - A(n-1, k); successive differences of A265905 read by descending antidiagonals as A(1,1), A(1,2), A(2,1), A(1,3), A(2,2), A(3,1), ...

The programs for A275950, there is no canonical definition to state claims against.
-/

/-! ## A275950.P5001914152016133735

`A275951(A038722(1+n))`
-/

namespace A275950.P5001914152016133735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275951 (A038722 (1 + n)).toNat

end

end A275950.P5001914152016133735

/-!
# A275951: Transpose of array A275950.

The programs for A275951, there is no canonical definition to state claims against.
-/

/-! ## A275951.P17206387850485824295

`A275950((row(n)+1)²-n)`
-/

namespace A275951.P17206387850485824295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275950 ((SequenceMachineLib.triRow n + 1) ^ 2 - n)

end

end A275951.P17206387850485824295

/-!
# A275952: a(n) = A225901(A256450(A225901(n))).

The programs for A275952, the canonical program `A275952.P12815213286082787669` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275952 has offset 0).

The definition of A275952 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A225901, A256450, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275952.P12815213286082787669

`A225901(A256450(A225901(n)))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A275952

/-- `A225901(A256450(A225901(n)))` -/
def P12815213286082787669.Spec : Prop :=
  ∀ n, P12815213286082787669.a n = A275952 n

theorem P12815213286082787669.correct : P12815213286082787669.Spec := by
  intro n
  simp only [A275952]

end A275952

/-! ## A275952.P13717204376550942802

`A275837(A273670(A275838(n)))`
-/

namespace A275952.P13717204376550942802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275837 (A273670 (A275838 n).toNat).toNat

end

end A275952.P13717204376550942802

namespace A275952

/-- `A275837(A273670(A275838(n)))` -/
def P13717204376550942802.Spec : Prop :=
  ∀ n, P13717204376550942802.a n = A275952 n

end A275952

/-! ## A275952.P13082250881901680039

`A273670(A276012(A225901(2*n-n)))`
-/

namespace A275952.P13082250881901680039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273670 (A276012 (A225901 (2 * n - n)).toNat).toNat

end

end A275952.P13082250881901680039

namespace A275952

/-- `A273670(A276012(A225901(2*n-n)))` -/
def P13082250881901680039.Spec : Prop :=
  ∀ n, P13082250881901680039.a n = A275952 n

end A275952

/-! ## A275952.P17669145694772917737

`A275836(A273667(A256450(A275836(A273667(n)))))`
-/

namespace A275952.P17669145694772917737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275836 (A273667 (A256450 (A275836 (A273667 n).toNat).toNat).toNat).toNat

end

end A275952.P17669145694772917737

namespace A275952

/-- `A275836(A273667(A256450(A275836(A273667(n)))))` -/
def P17669145694772917737.Spec : Prop :=
  ∀ n, P17669145694772917737.a n = A275952 n

end A275952

/-!
# A275953: First differences of A265906; second differences of A265905.

The programs for A275953, the canonical program `A275953.P16174222313952605767` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275953 has offset 1).

The definition of A275953 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A265906, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275953.P16174222313952605767

`A265906(n+2)-A265906(n+1)`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A275953

/-- `A265906(n+2)-A265906(n+1)` -/
def P16174222313952605767.Spec : Prop :=
  ∀ n, P16174222313952605767.a n = A275953 (n + 1)

theorem P16174222313952605767.correct : P16174222313952605767.Spec := by
  intro n
  simp only [A275953, Nat.add_sub_cancel]

end A275953

/-! ## A275953.P2257475519211475047

`Δ[A265906(1+n)]`
-/

namespace A275953.P2257475519211475047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265906 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275953.P2257475519211475047

namespace A275953

/-- `Δ[A265906(1+n)]` -/
def P2257475519211475047.Spec : Prop :=
  ∀ n, P2257475519211475047.a n = A275953 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P2257475519211475047.correct : P2257475519211475047.Spec := by
  intro n
  simp only [A275953, Nat.add_sub_cancel, A275953.P2257475519211475047.f1, A275953.P2257475519211475047.a, A275953.P16174222313952605767.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A275953

/-! ## A275953.P5780423019982654205

`Δ[Δ[A265905(1+n)]]`
-/

namespace A275953.P5780423019982654205
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265905 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275953.P5780423019982654205

namespace A275953

/-- `Δ[Δ[A265905(1+n)]]` -/
def P5780423019982654205.Spec : Prop :=
  ∀ n, P5780423019982654205.a n = A275953 (n + 1)

end A275953

/-! ## A275953.P8553585193867861807

`Δ[A275951(∑[n+2])]`
-/

namespace A275953.P8553585193867861807
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275951 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275953.P8553585193867861807

namespace A275953

/-- `Δ[A275951(∑[n+2])]` -/
def P8553585193867861807.Spec : Prop :=
  ∀ n, P8553585193867861807.a n = A275953 (n + 1)

end A275953

/-! ## A275953.P11606932915908802921

`A275951(∑[n+3]+1)`
-/

namespace A275953.P11606932915908802921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275951 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A275953.P11606932915908802921

namespace A275953

/-- `A275951(∑[n+3]+1)` -/
def P11606932915908802921.Spec : Prop :=
  ∀ n, P11606932915908802921.a n = A275953 (n + 1)

end A275953

/-!
# A275954: a(n) = A225901(A273670(A225901(n))).

The programs for A275954, the canonical program `A275954.P15902114362716528330` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275954 has offset 0).

The definition of A275954 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A225901, A273670, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275954.P15902114362716528330

`A225901(A273670(A225901(n)))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A275954

/-- `A225901(A273670(A225901(n)))` -/
def P15902114362716528330.Spec : Prop :=
  ∀ n, P15902114362716528330.a n = A275954 n

theorem P15902114362716528330.correct : P15902114362716528330.Spec := by
  intro n
  simp only [A275954]

end A275954

/-! ## A275954.P12905329309521948198

`A275836(A256450(A275835(n)))`
-/

namespace A275954.P12905329309521948198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275836 (A256450 (A275835 n).toNat).toNat

end

end A275954.P12905329309521948198

namespace A275954

/-- `A275836(A256450(A275835(n)))` -/
def P12905329309521948198.Spec : Prop :=
  ∀ n, P12905329309521948198.a n = A275954 n

end A275954

/-! ## A275954.P13323883476543180437

`A256450(A276011(A225901(A273662(A256450(n)))))`
-/

namespace A275954.P13323883476543180437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256450 (A276011 (A225901 (A273662 (A256450 n).toNat).toNat).toNat).toNat

end

end A275954.P13323883476543180437

namespace A275954

/-- `A256450(A276011(A225901(A273662(A256450(n)))))` -/
def P13323883476543180437.Spec : Prop :=
  ∀ n, P13323883476543180437.a n = A275954 n

end A275954

/-! ## A275954.P2038957460048368995

`A275837(A273668(A273670(A275837(A273668(n)))))`
-/

namespace A275954.P2038957460048368995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275837 (A273668 (A273670 (A275837 (A273668 n).toNat).toNat).toNat).toNat

end

end A275954.P2038957460048368995

namespace A275954

/-- `A275837(A273668(A273670(A275837(A273668(n)))))` -/
def P2038957460048368995.Spec : Prop :=
  ∀ n, P2038957460048368995.a n = A275954 n

end A275954

/-!
# A275955: Leftmost column of array A275950.

The programs for A275955, there is no canonical definition to state claims against.
-/

/-! ## A275955.P9695500159053406318

`A275950(∑[n+1])`
-/

namespace A275955.P9695500159053406318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275950 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A275955.P9695500159053406318

/-! ## A275955.P9223840657810090876

`A275951(1+∑[n])`
-/

namespace A275955.P9223840657810090876
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275951 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A275955.P9223840657810090876

/-! ## A275955.P13764711665843475958

`record[A010054(n)*A275951(n+1)]`
-/

namespace A275955.P13764711665843475958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A275951 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275955.P13764711665843475958

/-! ## A275955.P1189668736427781351

`record[A103452(n)*A275950(n+1)]`
-/

namespace A275955.P1189668736427781351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103452 n * A275950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275955.P1189668736427781351

/-! ## A275955.P17864229213694646366

`record[A275951(n+1)/A143461(n)]`
-/

namespace A275955.P17864229213694646366
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275951 (n + 1) : ℚ) / (A143461 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275955.P17864229213694646366

/-!
# A275956: Numbers n for which A060502(n) = A275806(n); numbers whose factorial base representation has an equal number of distinct nonzero digits and occupied slopes.

The programs for A275956, the canonical program `A275956.P9977236918483787682` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275956 has offset 0).

The definition of A275956 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275956.P15565419977031947860

`eq[A060502(n), A275806(n)]`
-/

namespace A275956.P15565419977031947860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A275956.P15565419977031947860

namespace A275956

/-- `eq[A060502(n), A275806(n)]` -/
def P15565419977031947860.Spec : Prop :=
  ∀ n, (P15565419977031947860.a n : ℤ) = A275956 n

end A275956

/-! ## A275956.P9977236918483787682

`eq[A275849(n), A275850(n)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275956

/-- `eq[A275849(n), A275850(n)]` -/
def P9977236918483787682.Spec : Prop :=
  ∀ n, (P9977236918483787682.a n : ℤ) = A275956 n

theorem P9977236918483787682.correct : P9977236918483787682.Spec := by
  intro n
  simp only [A275956]

end A275956

/-! ## A275956.P5179221976221741709

`eq[A275850(n)+1, A060501(n)]`
-/

namespace A275956.P5179221976221741709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275850 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060501 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A275956.P5179221976221741709

namespace A275956

/-- `eq[A275850(n)+1, A060501(n)]` -/
def P5179221976221741709.Spec : Prop :=
  ∀ n, (P5179221976221741709.a n : ℤ) = A275956 n

end A275956

/-! ## A275956.P12339716124130201587

`eq[A060502(n), A060502(A225901(n))]`
-/

namespace A275956.P12339716124130201587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A225901 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A275956.P12339716124130201587

namespace A275956

/-- `eq[A060502(n), A060502(A225901(n))]` -/
def P12339716124130201587.Spec : Prop :=
  ∀ n, (P12339716124130201587.a n : ℤ) = A275956 n

end A275956

/-! ## A275956.P15491837716314147752

`eq[A275806(A225901(n)), A275806(n)]`
-/

namespace A275956.P15491837716314147752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A225901 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A275956.P15491837716314147752

namespace A275956

/-- `eq[A275806(A225901(n)), A275806(n)]` -/
def P15491837716314147752.Spec : Prop :=
  ∀ n, (P15491837716314147752.a n : ℤ) = A275956 n

end A275956

/-! ## A275956.P6343145345739705303

`eq[A275849(A225901(n)), A275849(n)]`
-/

namespace A275956.P6343145345739705303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275849 (A225901 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275849 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A275956.P6343145345739705303

namespace A275956

/-- `eq[A275849(A225901(n)), A275849(n)]` -/
def P6343145345739705303.Spec : Prop :=
  ∀ n, (P6343145345739705303.a n : ℤ) = A275956 n

end A275956

/-!
# A275957: Permutation of nonnegative integers: a(n) = A225901(A060125(n)).

The programs for A275957, there is no canonical definition to state claims against.
-/

/-! ## A275957.P7429625383627644555

`A225901(A060125(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A275957.P7429625383627644555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225901 (A060125 n).toNat

end

end A275957.P7429625383627644555

/-! ## A275957.P8760923298423751249

`fo[A275958(n)]`
-/

namespace A275957.P8760923298423751249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275958 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A275957.P8760923298423751249

/-! ## A275957.P11138725470410670966

`A276008(A153880(n))-A060125(n)`
-/

namespace A275957.P11138725470410670966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A153880 n).toNat - A060125 n

end

end A275957.P11138725470410670966

/-! ## A275957.P2941545879979597644

`A276008(A255411(n))-A060125(n)`
-/

namespace A275957.P2941545879979597644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A255411 n).toNat - A060125 n

end

end A275957.P2941545879979597644

/-! ## A275957.P16961299392736693886

`A060125(A275958(n))+n-A060125(n)`
-/

namespace A275957.P16961299392736693886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060125 (A275958 n).toNat + ((n : ℤ) - A060125 n)

end

end A275957.P16961299392736693886

/-! ## A275957.P8352875900957815614

`A255411(n)-(A153880(n)+A060125(n))`
-/

namespace A275957.P8352875900957815614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255411 n - (A153880 n + A060125 n)

end

end A275957.P8352875900957815614

/-! ## A275957.P2684379869494410443

`A275958(A225901(A275958(A275958(A225901(n)))))`
-/

namespace A275957.P2684379869494410443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275958 (A225901 (A275958 (A275958 (A225901 n).toNat).toNat).toNat).toNat

end

end A275957.P2684379869494410443

/-! ## A275957.P6304148901962898296

`A275837(A273668(n))+n-A060125(n)`
-/

namespace A275957.P6304148901962898296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275837 (A273668 n).toNat + ((n : ℤ) - A060125 n)

end

end A275957.P6304148901962898296

/-!
# A275958: Permutation of nonnegative integers: a(n) = A060125(A225901(n)).

The programs for A275958, there is no canonical definition to state claims against.
-/

/-! ## A275958.P12921813214970244438

`A060125(A225901(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A275958.P12921813214970244438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060125 (A225901 n).toNat

end

end A275958.P12921813214970244438

/-! ## A275958.P9367616640686607237

`fo[A275957(n)]`
-/

namespace A275958.P9367616640686607237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275957 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A275958.P9367616640686607237

/-! ## A275958.P11750727987743337031

`A276008(A153880(n))-A275957(A225901(n))`
-/

namespace A275958.P11750727987743337031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A153880 n).toNat - A275957 (A225901 n).toNat

end

end A275958.P11750727987743337031

/-! ## A275958.P4253095355758037895

`A276008(A255411(n))-A275957(A225901(n))`
-/

namespace A275958.P4253095355758037895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276008 (A255411 n).toNat - A275957 (A225901 n).toNat

end

end A275958.P4253095355758037895

/-! ## A275958.P2880708354157561604

`A275957(A060125(A275957(A275957(A060125(n)))))`
-/

namespace A275958.P2880708354157561604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275957 (A060125 (A275957 (A275957 (A060125 n).toNat).toNat).toNat).toNat

end

end A275958.P2880708354157561604

/-!
# A275959: Sum of distinct terms of A002674: a(0) = 0, a(2n) = A255411(A153880(a(n))), a(2n+1) = 1+A255411(A153880(a(n))).

The programs for A275959, there is no canonical definition to state claims against.
-/

/-! ## A275959.P9227047719947349632

`A276089(A276091(n))`
-/

namespace A275959.P9227047719947349632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276089 (A276091 n).toNat

end

end A275959.P9227047719947349632

/-! ## A275959.P15352577845950317272

`A059590(2*(2*∑[and(n, -n)²]+n)/3)/2`
-/

namespace A275959.P15352577845950317272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059590 (SequenceMachineLib.roundAway (2 * (((2 * (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ) : ℤ) : ℚ) / 3))).toNat : ℚ) / 2

end

end A275959.P15352577845950317272

/-! ## A275959.P3342592018633207137

`A059590(A062880(n))/2`
-/

namespace A275959.P3342592018633207137
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059590 (A062880 n).toNat : ℚ) / 2

end

end A275959.P3342592018633207137

/-!
# A275960: Square array A(1,k) = A265907(k), A(n>1,k) = A(n-1, k+1) - A(n-1, k); successive differences of A265907 read by descending antidiagonals as A(1,1), A(1,2), A(2,1), A(1,3), A(2,2), A(3,1), ...

The programs for A275960, there is no canonical definition to state claims against.
-/

/-! ## A275960.P2153039241388487569

`A275961(A038722(1+n))`
-/

namespace A275960.P2153039241388487569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275961 (A038722 (1 + n)).toNat

end

end A275960.P2153039241388487569

/-!
# A275961: Transpose of array A275960.

The programs for A275961, there is no canonical definition to state claims against.
-/

/-! ## A275961.P11340803406257568833

`A275960(A038722(1+n))`
-/

namespace A275961.P11340803406257568833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275960 (A038722 (1 + n)).toNat

end

end A275961.P11340803406257568833

/-!
# A275962: Total number of nonzero digits that occur on the multiply occupied slopes of the factorial base representation of n: a(n) = A275812(A275734(n)). (See comments for more exact definition).

The programs for A275962, the canonical program `A275962.P13921118705233490041` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275962 has offset 0).

The definition of A275962 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275734, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275962.P3796369404639045991

`A060130(n)-A275946(n)`
-/

namespace A275962.P3796369404639045991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275946 n

end

end A275962.P3796369404639045991

namespace A275962

/-- `A060130(n)-A275946(n)` -/
def P3796369404639045991.Spec : Prop :=
  ∀ n, P3796369404639045991.a n = A275962 n

end A275962

/-! ## A275962.P18030145755670047390

`A275964(A225901(n))`
-/

namespace A275962.P18030145755670047390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275964 (A225901 n).toNat

end

end A275962.P18030145755670047390

namespace A275962

/-- `A275964(A225901(n))` -/
def P18030145755670047390.Spec : Prop :=
  ∀ n, P18030145755670047390.a n = A275962 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18030145755670047390.correct : P18030145755670047390.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275962] [A275962.P18030145755670047390.a, A275962.P13921118705233490041.a] []

end A275962

/-! ## A275962.P13921118705233490041

`A275812(A275734(n))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275962

/-- `A275812(A275734(n))` -/
def P13921118705233490041.Spec : Prop :=
  ∀ n, P13921118705233490041.a n = A275962 n

theorem P13921118705233490041.correct : P13921118705233490041.Spec := by
  intro n
  simp only [A275962]

end A275962

/-! ## A275962.P15529574574739242342

`A001222(A278234(n))-A275946(n)`
-/

namespace A275962.P15529574574739242342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A278234 n).toNat - A275946 n

end

end A275962.P15529574574739242342

namespace A275962

/-- `A001222(A278234(n))-A275946(n)` -/
def P15529574574739242342.Spec : Prop :=
  ∀ n, P15529574574739242342.a n = A275962 n

end A275962

/-! ## A275962.P13231395341629993588

`A001222(A275734(n))-A275946(n)`
-/

namespace A275962.P13231395341629993588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A275734 n).toNat - A275946 n

end

end A275962.P13231395341629993588

namespace A275962

/-- `A001222(A275734(n))-A275946(n)` -/
def P13231395341629993588.Spec : Prop :=
  ∀ n, P13231395341629993588.a n = A275962 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13231395341629993588.correct : P13231395341629993588.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275962] [A275962.P13231395341629993588.a, A275962.P13921118705233490041.a] []

end A275962

/-! ## A275962.P12572766314979391295

`A060130(n)-A275948(A225901(n))`
-/

namespace A275962.P12572766314979391295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275948 (A225901 n).toNat

end

end A275962.P12572766314979391295

namespace A275962

/-- `A060130(n)-A275948(A225901(n))` -/
def P12572766314979391295.Spec : Prop :=
  ∀ n, P12572766314979391295.a n = A275962 n

end A275962

/-! ## A275962.P15037309378446610426

`A257511(A225901(n)+n)-A275946(n)`
-/

namespace A275962.P15037309378446610426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257511 (A225901 n + (n : ℤ)).toNat - A275946 n

end

end A275962.P15037309378446610426

namespace A275962

/-- `A257511(A225901(n)+n)-A275946(n)` -/
def P15037309378446610426.Spec : Prop :=
  ∀ n, P15037309378446610426.a n = A275962 n

end A275962

/-! ## A275962.P7549563107974626742

`A275946(A225901(n)+n)-A275946(n)`
-/

namespace A275962.P7549563107974626742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275946 (A225901 n + (n : ℤ)).toNat - A275946 n

end

end A275962.P7549563107974626742

namespace A275962

/-- `A275946(A225901(n)+n)-A275946(n)` -/
def P7549563107974626742.Spec : Prop :=
  ∀ n, P7549563107974626742.a n = A275962 n

end A275962

/-! ## A275962.P13686949582708745475

`A060130(n)-A056169(A278234(n))`
-/

namespace A275962.P13686949582708745475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A056169 (A278234 n).toNat

end

end A275962.P13686949582708745475

namespace A275962

/-- `A060130(n)-A056169(A278234(n))` -/
def P13686949582708745475.Spec : Prop :=
  ∀ n, P13686949582708745475.a n = A275962 n

end A275962

/-! ## A275962.P8219202570317808598

`A060130(n)-A056169(A275734(n))`
-/

namespace A275962.P8219202570317808598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A056169 (A275734 n).toNat

end

end A275962.P8219202570317808598

namespace A275962

/-- `A060130(n)-A056169(A275734(n))` -/
def P8219202570317808598.Spec : Prop :=
  ∀ n, P8219202570317808598.a n = A275962 n

end A275962

/-!
# A275963: First differences of A265908; second differences of A265907.

The programs for A275963, the canonical program `A275963.P5080108066201275868` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275963 has offset 1).

The definition of A275963 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A265908, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275963.P5080108066201275868

`A265908(n+2)-A265908(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A275963

/-- `A265908(n+2)-A265908(n+1)` -/
def P5080108066201275868.Spec : Prop :=
  ∀ n, P5080108066201275868.a n = A275963 (n + 1)

theorem P5080108066201275868.correct : P5080108066201275868.Spec := by
  intro n
  simp only [A275963, Nat.add_sub_cancel]

end A275963

/-! ## A275963.P5249270685691914340

`Δ[A265908(1+n)]`
-/

namespace A275963.P5249270685691914340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265908 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275963.P5249270685691914340

namespace A275963

/-- `Δ[A265908(1+n)]` -/
def P5249270685691914340.Spec : Prop :=
  ∀ n, P5249270685691914340.a n = A275963 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P5249270685691914340.correct : P5249270685691914340.Spec := by
  intro n
  simp only [A275963, Nat.add_sub_cancel, A275963.P5249270685691914340.f1, A275963.P5249270685691914340.a, A275963.P5080108066201275868.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A275963

/-! ## A275963.P13840198810254961490

`Δ[Δ[A265907(1+n)]]`
-/

namespace A275963.P13840198810254961490
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265907 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275963.P13840198810254961490

namespace A275963

/-- `Δ[Δ[A265907(1+n)]]` -/
def P13840198810254961490.Spec : Prop :=
  ∀ n, P13840198810254961490.a n = A275963 (n + 1)

end A275963

/-! ## A275963.P9669603018579355148

`Δ[A275961(∑[n+2])]`
-/

namespace A275963.P9669603018579355148
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275961 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A275963.P9669603018579355148

namespace A275963

/-- `Δ[A275961(∑[n+2])]` -/
def P9669603018579355148.Spec : Prop :=
  ∀ n, P9669603018579355148.a n = A275963 (n + 1)

end A275963

/-! ## A275963.P568843780220235488

`A275961(∑[n+3]+1)`
-/

namespace A275963.P568843780220235488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275961 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A275963.P568843780220235488

namespace A275963

/-- `A275961(∑[n+3]+1)` -/
def P568843780220235488.Spec : Prop :=
  ∀ n, P568843780220235488.a n = A275963 (n + 1)

end A275963

/-!
# A275964: Total number of nonzero digits with multiple occurrences in factorial base representation of n (counted with multiplicity): a(n) = A275812(A275735(n)).

The programs for A275964, the canonical program `A275964.P6194409533017473604` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275964 has offset 0).

The definition of A275964 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A275735, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A275964.P1969388675666734517

`A060130(n)-A275948(n)`
-/

namespace A275964.P1969388675666734517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275948 n

end

end A275964.P1969388675666734517

namespace A275964

/-- `A060130(n)-A275948(n)` -/
def P1969388675666734517.Spec : Prop :=
  ∀ n, P1969388675666734517.a n = A275964 n

end A275964

/-! ## A275964.P13983519309942655623

`A275962(A225901(n))`
-/

namespace A275964.P13983519309942655623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275962 (A225901 n).toNat

end

end A275964.P13983519309942655623

namespace A275964

/-- `A275962(A225901(n))` -/
def P13983519309942655623.Spec : Prop :=
  ∀ n, P13983519309942655623.a n = A275964 n

end A275964

/-! ## A275964.P6194409533017473604

`A275812(A275735(n))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A275964

/-- `A275812(A275735(n))` -/
def P6194409533017473604.Spec : Prop :=
  ∀ n, P6194409533017473604.a n = A275964 n

theorem P6194409533017473604.correct : P6194409533017473604.Spec := by
  intro n
  simp only [A275964]

end A275964

/-! ## A275964.P260182756241312776

`A060130(n)+A275949(n)-A275806(n)`
-/

namespace A275964.P260182756241312776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n + (A275949 n - A275806 n)

end

end A275964.P260182756241312776

namespace A275964

/-- `A060130(n)+A275949(n)-A275806(n)` -/
def P260182756241312776.Spec : Prop :=
  ∀ n, P260182756241312776.a n = A275964 n

end A275964

/-! ## A275964.P15937498688769917137

`A060130(n)-A275946(A225901(n))`
-/

namespace A275964.P15937498688769917137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A275946 (A225901 n).toNat

end

end A275964.P15937498688769917137

namespace A275964

/-- `A060130(n)-A275946(A225901(n))` -/
def P15937498688769917137.Spec : Prop :=
  ∀ n, P15937498688769917137.a n = A275964 n

end A275964

/-! ## A275964.P1420302739320208908

`A060502(A225901(n)+n)-A275948(n)`
-/

namespace A275964.P1420302739320208908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A225901 n + (n : ℤ)).toNat - A275948 n

end

end A275964.P1420302739320208908

namespace A275964

/-- `A060502(A225901(n)+n)-A275948(n)` -/
def P1420302739320208908.Spec : Prop :=
  ∀ n, P1420302739320208908.a n = A275964 n

end A275964

/-! ## A275964.P6098633538927010099

`A060130(n)-A056169(A278235(n))`
-/

namespace A275964.P6098633538927010099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A056169 (A278235 n).toNat

end

end A275964.P6098633538927010099

namespace A275964

/-- `A060130(n)-A056169(A278235(n))` -/
def P6098633538927010099.Spec : Prop :=
  ∀ n, P6098633538927010099.a n = A275964 n

end A275964

/-! ## A275964.P13531196424999527192

`A060130(n)-A056169(A275735(n))`
-/

namespace A275964.P13531196424999527192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060130 n - A056169 (A275735 n).toNat

end

end A275964.P13531196424999527192

namespace A275964

/-- `A060130(n)-A056169(A275735(n))` -/
def P13531196424999527192.Spec : Prop :=
  ∀ n, P13531196424999527192.a n = A275964 n

end A275964

/-!
# A275965: Leftmost column of array A275960.

The programs for A275965, there is no canonical definition to state claims against.
-/

/-! ## A275965.P6503945705382722971

`A275961(1+∑[n])`
-/

namespace A275965.P6503945705382722971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275961 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A275965.P6503945705382722971

/-! ## A275965.P2728819427061088850

`record[A275961(n+1)/A059268(n)]`
-/

namespace A275965.P2728819427061088850
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275961 (n + 1) : ℚ) / (A059268 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275965.P2728819427061088850

/-! ## A275965.P4476109101273660753

`record[A275961(n+1)/A141539(n)]`
-/

namespace A275965.P4476109101273660753
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275961 (n + 1) : ℚ) / (A141539 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275965.P4476109101273660753

/-! ## A275965.P14657212954057831068

`record[gcd(A002262(n), A275961(n+1))]`
-/

namespace A275965.P14657212954057831068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A275961 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275965.P14657212954057831068

/-! ## A275965.P12117267737148052961

`record[A275961(n+1)/A002260(n+1)]`
-/

namespace A275965.P12117267737148052961
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A275961 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275965.P12117267737148052961

/-!
# A275966: a(n) is the real part of -I*Sum_{d|n}(mobius(d)*I^(n/d)), I=sqrt(-1), mobius(n) is A008683.

The programs for A275966, the canonical program `A275966.P4192951619174800952` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275966 has offset 1).

The definition of A275966 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275966.P15724325871022687926

`A008836(n+1)*A284059(n+1)`
-/

namespace A275966.P15724325871022687926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008836 (n + 1) * A284059 (n + 1)

end

end A275966.P15724325871022687926

namespace A275966

/-- `A008836(n+1)*A284059(n+1)` -/
def P15724325871022687926.Spec : Prop :=
  ∀ n, P15724325871022687926.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P364230583071526287

`A112299(n+1)*A284059(n+1)`
-/

namespace A275966.P364230583071526287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112299 (n + 1) * A284059 (n + 1)

end

end A275966.P364230583071526287

namespace A275966

/-- `A112299(n+1)*A284059(n+1)` -/
def P364230583071526287.Spec : Prop :=
  ∀ n, P364230583071526287.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P17252487433257366855

`A112299(n+1)*A374366(n+1)`
-/

namespace A275966.P17252487433257366855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112299 (n + 1) * A374366 (n + 1)

end

end A275966.P17252487433257366855

namespace A275966

/-- `A112299(n+1)*A374366(n+1)` -/
def P17252487433257366855.Spec : Prop :=
  ∀ n, P17252487433257366855.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P8630987218193175876

`A209615(n+1)*A284059(n+1)`
-/

namespace A275966.P8630987218193175876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209615 (n + 1) * A284059 (n + 1)

end

end A275966.P8630987218193175876

namespace A275966

/-- `A209615(n+1)*A284059(n+1)` -/
def P8630987218193175876.Spec : Prop :=
  ∀ n, P8630987218193175876.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P2763043108125889691

`A284059(n+1)*A358839(n+1)`
-/

namespace A275966.P2763043108125889691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284059 (n + 1) * A358839 (n + 1)

end

end A275966.P2763043108125889691

namespace A275966

/-- `A284059(n+1)*A358839(n+1)` -/
def P2763043108125889691.Spec : Prop :=
  ∀ n, P2763043108125889691.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P2124691573468896364

`A358839(n+1)*A374366(n+1)`
-/

namespace A275966.P2124691573468896364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358839 (n + 1) * A374366 (n + 1)

end

end A275966.P2124691573468896364

namespace A275966

/-- `A358839(n+1)*A374366(n+1)` -/
def P2124691573468896364.Spec : Prop :=
  ∀ n, P2124691573468896364.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P4192951619174800952

`∑{d}[n+1, A002654(#)*A007427((n+1)/#)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A275966

/-- `∑{d}[n+1, A002654(#)*A007427((n+1)/#)]` -/
def P4192951619174800952.Spec : Prop :=
  ∀ n, P4192951619174800952.a n = A275966 (n + 1)

theorem P4192951619174800952.correct : P4192951619174800952.Spec := by
  intro n
  simp only [A275966, Nat.add_sub_cancel]

end A275966

/-! ## A275966.P4107858373182915060

`∑{d}[n+1, A046692(#)*A050469((n+1)/#)]`
-/

namespace A275966.P4107858373182915060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A046692 d * A050469 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P4107858373182915060

namespace A275966

/-- `∑{d}[n+1, A046692(#)*A050469((n+1)/#)]` -/
def P4107858373182915060.Spec : Prop :=
  ∀ n, P4107858373182915060.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P18312463275032198054

`∑{d}[n+1, A050470(#)*A053822((n+1)/#)]`
-/

namespace A275966.P18312463275032198054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A050470 d * A053822 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P18312463275032198054

namespace A275966

/-- `∑{d}[n+1, A050470(#)*A053822((n+1)/#)]` -/
def P18312463275032198054.Spec : Prop :=
  ∀ n, P18312463275032198054.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P9133681480490488372

`∑{d}[n+1, A050468(#)*A053826((n+1)/#)]`
-/

namespace A275966.P9133681480490488372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A050468 d * A053826 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P9133681480490488372

namespace A275966

/-- `∑{d}[n+1, A050468(#)*A053826((n+1)/#)]` -/
def P9133681480490488372.Spec : Prop :=
  ∀ n, P9133681480490488372.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P10329120539088960051

`∑{d}[n+1, A050471(#)*A053825((n+1)/#)]`
-/

namespace A275966.P10329120539088960051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A050471 d * A053825 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P10329120539088960051

namespace A275966

/-- `∑{d}[n+1, A050471(#)*A053825((n+1)/#)]` -/
def P10329120539088960051.Spec : Prop :=
  ∀ n, P10329120539088960051.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P2868021837365075171

`∑{d}[n+1, A034947(#)*A092673((n+1)/#)]`
-/

namespace A275966.P2868021837365075171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A034947 d * A092673 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P2868021837365075171

namespace A275966

/-- `∑{d}[n+1, A034947(#)*A092673((n+1)/#)]` -/
def P2868021837365075171.Spec : Prop :=
  ∀ n, P2868021837365075171.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P11948637588100706247

`∑{d}[n+1, A000089(#)*A158522((n+1)/#)]`
-/

namespace A275966.P11948637588100706247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000089 d * A158522 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P11948637588100706247

namespace A275966

/-- `∑{d}[n+1, A000089(#)*A158522((n+1)/#)]` -/
def P11948637588100706247.Spec : Prop :=
  ∀ n, P11948637588100706247.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P18014523561198350261

`∑{d}[n+1, A087003(#)*A112299((n+1)/#)]`
-/

namespace A275966.P18014523561198350261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A087003 d * A112299 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P18014523561198350261

namespace A275966

/-- `∑{d}[n+1, A087003(#)*A112299((n+1)/#)]` -/
def P18014523561198350261.Spec : Prop :=
  ∀ n, P18014523561198350261.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P2921181603780024698

`∑{d}[n+1, A007428(#)*A262209((n+1)/#)]`
-/

namespace A275966.P2921181603780024698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007428 d * A262209 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P2921181603780024698

namespace A275966

/-- `∑{d}[n+1, A007428(#)*A262209((n+1)/#)]` -/
def P2921181603780024698.Spec : Prop :=
  ∀ n, P2921181603780024698.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P8124400874639696420

`∑{d}[n+1, A008442(#)*A327276((n+1)/#)]`
-/

namespace A275966.P8124400874639696420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008442 d * A327276 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P8124400874639696420

namespace A275966

/-- `∑{d}[n+1, A008442(#)*A327276((n+1)/#)]` -/
def P8124400874639696420.Spec : Prop :=
  ∀ n, P8124400874639696420.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P8533104333549158218

`∑{d}[n+1, A055615(#)*A327123((n+1)/#)]`
-/

namespace A275966.P8533104333549158218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055615 d * A327123 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P8533104333549158218

namespace A275966

/-- `∑{d}[n+1, A055615(#)*A327123((n+1)/#)]` -/
def P8533104333549158218.Spec : Prop :=
  ∀ n, P8533104333549158218.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P13323515097225797390

`∑{d}[n+1, A055975(#)*A361019((n+1)/#)]`
-/

namespace A275966.P13323515097225797390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A055975 d * A361019 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P13323515097225797390

namespace A275966

/-- `∑{d}[n+1, A055975(#)*A361019((n+1)/#)]` -/
def P13323515097225797390.Spec : Prop :=
  ∀ n, P13323515097225797390.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P268538854364496898

`∑{d}[n+1, A113652(#)*A327274((n+1)/#)]`
-/

namespace A275966.P268538854364496898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A113652 d * A327274 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P268538854364496898

namespace A275966

/-- `∑{d}[n+1, A113652(#)*A327274((n+1)/#)]` -/
def P268538854364496898.Spec : Prop :=
  ∀ n, P268538854364496898.a n = A275966 (n + 1)

end A275966

/-! ## A275966.P3252258833319235514

`∑{d}[n+1, A178448(#)*A321829((n+1)/#)]`
-/

namespace A275966.P3252258833319235514
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A178448 d * A321829 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A275966.P3252258833319235514

namespace A275966

/-- `∑{d}[n+1, A178448(#)*A321829((n+1)/#)]` -/
def P3252258833319235514.Spec : Prop :=
  ∀ n, P3252258833319235514.a n = A275966 (n + 1)

end A275966

/-!
# A275968: Smaller of two consecutive primes p and q such that c(p) = c(q), where c(n) = A008908(n) is the length of x, f(x), f(f(x)), ... , 1 in the Collatz conjecture.

The programs for A275968, there is no canonical definition to state claims against.
-/

/-! ## A275968.P14255677735290970043

`A065091(eq[A070975(n+1), A070975(n+2)])`
-/

namespace A275968.P14255677735290970043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070975 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A275968.P14255677735290970043

/-! ## A275968.P4630566812951983379

`A000040(eq[A070975(n+1), A070975(n+2)]+1)`
-/

namespace A275968.P4630566812951983379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070975 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A275968.P4630566812951983379

/-!
# A275970: a(n) = 3*2^n + n - 1.

The programs for A275970, the canonical program `A275970.P12107323919332335685` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275970 has offset 0).

The definition of A275970 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*2^n+n-1` (program `A275970.P12107323919332335685`, by `A275970.P12107323919332335685.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275970.P12107323919332335685

`3*2^n+n-1`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275970

/-- `3*2^n+n-1` -/
def P12107323919332335685.Spec : Prop :=
  ∀ n, P12107323919332335685.a n = A275970 n

theorem P12107323919332335685.correct : P12107323919332335685.Spec := by
  intro n
  simp only [A275970]

end A275970

/-! ## A275970.P17428983374981161033

`ogf((2-2x-x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A275970.P17428983374981161033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, -1] [1, -4, 5, -2] n

end

end A275970.P17428983374981161033

namespace A275970

/-- `ogf((2-2x-x^2)/(1-4x+5x^2-2x^3))` -/
def P17428983374981161033.Spec : Prop :=
  ∀ n, P17428983374981161033.a n = A275970 n

/-- Found by the tactic `generating_function`. -/
theorem P17428983374981161033.correct : P17428983374981161033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A275970, Nat.add_sub_cancel, A275970.P17428983374981161033.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A275970

/-! ## A275970.P12638681579876300990

`(A068156(n+1)+A005408(n))/2`
-/

namespace A275970.P12638681579876300990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068156 (n + 1) + A005408 n : ℚ) / 2

end

end A275970.P12638681579876300990

namespace A275970

/-- `(A068156(n+1)+A005408(n))/2` -/
def P12638681579876300990.Spec : Prop :=
  ∀ n, P12638681579876300990.a n = (A275970 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12638681579876300990.correct : P12638681579876300990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275970] [A275970.P12638681579876300990.a, A275970.P12107323919332335685.a] [A005408, A005408.P17437947328870227736.a, A068156, A068156.P1770333181684600762.a]

end A275970

/-! ## A275970.P1872945002733098418

`∑[∑[ogf((-2+2x+x^2)/(-1+2x))]]`
-/

namespace A275970.P1872945002733098418
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, -1] [1, -2] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275970.P1872945002733098418

namespace A275970

/-- `∑[∑[ogf((-2+2x+x^2)/(-1+2x))]]` -/
def P1872945002733098418.Spec : Prop :=
  ∀ n, P1872945002733098418.a n = A275970 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1872945002733098418.correct : P1872945002733098418.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275970] [A275970.P1872945002733098418.f2, A275970.P1872945002733098418.f1, A275970.P1872945002733098418.a, A275970.P12107323919332335685.a] []

end A275970

/-! ## A275970.P13660862620634214493

`abs(lcm(3, 2^n)+n-1)`
-/

namespace A275970.P13660862620634214493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.lcm 3 (2 ^ n) : ℤ) + ((n : ℤ) - 1)|

end

end A275970.P13660862620634214493

namespace A275970

/-- `abs(lcm(3, 2^n)+n-1)` -/
def P13660862620634214493.Spec : Prop :=
  ∀ n, P13660862620634214493.a n = A275970 n

end A275970

/-! ## A275970.P18133443257892094385

`xor(3*2^n, abs(1-n))`
-/

namespace A275970.P18133443257892094385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (3 * 2 ^ n : ℤ) |1 - (n : ℤ)|

end

end A275970.P18133443257892094385

namespace A275970

/-- `xor(3*2^n, abs(1-n))` -/
def P18133443257892094385.Spec : Prop :=
  ∀ n, P18133443257892094385.a n = A275970 n

end A275970

/-! ## A275970.P5658860708940252866

`∑[2*a(n-1)-1]` with `a(0)=2, a(1)=4`
-/

namespace A275970.P5658860708940252866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n f1 =>
  2 * f1 (n - 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275970.P5658860708940252866

namespace A275970

/-- `∑[2*a(n-1)-1]` -/
def P5658860708940252866.Spec : Prop :=
  ∀ n, P5658860708940252866.a n = A275970 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5658860708940252866.correct : P5658860708940252866.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275970] [A275970.P5658860708940252866.f1, A275970.P5658860708940252866.a, A275970.P12107323919332335685.a] []

end A275970

/-! ## A275970.P17184630409523613399

`2*a(n-1)+3-n` with `a(0)=2`
-/

namespace A275970.P17184630409523613399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * a (n - 1) + 3 - (n : ℤ)

end

end A275970.P17184630409523613399

namespace A275970

/-- `2*a(n-1)+3-n` -/
def P17184630409523613399.Spec : Prop :=
  ∀ n, P17184630409523613399.a n = A275970 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17184630409523613399.correct : P17184630409523613399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A275970, Nat.add_sub_cancel, A275970.P17184630409523613399.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A275970, Nat.add_sub_cancel, A275970.P17184630409523613399.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A275970

/-! ## A275970.P3601247663541664895

`3-(n-2*a(n-1))` with `a(0)=2`
-/

namespace A275970.P3601247663541664895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  3 - ((n : ℤ) - 2 * a (n - 1))

end

end A275970.P3601247663541664895

namespace A275970

/-- `3-(n-2*a(n-1))` -/
def P3601247663541664895.Spec : Prop :=
  ∀ n, P3601247663541664895.a n = A275970 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3601247663541664895.correct : P3601247663541664895.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A275970, Nat.add_sub_cancel, A275970.P3601247663541664895.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A275970, Nat.add_sub_cancel, A275970.P3601247663541664895.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A275970

/-! ## A275970.P9751961989623667396

`∑[a(n-1)+a(n-1)-1]` with `a(0)=2, a(1)=4`
-/

namespace A275970.P9751961989623667396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275970.P9751961989623667396

namespace A275970

/-- `∑[a(n-1)+a(n-1)-1]` -/
def P9751961989623667396.Spec : Prop :=
  ∀ n, P9751961989623667396.a n = A275970 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P9751961989623667396.correct : P9751961989623667396.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275970] [A275970.P9751961989623667396.f1, A275970.P9751961989623667396.a, A275970.P12107323919332335685.a] []

end A275970

/-! ## A275970.P702964889673710227

`∑[a(n-1)-(1-a(n-1))]` with `a(0)=2, a(1)=4`
-/

namespace A275970.P702964889673710227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275970.P702964889673710227

namespace A275970

/-- `∑[a(n-1)-(1-a(n-1))]` -/
def P702964889673710227.Spec : Prop :=
  ∀ n, P702964889673710227.a n = A275970 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P702964889673710227.correct : P702964889673710227.Spec := by
  sequence_tactic Tactics.offset_window_closers [A275970] [A275970.P702964889673710227.f1, A275970.P702964889673710227.a, A275970.P12107323919332335685.a] []

end A275970

/-! ## A275970.P2239486526978793118

`floor(a(n-1)+a(n-1)+3-n)` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A275970.P2239486526978793118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (a (n - 1) + (3 - (n : ℤ)))

end

end A275970.P2239486526978793118

namespace A275970

/-- `floor(a(n-1)+a(n-1)+3-n)` -/
def P2239486526978793118.Spec : Prop :=
  ∀ n, P2239486526978793118.a n = A275970 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2239486526978793118.correct : P2239486526978793118.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A275970, Nat.add_sub_cancel, A275970.P2239486526978793118.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A275970, Nat.add_sub_cancel, A275970.P2239486526978793118.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A275970

/-! ## A275970.P6367504620724135414

`floor(a(n-1)-(n-3-a(n-1)))` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A275970.P6367504620724135414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) - ((n : ℤ) - 3 - a (n - 1))

end

end A275970.P6367504620724135414

namespace A275970

/-- `floor(a(n-1)-(n-3-a(n-1)))` -/
def P6367504620724135414.Spec : Prop :=
  ∀ n, P6367504620724135414.a n = A275970 n

/-- Found by the tactic `recursion_induction`. -/
theorem P6367504620724135414.correct : P6367504620724135414.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A275970, Nat.add_sub_cancel, A275970.P6367504620724135414.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A275970, Nat.add_sub_cancel, A275970.P6367504620724135414.a, A275970.P12107323919332335685.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A275970

/-! ## A275970.P13088865324839831053

`a(n-1)+(a(n-1)-n)%a(n-1)+3` with `a(0)=2`
-/

namespace A275970.P13088865324839831053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + Int.tmod (a (n - 1) - (n : ℤ)) (a (n - 1)) + 3

end

end A275970.P13088865324839831053

namespace A275970

/-- `a(n-1)+(a(n-1)-n)%a(n-1)+3` -/
def P13088865324839831053.Spec : Prop :=
  ∀ n, P13088865324839831053.a n = A275970 n

end A275970

/-! ## A275970.P17846193327826872068

`∑[A003945(n)+1]`
-/

namespace A275970.P17846193327826872068
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003945 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275970.P17846193327826872068

namespace A275970

/-- `∑[A003945(n)+1]` -/
def P17846193327826872068.Spec : Prop :=
  ∀ n, P17846193327826872068.a n = A275970 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17846193327826872068.correct : P17846193327826872068.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275970] [A275970.P17846193327826872068.f1, A275970.P17846193327826872068.a, A275970.P12107323919332335685.a] [A003945, A003945.P12788170286662564492.a]

end A275970

/-!
# A275971: Numbers n such that the decimal digits of n^2 are all prime.

The programs for A275971, there is no canonical definition to state claims against.
-/

/-! ## A275971.P17269918325500618663

`sqrt(A191486(n+1))`
-/

namespace A275971.P17269918325500618663
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A191486 (n + 1) : ℝ)

end

end A275971.P17269918325500618663

/-! ## A275971.P7416801515200382972

`∩[A034905(n+1), A160109(n+1)]`
-/

namespace A275971.P7416801515200382972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034905 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A275971.P7416801515200382972

/-! ## A275971.P1436168900591717050

`∩[A034905(n+1), A291627(n+1)]`
-/

namespace A275971.P1436168900591717050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034905 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A275971.P1436168900591717050

/-! ## A275971.P2098834799385597998

`∩[A034905(n+1), A255398(n+1)]`
-/

namespace A275971.P2098834799385597998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034905 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255398 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A275971.P2098834799385597998

/-!
# A275972: Number of strict knapsack partitions of n.

The programs for A275972, there is no canonical definition to state claims against.
-/

/-! ## A275972.P17887259656450944647

`A000009(n)-A316402(round(sqrt(n²+1)))`
-/

namespace A275972.P17887259656450944647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n - A316402 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A275972.P17887259656450944647

/-! ## A275972.P9710825019227104145

`abs(A081360(n))-A316402(A028310(n))`
-/

namespace A275972.P9710825019227104145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n| - A316402 (A028310 n).toNat

end

end A275972.P9710825019227104145

/-! ## A275972.P13810277342594873996

`A054242(∑[n])-A316402(A028310(n))`
-/

namespace A275972.P13810277342594873996
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054242 (∑ j ∈ Finset.range (n + 1), f1 j) - A316402 (A028310 n).toNat

end

end A275972.P13810277342594873996

/-! ## A275972.P5753580867102517906

`abs(A081360(n))-A316402(A233583(n+1))`
-/

namespace A275972.P5753580867102517906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A081360 n| - A316402 (A233583 (n + 1)).toNat

end

end A275972.P5753580867102517906

/-! ## A275972.P12040139131518849747

`A364349(n)-A010054(A163695(n+1))`
-/

namespace A275972.P12040139131518849747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364349 n - A010054 (A163695 (n + 1)).toNat

end

end A275972.P12040139131518849747

/-!
# A275973: A binary sequence due to Harold Jeffreys.

The programs for A275973, the canonical program `A275973.P5287038205208055230` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275973 has offset 1).

The definition of A275973 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275973.P13884812385555646838

`and(1, ceil(log2(acot(n))))`
-/

namespace A275973.P13884812385555646838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌈Real.logb 2 (SequenceMachineLib.acot (n : ℝ))⌉

end

end A275973.P13884812385555646838

namespace A275973

/-- `and(1, ceil(log2(acot(n))))` -/
def P13884812385555646838.Spec : Prop :=
  ∀ n, P13884812385555646838.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P5287038205208055230

`a(floor(n/4))` with `a(0)=1, a(1)=0`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275973

/-- `a(floor(n/4))` -/
def P5287038205208055230.Spec : Prop :=
  ∀ n, (P5287038205208055230.a n : ℤ) = A275973 (n + 1)

theorem P5287038205208055230.correct : P5287038205208055230.Spec := by
  intro n
  simp only [A275973, Nat.add_sub_cancel]

end A275973

/-! ## A275973.P3955976681705134154

`and(1, floor(log2(n+γ)))`
-/

namespace A275973.P3955976681705134154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌊Real.logb 2 ((n : ℝ) + Real.eulerMascheroniConstant)⌋

end

end A275973.P3955976681705134154

namespace A275973

/-- `and(1, floor(log2(n+γ)))` -/
def P3955976681705134154.Spec : Prop :=
  ∀ n, P3955976681705134154.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P6187328212631348376

`(fp[2^n]+1)%2`
-/

namespace A275973.P6187328212631348376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f1 j) 0 + 1) % 2

end

end A275973.P6187328212631348376

namespace A275973

/-- `(fp[2^n]+1)%2` -/
def P6187328212631348376.Spec : Prop :=
  ∀ n, (P6187328212631348376.a n : ℤ) = A275973 (n + 1)

end A275973

/-! ## A275973.P13476103703567416302

`1-fp[2^n]%2`
-/

namespace A275973.P13476103703567416302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((SequenceMachineLib.nth (fun j => n < f1 j) 0 % 2 : ℕ) : ℤ)

end

end A275973.P13476103703567416302

namespace A275973

/-- `1-fp[2^n]%2` -/
def P13476103703567416302.Spec : Prop :=
  ∀ n, P13476103703567416302.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P13550760803351983453

`gcd(2, fp[2^n])-1`
-/

namespace A275973.P13550760803351983453
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (SequenceMachineLib.nth (fun j => n < f1 j) 0) : ℤ) - 1

end

end A275973.P13550760803351983453

namespace A275973

/-- `gcd(2, fp[2^n])-1` -/
def P13550760803351983453.Spec : Prop :=
  ∀ n, P13550760803351983453.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P14701340885725936535

`∑[∏{p}[n, #+1]]%2`
-/

namespace A275973.P14701340885725936535
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (p + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 2

end

end A275973.P14701340885725936535

namespace A275973

/-- `∑[∏{p}[n, #+1]]%2` -/
def P14701340885725936535.Spec : Prop :=
  ∀ n, (P14701340885725936535.a n : ℤ) = A275973 (n + 1)

end A275973

/-! ## A275973.P9350599951698972632

`ceil(record[log2(or(2, n))])%2`
-/

namespace A275973.P9350599951698972632
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.lor 2 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)⌉ 2

end

end A275973.P9350599951698972632

namespace A275973

/-- `ceil(record[log2(or(2, n))])%2` -/
def P9350599951698972632.Spec : Prop :=
  ∀ n, P9350599951698972632.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P4858209881408659203

`(ceil(log2(n+1))+1)%2`
-/

namespace A275973.P4858209881408659203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (⌈Real.logb 2 (n + 1 : ℝ)⌉ + 1) 2

end

end A275973.P4858209881408659203

namespace A275973

/-- `(ceil(log2(n+1))+1)%2` -/
def P4858209881408659203.Spec : Prop :=
  ∀ n, P4858209881408659203.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P410281525224664143

`1-a(ceil((n-1)/2))` with `a(0)=1`
-/

namespace A275973.P410281525224664143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - a ⌈((n : ℤ) - 1 : ℚ) / 2⌉.toNat

end

end A275973.P410281525224664143

namespace A275973

/-- `1-a(ceil((n-1)/2))` -/
def P410281525224664143.Spec : Prop :=
  ∀ n, P410281525224664143.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P13433137996442695143

`(char[2^n]-a(n-1))²` with `a(0)=1`
-/

namespace A275973.P13433137996442695143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a (n - 1)) ^ 2

end

end A275973.P13433137996442695143

namespace A275973

/-- `(char[2^n]-a(n-1))²` -/
def P13433137996442695143.Spec : Prop :=
  ∀ n, P13433137996442695143.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P16971738694211620512

`a(and(a(n-1)+n, n-1))²` with `a(0)=1, a(1)=0`
-/

namespace A275973.P16971738694211620512
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (Int.land (a (n - 1) + n : ℤ) ((n : ℤ) - 1)).toNat ^ 2

end

end A275973.P16971738694211620512

namespace A275973

/-- `a(and(a(n-1)+n, n-1))²` -/
def P16971738694211620512.Spec : Prop :=
  ∀ n, (P16971738694211620512.a n : ℤ) = A275973 (n + 1)

end A275973

/-! ## A275973.P15064798944638432214

`(a(n-1)-char[2*a(n-1)])²` with `a(0)=1`
-/

namespace A275973.P15064798944638432214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) ^ 2

end

end A275973.P15064798944638432214

namespace A275973

/-- `(a(n-1)-char[2*a(n-1)])²` -/
def P15064798944638432214.Spec : Prop :=
  ∀ n, P15064798944638432214.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P6537016646952271074

`A030300(Δ[n²])`
-/

namespace A275973.P6537016646952271074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030300 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A275973.P6537016646952271074

namespace A275973

/-- `A030300(Δ[n²])` -/
def P6537016646952271074.Spec : Prop :=
  ∀ n, P6537016646952271074.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P12172425067552634966

`char[A053754(n+1)]`
-/

namespace A275973.P12172425067552634966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A275973.P12172425067552634966

namespace A275973

/-- `char[A053754(n+1)]` -/
def P12172425067552634966.Spec : Prop :=
  ∀ n, (P12172425067552634966.a n : ℤ) = A275973 (n + 1)

end A275973

/-! ## A275973.P2284974759560980081

`char[A307613(2*n)]`
-/

namespace A275973.P2284974759560980081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307613 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A275973.P2284974759560980081

namespace A275973

/-- `char[A307613(2*n)]` -/
def P2284974759560980081.Spec : Prop :=
  ∀ n, (P2284974759560980081.a n : ℤ) = A275973 (n + 1)

end A275973

/-! ## A275973.P11107746024316124718

`floor(acot(A317050(n)))²`
-/

namespace A275973.P11107746024316124718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A317050 n : ℝ)⌋ ^ 2

end

end A275973.P11107746024316124718

namespace A275973

/-- `floor(acot(A317050(n)))²` -/
def P11107746024316124718.Spec : Prop :=
  ∀ n, P11107746024316124718.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P3691750183694037653

`A030301(4*n+2)`
-/

namespace A275973.P3691750183694037653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030301 (4 * n + 2)

end

end A275973.P3691750183694037653

namespace A275973

/-- `A030301(4*n+2)` -/
def P3691750183694037653.Spec : Prop :=
  ∀ n, P3691750183694037653.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P16262608604569193197

`gcd(2, A048794(n))-1`
-/

namespace A275973.P16262608604569193197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A048794 n) : ℤ) - 1

end

end A275973.P16262608604569193197

namespace A275973

/-- `gcd(2, A048794(n))-1` -/
def P16262608604569193197.Spec : Prop :=
  ∀ n, P16262608604569193197.a n = A275973 (n + 1)

end A275973

/-! ## A275973.P199162148600362072

`A059841(ceil(log2(n+1)))`
-/

namespace A275973.P199162148600362072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 ⌈Real.logb 2 (n + 1 : ℝ)⌉.toNat

end

end A275973.P199162148600362072

namespace A275973

/-- `A059841(ceil(log2(n+1)))` -/
def P199162148600362072.Spec : Prop :=
  ∀ n, P199162148600362072.a n = A275973 (n + 1)

end A275973

/-!
# A275974: Partial sums of the Jeffreys binary sequence A275973.

The programs for A275974, the canonical program `A275974.P13453548968113701844` is in `Seq.B000.C042`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275974 has offset 1).

The definition of A275974 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A275974.P13915518724579387980

`∑[and(1, ceil(log2(acot(n))))]`
-/

namespace A275974.P13915518724579387980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 ⌈Real.logb 2 (SequenceMachineLib.acot (n : ℝ))⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P13915518724579387980

namespace A275974

/-- `∑[and(1, ceil(log2(acot(n))))]` -/
def P13915518724579387980.Spec : Prop :=
  ∀ n, P13915518724579387980.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P13453548968113701844

`∑[1-a(floor(n/2))]` with `a(0)=1`

The canonical program, it is in `Seq.B000.C042`.
-/

namespace A275974

/-- `∑[1-a(floor(n/2))]` -/
def P13453548968113701844.Spec : Prop :=
  ∀ n, P13453548968113701844.a n = A275974 (n + 1)

theorem P13453548968113701844.correct : P13453548968113701844.Spec := by
  intro n
  simp only [A275974, Nat.add_sub_cancel]

end A275974

/-! ## A275974.P11752398853005496614

`∑[abs(a(floor(n/4)))]` with `a(0)=1, a(1)=0`
-/

namespace A275974.P11752398853005496614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 ⌊(n : ℚ) / 4⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P11752398853005496614

namespace A275974

/-- `∑[abs(a(floor(n/4)))]` -/
def P11752398853005496614.Spec : Prop :=
  ∀ n, (P11752398853005496614.a n : ℤ) = A275974 (n + 1)

end A275974

/-! ## A275974.P8946643783516054874

`∑[a(floor(n/4))²]` with `a(0)=1, a(1)=0`
-/

namespace A275974.P8946643783516054874
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 ⌊(n : ℚ) / 4⌋.toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P8946643783516054874

namespace A275974

/-- `∑[a(floor(n/4))²]` -/
def P8946643783516054874.Spec : Prop :=
  ∀ n, (P8946643783516054874.a n : ℤ) = A275974 (n + 1)

end A275974

/-! ## A275974.P2601525339339035761

`∑[sqrt(a(floor(n/4)))]` with `a(0)=1, a(1)=0`
-/

namespace A275974.P2601525339339035761
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  Real.sqrt (f1 ⌊(n : ℚ) / 4⌋.toNat)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P2601525339339035761

namespace A275974

/-- `∑[sqrt(a(floor(n/4)))]` -/
def P2601525339339035761.Spec : Prop :=
  ∀ n, P2601525339339035761.a n = (A275974 (n + 1) : ℝ)

end A275974

/-! ## A275974.P13557665061218153781

`∑[floor(a(floor(n/4)))]` with `a(0)=1, a(1)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A275974.P13557665061218153781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 ⌊(n : ℚ) / 4⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P13557665061218153781

namespace A275974

/-- `∑[floor(a(floor(n/4)))]` -/
def P13557665061218153781.Spec : Prop :=
  ∀ n, (P13557665061218153781.a n : ℤ) = A275974 (n + 1)

end A275974

/-! ## A275974.P12111405368889943848

`∑[A275973(n+1)]`
-/

namespace A275974.P12111405368889943848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275973 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P12111405368889943848

namespace A275974

/-- `∑[A275973(n+1)]` -/
def P12111405368889943848.Spec : Prop :=
  ∀ n, P12111405368889943848.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P14155826746078988334

`∑[A070941(n)%2]`
-/

namespace A275974.P14155826746078988334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A070941 n) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P14155826746078988334

namespace A275974

/-- `∑[A070941(n)%2]` -/
def P14155826746078988334.Spec : Prop :=
  ∀ n, P14155826746078988334.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P8438137910891536733

`fp[A053754(n+1)]`
-/

namespace A275974.P8438137910891536733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053754 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A275974.P8438137910891536733

namespace A275974

/-- `fp[A053754(n+1)]` -/
def P8438137910891536733.Spec : Prop :=
  ∀ n, (P8438137910891536733.a n : ℤ) = A275974 (n + 1)

end A275974

/-! ## A275974.P3400888081908067651

`fp[A307613(2*n)]`
-/

namespace A275974.P3400888081908067651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307613 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A275974.P3400888081908067651

namespace A275974

/-- `fp[A307613(2*n)]` -/
def P3400888081908067651.Spec : Prop :=
  ∀ n, (P3400888081908067651.a n : ℤ) = A275974 (n + 1)

end A275974

/-! ## A275974.P13397746457812080083

`∑[A030300(2*n+1)]`
-/

namespace A275974.P13397746457812080083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030300 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P13397746457812080083

namespace A275974

/-- `∑[A030300(2*n+1)]` -/
def P13397746457812080083.Spec : Prop :=
  ∀ n, P13397746457812080083.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P15665727632098967742

`∑[and(1, A048794(n)+1)]`
-/

namespace A275974.P15665727632098967742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A048794 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P15665727632098967742

namespace A275974

/-- `∑[and(1, A048794(n)+1)]` -/
def P15665727632098967742.Spec : Prop :=
  ∀ n, P15665727632098967742.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P8267428346273704767

`∑[and(1, A124754(n)+1)]`
-/

namespace A275974.P8267428346273704767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A124754 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P8267428346273704767

namespace A275974

/-- `∑[and(1, A124754(n)+1)]` -/
def P8267428346273704767.Spec : Prop :=
  ∀ n, P8267428346273704767.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P4529616521952207143

`∑[∑[A000120(n)!]%2]`
-/

namespace A275974.P4529616521952207143
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000120 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P4529616521952207143

namespace A275974

/-- `∑[∑[A000120(n)!]%2]` -/
def P4529616521952207143.Spec : Prop :=
  ∀ n, (P4529616521952207143.a n : ℤ) = A275974 (n + 1)

end A275974

/-! ## A275974.P16216919850782485491

`A030301(n)+a(n-1)` with `a(0)=1`
-/

namespace A275974.P16216919850782485491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A030301 n + a (n - 1)

end

end A275974.P16216919850782485491

namespace A275974

/-- `A030301(n)+a(n-1)` -/
def P16216919850782485491.Spec : Prop :=
  ∀ n, P16216919850782485491.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P12584940632639446733

`∑[1-A030301(2*n+1)]`
-/

namespace A275974.P12584940632639446733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A030301 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P12584940632639446733

namespace A275974

/-- `∑[1-A030301(2*n+1)]` -/
def P12584940632639446733.Spec : Prop :=
  ∀ n, P12584940632639446733.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P15134000752712343919

`∑[A284556(A053644(n))]+1`
-/

namespace A275974.P15134000752712343919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284556 (A053644 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A275974.P15134000752712343919

namespace A275974

/-- `∑[A284556(A053644(n))]+1` -/
def P15134000752712343919.Spec : Prop :=
  ∀ n, P15134000752712343919.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P6563709475743411877

`∑[A123108(a(A123108(n)))]` with `a(0)=1`
-/

namespace A275974.P6563709475743411877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A123108 (f1 (A123108 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A275974.P6563709475743411877

namespace A275974

/-- `∑[A123108(a(A123108(n)))]` -/
def P6563709475743411877.Spec : Prop :=
  ∀ n, P6563709475743411877.a n = A275974 (n + 1)

end A275974

/-! ## A275974.P7715094619841801492

`A079954(n+1)+A030300(n+1)`
-/

namespace A275974.P7715094619841801492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079954 (n + 1) + A030300 (n + 1)

end

end A275974.P7715094619841801492

namespace A275974

/-- `A079954(n+1)+A030300(n+1)` -/
def P7715094619841801492.Spec : Prop :=
  ∀ n, P7715094619841801492.a n = A275974 (n + 1)

end A275974

/-!
# A275985: Least k such that n divides phi(k!) (k > 0).

The programs for A275985, there is no canonical definition to state claims against.
-/

/-! ## A275985.P13561948756579956181

`A010815(A274005(n))+2*A006530(n+1)`
-/

namespace A275985.P13561948756579956181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A274005 n).toNat + 2 * A006530 (n + 1)

end

end A275985.P13561948756579956181

/-!
# A275986: Positive integers of the form x*10^k + y which also equal x^2 + y^2 (x, y and k being positive integers).

The programs for A275986, there is no canonical definition to state claims against.
-/

/-! ## A275986.P6511979893430481661

`filter[A085251(n+1), A226464(#)]`
-/

namespace A275986.P6511979893430481661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085251 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A226464 (f1 j).toNat = 1) n)

end

end A275986.P6511979893430481661

/-!
# A275987: Least k such that sigma(k) = sigma(n).

The programs for A275987, there is no canonical definition to state claims against.
-/

/-! ## A275987.P14328947309955612245

`A051444(∑{d}[1+n, #])`
-/

namespace A275987.P14328947309955612245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051444 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A275987.P14328947309955612245

/-! ## A275987.P15059268058255803818

`A233929(∑{d}[n+1, #]+1)`
-/

namespace A275987.P15059268058255803818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233929 (∑ d ∈ Nat.divisors (f1 n), d + 1)

end

end A275987.P15059268058255803818

/-! ## A275987.P3700404054546758400

`A097014(∑{d}[n+1, #])`
-/

namespace A275987.P3700404054546758400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097014 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A275987.P3700404054546758400

/-! ## A275987.P1797765817884196145

`A256632(∑{d}[n+1, #])`
-/

namespace A275987.P1797765817884196145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256632 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A275987.P1797765817884196145

/-!
# A275988: a(n) = prime(3n) - prime(n).

The programs for A275988, the canonical program `A275988.P10341730878342561824` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275988 has offset 1).

The definition of A275988 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(3*(n+1))-A000040(n+1)` (program `A275988.P10341730878342561824`, by `A275988.P10341730878342561824.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275988.P2515707421048682127

`A031336(n+1)-A000040(n+1)`
-/

namespace A275988.P2515707421048682127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1) - A000040 (n + 1)

end

end A275988.P2515707421048682127

namespace A275988

/-- `A031336(n+1)-A000040(n+1)` -/
def P2515707421048682127.Spec : Prop :=
  ∀ n, P2515707421048682127.a n = A275988 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2515707421048682127.correct : P2515707421048682127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275988] [A275988.P2515707421048682127.a, A275988.P10341730878342561824.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a]

end A275988

/-! ## A275988.P10341730878342561824

`A000040(3*(n+1))-A000040(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A275988

/-- `A000040(3*(n+1))-A000040(n+1)` -/
def P10341730878342561824.Spec : Prop :=
  ∀ n, P10341730878342561824.a n = A275988 (n + 1)

theorem P10341730878342561824.correct : P10341730878342561824.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel]

end A275988

/-! ## A275988.P4487765570441807085

`A031336(n+1)-Δ[A007504(n)]`
-/

namespace A275988.P4487765570441807085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1) - (f1 (n + 1) - f1 n)

end

end A275988.P4487765570441807085

namespace A275988

/-- `A031336(n+1)-Δ[A007504(n)]` -/
def P4487765570441807085.Spec : Prop :=
  ∀ n, P4487765570441807085.a n = A275988 (n + 1)

end A275988

/-! ## A275988.P1157771596861959133

`A255174(n+1)+A072473(n+1)`
-/

namespace A275988.P1157771596861959133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255174 (n + 1) + A072473 (n + 1)

end

end A275988.P1157771596861959133

namespace A275988

/-- `A255174(n+1)+A072473(n+1)` -/
def P1157771596861959133.Spec : Prop :=
  ∀ n, P1157771596861959133.a n = A275988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1157771596861959133.correct : P1157771596861959133.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel, A275988.P1157771596861959133.a, A275988.P10341730878342561824.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072473, A072473.P11303799734713741739.a, A255174, A255174.P18399948904925372527.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275988

/-! ## A275988.P1964764447464138878

`A031336(n+1)-A100484(n+1)/2`
-/

namespace A275988.P1964764447464138878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A031336 (n + 1) : ℚ) - (A100484 (n + 1) : ℚ) / 2

end

end A275988.P1964764447464138878

namespace A275988

/-- `A031336(n+1)-A100484(n+1)/2` -/
def P1964764447464138878.Spec : Prop :=
  ∀ n, P1964764447464138878.a n = (A275988 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1964764447464138878.correct : P1964764447464138878.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel, A275988.P1964764447464138878.a, A275988.P10341730878342561824.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275988

/-! ## A275988.P18019686397726516273

`A031336(n+1)+A072473(n+1)-A031215(n+1)`
-/

namespace A275988.P18019686397726516273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1) + (A072473 (n + 1) - A031215 (n + 1))

end

end A275988.P18019686397726516273

namespace A275988

/-- `A031336(n+1)+A072473(n+1)-A031215(n+1)` -/
def P18019686397726516273.Spec : Prop :=
  ∀ n, P18019686397726516273.a n = A275988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18019686397726516273.correct : P18019686397726516273.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel, A275988.P18019686397726516273.a, A275988.P10341730878342561824.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031215, A031215.P2952175553723239727.a, A031336, A031336.P4665773882426171462.a, A072473, A072473.P11303799734713741739.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275988

/-! ## A275988.P8055705555699469161

`A031336(n+1)+A066066(n+1)-A072473(n+1)`
-/

namespace A275988.P8055705555699469161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1) + (A066066 (n + 1) - A072473 (n + 1))

end

end A275988.P8055705555699469161

namespace A275988

/-- `A031336(n+1)+A066066(n+1)-A072473(n+1)` -/
def P8055705555699469161.Spec : Prop :=
  ∀ n, P8055705555699469161.a n = A275988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8055705555699469161.correct : P8055705555699469161.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel, A275988.P8055705555699469161.a, A275988.P10341730878342561824.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a, A066066, A066066.P16664765326660587690.a, A072473, A072473.P11303799734713741739.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275988

/-! ## A275988.P9099591560007380323

`A031336(n+1)-Δ[A036439(n+1)]`
-/

namespace A275988.P9099591560007380323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036439 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1) - (f1 (n + 1) - f1 n)

end

end A275988.P9099591560007380323

namespace A275988

/-- `A031336(n+1)-Δ[A036439(n+1)]` -/
def P9099591560007380323.Spec : Prop :=
  ∀ n, P9099591560007380323.a n = A275988 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9099591560007380323.correct : P9099591560007380323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275988] [A275988.P9099591560007380323.f1, A275988.P9099591560007380323.a, A275988.P10341730878342561824.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A031336, A031336.P4665773882426171462.a, A036439, A036439.P376659802180600074.a]

end A275988

/-! ## A275988.P10031054187326848027

`A031336(n+1)-A067747(2*n+1)`
-/

namespace A275988.P10031054187326848027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031336 (n + 1) - A067747 (2 * n + 1)

end

end A275988.P10031054187326848027

namespace A275988

/-- `A031336(n+1)-A067747(2*n+1)` -/
def P10031054187326848027.Spec : Prop :=
  ∀ n, P10031054187326848027.a n = A275988 (n + 1)

end A275988

/-! ## A275988.P4107864396653275913

`A215848(A016777(n))-A000040(n+1)`
-/

namespace A275988.P4107864396653275913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215848 (A016777 n).toNat - A000040 (n + 1)

end

end A275988.P4107864396653275913

namespace A275988

/-- `A215848(A016777(n))-A000040(n+1)` -/
def P4107864396653275913.Spec : Prop :=
  ∀ n, P4107864396653275913.a n = A275988 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4107864396653275913.correct : P4107864396653275913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275988] [A275988.P4107864396653275913.a, A275988.P10341730878342561824.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016777, A016777.P9931792138852554157.a, A215848, A215848.P17068717743202425727.a]

end A275988

/-! ## A275988.P2489662101551753070

`A000040(3*(n+1))-Δ[A007504(n)]`
-/

namespace A275988.P2489662101551753070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (3 * (n + 1)) - (f1 (n + 1) - f1 n)

end

end A275988.P2489662101551753070

namespace A275988

/-- `A000040(3*(n+1))-Δ[A007504(n)]` -/
def P2489662101551753070.Spec : Prop :=
  ∀ n, P2489662101551753070.a n = A275988 (n + 1)

end A275988

/-! ## A275988.P13955359566220962480

`A065091(3*n+2)-Δ[A007504(n)]`
-/

namespace A275988.P13955359566220962480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (3 * n + 2) - (f1 (n + 1) - f1 n)

end

end A275988.P13955359566220962480

namespace A275988

/-- `A065091(3*n+2)-Δ[A007504(n)]` -/
def P13955359566220962480.Spec : Prop :=
  ∀ n, P13955359566220962480.a n = A275988 (n + 1)

end A275988

/-! ## A275988.P6642579460104211592

`A006093(3*(n+1))-A006093(n+1)`
-/

namespace A275988.P6642579460104211592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (3 * (n + 1)) - A006093 (n + 1)

end

end A275988.P6642579460104211592

namespace A275988

/-- `A006093(3*(n+1))-A006093(n+1)` -/
def P6642579460104211592.Spec : Prop :=
  ∀ n, P6642579460104211592.a n = A275988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6642579460104211592.correct : P6642579460104211592.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel, A275988.P6642579460104211592.a, A275988.P10341730878342561824.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275988

/-! ## A275988.P16217139147409045252

`A008864(3*(n+1))-A008864(n+1)`
-/

namespace A275988.P16217139147409045252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (3 * (n + 1)) - A008864 (n + 1)

end

end A275988.P16217139147409045252

namespace A275988

/-- `A008864(3*(n+1))-A008864(n+1)` -/
def P16217139147409045252.Spec : Prop :=
  ∀ n, P16217139147409045252.a n = A275988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16217139147409045252.correct : P16217139147409045252.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel, A275988.P16217139147409045252.a, A275988.P10341730878342561824.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275988

/-! ## A275988.P2489687966170012899

`A040976(3*(n+1))-A040976(n+1)`
-/

namespace A275988.P2489687966170012899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (3 * (n + 1)) - A040976 (n + 1)

end

end A275988.P2489687966170012899

namespace A275988

/-- `A040976(3*(n+1))-A040976(n+1)` -/
def P2489687966170012899.Spec : Prop :=
  ∀ n, P2489687966170012899.a n = A275988 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2489687966170012899.correct : P2489687966170012899.Spec := by
  intro n
  simp only [A275988, Nat.add_sub_cancel, A275988.P2489687966170012899.a, A275988.P10341730878342561824.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275988

/-! ## A275988.P6947165376184699735

`A065091(3*n+2)-record[A006530(n+2)]`
-/

namespace A275988.P6947165376184699735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (3 * n + 2) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275988.P6947165376184699735

namespace A275988

/-- `A065091(3*n+2)-record[A006530(n+2)]` -/
def P6947165376184699735.Spec : Prop :=
  ∀ n, P6947165376184699735.a n = A275988 (n + 1)

end A275988

/-! ## A275988.P8755165670872350357

`A065091(3*n+2)-record[A020639(n+2)]`
-/

namespace A275988.P8755165670872350357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (3 * n + 2) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275988.P8755165670872350357

namespace A275988

/-- `A065091(3*n+2)-record[A020639(n+2)]` -/
def P8755165670872350357.Spec : Prop :=
  ∀ n, P8755165670872350357.a n = A275988 (n + 1)

end A275988

/-! ## A275988.P2059656510003281158

`A000040(Δ[(n+1)²]+n)-p?[A207790(n+1)]`
-/

namespace A275988.P2059656510003281158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207790 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + (n : ℤ)).toNat - f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A275988.P2059656510003281158

namespace A275988

/-- `A000040(Δ[(n+1)²]+n)-p?[A207790(n+1)]` -/
def P2059656510003281158.Spec : Prop :=
  ∀ n, P2059656510003281158.a n = A275988 (n + 1)

end A275988

/-! ## A275988.P14357607206591820681

`A008578(A016777(n+1))-A008578(n+2)`
-/

namespace A275988.P14357607206591820681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A016777 (n + 1)).toNat - A008578 (n + 2)

end

end A275988.P14357607206591820681

namespace A275988

/-- `A008578(A016777(n+1))-A008578(n+2)` -/
def P14357607206591820681.Spec : Prop :=
  ∀ n, P14357607206591820681.a n = A275988 (n + 1)

end A275988

/-!
# A275989: a(n) = prime(prime(n)+1) - prime(n).

The programs for A275989, the canonical program `A275989.P1844067255973840007` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275989 has offset 1).

The definition of A275989 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A000040(n+1)+1)-A000040(n+1)` (program `A275989.P1844067255973840007`, by `A275989.P1844067255973840007.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275989.P8490521499288907832

`A072677(n+1)-A000040(n+1)`
-/

namespace A275989.P8490521499288907832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (n + 1) - A000040 (n + 1)

end

end A275989.P8490521499288907832

namespace A275989

/-- `A072677(n+1)-A000040(n+1)` -/
def P8490521499288907832.Spec : Prop :=
  ∀ n, P8490521499288907832.a n = A275989 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8490521499288907832.correct : P8490521499288907832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275989] [A275989.P8490521499288907832.a, A275989.P1844067255973840007.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072677, A072677.P15673832818154318701.a]

end A275989

/-! ## A275989.P881113732274187285

`A000040(A008864(n+1))-A000040(n+1)`
-/

namespace A275989.P881113732274187285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A008864 (n + 1)).toNat - A000040 (n + 1)

end

end A275989.P881113732274187285

namespace A275989

/-- `A000040(A008864(n+1))-A000040(n+1)` -/
def P881113732274187285.Spec : Prop :=
  ∀ n, P881113732274187285.a n = A275989 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P881113732274187285.correct : P881113732274187285.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275989] [A275989.P881113732274187285.a, A275989.P1844067255973840007.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A275989

/-! ## A275989.P1844067255973840007

`A000040(A000040(n+1)+1)-A000040(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A275989

/-- `A000040(A000040(n+1)+1)-A000040(n+1)` -/
def P1844067255973840007.Spec : Prop :=
  ∀ n, P1844067255973840007.a n = A275989 (n + 1)

theorem P1844067255973840007.correct : P1844067255973840007.Spec := by
  intro n
  simp only [A275989, Nat.add_sub_cancel]

end A275989

/-! ## A275989.P14373182638613441663

`A168152(n+1)+A073124(n+1)`
-/

namespace A275989.P14373182638613441663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168152 (n + 1) + A073124 (n + 1)

end

end A275989.P14373182638613441663

namespace A275989

/-- `A168152(n+1)+A073124(n+1)` -/
def P14373182638613441663.Spec : Prop :=
  ∀ n, P14373182638613441663.a n = A275989 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14373182638613441663.correct : P14373182638613441663.Spec := by
  intro n
  simp only [A275989, Nat.add_sub_cancel, A275989.P14373182638613441663.a, A275989.P1844067255973840007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A073124, A073124.P13506712241066416936.a, A168152, A168152.P4567682893620914765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275989

/-! ## A275989.P9177020004812085263

`A073123(n+1)-A006093(n+1)`
-/

namespace A275989.P9177020004812085263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073123 (n + 1) - A006093 (n + 1)

end

end A275989.P9177020004812085263

namespace A275989

/-- `A073123(n+1)-A006093(n+1)` -/
def P9177020004812085263.Spec : Prop :=
  ∀ n, P9177020004812085263.a n = A275989 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9177020004812085263.correct : P9177020004812085263.Spec := by
  intro n
  simp only [A275989, Nat.add_sub_cancel, A275989.P9177020004812085263.a, A275989.P1844067255973840007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A073123, A073123.P10114706800614711162.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275989

/-! ## A275989.P2830474844724726901

`A072677(n+1)+2-A052147(n+1)`
-/

namespace A275989.P2830474844724726901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (n + 1) + (2 - A052147 (n + 1))

end

end A275989.P2830474844724726901

namespace A275989

/-- `A072677(n+1)+2-A052147(n+1)` -/
def P2830474844724726901.Spec : Prop :=
  ∀ n, P2830474844724726901.a n = A275989 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2830474844724726901.correct : P2830474844724726901.Spec := by
  intro n
  simp only [A275989, Nat.add_sub_cancel, A275989.P2830474844724726901.a, A275989.P1844067255973840007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a, A072677, A072677.P15673832818154318701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275989

/-! ## A275989.P13901314803466984869

`A072677(n+1)-A008578(n+2)`
-/

namespace A275989.P13901314803466984869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (n + 1) - A008578 (n + 2)

end

end A275989.P13901314803466984869

namespace A275989

/-- `A072677(n+1)-A008578(n+2)` -/
def P13901314803466984869.Spec : Prop :=
  ∀ n, P13901314803466984869.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P3281251881417684210

`A072677(n+1)-A109763(2*n+1)`
-/

namespace A275989.P3281251881417684210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072677 (n + 1) - A109763 (2 * n + 1)

end

end A275989.P3281251881417684210

namespace A275989

/-- `A072677(n+1)-A109763(2*n+1)` -/
def P3281251881417684210.Spec : Prop :=
  ∀ n, P3281251881417684210.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P6050900089896979492

`A055670(A299763(n+2))-A299763(n+2)`
-/

namespace A275989.P6050900089896979492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A299763 (n + 2)).toNat - A299763 (n + 2)

end

end A275989.P6050900089896979492

namespace A275989

/-- `A055670(A299763(n+2))-A299763(n+2)` -/
def P6050900089896979492.Spec : Prop :=
  ∀ n, P6050900089896979492.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P8787939480871730327

`A014692(p?[abs(xor(n, -2))]+1)`
-/

namespace A275989.P8787939480871730327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014692 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1).toNat

end

end A275989.P8787939480871730327

namespace A275989

/-- `A014692(p?[abs(xor(n, -2))]+1)` -/
def P8787939480871730327.Spec : Prop :=
  ∀ n, P8787939480871730327.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P1602009953009921796

`A014689(p?[xor(1, n)+1]+1)+1`
-/

namespace A275989.P1602009953009921796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1) + 1

end

end A275989.P1602009953009921796

namespace A275989

/-- `A014689(p?[xor(1, n)+1]+1)+1` -/
def P1602009953009921796.Spec : Prop :=
  ∀ n, P1602009953009921796.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P3226573141975798706

`A065890(p?[xor(1, n)+1]+1)+2`
-/

namespace A275989.P3226573141975798706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065890 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 1) + 2

end

end A275989.P3226573141975798706

namespace A275989

/-- `A065890(p?[xor(1, n)+1]+1)+2` -/
def P3226573141975798706.Spec : Prop :=
  ∀ n, P3226573141975798706.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P7400728043928771264

`A065091(p?[n-(-1)^n])-p?[n-(-1)^n]`
-/

namespace A275989.P7400728043928771264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat - f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A275989.P7400728043928771264

namespace A275989

/-- `A065091(p?[n-(-1)^n])-p?[n-(-1)^n]` -/
def P7400728043928771264.Spec : Prop :=
  ∀ n, P7400728043928771264.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P380125418197177580

`A006093(A008864(n+1))-A006093(n+1)`
-/

namespace A275989.P380125418197177580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A008864 (n + 1)).toNat - A006093 (n + 1)

end

end A275989.P380125418197177580

namespace A275989

/-- `A006093(A008864(n+1))-A006093(n+1)` -/
def P380125418197177580.Spec : Prop :=
  ∀ n, P380125418197177580.a n = A275989 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P380125418197177580.correct : P380125418197177580.Spec := by
  intro n
  simp only [A275989, Nat.add_sub_cancel, A275989.P380125418197177580.a, A275989.P1844067255973840007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275989

/-! ## A275989.P6486931332836413570

`A000040(A028815(n+1))-A000040(n+1)`
-/

namespace A275989.P6486931332836413570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A028815 (n + 1)).toNat - A000040 (n + 1)

end

end A275989.P6486931332836413570

namespace A275989

/-- `A000040(A028815(n+1))-A000040(n+1)` -/
def P6486931332836413570.Spec : Prop :=
  ∀ n, P6486931332836413570.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P10891057885525685894

`A008864(A008864(n+1))-A028815(n+1)`
-/

namespace A275989.P10891057885525685894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (A008864 (n + 1)).toNat - A028815 (n + 1)

end

end A275989.P10891057885525685894

namespace A275989

/-- `A008864(A008864(n+1))-A028815(n+1)` -/
def P10891057885525685894.Spec : Prop :=
  ∀ n, P10891057885525685894.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P17130630393945939987

`A052147(A008864(n+1))-A052147(n+1)`
-/

namespace A275989.P17130630393945939987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (A008864 (n + 1)).toNat - A052147 (n + 1)

end

end A275989.P17130630393945939987

namespace A275989

/-- `A052147(A008864(n+1))-A052147(n+1)` -/
def P17130630393945939987.Spec : Prop :=
  ∀ n, P17130630393945939987.a n = A275989 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17130630393945939987.correct : P17130630393945939987.Spec := by
  intro n
  simp only [A275989, Nat.add_sub_cancel, A275989.P17130630393945939987.a, A275989.P1844067255973840007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A052147, A052147.P15217781913070555828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275989

/-! ## A275989.P3297238323925247435

`A165972(A000040(n+1))-A006093(n+1)`
-/

namespace A275989.P3297238323925247435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165972 (A000040 (n + 1)).toNat - A006093 (n + 1)

end

end A275989.P3297238323925247435

namespace A275989

/-- `A165972(A000040(n+1))-A006093(n+1)` -/
def P3297238323925247435.Spec : Prop :=
  ∀ n, P3297238323925247435.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P4884668963526480590

`A175216(A055670(n+1))-A055670(n+1)`
-/

namespace A275989.P4884668963526480590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175216 (A055670 (n + 1)).toNat - A055670 (n + 1)

end

end A275989.P4884668963526480590

namespace A275989

/-- `A175216(A055670(n+1))-A055670(n+1)` -/
def P4884668963526480590.Spec : Prop :=
  ∀ n, P4884668963526480590.a n = A275989 (n + 1)

end A275989

/-! ## A275989.P3739817239968140619

`A139049(A008864(n+1))-A139049(n+1)`
-/

namespace A275989.P3739817239968140619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139049 (A008864 (n + 1)).toNat - A139049 (n + 1)

end

end A275989.P3739817239968140619

namespace A275989

/-- `A139049(A008864(n+1))-A139049(n+1)` -/
def P3739817239968140619.Spec : Prop :=
  ∀ n, P3739817239968140619.a n = A275989 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3739817239968140619.correct : P3739817239968140619.Spec := by
  intro n
  simp only [A275989, Nat.add_sub_cancel, A275989.P3739817239968140619.a, A275989.P1844067255973840007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A139049, A139049.P7343931796022599555.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275989

/-!
# A275990: a(n) = prime(prime(n)-1) - prime(n).

The programs for A275990, the canonical program `A275990.P17639656408816641302` is in `Seq.B001.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275990 has offset 1).

The definition of A275990 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A000040(n+1)-1)-A000040(n+1)` (program `A275990.P17639656408816641302`, by `A275990.P17639656408816641302.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275990.P7805585595172944327

`A055003(n+1)-A000040(n+1)`
-/

namespace A275990.P7805585595172944327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1) - A000040 (n + 1)

end

end A275990.P7805585595172944327

namespace A275990

/-- `A055003(n+1)-A000040(n+1)` -/
def P7805585595172944327.Spec : Prop :=
  ∀ n, P7805585595172944327.a n = A275990 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7805585595172944327.correct : P7805585595172944327.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275990] [A275990.P7805585595172944327.a, A275990.P17639656408816641302.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A055003, A055003.P13646615828976362459.a]

end A275990

/-! ## A275990.P8028834788188071667

`A000040(A006093(n+1))-A000040(n+1)`
-/

namespace A275990.P8028834788188071667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A006093 (n + 1)).toNat - A000040 (n + 1)

end

end A275990.P8028834788188071667

namespace A275990

/-- `A000040(A006093(n+1))-A000040(n+1)` -/
def P8028834788188071667.Spec : Prop :=
  ∀ n, P8028834788188071667.a n = A275990 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8028834788188071667.correct : P8028834788188071667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275990] [A275990.P8028834788188071667.a, A275990.P17639656408816641302.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A275990

/-! ## A275990.P17639656408816641302

`A000040(A000040(n+1)-1)-A000040(n+1)`

The canonical program, it is in `Seq.B001.C011`.
-/

namespace A275990

/-- `A000040(A000040(n+1)-1)-A000040(n+1)` -/
def P17639656408816641302.Spec : Prop :=
  ∀ n, P17639656408816641302.a n = A275990 (n + 1)

theorem P17639656408816641302.correct : P17639656408816641302.Spec := by
  intro n
  simp only [A275990, Nat.add_sub_cancel]

end A275990

/-! ## A275990.P9511113893591293350

`A140853(n+1)-A006093(n+1)`
-/

namespace A275990.P9511113893591293350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140853 (n + 1) - A006093 (n + 1)

end

end A275990.P9511113893591293350

namespace A275990

/-- `A140853(n+1)-A006093(n+1)` -/
def P9511113893591293350.Spec : Prop :=
  ∀ n, P9511113893591293350.a n = A275990 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9511113893591293350.correct : P9511113893591293350.Spec := by
  intro n
  simp only [A275990, Nat.add_sub_cancel, A275990.P9511113893591293350.a, A275990.P17639656408816641302.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A140853, A140853.P12533604689105357758.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275990

/-! ## A275990.P1993092934925122306

`A055003(n+1)-(A006093(n+1)+1)`
-/

namespace A275990.P1993092934925122306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1) - (A006093 (n + 1) + 1)

end

end A275990.P1993092934925122306

namespace A275990

/-- `A055003(n+1)-(A006093(n+1)+1)` -/
def P1993092934925122306.Spec : Prop :=
  ∀ n, P1993092934925122306.a n = A275990 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1993092934925122306.correct : P1993092934925122306.Spec := by
  intro n
  simp only [A275990, Nat.add_sub_cancel, A275990.P1993092934925122306.a, A275990.P17639656408816641302.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A055003, A055003.P13646615828976362459.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275990

/-! ## A275990.P4732824431461252221

`A140853(n+1)+1-A000040(n+1)`
-/

namespace A275990.P4732824431461252221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140853 (n + 1) + (1 - A000040 (n + 1))

end

end A275990.P4732824431461252221

namespace A275990

/-- `A140853(n+1)+1-A000040(n+1)` -/
def P4732824431461252221.Spec : Prop :=
  ∀ n, P4732824431461252221.a n = A275990 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4732824431461252221.correct : P4732824431461252221.Spec := by
  intro n
  simp only [A275990, Nat.add_sub_cancel, A275990.P4732824431461252221.a, A275990.P17639656408816641302.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A140853, A140853.P12533604689105357758.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275990

/-! ## A275990.P1383001036177367420

`A055003(n+1)-A008578(n+2)`
-/

namespace A275990.P1383001036177367420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055003 (n + 1) - A008578 (n + 2)

end

end A275990.P1383001036177367420

namespace A275990

/-- `A055003(n+1)-A008578(n+2)` -/
def P1383001036177367420.Spec : Prop :=
  ∀ n, P1383001036177367420.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P7485486468328397059

`A175248(n+2)-A000040(n+1)`
-/

namespace A275990.P7485486468328397059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (n + 2) - A000040 (n + 1)

end

end A275990.P7485486468328397059

namespace A275990

/-- `A175248(n+2)-A000040(n+1)` -/
def P7485486468328397059.Spec : Prop :=
  ∀ n, P7485486468328397059.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P1281498733267900363

`A175248(n+2)-A008578(n+2)`
-/

namespace A275990.P1281498733267900363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175248 (n + 2) - A008578 (n + 2)

end

end A275990.P1281498733267900363

namespace A275990

/-- `A175248(n+2)-A008578(n+2)` -/
def P1281498733267900363.Spec : Prop :=
  ∀ n, P1281498733267900363.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P2281042785682941776

`A140853(n+1)-record[A000010(n+1)]`
-/

namespace A275990.P2281042785682941776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140853 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A275990.P2281042785682941776

namespace A275990

/-- `A140853(n+1)-record[A000010(n+1)]` -/
def P2281042785682941776.Spec : Prop :=
  ∀ n, P2281042785682941776.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P14209970827981878558

`A055670(A006093(n+1))-A055670(n+1)`
-/

namespace A275990.P14209970827981878558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055670 (A006093 (n + 1)).toNat - A055670 (n + 1)

end

end A275990.P14209970827981878558

namespace A275990

/-- `A055670(A006093(n+1))-A055670(n+1)` -/
def P14209970827981878558.Spec : Prop :=
  ∀ n, P14209970827981878558.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P13573937804487966731

`A156037(A006093(n+1))-A156037(n+1)`
-/

namespace A275990.P13573937804487966731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156037 (A006093 (n + 1)).toNat - A156037 (n + 1)

end

end A275990.P13573937804487966731

namespace A275990

/-- `A156037(A006093(n+1))-A156037(n+1)` -/
def P13573937804487966731.Spec : Prop :=
  ∀ n, P13573937804487966731.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P8232776203770696624

`A065890(∑[A075526(n)])`
-/

namespace A275990.P8232776203770696624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065890 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A275990.P8232776203770696624

namespace A275990

/-- `A065890(∑[A075526(n)])` -/
def P8232776203770696624.Spec : Prop :=
  ∀ n, P8232776203770696624.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P11673910436502474772

`A162177(Δ[A007504(n)])`
-/

namespace A275990.P11673910436502474772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162177 (f1 (n + 1) - f1 n).toNat

end

end A275990.P11673910436502474772

namespace A275990

/-- `A162177(Δ[A007504(n)])` -/
def P11673910436502474772.Spec : Prop :=
  ∀ n, P11673910436502474772.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P10372860563031095717

`A014689(A006093(n+1))-1`
-/

namespace A275990.P10372860563031095717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (A006093 (n + 1)).toNat - 1

end

end A275990.P10372860563031095717

namespace A275990

/-- `A014689(A006093(n+1))-1` -/
def P10372860563031095717.Spec : Prop :=
  ∀ n, P10372860563031095717.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P15323291396878976316

`A006005(A006093(n+1))-A006005(n+1)`
-/

namespace A275990.P15323291396878976316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A006093 (n + 1)).toNat - A006005 (n + 1)

end

end A275990.P15323291396878976316

namespace A275990

/-- `A006005(A006093(n+1))-A006005(n+1)` -/
def P15323291396878976316.Spec : Prop :=
  ∀ n, P15323291396878976316.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P5555418735852621875

`A008864(A006093(n+1))-A008864(n+1)`
-/

namespace A275990.P5555418735852621875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (A006093 (n + 1)).toNat - A008864 (n + 1)

end

end A275990.P5555418735852621875

namespace A275990

/-- `A008864(A006093(n+1))-A008864(n+1)` -/
def P5555418735852621875.Spec : Prop :=
  ∀ n, P5555418735852621875.a n = A275990 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5555418735852621875.correct : P5555418735852621875.Spec := by
  intro n
  simp only [A275990, Nat.add_sub_cancel, A275990.P5555418735852621875.a, A275990.P17639656408816641302.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275990

/-! ## A275990.P13030767840886399869

`A039915(A006093(n+1))-A039915(n+1)`
-/

namespace A275990.P13030767840886399869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039915 (A006093 (n + 1)).toNat - A039915 (n + 1)

end

end A275990.P13030767840886399869

namespace A275990

/-- `A039915(A006093(n+1))-A039915(n+1)` -/
def P13030767840886399869.Spec : Prop :=
  ∀ n, P13030767840886399869.a n = A275990 (n + 1)

end A275990

/-! ## A275990.P9207296401638356534

`A040976(A006093(n+1))-A040976(n+1)`
-/

namespace A275990.P9207296401638356534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A006093 (n + 1)).toNat - A040976 (n + 1)

end

end A275990.P9207296401638356534

namespace A275990

/-- `A040976(A006093(n+1))-A040976(n+1)` -/
def P9207296401638356534.Spec : Prop :=
  ∀ n, P9207296401638356534.a n = A275990 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9207296401638356534.correct : P9207296401638356534.Spec := by
  intro n
  simp only [A275990, Nat.add_sub_cancel, A275990.P9207296401638356534.a, A275990.P17639656408816641302.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A040976, A040976.P11599754272797435513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A275990

/-! ## A275990.P16207370012809228021

`A299763(A000040(n+1))-A008864(n+1)`
-/

namespace A275990.P16207370012809228021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (A000040 (n + 1)).toNat - A008864 (n + 1)

end

end A275990.P16207370012809228021

namespace A275990

/-- `A299763(A000040(n+1))-A008864(n+1)` -/
def P16207370012809228021.Spec : Prop :=
  ∀ n, P16207370012809228021.a n = A275990 (n + 1)

end A275990

/-!
# A275991: a(n) = prime(composite(n)) - prime(n).

The programs for A275991, the canonical program `A275991.P2384493440369064135` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A275991 has offset 1).

The definition of A275991 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(A002808(n+1))-A000040(n+1)` (program `A275991.P2384493440369064135`, by `A275991.P2384493440369064135.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A275991.P8659216433312454549

`A088982(n+1)-A000040(n+1)`
-/

namespace A275991.P8659216433312454549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (n + 1) - A000040 (n + 1)

end

end A275991.P8659216433312454549

namespace A275991

/-- `A088982(n+1)-A000040(n+1)` -/
def P8659216433312454549.Spec : Prop :=
  ∀ n, P8659216433312454549.a n = A275991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8659216433312454549.correct : P8659216433312454549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A275991] [A275991.P8659216433312454549.a, A275991.P2384493440369064135.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A088982, A088982.P4156197862445489170.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a]

end A275991

/-! ## A275991.P2384493440369064135

`A000040(A002808(n+1))-A000040(n+1)`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A275991

/-- `A000040(A002808(n+1))-A000040(n+1)` -/
def P2384493440369064135.Spec : Prop :=
  ∀ n, P2384493440369064135.a n = A275991 (n + 1)

theorem P2384493440369064135.correct : P2384493440369064135.Spec := by
  intro n
  simp only [A275991, Nat.add_sub_cancel]

end A275991

/-! ## A275991.P10997165918019657123

`A088982(n+1)-Δ[A007504(n)]`
-/

namespace A275991.P10997165918019657123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (n + 1) - (f1 (n + 1) - f1 n)

end

end A275991.P10997165918019657123

namespace A275991

/-- `A088982(n+1)-Δ[A007504(n)]` -/
def P10997165918019657123.Spec : Prop :=
  ∀ n, P10997165918019657123.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P2043520989554519252

`A088982(n+1)-(A006093(n+1)+1)`
-/

namespace A275991.P2043520989554519252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (n + 1) - (A006093 (n + 1) + 1)

end

end A275991.P2043520989554519252

namespace A275991

/-- `A088982(n+1)-(A006093(n+1)+1)` -/
def P2043520989554519252.Spec : Prop :=
  ∀ n, P2043520989554519252.a n = A275991 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2043520989554519252.correct : P2043520989554519252.Spec := by
  intro n
  simp only [A275991, Nat.add_sub_cancel, A275991.P2043520989554519252.a, A275991.P2384493440369064135.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A006093, A006093.P2906174024863549003.a, A088982, A088982.P4156197862445489170.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A275991

/-! ## A275991.P12785298587510022770

`A088982(n+1)+1-A008864(n+1)`
-/

namespace A275991.P12785298587510022770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (n + 1) + (1 - A008864 (n + 1))

end

end A275991.P12785298587510022770

namespace A275991

/-- `A088982(n+1)+1-A008864(n+1)` -/
def P12785298587510022770.Spec : Prop :=
  ∀ n, P12785298587510022770.a n = A275991 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12785298587510022770.correct : P12785298587510022770.Spec := by
  intro n
  simp only [A275991, Nat.add_sub_cancel, A275991.P12785298587510022770.a, A275991.P2384493440369064135.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A002808, A002808.P568819275912777150.f1, A002808.P568819275912777150.f2, A002808.P568819275912777150.a, A008864, A008864.P9177617808325052279.a, A088982, A088982.P4156197862445489170.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A275991

/-! ## A275991.P14675439058490257718

`A007821(n+2)-p?[ceil(2/acot(n))]`
-/

namespace A275991.P14675439058490257718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 2) - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A275991.P14675439058490257718

namespace A275991

/-- `A007821(n+2)-p?[ceil(2/acot(n))]` -/
def P14675439058490257718.Spec : Prop :=
  ∀ n, P14675439058490257718.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P12702025432230730149

`A007821(n+2)-Δ[A007504(n)]`
-/

namespace A275991.P12702025432230730149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 2) - (f1 (n + 1) - f1 n)

end

end A275991.P12702025432230730149

namespace A275991

/-- `A007821(n+2)-Δ[A007504(n)]` -/
def P12702025432230730149.Spec : Prop :=
  ∀ n, P12702025432230730149.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P1590494929735707029

`A007821(n+2)-A000040(n+1)`
-/

namespace A275991.P1590494929735707029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 2) - A000040 (n + 1)

end

end A275991.P1590494929735707029

namespace A275991

/-- `A007821(n+2)-A000040(n+1)` -/
def P1590494929735707029.Spec : Prop :=
  ∀ n, P1590494929735707029.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P11747691909417926352

`A088982(n+1)-A008578(n+2)`
-/

namespace A275991.P11747691909417926352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088982 (n + 1) - A008578 (n + 2)

end

end A275991.P11747691909417926352

namespace A275991

/-- `A088982(n+1)-A008578(n+2)` -/
def P11747691909417926352.Spec : Prop :=
  ∀ n, P11747691909417926352.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P1899537564914663695

`A309649(n+2)-A000040(n+1)`
-/

namespace A275991.P1899537564914663695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309649 (n + 2) - A000040 (n + 1)

end

end A275991.P1899537564914663695

namespace A275991

/-- `A309649(n+2)-A000040(n+1)` -/
def P1899537564914663695.Spec : Prop :=
  ∀ n, P1899537564914663695.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P15918257855084059091

`A007821(n+2)-A008578(n+2)`
-/

namespace A275991.P15918257855084059091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 2) - A008578 (n + 2)

end

end A275991.P15918257855084059091

namespace A275991

/-- `A007821(n+2)-A008578(n+2)` -/
def P15918257855084059091.Spec : Prop :=
  ∀ n, P15918257855084059091.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P5721497319641414567

`A007821(n+2)-A182986(n+2)`
-/

namespace A275991.P5721497319641414567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007821 (n + 2) - A182986 (n + 2)

end

end A275991.P5721497319641414567

namespace A275991

/-- `A007821(n+2)-A182986(n+2)` -/
def P5721497319641414567.Spec : Prop :=
  ∀ n, P5721497319641414567.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P4647330822860544008

`A309649(n+2)-A008578(n+2)`
-/

namespace A275991.P4647330822860544008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309649 (n + 2) - A008578 (n + 2)

end

end A275991.P4647330822860544008

namespace A275991

/-- `A309649(n+2)-A008578(n+2)` -/
def P4647330822860544008.Spec : Prop :=
  ∀ n, P4647330822860544008.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P9840307658496571110

`A073168(n+1)+A022449(n+2)-A000040(n+1)`
-/

namespace A275991.P9840307658496571110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073168 (n + 1) + (A022449 (n + 2) - A000040 (n + 1))

end

end A275991.P9840307658496571110

namespace A275991

/-- `A073168(n+1)+A022449(n+2)-A000040(n+1)` -/
def P9840307658496571110.Spec : Prop :=
  ∀ n, P9840307658496571110.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P4834284652437677083

`A000720(n+1)+A007821(n+2)-A100486(n+1)`
-/

namespace A275991.P4834284652437677083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (n + 1) + (A007821 (n + 2) - A100486 (n + 1))

end

end A275991.P4834284652437677083

namespace A275991

/-- `A000720(n+1)+A007821(n+2)-A100486(n+1)` -/
def P4834284652437677083.Spec : Prop :=
  ∀ n, P4834284652437677083.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P6499419526251245993

`A018252(n+2)+A168285(n+2)-A000040(n+1)`
-/

namespace A275991.P6499419526251245993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 2) + (A168285 (n + 2) - A000040 (n + 1))

end

end A275991.P6499419526251245993

namespace A275991

/-- `A018252(n+2)+A168285(n+2)-A000040(n+1)` -/
def P6499419526251245993.Spec : Prop :=
  ∀ n, P6499419526251245993.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P15344972194207124167

`A144570(n+2)+A168271(n+2)-A000040(n+1)`
-/

namespace A275991.P15344972194207124167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144570 (n + 2) + (A168271 (n + 2) - A000040 (n + 1))

end

end A275991.P15344972194207124167

namespace A275991

/-- `A144570(n+2)+A168271(n+2)-A000040(n+1)` -/
def P15344972194207124167.Spec : Prop :=
  ∀ n, P15344972194207124167.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P9063123662242894424

`A000040(comp[p?[2*n+1]-3]+3)-p?[n%3+n]`
-/

namespace A275991.P9063123662242894424
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 3

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 3) - (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n) : ℤ)

end

end A275991.P9063123662242894424

namespace A275991

/-- `A000040(comp[p?[2*n+1]-3]+3)-p?[n%3+n]` -/
def P9063123662242894424.Spec : Prop :=
  ∀ n, P9063123662242894424.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P10494772799533607264

`A000040(Δ[A053767(n)])-A000040(n+1)`
-/

namespace A275991.P10494772799533607264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (f1 (n + 1) - f1 n).toNat - A000040 (n + 1)

end

end A275991.P10494772799533607264

namespace A275991

/-- `A000040(Δ[A053767(n)])-A000040(n+1)` -/
def P10494772799533607264.Spec : Prop :=
  ∀ n, P10494772799533607264.a n = A275991 (n + 1)

end A275991

/-! ## A275991.P10581752219537751641

`A006093(Δ[A053767(n)])-A006093(n+1)`
-/

namespace A275991.P10581752219537751641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (f1 (n + 1) - f1 n).toNat - A006093 (n + 1)

end

end A275991.P10581752219537751641

namespace A275991

/-- `A006093(Δ[A053767(n)])-A006093(n+1)` -/
def P10581752219537751641.Spec : Prop :=
  ∀ n, P10581752219537751641.a n = A275991 (n + 1)

end A275991

/-!
# A275992: Number of times n occurs in A022290.

The programs for A275992, there is no canonical definition to state claims against.
-/

/-! ## A275992.P5377309517410328489

`A000119(A022290(n))`
-/

namespace A275992.P5377309517410328489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000119 (A022290 n).toNat

end

end A275992.P5377309517410328489

/-! ## A275992.P7327595942843976472

`A239002(A022290(2*n))`
-/

namespace A275992.P7327595942843976472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239002 (A022290 (2 * n)).toNat

end

end A275992.P7327595942843976472

/-! ## A275992.P12711351467404555392

`A239003(A022290(2*n)+A022290(n))`
-/

namespace A275992.P12711351467404555392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239003 (A022290 (2 * n) + A022290 n).toNat

end

end A275992.P12711351467404555392

/-! ## A275992.P7446631568056941307

`A239003(A022290(4*n))`
-/

namespace A275992.P7446631568056941307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239003 (A022290 (4 * n)).toNat

end

end A275992.P7446631568056941307

/-!
# A275994: Numerators of coefficients in the asymptotic expansion of the logarithm of the central binomial coefficient.

The programs for A275994, there is no canonical definition to state claims against.
-/

/-! ## A275994.P16561512771696176513

`A198631(Δ[n²])`
-/

namespace A275994.P16561512771696176513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198631 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A275994.P16561512771696176513

/-! ## A275994.P15779037390906571778

`A237717(Δ[n²])`
-/

namespace A275994.P15779037390906571778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237717 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A275994.P15779037390906571778

/-! ## A275994.P4352625048856427426

`(-1)^n*A002425(n+1)`
-/

namespace A275994.P4352625048856427426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A002425 (n + 1)

end

end A275994.P4352625048856427426

/-! ## A275994.P15037864134215381614

`A089170(n)*A089171(n)`
-/

namespace A275994.P15037864134215381614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089170 n * A089171 n

end

end A275994.P15037864134215381614

/-! ## A275994.P13112450600343902191

`-A335955(2*n+1)`
-/

namespace A275994.P13112450600343902191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A335955 (2 * n + 1)

end

end A275994.P13112450600343902191

/-!
# A275995: Denominators of coefficients in the asymptotic expansion of the logarithm of the central binomial coefficient.

The programs for A275995, there is no canonical definition to state claims against.
-/

/-! ## A275995.P13985193792032498062

`lcm(A219931(n+1), A255932(n+1))`
-/

namespace A275995.P13985193792032498062
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A219931 (n + 1)) (A255932 (n + 1))

end

end A275995.P13985193792032498062

/-! ## A275995.P6438302417798826617

`8*A000079(n)²*A219931(n+1)`
-/

namespace A275995.P6438302417798826617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A000079 n ^ 2 * A219931 (n + 1)

end

end A275995.P6438302417798826617

/-! ## A275995.P1522507453603758738

`A000079(2*(n+1)+1)*A219931(n+1)`
-/

namespace A275995.P1522507453603758738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * (n + 1) + 1) * A219931 (n + 1)

end

end A275995.P1522507453603758738

/-!
# A275997: Numbers k whose deficiency is 64: 2k - sigma(k) = 64.

The programs for A275997, there is no canonical definition to state claims against.
-/

/-! ## A275997.P15786155343265396122

`eq[64, A033879(A028310(n))]`
-/

namespace A275997.P15786155343265396122
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  64

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A275997.P15786155343265396122

/-!
# A275999: Smallest nonnegative number k such that A240088(k) = n.

The programs for A275999, there is no canonical definition to state claims against.
-/

/-! ## A275999.P16854160483768138653

`fo[A240088(n)-1]`
-/

namespace A275999.P16854160483768138653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240088 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A275999.P16854160483768138653

