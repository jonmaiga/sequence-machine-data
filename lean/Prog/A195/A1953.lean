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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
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
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A195302: Xmas tree primes.

The programs for A195302, there is no canonical definition to state claims against.
-/

/-! ## A195302.P4968440235550896178

`p?[record[A216556(A096182(n+1))]]`
-/

namespace A195302.P4968440235550896178
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216556 (A096182 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A195302.P4968440235550896178

/-! ## A195302.P16184424505858119545

`A274335(A098549(n+1))`
-/

namespace A195302.P16184424505858119545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274335 (A098549 (n + 1)).toNat

end

end A195302.P16184424505858119545

/-!
# A195307: Where records occur in A129308 and also in A195155.

The programs for A195307, there is no canonical definition to state claims against.
-/

/-! ## A195307.P10680241618287672414

`(2-C(2, n+2))*A350756(A028310(n))`
-/

namespace A195307.P10680241618287672414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.choose 2 (n + 2) : ℤ)) * A350756 (A028310 n).toNat

end

end A195307.P10680241618287672414

/-! ## A195307.P878418223304465210

`A040000(n)*A350756(A028310(n))`
-/

namespace A195307.P878418223304465210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A350756 (A028310 n).toNat

end

end A195307.P878418223304465210

/-! ## A195307.P14887456361940619795

`A036453(n+1)*A350756(A028310(n))`
-/

namespace A195307.P14887456361940619795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A350756 (A028310 n).toNat

end

end A195307.P14887456361940619795

/-! ## A195307.P15224357221513374513

`A036453(n+1)*A350756(A065033(2*n))`
-/

namespace A195307.P15224357221513374513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A350756 (A065033 (2 * n)).toNat

end

end A195307.P15224357221513374513

/-! ## A195307.P15431203696479202147

`A020639(A001316(n))*A350756(A028310(n))`
-/

namespace A195307.P15431203696479202147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001316 n).toNat * A350756 (A028310 n).toNat

end

end A195307.P15431203696479202147

/-!
# A195308: a(n) = A005291(n) + A005291(n+1).

The programs for A195308, there is no canonical definition to state claims against.
-/

/-! ## A195308.P8236899849651761499

`A005291(n+1)+A005291(n+2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A195308.P8236899849651761499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005291 (n + 1) + A005291 (n + 2)

end

end A195308.P8236899849651761499

/-! ## A195308.P5739231282060261721

`A320315(n+9)-record[A320316(n)]`
-/

namespace A195308.P5739231282060261721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320316 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320315 (n + 9) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195308.P5739231282060261721

/-! ## A195308.P9422459427592289862

`A320315(n+9)-A320316(n+10)`
-/

namespace A195308.P9422459427592289862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320315 (n + 9) - A320316 (n + 10)

end

end A195308.P9422459427592289862

/-! ## A195308.P513773012699498297

`A003056(A135491(n))-A003056(A032741(n))`
-/

namespace A195308.P513773012699498297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A135491 n).toNat - A003056 (A032741 n).toNat

end

end A195308.P513773012699498297

/-! ## A195308.P1674398078171740908

`A137735(A000225(n))-A326598(n)`
-/

namespace A195308.P1674398078171740908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 (A000225 n).toNat - A326598 n

end

end A195308.P1674398078171740908

/-!
# A195309: Row sums of an irregular triangle read by rows in which row n lists the next A026741(n+1) natural numbers A000027.

The programs for A195309, the canonical program `A195309.P17397797309751963305` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195309 has offset 1).

The definition of A195309 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195309.P17397797309751963305

`ogf((1+9x+7x^2+9x^3+x^4)/(1-4x^2+6x^4-4x^6+x^8))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195309

/-- `ogf((1+9x+7x^2+9x^3+x^4)/(1-4x^2+6x^4-4x^6+x^8))` -/
def P17397797309751963305.Spec : Prop :=
  ∀ n, P17397797309751963305.a n = A195309 (n + 1)

theorem P17397797309751963305.correct : P17397797309751963305.Spec := by
  intro n
  simp only [A195309, Nat.add_sub_cancel]

end A195309

/-! ## A195309.P10488343771916277775

`(n+2)*(9*(n+1)²+18*(n+1)-1+(3*(n+1)²+6*(n+1)+1)*(-1)^(n+1))/32`
-/

namespace A195309.P10488343771916277775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * ((9 * (n + 1) ^ 2 + 18 * (n + 1) : ℤ) - 1 + (3 * (n + 1) ^ 2 + 6 * (n + 1) + 1 : ℤ) * (-1) ^ (n + 1)) : ℚ) / 32

end

end A195309.P10488343771916277775

namespace A195309

/-- `(n+2)*(9*(n+1)²+18*(n+1)-1+(3*(n+1)²+6*(n+1)+1)*(-1)^(n+1))/32` -/
def P10488343771916277775.Spec : Prop :=
  ∀ n, P10488343771916277775.a n = (A195309 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10488343771916277775.correct : P10488343771916277775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195309, Nat.add_sub_cancel, A195309.P10488343771916277775.a, A195309.P17397797309751963305.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A195309

/-! ## A195309.P7512228494154126908

`Δ[C(∑[lcm(2, n+1)]/2, 2)]`
-/

namespace A195309.P7512228494154126908
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A195309.P7512228494154126908

namespace A195309

/-- `Δ[C(∑[lcm(2, n+1)]/2, 2)]` -/
def P7512228494154126908.Spec : Prop :=
  ∀ n, P7512228494154126908.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P14761966052744788230

`A000217(n+1)+A001318(n+1)*A174239(n+1)`
-/

namespace A195309.P14761966052744788230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 1) + A001318 (n + 1) * A174239 (n + 1)

end

end A195309.P14761966052744788230

namespace A195309

/-- `A000217(n+1)+A001318(n+1)*A174239(n+1)` -/
def P14761966052744788230.Spec : Prop :=
  ∀ n, P14761966052744788230.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P3170451913007093445

`Δ[C(A001318(n+1), 2)]`
-/

namespace A195309.P3170451913007093445
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001318 (n + 1)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A195309.P3170451913007093445

namespace A195309

/-- `Δ[C(A001318(n+1), 2)]` -/
def P3170451913007093445.Spec : Prop :=
  ∀ n, P3170451913007093445.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P8411728878174533522

`A000292(∑[3-a(n-1)])-a(n-1)` with `a(0)=1`
-/

namespace A195309.P8411728878174533522
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000292 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - a (n - 1)

end

end A195309.P8411728878174533522

namespace A195309

/-- `A000292(∑[3-a(n-1)])-a(n-1)` -/
def P8411728878174533522.Spec : Prop :=
  ∀ n, P8411728878174533522.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P1775761132625019296

`A000292(∑[A080247(a(n-1))])-a(n-1)` with `a(0)=1`
-/

namespace A195309.P1775761132625019296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A080247 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000292 (∑ j ∈ Finset.range (n + 1), f1 j).toNat - a (n - 1)

end

end A195309.P1775761132625019296

namespace A195309

/-- `A000292(∑[A080247(a(n-1))])-a(n-1)` -/
def P1775761132625019296.Spec : Prop :=
  ∀ n, P1775761132625019296.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P18181062210202017032

`Δ[C(A308160(2*n+3), 2)]`
-/

namespace A195309.P18181062210202017032
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A308160 (2 * n + 3)).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A195309.P18181062210202017032

namespace A195309

/-- `Δ[C(A308160(2*n+3), 2)]` -/
def P18181062210202017032.Spec : Prop :=
  ∀ n, P18181062210202017032.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P9904475737803107748

`Δ[A000217(A144065(n))]`
-/

namespace A195309.P9904475737803107748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A144065 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195309.P9904475737803107748

namespace A195309

/-- `Δ[A000217(A144065(n))]` -/
def P9904475737803107748.Spec : Prop :=
  ∀ n, P9904475737803107748.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P8979349425827019397

`Δ[A000217(A001318(n+1)-1)]`
-/

namespace A195309.P8979349425827019397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A001318 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195309.P8979349425827019397

namespace A195309

/-- `Δ[A000217(A001318(n+1)-1)]` -/
def P8979349425827019397.Spec : Prop :=
  ∀ n, P8979349425827019397.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P17928239081419159733

`Δ[A000217(A319390(n+1)-2)]`
-/

namespace A195309.P17928239081419159733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A319390 (n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195309.P17928239081419159733

namespace A195309

/-- `Δ[A000217(A319390(n+1)-2)]` -/
def P17928239081419159733.Spec : Prop :=
  ∀ n, P17928239081419159733.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P16403218447867731880

`Δ[A000217(A135370(n+1)%A001318(n+1))]`
-/

namespace A195309.P16403218447867731880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (Int.tmod (A135370 (n + 1)) (A001318 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195309.P16403218447867731880

namespace A195309

/-- `Δ[A000217(A135370(n+1)%A001318(n+1))]` -/
def P16403218447867731880.Spec : Prop :=
  ∀ n, P16403218447867731880.a n = A195309 (n + 1)

end A195309

/-! ## A195309.P17900528071059735888

`Δ[A000124(∑[A026741(n+1)]-1)]`
-/

namespace A195309.P17900528071059735888
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (∑ j ∈ Finset.range (n + 1), f2 j - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195309.P17900528071059735888

namespace A195309

/-- `Δ[A000124(∑[A026741(n+1)]-1)]` -/
def P17900528071059735888.Spec : Prop :=
  ∀ n, P17900528071059735888.a n = A195309 (n + 1)

end A195309

/-!
# A195310: Triangle read by rows with T(n,k) = n - A001318(k), n >= 1, k >= 1, if (n - A001318(k)) >= 0.

The programs for A195310, there is no canonical definition to state claims against.
-/

/-! ## A195310.P2087813037499218077

`A260672(comp[A260706(n)])`
-/

namespace A195310.P2087813037499218077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260706 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260672 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A195310.P2087813037499218077

/-!
# A195311: Row sums of A195310.

The programs for A195311, there is no canonical definition to state claims against.
-/

/-! ## A195311.P13889737505652899485

`∑[fp[∑[gcd(n+1, ∑[n])]]]`
-/

namespace A195311.P13889737505652899485
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (∑ j ∈ Finset.range (n + 1), f4 j)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P13889737505652899485

/-! ## A195311.P7719960986482698539

`∑[fp[∑[lcm(2, n+1)]/2]]`
-/

namespace A195311.P7719960986482698539
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (n + 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℚ) / 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P7719960986482698539

/-! ## A195311.P3756001161941105930

`∑[fp[∑[∑[n]/a(n-1)]]]` with `a(0)=1`
-/

namespace A195311.P3756001161941105930
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℚ := SequenceMachineLib.rec [1] fun n f3 =>
  ((∑ j ∈ Finset.range (n + 1), f4 j : ℕ) : ℚ) / f3 (n - 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P3756001161941105930

/-! ## A195311.P12304404707421481447

`∑[A235963(n)]`
-/

namespace A195311.P12304404707421481447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235963 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P12304404707421481447

/-! ## A195311.P14703232523873693791

`∑[∑[abs(A203568(n))]]`
-/

namespace A195311.P14703232523873693791
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A203568 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P14703232523873693791

/-! ## A195311.P5357776057781882678

`∑[∑[abs(A257628(n))]]`
-/

namespace A195311.P5357776057781882678
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A257628 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P5357776057781882678

/-! ## A195311.P1459238962229746907

`∑[∑[A080995(n)]-1]`
-/

namespace A195311.P1459238962229746907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080995 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P1459238962229746907

/-! ## A195311.P12200253895701002450

`∑[∑[A073424(3*n)]]`
-/

namespace A195311.P12200253895701002450
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073424 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195311.P12200253895701002450

/-!
# A195312: Multiples of 9 and odd numbers interleaved.

The programs for A195312, the canonical program `A195312.P2471572074012127794` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195312 has offset 0).

The definition of A195312 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195312.P2471572074012127794

`ogf((x+9x^2+x^3)/(1-2x^2+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195312

/-- `ogf((x+9x^2+x^3)/(1-2x^2+x^4))` -/
def P2471572074012127794.Spec : Prop :=
  ∀ n, P2471572074012127794.a n = A195312 n

theorem P2471572074012127794.correct : P2471572074012127794.Spec := by
  intro n
  simp only [A195312]

end A195312

/-! ## A195312.P1437192514877440027

`(7*(-1)^n+11)*n/4`
-/

namespace A195312.P1437192514877440027
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * (-1) ^ n + 11) * (n : ℤ) : ℚ) / 4

end

end A195312.P1437192514877440027

namespace A195312

/-- `(7*(-1)^n+11)*n/4` -/
def P1437192514877440027.Spec : Prop :=
  ∀ n, P1437192514877440027.a n = (A195312 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1437192514877440027.correct : P1437192514877440027.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195312, Nat.add_sub_cancel, A195312.P1437192514877440027.a, A195312.P2471572074012127794.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A195312

/-! ## A195312.P8351621223937737649

`7*(n-gcd(n, ∑[n]))+n`
-/

namespace A195312.P8351621223937737649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * ((n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ)) + (n : ℤ)

end

end A195312.P8351621223937737649

namespace A195312

/-- `7*(n-gcd(n, ∑[n]))+n` -/
def P8351621223937737649.Spec : Prop :=
  ∀ n, P8351621223937737649.a n = A195312 n

end A195312

/-! ## A195312.P9883094065754832638

`n/(2/9)^and(1, n+1)`
-/

namespace A195312.P9883094065754832638
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((2 : ℚ) / 9) ^ Nat.land 1 (n + 1)

end

end A195312.P9883094065754832638

namespace A195312

/-- `n/(2/9)^and(1, n+1)` -/
def P9883094065754832638.Spec : Prop :=
  ∀ n, P9883094065754832638.a n = (A195312 n : ℚ)

end A195312

/-! ## A195312.P2271800204227020874

`(7/2*(n+1)%2+1)*n`
-/

namespace A195312.P2271800204227020874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 : ℚ) / 2 * (((n + 1) % 2 : ℕ) : ℚ) + 1) * (n : ℚ)

end

end A195312.P2271800204227020874

namespace A195312

/-- `(7/2*(n+1)%2+1)*n` -/
def P2271800204227020874.Spec : Prop :=
  ∀ n, P2271800204227020874.a n = (A195312 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P2271800204227020874.correct : P2271800204227020874.Spec := by
  sequence_tactic Tactics.keepers_merged [A195312] [A195312.P2271800204227020874.a, A195312.P2471572074012127794.a] []

end A195312

/-! ## A195312.P13642936425631366801

`∑[11-a(n-1)]-a(n-1)` with `a(0)=0, a(1)=1, a(2)=9`
-/

namespace A195312.P13642936425631366801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 9] fun n f1 =>
  11 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 9] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j - a (n - 1)

end

end A195312.P13642936425631366801

namespace A195312

/-- `∑[11-a(n-1)]-a(n-1)` -/
def P13642936425631366801.Spec : Prop :=
  ∀ n, P13642936425631366801.a n = A195312 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13642936425631366801.correct : P13642936425631366801.Spec := by
  sequence_tactic Tactics.keepers_merged [A195312] [A195312.P13642936425631366801.f1, A195312.P13642936425631366801.a, A195312.P2471572074012127794.a] []

end A195312

/-! ## A195312.P7710510841718393536

`7*A142150(n)+n`
-/

namespace A195312.P7710510841718393536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A142150 n + (n : ℤ)

end

end A195312.P7710510841718393536

namespace A195312

/-- `7*A142150(n)+n` -/
def P7710510841718393536.Spec : Prop :=
  ∀ n, P7710510841718393536.a n = A195312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7710510841718393536.correct : P7710510841718393536.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195312, Nat.add_sub_cancel, A195312.P7710510841718393536.a, A195312.P2471572074012127794.a, A142150, A142150.P17187063318547882225.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 9, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195312

/-! ## A195312.P6062738661511379042

`A175885(n)-a(n-1)` with `a(0)=0`
-/

namespace A195312.P6062738661511379042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A175885 n - a (n - 1)

end

end A195312.P6062738661511379042

namespace A195312

/-- `A175885(n)-a(n-1)` -/
def P6062738661511379042.Spec : Prop :=
  ∀ n, P6062738661511379042.a n = A195312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6062738661511379042.correct : P6062738661511379042.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195312] [A195312.P6062738661511379042.a, A195312.P2471572074012127794.a] [A175885, A175885.P3656749870854080995.a]

end A195312

/-! ## A195312.P4059516602557553805

`lcm(2, n)/2*A176040(n)²`
-/

namespace A195312.P4059516602557553805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2 * (A176040 n ^ 2 : ℚ)

end

end A195312.P4059516602557553805

namespace A195312

/-- `lcm(2, n)/2*A176040(n)²` -/
def P4059516602557553805.Spec : Prop :=
  ∀ n, P4059516602557553805.a n = (A195312 n : ℚ)

end A195312

/-! ## A195312.P7313278799966942973

`A274406(n)-a(n-1)+n` with `a(0)=0`
-/

namespace A195312.P7313278799966942973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A274406 n - a (n - 1) + (n : ℤ)

end

end A195312.P7313278799966942973

namespace A195312

/-- `A274406(n)-a(n-1)+n` -/
def P7313278799966942973.Spec : Prop :=
  ∀ n, P7313278799966942973.a n = A195312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7313278799966942973.correct : P7313278799966942973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195312] [A195312.P7313278799966942973.a, A195312.P2471572074012127794.a] [A274406, A274406.P920743806926607208.a]

end A195312

/-! ## A195312.P8138567372151457656

`(A047336(n+1)-1)*char[2*n]+n`
-/

namespace A195312.P8138567372151457656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047336 (n + 1) - 1) * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)

end

end A195312.P8138567372151457656

namespace A195312

/-- `(A047336(n+1)-1)*char[2*n]+n` -/
def P8138567372151457656.Spec : Prop :=
  ∀ n, P8138567372151457656.a n = A195312 n

end A195312

/-! ## A195312.P8065079045569406975

`A047358(n*char[2*n]+1)-2+n`
-/

namespace A195312.P8065079045569406975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047358 (n * (if ∃ j, f1 j = n then 1 else 0) + 1) - 2 + (n : ℤ)

end

end A195312.P8065079045569406975

namespace A195312

/-- `A047358(n*char[2*n]+1)-2+n` -/
def P8065079045569406975.Spec : Prop :=
  ∀ n, P8065079045569406975.a n = A195312 n

end A195312

/-! ## A195312.P16853120532129300083

`A195161(n)+A142150(n)`
-/

namespace A195312.P16853120532129300083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195161 n + A142150 n

end

end A195312.P16853120532129300083

namespace A195312

/-- `A195161(n)+A142150(n)` -/
def P16853120532129300083.Spec : Prop :=
  ∀ n, P16853120532129300083.a n = A195312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16853120532129300083.correct : P16853120532129300083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195312, Nat.add_sub_cancel, A195312.P16853120532129300083.a, A195312.P2471572074012127794.a, A142150, A142150.P17187063318547882225.a, A195161, A195161.P14193269120271702246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 9, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195312

/-! ## A195312.P4854583532439212916

`A237420(n)+A195159(n)`
-/

namespace A195312.P4854583532439212916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237420 n + A195159 n

end

end A195312.P4854583532439212916

namespace A195312

/-- `A237420(n)+A195159(n)` -/
def P4854583532439212916.Spec : Prop :=
  ∀ n, P4854583532439212916.a n = A195312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4854583532439212916.correct : P4854583532439212916.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195312, Nat.add_sub_cancel, A195312.P4854583532439212916.a, A195312.P2471572074012127794.a, A195159, A195159.P6783981603847289418.a, A237420, A237420.P18309215415516619502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 9, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 7, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195312

/-! ## A195312.P6021660020460291700

`A035877(n)-A257143(n)`
-/

namespace A195312.P6021660020460291700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035877 n - A257143 n

end

end A195312.P6021660020460291700

namespace A195312

/-- `A035877(n)-A257143(n)` -/
def P6021660020460291700.Spec : Prop :=
  ∀ n, P6021660020460291700.a n = A195312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6021660020460291700.correct : P6021660020460291700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195312, Nat.add_sub_cancel, A195312.P6021660020460291700.a, A195312.P2471572074012127794.a, A035877, A035877.P6331753513219580889.a, A257143, A257143.P16077465447306700189.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1, 1, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2, 10, 2, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195312

/-! ## A195312.P13959244614781463631

`A195817(n)-A142150(n)`
-/

namespace A195312.P13959244614781463631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195817 n - A142150 n

end

end A195312.P13959244614781463631

namespace A195312

/-- `A195817(n)-A142150(n)` -/
def P13959244614781463631.Spec : Prop :=
  ∀ n, P13959244614781463631.a n = A195312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13959244614781463631.correct : P13959244614781463631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195312, Nat.add_sub_cancel, A195312.P13959244614781463631.a, A195312.P2471572074012127794.a, A142150, A142150.P17187063318547882225.a, A195817, A195817.P10868073384841186219.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 9, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195312

/-! ## A195312.P17271315816509631007

`A317311(n)-A237420(n)`
-/

namespace A195312.P17271315816509631007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317311 n - A237420 n

end

end A195312.P17271315816509631007

namespace A195312

/-- `A317311(n)-A237420(n)` -/
def P17271315816509631007.Spec : Prop :=
  ∀ n, P17271315816509631007.a n = A195312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17271315816509631007.correct : P17271315816509631007.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195312, Nat.add_sub_cancel, A195312.P17271315816509631007.a, A195312.P2471572074012127794.a, A237420, A237420.P18309215415516619502.a, A317311, A317311.P6227971398230635534.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, 1, 9, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195312

/-! ## A195312.P905112265637071815

`A001106(n)%A168102(n)`
-/

namespace A195312.P905112265637071815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001106 n) (A168102 n)

end

end A195312.P905112265637071815

namespace A195312

/-- `A001106(n)%A168102(n)` -/
def P905112265637071815.Spec : Prop :=
  ∀ n, P905112265637071815.a n = A195312 n

end A195312

/-! ## A195312.P4795614228817335099

`A289721(n)%A035877(n)`
-/

namespace A195312.P4795614228817335099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A289721 n) (A035877 n)

end

end A195312.P4795614228817335099

namespace A195312

/-- `A289721(n)%A035877(n)` -/
def P4795614228817335099.Spec : Prop :=
  ∀ n, P4795614228817335099.a n = A195312 n

end A195312

/-! ## A195312.P1276457571005183890

`A317321(n)%A008458(n)`
-/

namespace A195312.P1276457571005183890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A317321 n) (A008458 n)

end

end A195312.P1276457571005183890

namespace A195312

/-- `A317321(n)%A008458(n)` -/
def P1276457571005183890.Spec : Prop :=
  ∀ n, P1276457571005183890.a n = A195312 n

end A195312

/-!
# A195313: Generalized 13-gonal numbers: m*(11*m-9)/2 with m = 0, 1, -1, 2, -2, 3, -3, ...

The programs for A195313, the canonical program `A195313.P8546016590030402855` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195313 has offset 0).

The definition of A195313 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195313.P8546016590030402855

`ogf((x+9x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195313

/-- `ogf((x+9x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P8546016590030402855.Spec : Prop :=
  ∀ n, P8546016590030402855.a n = A195313 n

theorem P8546016590030402855.correct : P8546016590030402855.Spec := by
  intro n
  simp only [A195313]

end A195313

/-! ## A195313.P3784587451161472490

`(22*n*(n+1)+7*(2*n+1)*(-1)^n-7)/16`
-/

namespace A195313.P3784587451161472490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((22 * n * (n + 1) : ℤ) + (7 * (2 * n + 1) : ℤ) * (-1) ^ n - 7 : ℚ) / 16

end

end A195313.P3784587451161472490

namespace A195313

/-- `(22*n*(n+1)+7*(2*n+1)*(-1)^n-7)/16` -/
def P3784587451161472490.Spec : Prop :=
  ∀ n, P3784587451161472490.a n = (A195313 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3784587451161472490.correct : P3784587451161472490.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P3784587451161472490.a, A195313.P8546016590030402855.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A195313

/-! ## A195313.P4027649350138334821

`∑[n*(8-7/gcd(2, n))]`
-/

namespace A195313.P4027649350138334821
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (8 - 7 / (Nat.gcd 2 n : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195313.P4027649350138334821

namespace A195313

/-- `∑[n*(8-7/gcd(2, n))]` -/
def P4027649350138334821.Spec : Prop :=
  ∀ n, P4027649350138334821.a n = (A195313 n : ℚ)

end A195313

/-! ## A195313.P17796839203605696596

`∑[(9-7*n%2)*n/2]`
-/

namespace A195313.P17796839203605696596
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 - ((7 * (n % 2) : ℕ) : ℤ) : ℚ) * ((n : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195313.P17796839203605696596

namespace A195313

/-- `∑[(9-7*n%2)*n/2]` -/
def P17796839203605696596.Spec : Prop :=
  ∀ n, P17796839203605696596.a n = (A195313 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P17796839203605696596.correct : P17796839203605696596.Spec := by
  sequence_tactic Tactics.keepers_merged [A195313] [A195313.P17796839203605696596.f1, A195313.P17796839203605696596.a, A195313.P8546016590030402855.a] []

end A195313

/-! ## A195313.P12296703083684450578

`∑[A195312(n)]`
-/

namespace A195313.P12296703083684450578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195312 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195313.P12296703083684450578

namespace A195313

/-- `∑[A195312(n)]` -/
def P12296703083684450578.Spec : Prop :=
  ∀ n, P12296703083684450578.a n = A195313 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12296703083684450578.correct : P12296703083684450578.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P12296703083684450578.f1, A195313.P12296703083684450578.a, A195313.P8546016590030402855.a, A195312, A195312.P2471572074012127794.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, 0, -2, 0, 1] [1] [1, 0, -2, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195313

/-! ## A195313.P3517571795940595528

`∑[(A317316(n)+n)/2]`
-/

namespace A195313.P3517571795940595528
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317316 n + (n : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195313.P3517571795940595528

namespace A195313

/-- `∑[(A317316(n)+n)/2]` -/
def P3517571795940595528.Spec : Prop :=
  ∀ n, P3517571795940595528.a n = (A195313 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3517571795940595528.correct : P3517571795940595528.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P3517571795940595528.f1, A195313.P3517571795940595528.a, A195313.P8546016590030402855.a, A317316, A317316.P9152008076450725031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195313

/-! ## A195313.P10473941465812819271

`A195043(n)-a(n-1)` with `a(0)=0`
-/

namespace A195313.P10473941465812819271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A195043 n - a (n - 1)

end

end A195313.P10473941465812819271

namespace A195313

/-- `A195043(n)-a(n-1)` -/
def P10473941465812819271.Spec : Prop :=
  ∀ n, P10473941465812819271.a n = A195313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10473941465812819271.correct : P10473941465812819271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195313] [A195313.P10473941465812819271.a, A195313.P8546016590030402855.a] [A195043, A195043.P11579484504942696166.a]

end A195313

/-! ## A195313.P11130862625795606695

`A195160(n)+A110660(n)`
-/

namespace A195313.P11130862625795606695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195160 n + A110660 n

end

end A195313.P11130862625795606695

namespace A195313

/-- `A195160(n)+A110660(n)` -/
def P11130862625795606695.Spec : Prop :=
  ∀ n, P11130862625795606695.a n = A195313 n

end A195313

/-! ## A195313.P7966075194684556318

`A277082(n)-A110660(n)`
-/

namespace A195313.P7966075194684556318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277082 n - A110660 n

end

end A195313.P7966075194684556318

namespace A195313

/-- `A277082(n)-A110660(n)` -/
def P7966075194684556318.Spec : Prop :=
  ∀ n, P7966075194684556318.a n = A195313 n

end A195313

/-! ## A195313.P11136214145990356012

`∪[A051865(n), A211013(n)]`
-/

namespace A195313.P11136214145990356012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051865 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211013 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A195313.P11136214145990356012

namespace A195313

/-- `∪[A051865(n), A211013(n)]` -/
def P11136214145990356012.Spec : Prop :=
  ∀ n, (P11136214145990356012.a n : ℤ) = A195313 n

end A195313

/-! ## A195313.P7938722099514626664

`A106388(n+1)-A083511(n)`
-/

namespace A195313.P7938722099514626664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106388 (n + 1) - A083511 n

end

end A195313.P7938722099514626664

namespace A195313

/-- `A106388(n+1)-A083511(n)` -/
def P7938722099514626664.Spec : Prop :=
  ∀ n, P7938722099514626664.a n = A195313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7938722099514626664.correct : P7938722099514626664.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195313] [A195313.P7938722099514626664.a, A195313.P8546016590030402855.a] [A083511, A083511.P12398400288618322435.a, A106388, A106388.P1915075153446791332.a]

end A195313

/-! ## A195313.P11810050387875543677

`A273368(n)-A117748(n+1)`
-/

namespace A195313.P11810050387875543677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273368 n - A117748 (n + 1)

end

end A195313.P11810050387875543677

namespace A195313

/-- `A273368(n)-A117748(n+1)` -/
def P11810050387875543677.Spec : Prop :=
  ∀ n, P11810050387875543677.a n = A195313 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11810050387875543677.correct : P11810050387875543677.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P11810050387875543677.a, A195313.P8546016590030402855.a, A117748, A117748.P6377356464748108115.a, A273368, A273368.P9948727436950837733.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195313

/-! ## A195313.P8320461912275234501

`A118277(n)+2*A110660(n)`
-/

namespace A195313.P8320461912275234501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118277 n + 2 * A110660 n

end

end A195313.P8320461912275234501

namespace A195313

/-- `A118277(n)+2*A110660(n)` -/
def P8320461912275234501.Spec : Prop :=
  ∀ n, P8320461912275234501.a n = A195313 n

end A195313

/-! ## A195313.P9542169455016529451

`2*A118277(n)-A001318(n)`
-/

namespace A195313.P9542169455016529451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A118277 n - A001318 n

end

end A195313.P9542169455016529451

namespace A195313

/-- `2*A118277(n)-A001318(n)` -/
def P9542169455016529451.Spec : Prop :=
  ∀ n, P9542169455016529451.a n = A195313 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9542169455016529451.correct : P9542169455016529451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195313] [A195313.P9542169455016529451.a, A195313.P8546016590030402855.a] [A001318, A001318.P1703379608458692801.a, A118277, A118277.P2922917183040751781.a]

end A195313

/-! ## A195313.P14749618512832243391

`2*A074377(n)-A085787(n)`
-/

namespace A195313.P14749618512832243391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074377 n - A085787 n

end

end A195313.P14749618512832243391

namespace A195313

/-- `2*A074377(n)-A085787(n)` -/
def P14749618512832243391.Spec : Prop :=
  ∀ n, P14749618512832243391.a n = A195313 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14749618512832243391.correct : P14749618512832243391.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P14749618512832243391.a, A195313.P8546016590030402855.a, A074377, A074377.P7456188805974773570.a, A085787, A085787.P15793213974452487297.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 6, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195313

/-! ## A195313.P5229336186403789099

`A195162(n)+A110660(n)/2`
-/

namespace A195313.P5229336186403789099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A195162 n : ℚ) + (A110660 n : ℚ) / 2

end

end A195313.P5229336186403789099

namespace A195313

/-- `A195162(n)+A110660(n)/2` -/
def P5229336186403789099.Spec : Prop :=
  ∀ n, P5229336186403789099.a n = (A195313 n : ℚ)

end A195313

/-! ## A195313.P15710537507073534597

`2*A085787(n)-A317301(n)`
-/

namespace A195313.P15710537507073534597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A085787 n - A317301 n

end

end A195313.P15710537507073534597

namespace A195313

/-- `2*A085787(n)-A317301(n)` -/
def P15710537507073534597.Spec : Prop :=
  ∀ n, P15710537507073534597.a n = A195313 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15710537507073534597.correct : P15710537507073534597.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P15710537507073534597.a, A195313.P8546016590030402855.a, A085787, A085787.P15793213974452487297.a, A317301, A317301.P10546817494848290581.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 3, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195313

/-! ## A195313.P6217740295992090929

`A303305(n)-2*A110660(n)`
-/

namespace A195313.P6217740295992090929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303305 n - 2 * A110660 n

end

end A195313.P6217740295992090929

namespace A195313

/-- `A303305(n)-2*A110660(n)` -/
def P6217740295992090929.Spec : Prop :=
  ∀ n, P6217740295992090929.a n = A195313 n

end A195313

/-! ## A195313.P10947719540605089735

`2*A277082(n)-A303305(n)`
-/

namespace A195313.P10947719540605089735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A277082 n - A303305 n

end

end A195313.P10947719540605089735

namespace A195313

/-- `2*A277082(n)-A303305(n)` -/
def P10947719540605089735.Spec : Prop :=
  ∀ n, P10947719540605089735.a n = A195313 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10947719540605089735.correct : P10947719540605089735.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P10947719540605089735.a, A195313.P8546016590030402855.a, A277082, A277082.P6292742049226918344.a, A303305, A303305.P15652256000223301674.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195313

/-! ## A195313.P1492672731246071676

`2*A303305(n)-A303298(n)`
-/

namespace A195313.P1492672731246071676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A303305 n - A303298 n

end

end A195313.P1492672731246071676

namespace A195313

/-- `2*A303305(n)-A303298(n)` -/
def P1492672731246071676.Spec : Prop :=
  ∀ n, P1492672731246071676.a n = A195313 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1492672731246071676.correct : P1492672731246071676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195313, Nat.add_sub_cancel, A195313.P1492672731246071676.a, A195313.P8546016590030402855.a, A303298, A303298.P16608124388466489229.a, A303305, A303305.P15652256000223301674.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 1, 9, 1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195313

/-!
# A195314: Centered 28-gonal numbers.

The programs for A195314, the canonical program `A195314.P2202678201508034667` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195314 has offset 1).

The definition of A195314 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195314.P2754227032172146262

`ogf((1+26x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A195314.P2754227032172146262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 26, 1] [1, -3, 3, -1] n

end

end A195314.P2754227032172146262

namespace A195314

/-- `ogf((1+26x+x^2)/(1-3x+3x^2-x^3))` -/
def P2754227032172146262.Spec : Prop :=
  ∀ n, P2754227032172146262.a n = A195314 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2754227032172146262.correct : P2754227032172146262.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195314, Nat.add_sub_cancel, A195314.P2754227032172146262.a, A195314.P2202678201508034667.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195314

/-! ## A195314.P2202678201508034667

`14*(n+1)²-14*(n+1)+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195314

/-- `14*(n+1)²-14*(n+1)+1` -/
def P2202678201508034667.Spec : Prop :=
  ∀ n, P2202678201508034667.a n = A195314 (n + 1)

theorem P2202678201508034667.correct : P2202678201508034667.Spec := by
  intro n
  simp only [A195314, Nat.add_sub_cancel]

end A195314

/-! ## A195314.P6844613088272029131

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=29, a(2)=85`
-/

namespace A195314.P6844613088272029131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 29, 85] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A195314.P6844613088272029131

namespace A195314

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P6844613088272029131.Spec : Prop :=
  ∀ n, P6844613088272029131.a n = A195314 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6844613088272029131.correct : P6844613088272029131.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A195314, Nat.add_sub_cancel, A195314.P6844613088272029131.a, A195314.P2202678201508034667.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A195314, Nat.add_sub_cancel, A195314.P6844613088272029131.a, A195314.P2202678201508034667.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A195314

/-! ## A195314.P4578534973995532849

`or(1, ∑[28*n])`
-/

namespace A195314.P4578534973995532849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  28 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195314.P4578534973995532849

namespace A195314

/-- `or(1, ∑[28*n])` -/
def P4578534973995532849.Spec : Prop :=
  ∀ n, (P4578534973995532849.a n : ℤ) = A195314 (n + 1)

end A195314

/-! ## A195314.P11823160996771194408

`xor(1, ∑[28*n])`
-/

namespace A195314.P11823160996771194408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  28 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195314.P11823160996771194408

namespace A195314

/-- `xor(1, ∑[28*n])` -/
def P11823160996771194408.Spec : Prop :=
  ∀ n, (P11823160996771194408.a n : ℤ) = A195314 (n + 1)

end A195314

/-! ## A195314.P10616852525431241551

`1+28*C(n+1, 2)`
-/

namespace A195314.P10616852525431241551
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 28 * Nat.choose (n + 1) 2

end

end A195314.P10616852525431241551

namespace A195314

/-- `1+28*C(n+1, 2)` -/
def P10616852525431241551.Spec : Prop :=
  ∀ n, (P10616852525431241551.a n : ℤ) = A195314 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10616852525431241551.correct : P10616852525431241551.Spec := by
  intro n
  simp only [A195314, Nat.add_sub_cancel, A195314.P10616852525431241551.a, A195314.P2202678201508034667.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A195314

/-! ## A195314.P2941348105462029074

`∑[a(n-1)+28]` with `a(0)=1, a(1)=28`
-/

namespace A195314.P2941348105462029074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 28] fun n f1 =>
  f1 (n - 1) + 28

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P2941348105462029074

namespace A195314

/-- `∑[a(n-1)+28]` -/
def P2941348105462029074.Spec : Prop :=
  ∀ n, (P2941348105462029074.a n : ℤ) = A195314 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2941348105462029074.correct : P2941348105462029074.Spec := by
  sequence_tactic Tactics.keepers_merged [A195314] [A195314.P2941348105462029074.f1, A195314.P2941348105462029074.a, A195314.P2202678201508034667.a] []

end A195314

/-! ## A195314.P17507335135394825611

`a(n-1)+28*n` with `a(0)=1`
-/

namespace A195314.P17507335135394825611
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 28 * n

end

end A195314.P17507335135394825611

namespace A195314

/-- `a(n-1)+28*n` -/
def P17507335135394825611.Spec : Prop :=
  ∀ n, (P17507335135394825611.a n : ℤ) = A195314 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P17507335135394825611.correct : P17507335135394825611.Spec := by
  intro n
  induction n with
  | zero => simp [A195314, A195314.P17507335135394825611.a, A195314.P2202678201508034667.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A195314, Nat.add_sub_cancel, A195314.P17507335135394825611.a, A195314.P2202678201508034667.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A195314

/-! ## A195314.P15168763278741018944

`1-4*∑[a(n-1)-7]` with `a(0)=0`
-/

namespace A195314.P15168763278741018944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195314.P15168763278741018944

namespace A195314

/-- `1-4*∑[a(n-1)-7]` -/
def P15168763278741018944.Spec : Prop :=
  ∀ n, P15168763278741018944.a n = A195314 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15168763278741018944.correct : P15168763278741018944.Spec := by
  sequence_tactic Tactics.offset_window_closers [A195314] [A195314.P15168763278741018944.f1, A195314.P15168763278741018944.a, A195314.P2202678201508034667.a] []

end A195314

/-! ## A195314.P4382329156456829025

`abs(3-2*2*A069099(n+1))`
-/

namespace A195314.P4382329156456829025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - 2 * (2 * A069099 (n + 1))|

end

end A195314.P4382329156456829025

namespace A195314

/-- `abs(3-2*2*A069099(n+1))` -/
def P4382329156456829025.Spec : Prop :=
  ∀ n, P4382329156456829025.a n = A195314 (n + 1)

end A195314

/-! ## A195314.P12250303988990989429

`A017150(n)%A157514(n+1)`
-/

namespace A195314.P12250303988990989429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017150 n) (A157514 (n + 1))

end

end A195314.P12250303988990989429

namespace A195314

/-- `A017150(n)%A157514(n+1)` -/
def P12250303988990989429.Spec : Prop :=
  ∀ n, P12250303988990989429.a n = A195314 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12250303988990989429.correct : P12250303988990989429.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195314] [A195314.P12250303988990989429.a, A195314.P2202678201508034667.a] [A017150, A017150.P5455253405257364887.a, A157514, A157514.P10444114848304295552.a]

end A195314

/-! ## A195314.P9676097684681726304

`A195145(Δ[n²])`
-/

namespace A195314.P9676097684681726304
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195145 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A195314.P9676097684681726304

namespace A195314

/-- `A195145(Δ[n²])` -/
def P9676097684681726304.Spec : Prop :=
  ∀ n, P9676097684681726304.a n = A195314 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9676097684681726304.correct : P9676097684681726304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195314] [A195314.P9676097684681726304.f1, A195314.P9676097684681726304.a, A195314.P2202678201508034667.a] [A195145, A195145.P3420940317654394550.a]

end A195314

/-! ## A195314.P16214312202613219350

`∑[A317314(record[A257088(n)])]`
-/

namespace A195314.P16214312202613219350
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257088 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317314 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P16214312202613219350

namespace A195314

/-- `∑[A317314(record[A257088(n)])]` -/
def P16214312202613219350.Spec : Prop :=
  ∀ n, P16214312202613219350.a n = A195314 (n + 1)

end A195314

/-! ## A195314.P3654027143543418636

`∑[A317314(A257088(2*n))]`
-/

namespace A195314.P3654027143543418636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317314 (A257088 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P3654027143543418636

namespace A195314

/-- `∑[A317314(A257088(2*n))]` -/
def P3654027143543418636.Spec : Prop :=
  ∀ n, P3654027143543418636.a n = A195314 (n + 1)

end A195314

/-! ## A195314.P16303156813161165302

`∑[A310532(5*n)]`
-/

namespace A195314.P16303156813161165302
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310532 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P16303156813161165302

namespace A195314

/-- `∑[A310532(5*n)]` -/
def P16303156813161165302.Spec : Prop :=
  ∀ n, P16303156813161165302.a n = A195314 (n + 1)

end A195314

/-! ## A195314.P13696443785373974354

`∑[A315691(5*n)]`
-/

namespace A195314.P13696443785373974354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315691 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P13696443785373974354

namespace A195314

/-- `∑[A315691(5*n)]` -/
def P13696443785373974354.Spec : Prop :=
  ∀ n, P13696443785373974354.a n = A195314 (n + 1)

end A195314

/-! ## A195314.P3839522291824178621

`∑[A008574(7*n)]`
-/

namespace A195314.P3839522291824178621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (7 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P3839522291824178621

namespace A195314

/-- `∑[A008574(7*n)]` -/
def P3839522291824178621.Spec : Prop :=
  ∀ n, P3839522291824178621.a n = A195314 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3839522291824178621.correct : P3839522291824178621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195314] [A195314.P3839522291824178621.f1, A195314.P3839522291824178621.a, A195314.P2202678201508034667.a] [A008574, A008574.P1300280032690682112.a]

end A195314

/-! ## A195314.P17159498637162465714

`∑[A004277(2*7*n)]`
-/

namespace A195314.P17159498637162465714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * (7 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P17159498637162465714

namespace A195314

/-- `∑[A004277(2*7*n)]` -/
def P17159498637162465714.Spec : Prop :=
  ∀ n, P17159498637162465714.a n = A195314 (n + 1)

end A195314

/-! ## A195314.P8277471153033866566

`∑[A315496(5*n)]`
-/

namespace A195314.P8277471153033866566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315496 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P8277471153033866566

namespace A195314

/-- `∑[A315496(5*n)]` -/
def P8277471153033866566.Spec : Prop :=
  ∀ n, P8277471153033866566.a n = A195314 (n + 1)

end A195314

/-! ## A195314.P3941401477430772822

`∑[A315536(5*n)]`
-/

namespace A195314.P3941401477430772822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A315536 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195314.P3941401477430772822

namespace A195314

/-- `∑[A315536(5*n)]` -/
def P3941401477430772822.Spec : Prop :=
  ∀ n, P3941401477430772822.a n = A195314 (n + 1)

end A195314

/-!
# A195315: Centered 32-gonal numbers.

The programs for A195315, the canonical program `A195315.P11583310332755118474` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195315 has offset 1).

The definition of A195315 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195315.P18188804706215321547

`ogf((1+30x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A195315.P18188804706215321547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 30, 1] [1, -3, 3, -1] n

end

end A195315.P18188804706215321547

namespace A195315

/-- `ogf((1+30x+x^2)/(1-3x+3x^2-x^3))` -/
def P18188804706215321547.Spec : Prop :=
  ∀ n, P18188804706215321547.a n = A195315 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18188804706215321547.correct : P18188804706215321547.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195315, Nat.add_sub_cancel, A195315.P18188804706215321547.a, A195315.P11583310332755118474.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195315

/-! ## A195315.P11583310332755118474

`16*(n+1)²-16*(n+1)+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195315

/-- `16*(n+1)²-16*(n+1)+1` -/
def P11583310332755118474.Spec : Prop :=
  ∀ n, P11583310332755118474.a n = A195315 (n + 1)

theorem P11583310332755118474.correct : P11583310332755118474.Spec := by
  intro n
  simp only [A195315, Nat.add_sub_cancel]

end A195315

/-! ## A195315.P7020418869284331430

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=33, a(2)=97`
-/

namespace A195315.P7020418869284331430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 33, 97] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A195315.P7020418869284331430

namespace A195315

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P7020418869284331430.Spec : Prop :=
  ∀ n, P7020418869284331430.a n = A195315 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P7020418869284331430.correct : P7020418869284331430.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A195315, Nat.add_sub_cancel, A195315.P7020418869284331430.a, A195315.P11583310332755118474.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A195315, Nat.add_sub_cancel, A195315.P7020418869284331430.a, A195315.P11583310332755118474.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A195315

/-! ## A195315.P17123230849091632598

`or(1, ∑[32*n])`
-/

namespace A195315.P17123230849091632598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  32 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195315.P17123230849091632598

namespace A195315

/-- `or(1, ∑[32*n])` -/
def P17123230849091632598.Spec : Prop :=
  ∀ n, (P17123230849091632598.a n : ℤ) = A195315 (n + 1)

end A195315

/-! ## A195315.P5373615840552530726

`xor(1, ∑[32*n])`
-/

namespace A195315.P5373615840552530726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  32 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195315.P5373615840552530726

namespace A195315

/-- `xor(1, ∑[32*n])` -/
def P5373615840552530726.Spec : Prop :=
  ∀ n, (P5373615840552530726.a n : ℤ) = A195315 (n + 1)

end A195315

/-! ## A195315.P13955995687854680356

`xor(2, 4*n)²-3`
-/

namespace A195315.P13955995687854680356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 (4 * n) ^ 2 : ℤ) - 3

end

end A195315.P13955995687854680356

namespace A195315

/-- `xor(2, 4*n)²-3` -/
def P13955995687854680356.Spec : Prop :=
  ∀ n, P13955995687854680356.a n = A195315 (n + 1)

end A195315

/-! ## A195315.P7700361384976772752

`filter[n²-3, and(5, #)]`
-/

namespace A195315.P7700361384976772752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.land 5 (f1 j) = 1) n)

end

end A195315.P7700361384976772752

namespace A195315

/-- `filter[n²-3, and(5, #)]` -/
def P7700361384976772752.Spec : Prop :=
  ∀ n, P7700361384976772752.a n = A195315 (n + 1)

end A195315

/-! ## A195315.P17822571002834687407

`∑[a(n-1)+32]` with `a(0)=1, a(1)=32`
-/

namespace A195315.P17822571002834687407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 32] fun n f1 =>
  f1 (n - 1) + 32

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195315.P17822571002834687407

namespace A195315

/-- `∑[a(n-1)+32]` -/
def P17822571002834687407.Spec : Prop :=
  ∀ n, (P17822571002834687407.a n : ℤ) = A195315 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17822571002834687407.correct : P17822571002834687407.Spec := by
  sequence_tactic Tactics.keepers_merged [A195315] [A195315.P17822571002834687407.f1, A195315.P17822571002834687407.a, A195315.P11583310332755118474.a] []

end A195315

/-! ## A195315.P12567799795945231139

`a(n-1)+32*n` with `a(0)=1`
-/

namespace A195315.P12567799795945231139
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 32 * n

end

end A195315.P12567799795945231139

namespace A195315

/-- `a(n-1)+32*n` -/
def P12567799795945231139.Spec : Prop :=
  ∀ n, (P12567799795945231139.a n : ℤ) = A195315 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P12567799795945231139.correct : P12567799795945231139.Spec := by
  intro n
  induction n with
  | zero => simp [A195315, A195315.P12567799795945231139.a, A195315.P11583310332755118474.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A195315, Nat.add_sub_cancel, A195315.P12567799795945231139.a, A195315.P11583310332755118474.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A195315

/-! ## A195315.P10650442177615334451

`record[lcm(2, n+1)²-3]`
-/

namespace A195315.P10650442177615334451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (n + 1) ^ 2 : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195315.P10650442177615334451

namespace A195315

/-- `record[lcm(2, n+1)²-3]` -/
def P10650442177615334451.Spec : Prop :=
  ∀ n, P10650442177615334451.a n = A195315 (n + 1)

end A195315

/-! ## A195315.P9743350355517277104

`record[lcm(4, (1-n)²)-3]`
-/

namespace A195315.P9743350355517277104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 4 ((1 - (n : ℤ)) ^ 2) : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195315.P9743350355517277104

namespace A195315

/-- `record[lcm(4, (1-n)²)-3]` -/
def P9743350355517277104.Spec : Prop :=
  ∀ n, P9743350355517277104.a n = A195315 (n + 1)

end A195315

/-! ## A195315.P17974951645138053553

`-or(3, -(4*n+2)²)`
-/

namespace A195315.P17974951645138053553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 3 (-((4 * n + 2) ^ 2 : ℤ))

end

end A195315.P17974951645138053553

namespace A195315

/-- `-or(3, -(4*n+2)²)` -/
def P17974951645138053553.Spec : Prop :=
  ∀ n, P17974951645138053553.a n = A195315 (n + 1)

end A195315

/-! ## A195315.P14946922404011285504

`ceil((n+1)/acot(4*4*n))`
-/

namespace A195315.P14946922404011285504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / SequenceMachineLib.acot (4 * (4 * n) : ℝ)⌉

end

end A195315.P14946922404011285504

namespace A195315

/-- `ceil((n+1)/acot(4*4*n))` -/
def P14946922404011285504.Spec : Prop :=
  ∀ n, P14946922404011285504.a n = A195315 (n + 1)

end A195315

/-! ## A195315.P3765763557764876941

`1-4*∑[a(n-1)-8]` with `a(0)=0`
-/

namespace A195315.P3765763557764876941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 4 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195315.P3765763557764876941

namespace A195315

/-- `1-4*∑[a(n-1)-8]` -/
def P3765763557764876941.Spec : Prop :=
  ∀ n, P3765763557764876941.a n = A195315 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P3765763557764876941.correct : P3765763557764876941.Spec := by
  sequence_tactic Tactics.keepers_merged [A195315] [A195315.P3765763557764876941.f1, A195315.P3765763557764876941.a, A195315.P11583310332755118474.a] []

end A195315

/-! ## A195315.P3836287459466984164

`(A001533(n)-3)/4`
-/

namespace A195315.P3836287459466984164
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001533 n - 3 : ℚ) / 4

end

end A195315.P3836287459466984164

namespace A195315

/-- `(A001533(n)-3)/4` -/
def P3836287459466984164.Spec : Prop :=
  ∀ n, P3836287459466984164.a n = (A195315 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3836287459466984164.correct : P3836287459466984164.Spec := by
  intro n
  simp only [A195315, Nat.add_sub_cancel, A195315.P3836287459466984164.a, A195315.P11583310332755118474.a, A001533, A001533.P14335588399281398662.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195315

/-! ## A195315.P7457205453547861539

`A017152(n)%A157446(n+1)`
-/

namespace A195315.P7457205453547861539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017152 n) (A157446 (n + 1))

end

end A195315.P7457205453547861539

namespace A195315

/-- `A017152(n)%A157446(n+1)` -/
def P7457205453547861539.Spec : Prop :=
  ∀ n, P7457205453547861539.a n = A195315 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7457205453547861539.correct : P7457205453547861539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195315] [A195315.P7457205453547861539.a, A195315.P11583310332755118474.a] [A017152, A017152.P9456559348915766175.a, A157446, A157446.P6226797554834386845.a]

end A195315

/-! ## A195315.P10268654052171165931

`A017654(n)%A157446(n+1)`
-/

namespace A195315.P10268654052171165931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A017654 n) (A157446 (n + 1))

end

end A195315.P10268654052171165931

namespace A195315

/-- `A017654(n)%A157446(n+1)` -/
def P10268654052171165931.Spec : Prop :=
  ∀ n, P10268654052171165931.a n = A195315 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10268654052171165931.correct : P10268654052171165931.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195315] [A195315.P10268654052171165931.a, A195315.P11583310332755118474.a] [A017654, A017654.P15848109358674397371.a, A157446, A157446.P6226797554834386845.a]

end A195315

/-! ## A195315.P1442044809512503232

`A001513(n)%A193448(n+1)`
-/

namespace A195315.P1442044809512503232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001513 n) (A193448 (n + 1))

end

end A195315.P1442044809512503232

namespace A195315

/-- `A001513(n)%A193448(n+1)` -/
def P1442044809512503232.Spec : Prop :=
  ∀ n, P1442044809512503232.a n = A195315 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1442044809512503232.correct : P1442044809512503232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195315] [A195315.P1442044809512503232.a, A195315.P11583310332755118474.a] [A001513, A001513.P5743200650267435422.a, A193448, A193448.P11663024226554784206.a]

end A195315

/-! ## A195315.P6258526417235989540

`∑[A022144(n)²/A004277(n)]`
-/

namespace A195315.P6258526417235989540
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022144 n ^ 2 : ℚ) / (A004277 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195315.P6258526417235989540

namespace A195315

/-- `∑[A022144(n)²/A004277(n)]` -/
def P6258526417235989540.Spec : Prop :=
  ∀ n, P6258526417235989540.a n = (A195315 (n + 1) : ℚ)

end A195315

/-! ## A195315.P15417763363140844820

`A082109(2*n)`
-/

namespace A195315.P15417763363140844820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082109 (2 * n)

end

end A195315.P15417763363140844820

namespace A195315

/-- `A082109(2*n)` -/
def P15417763363140844820.Spec : Prop :=
  ∀ n, P15417763363140844820.a n = A195315 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15417763363140844820.correct : P15417763363140844820.Spec := by
  intro n
  simp only [A195315, Nat.add_sub_cancel, A195315.P15417763363140844820.a, A195315.P11583310332755118474.a, A082109, A082109.P15494663758169868970.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195315

/-!
# A195316: Centered 36-gonal numbers.

The programs for A195316, the canonical program `A195316.P1586365391160239288` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195316 has offset 1).

The definition of A195316 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195316.P394737911790709098

`ogf((1+34x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A195316.P394737911790709098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 34, 1] [1, -3, 3, -1] n

end

end A195316.P394737911790709098

namespace A195316

/-- `ogf((1+34x+x^2)/(1-3x+3x^2-x^3))` -/
def P394737911790709098.Spec : Prop :=
  ∀ n, P394737911790709098.a n = A195316 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P394737911790709098.correct : P394737911790709098.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195316, Nat.add_sub_cancel, A195316.P394737911790709098.a, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195316

/-! ## A195316.P1586365391160239288

`18*(n+1)²-18*(n+1)+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195316

/-- `18*(n+1)²-18*(n+1)+1` -/
def P1586365391160239288.Spec : Prop :=
  ∀ n, P1586365391160239288.a n = A195316 (n + 1)

theorem P1586365391160239288.correct : P1586365391160239288.Spec := by
  intro n
  simp only [A195316, Nat.add_sub_cancel]

end A195316

/-! ## A195316.P7058262694715454659

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=37, a(2)=109`
-/

namespace A195316.P7058262694715454659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 37, 109] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A195316.P7058262694715454659

namespace A195316

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P7058262694715454659.Spec : Prop :=
  ∀ n, P7058262694715454659.a n = A195316 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P7058262694715454659.correct : P7058262694715454659.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A195316, Nat.add_sub_cancel, A195316.P7058262694715454659.a, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A195316, Nat.add_sub_cancel, A195316.P7058262694715454659.a, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A195316

/-! ## A195316.P4646966819867990327

`or(1, ∑[36*n])`
-/

namespace A195316.P4646966819867990327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195316.P4646966819867990327

namespace A195316

/-- `or(1, ∑[36*n])` -/
def P4646966819867990327.Spec : Prop :=
  ∀ n, (P4646966819867990327.a n : ℤ) = A195316 (n + 1)

end A195316

/-! ## A195316.P1065850949332391926

`xor(1, ∑[36*n])`
-/

namespace A195316.P1065850949332391926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195316.P1065850949332391926

namespace A195316

/-- `xor(1, ∑[36*n])` -/
def P1065850949332391926.Spec : Prop :=
  ∀ n, (P1065850949332391926.a n : ℤ) = A195316 (n + 1)

end A195316

/-! ## A195316.P18251965500480188372

`36*C(n+1, 2)+1`
-/

namespace A195316.P18251965500480188372
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36 * Nat.choose (n + 1) 2 + 1

end

end A195316.P18251965500480188372

namespace A195316

/-- `36*C(n+1, 2)+1` -/
def P18251965500480188372.Spec : Prop :=
  ∀ n, (P18251965500480188372.a n : ℤ) = A195316 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18251965500480188372.correct : P18251965500480188372.Spec := by
  intro n
  simp only [A195316, Nat.add_sub_cancel, A195316.P18251965500480188372.a, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A195316

/-! ## A195316.P12955721962664813526

`∑[a(n-1)+36]` with `a(0)=1, a(1)=36`
-/

namespace A195316.P12955721962664813526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 36] fun n f1 =>
  f1 (n - 1) + 36

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195316.P12955721962664813526

namespace A195316

/-- `∑[a(n-1)+36]` -/
def P12955721962664813526.Spec : Prop :=
  ∀ n, (P12955721962664813526.a n : ℤ) = A195316 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12955721962664813526.correct : P12955721962664813526.Spec := by
  sequence_tactic Tactics.keepers_merged [A195316] [A195316.P12955721962664813526.f1, A195316.P12955721962664813526.a, A195316.P1586365391160239288.a] []

end A195316

/-! ## A195316.P13588165277082761950

`36*n+a(n-1)` with `a(0)=1`
-/

namespace A195316.P13588165277082761950
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  36 * n + a (n - 1)

end

end A195316.P13588165277082761950

namespace A195316

/-- `36*n+a(n-1)` -/
def P13588165277082761950.Spec : Prop :=
  ∀ n, (P13588165277082761950.a n : ℤ) = A195316 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P13588165277082761950.correct : P13588165277082761950.Spec := by
  intro n
  induction n with
  | zero => simp [A195316, A195316.P13588165277082761950.a, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A195316, Nat.add_sub_cancel, A195316.P13588165277082761950.a, A195316.P1586365391160239288.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A195316

/-! ## A195316.P11168926622604258782

`xor(2, 36*(n²+n))/2`
-/

namespace A195316.P11168926622604258782
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 (36 * (n ^ 2 + n)) : ℚ) / 2

end

end A195316.P11168926622604258782

namespace A195316

/-- `xor(2, 36*(n²+n))/2` -/
def P11168926622604258782.Spec : Prop :=
  ∀ n, P11168926622604258782.a n = (A195316 (n + 1) : ℚ)

end A195316

/-! ## A195316.P1106979437086687584

`1-6*∑[a(n-1)-6]` with `a(0)=0`
-/

namespace A195316.P1106979437086687584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 6 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195316.P1106979437086687584

namespace A195316

/-- `1-6*∑[a(n-1)-6]` -/
def P1106979437086687584.Spec : Prop :=
  ∀ n, P1106979437086687584.a n = A195316 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1106979437086687584.correct : P1106979437086687584.Spec := by
  sequence_tactic Tactics.keepers_merged [A195316] [A195316.P1106979437086687584.f1, A195316.P1106979437086687584.a, A195316.P1586365391160239288.a] []

end A195316

/-! ## A195316.P6852792522008653365

`filter[(n-1)*2*n-3, dr(#)]`
-/

namespace A195316.P6852792522008653365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (2 * n : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => SequenceMachineLib.digitalRoot (f1 j) = 1) n)

end

end A195316.P6852792522008653365

namespace A195316

/-- `filter[(n-1)*2*n-3, dr(#)]` -/
def P6852792522008653365.Spec : Prop :=
  ∀ n, P6852792522008653365.a n = A195316 (n + 1)

end A195316

/-! ## A195316.P4236170875900948587

`(A001513(n)-3)/2`
-/

namespace A195316.P4236170875900948587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001513 n - 3 : ℚ) / 2

end

end A195316.P4236170875900948587

namespace A195316

/-- `(A001513(n)-3)/2` -/
def P4236170875900948587.Spec : Prop :=
  ∀ n, P4236170875900948587.a n = (A195316 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4236170875900948587.correct : P4236170875900948587.Spec := by
  intro n
  simp only [A195316, Nat.add_sub_cancel, A195316.P4236170875900948587.a, A195316.P1586365391160239288.a, A001513, A001513.P5743200650267435422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195316

/-! ## A195316.P13182077470032615029

`A365204(n+1)%A260955(n)`
-/

namespace A195316.P13182077470032615029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365204 (n + 1)) (A260955 n)

end

end A195316.P13182077470032615029

namespace A195316

/-- `A365204(n+1)%A260955(n)` -/
def P13182077470032615029.Spec : Prop :=
  ∀ n, P13182077470032615029.a n = A195316 (n + 1)

end A195316

/-! ## A195316.P2527571605896191187

`Δ[(n-1)*A003154(n+1)]`
-/

namespace A195316.P2527571605896191187
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A003154 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195316.P2527571605896191187

namespace A195316

/-- `Δ[(n-1)*A003154(n+1)]` -/
def P2527571605896191187.Spec : Prop :=
  ∀ n, P2527571605896191187.a n = A195316 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2527571605896191187.correct : P2527571605896191187.Spec := by
  intro n
  simp only [A195316, Nat.add_sub_cancel, A195316.P2527571605896191187.f1, A195316.P2527571605896191187.a, A195316.P1586365391160239288.a, A003154, A003154.P12292724974289202885.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A195316

/-! ## A195316.P9930602861750211901

`A195147(Δ[n²])`
-/

namespace A195316.P9930602861750211901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195147 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A195316.P9930602861750211901

namespace A195316

/-- `A195147(Δ[n²])` -/
def P9930602861750211901.Spec : Prop :=
  ∀ n, P9930602861750211901.a n = A195316 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9930602861750211901.correct : P9930602861750211901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195316] [A195316.P9930602861750211901.f1, A195316.P9930602861750211901.a, A195316.P1586365391160239288.a] [A195147, A195147.P16508004977823558074.a]

end A195316

/-! ## A195316.P9833681455617808529

`∩[A195147(n), A348228(n)]`
-/

namespace A195316.P9833681455617808529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195147 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348228 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195316.P9833681455617808529

namespace A195316

/-- `∩[A195147(n), A348228(n)]` -/
def P9833681455617808529.Spec : Prop :=
  ∀ n, (P9833681455617808529.a n : ℤ) = A195316 (n + 1)

end A195316

/-! ## A195316.P10710387163257547125

`A059993(3*n)`
-/

namespace A195316.P10710387163257547125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059993 (3 * n)

end

end A195316.P10710387163257547125

namespace A195316

/-- `A059993(3*n)` -/
def P10710387163257547125.Spec : Prop :=
  ∀ n, P10710387163257547125.a n = A195316 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10710387163257547125.correct : P10710387163257547125.Spec := by
  intro n
  simp only [A195316, Nat.add_sub_cancel, A195316.P10710387163257547125.a, A195316.P1586365391160239288.a, A059993, A059993.P2562257220738069371.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195316

/-! ## A195316.P1489282371359321679

`abs(3-A046092(2*n+1+n))`
-/

namespace A195316.P1489282371359321679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A046092 (2 * n + 1 + n)|

end

end A195316.P1489282371359321679

namespace A195316

/-- `abs(3-A046092(2*n+1+n))` -/
def P1489282371359321679.Spec : Prop :=
  ∀ n, P1489282371359321679.a n = A195316 (n + 1)

end A195316

/-! ## A195316.P12548488988290998799

`∩[A059993(n), A195147(n)]`
-/

namespace A195316.P12548488988290998799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059993 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195147 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195316.P12548488988290998799

namespace A195316

/-- `∩[A059993(n), A195147(n)]` -/
def P12548488988290998799.Spec : Prop :=
  ∀ n, (P12548488988290998799.a n : ℤ) = A195316 (n + 1)

end A195316

/-! ## A195316.P15936866315560846527

`∩[A059993(n), A348228(n)]`
-/

namespace A195316.P15936866315560846527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059993 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348228 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195316.P15936866315560846527

namespace A195316

/-- `∩[A059993(n), A348228(n)]` -/
def P15936866315560846527.Spec : Prop :=
  ∀ n, (P15936866315560846527.a n : ℤ) = A195316 (n + 1)

end A195316

/-!
# A195317: Centered 40-gonal numbers.

The programs for A195317, the canonical program `A195317.P14364024188265800422` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195317 has offset 1).

The definition of A195317 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195317.P14377767975179978588

`ogf((1+38x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A195317.P14377767975179978588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 38, 1] [1, -3, 3, -1] n

end

end A195317.P14377767975179978588

namespace A195317

/-- `ogf((1+38x+x^2)/(1-3x+3x^2-x^3))` -/
def P14377767975179978588.Spec : Prop :=
  ∀ n, P14377767975179978588.a n = A195317 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14377767975179978588.correct : P14377767975179978588.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195317, Nat.add_sub_cancel, A195317.P14377767975179978588.a, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195317

/-! ## A195317.P14364024188265800422

`20*(n+1)²-20*(n+1)+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195317

/-- `20*(n+1)²-20*(n+1)+1` -/
def P14364024188265800422.Spec : Prop :=
  ∀ n, P14364024188265800422.a n = A195317 (n + 1)

theorem P14364024188265800422.correct : P14364024188265800422.Spec := by
  intro n
  simp only [A195317, Nat.add_sub_cancel]

end A195317

/-! ## A195317.P15813229659879431708

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=41, a(2)=121`
-/

namespace A195317.P15813229659879431708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 41, 121] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A195317.P15813229659879431708

namespace A195317

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P15813229659879431708.Spec : Prop :=
  ∀ n, P15813229659879431708.a n = A195317 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P15813229659879431708.correct : P15813229659879431708.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A195317, Nat.add_sub_cancel, A195317.P15813229659879431708.a, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A195317, Nat.add_sub_cancel, A195317.P15813229659879431708.a, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A195317

/-! ## A195317.P15421399740080558778

`or(1, ∑[40*n])`
-/

namespace A195317.P15421399740080558778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  40 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195317.P15421399740080558778

namespace A195317

/-- `or(1, ∑[40*n])` -/
def P15421399740080558778.Spec : Prop :=
  ∀ n, (P15421399740080558778.a n : ℤ) = A195317 (n + 1)

end A195317

/-! ## A195317.P13104200141380709693

`xor(1, ∑[40*n])`
-/

namespace A195317.P13104200141380709693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  40 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195317.P13104200141380709693

namespace A195317

/-- `xor(1, ∑[40*n])` -/
def P13104200141380709693.Spec : Prop :=
  ∀ n, (P13104200141380709693.a n : ℤ) = A195317 (n + 1)

end A195317

/-! ## A195317.P1888071735078619818

`and(-1, ∑[40*n]+1)`
-/

namespace A195317.P1888071735078619818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  40 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-1) ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ)

end

end A195317.P1888071735078619818

namespace A195317

/-- `and(-1, ∑[40*n]+1)` -/
def P1888071735078619818.Spec : Prop :=
  ∀ n, P1888071735078619818.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P3671181643105807814

`1+40*C(n+1, 2)`
-/

namespace A195317.P3671181643105807814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 40 * Nat.choose (n + 1) 2

end

end A195317.P3671181643105807814

namespace A195317

/-- `1+40*C(n+1, 2)` -/
def P3671181643105807814.Spec : Prop :=
  ∀ n, (P3671181643105807814.a n : ℤ) = A195317 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3671181643105807814.correct : P3671181643105807814.Spec := by
  intro n
  simp only [A195317, Nat.add_sub_cancel, A195317.P3671181643105807814.a, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A195317

/-! ## A195317.P599094925698189012

`∑[a(n-1)+40]` with `a(0)=1, a(1)=40`
-/

namespace A195317.P599094925698189012
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 40] fun n f1 =>
  f1 (n - 1) + 40

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195317.P599094925698189012

namespace A195317

/-- `∑[a(n-1)+40]` -/
def P599094925698189012.Spec : Prop :=
  ∀ n, (P599094925698189012.a n : ℤ) = A195317 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P599094925698189012.correct : P599094925698189012.Spec := by
  sequence_tactic Tactics.keepers_merged [A195317] [A195317.P599094925698189012.f1, A195317.P599094925698189012.a, A195317.P14364024188265800422.a] []

end A195317

/-! ## A195317.P11364959109910943719

`a(n-1)+40*n` with `a(0)=1`
-/

namespace A195317.P11364959109910943719
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 40 * n

end

end A195317.P11364959109910943719

namespace A195317

/-- `a(n-1)+40*n` -/
def P11364959109910943719.Spec : Prop :=
  ∀ n, (P11364959109910943719.a n : ℤ) = A195317 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P11364959109910943719.correct : P11364959109910943719.Spec := by
  intro n
  induction n with
  | zero => simp [A195317, A195317.P11364959109910943719.a, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A195317, Nat.add_sub_cancel, A195317.P11364959109910943719.a, A195317.P14364024188265800422.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A195317

/-! ## A195317.P15715855445720064971

`ceil((n+1)/acot(4*5*n))`
-/

namespace A195317.P15715855445720064971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / SequenceMachineLib.acot (4 * (5 * n) : ℝ)⌉

end

end A195317.P15715855445720064971

namespace A195317

/-- `ceil((n+1)/acot(4*5*n))` -/
def P15715855445720064971.Spec : Prop :=
  ∀ n, P15715855445720064971.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P7154234044142099181

`1-5*∑[a(n-1)-8]` with `a(0)=0`
-/

namespace A195317.P7154234044142099181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  f1 (n - 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 5 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195317.P7154234044142099181

namespace A195317

/-- `1-5*∑[a(n-1)-8]` -/
def P7154234044142099181.Spec : Prop :=
  ∀ n, P7154234044142099181.a n = A195317 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7154234044142099181.correct : P7154234044142099181.Spec := by
  sequence_tactic Tactics.keepers_merged [A195317] [A195317.P7154234044142099181.f1, A195317.P7154234044142099181.a, A195317.P14364024188265800422.a] []

end A195317

/-! ## A195317.P47270705611003221

`abs(or(4, -(5*(2*n+1)²)))`
-/

namespace A195317.P47270705611003221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 4 (-(5 * (2 * n + 1) ^ 2 : ℤ))|

end

end A195317.P47270705611003221

namespace A195317

/-- `abs(or(4, -(5*(2*n+1)²)))` -/
def P47270705611003221.Spec : Prop :=
  ∀ n, P47270705611003221.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P11357384968600793935

`-or(4, -(5*(2*n+1)²))`
-/

namespace A195317.P11357384968600793935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 4 (-(5 * (2 * n + 1) ^ 2 : ℤ))

end

end A195317.P11357384968600793935

namespace A195317

/-- `-or(4, -(5*(2*n+1)²))` -/
def P11357384968600793935.Spec : Prop :=
  ∀ n, P11357384968600793935.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P9464216531191139772

`abs(xor(4, -(5*(2*n+1)²)))`
-/

namespace A195317.P9464216531191139772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 4 (-(5 * (2 * n + 1) ^ 2 : ℤ))|

end

end A195317.P9464216531191139772

namespace A195317

/-- `abs(xor(4, -(5*(2*n+1)²)))` -/
def P9464216531191139772.Spec : Prop :=
  ∀ n, P9464216531191139772.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P3795919827106260856

`-xor(4, -(5*(2*n+1)²))`
-/

namespace A195317.P3795919827106260856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 4 (-(5 * (2 * n + 1) ^ 2 : ℤ))

end

end A195317.P3795919827106260856

namespace A195317

/-- `-xor(4, -(5*(2*n+1)²))` -/
def P3795919827106260856.Spec : Prop :=
  ∀ n, P3795919827106260856.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P17392257483679453171

`(A001535(n)-4)/5`
-/

namespace A195317.P17392257483679453171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001535 n - 4 : ℚ) / 5

end

end A195317.P17392257483679453171

namespace A195317

/-- `(A001535(n)-4)/5` -/
def P17392257483679453171.Spec : Prop :=
  ∀ n, P17392257483679453171.a n = (A195317 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17392257483679453171.correct : P17392257483679453171.Spec := by
  intro n
  simp only [A195317, Nat.add_sub_cancel, A195317.P17392257483679453171.a, A195317.P14364024188265800422.a, A001535, A001535.P12452821338296333738.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195317

/-! ## A195317.P15669453494097232031

`abs(3-A193448(n+1))`
-/

namespace A195317.P15669453494097232031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |3 - A193448 (n + 1)|

end

end A195317.P15669453494097232031

namespace A195317

/-- `abs(3-A193448(n+1))` -/
def P15669453494097232031.Spec : Prop :=
  ∀ n, P15669453494097232031.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P5434676002345506936

`A193251(n+1)/(2*n+1)`
-/

namespace A195317.P5434676002345506936
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193251 (n + 1) : ℚ) / (2 * n + 1 : ℚ)

end

end A195317.P5434676002345506936

namespace A195317

/-- `A193251(n+1)/(2*n+1)` -/
def P5434676002345506936.Spec : Prop :=
  ∀ n, P5434676002345506936.a n = (A195317 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5434676002345506936.correct : P5434676002345506936.Spec := by
  intro n
  simp only [A195317, Nat.add_sub_cancel, A195317.P5434676002345506936.a, A195317.P14364024188265800422.a, A193251, A193251.P9469378301288820821.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195317

/-! ## A195317.P7498695236138647402

`A157331(n+1)%A304380(n+1)`
-/

namespace A195317.P7498695236138647402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157331 (n + 1)) (A304380 (n + 1))

end

end A195317.P7498695236138647402

namespace A195317

/-- `A157331(n+1)%A304380(n+1)` -/
def P7498695236138647402.Spec : Prop :=
  ∀ n, P7498695236138647402.a n = A195317 (n + 1)

end A195317

/-! ## A195317.P10669293491207466811

`A134593(2*n)`
-/

namespace A195317.P10669293491207466811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134593 (2 * n)

end

end A195317.P10669293491207466811

namespace A195317

/-- `A134593(2*n)` -/
def P10669293491207466811.Spec : Prop :=
  ∀ n, P10669293491207466811.a n = A195317 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10669293491207466811.correct : P10669293491207466811.Spec := by
  intro n
  simp only [A195317, Nat.add_sub_cancel, A195317.P10669293491207466811.a, A195317.P14364024188265800422.a, A134593, A134593.P12712515493315309902.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195317

/-!
# A195318: Centered 44-gonal numbers.

The programs for A195318, the canonical program `A195318.P17226037302329081485` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195318 has offset 1).

The definition of A195318 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A195318.P4928823863279283242

`ogf((1+42x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A195318.P4928823863279283242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 42, 1] [1, -3, 3, -1] n

end

end A195318.P4928823863279283242

namespace A195318

/-- `ogf((1+42x+x^2)/(1-3x+3x^2-x^3))` -/
def P4928823863279283242.Spec : Prop :=
  ∀ n, P4928823863279283242.a n = A195318 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4928823863279283242.correct : P4928823863279283242.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195318, Nat.add_sub_cancel, A195318.P4928823863279283242.a, A195318.P17226037302329081485.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195318

/-! ## A195318.P17226037302329081485

`22*(n+1)²-22*(n+1)+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195318

/-- `22*(n+1)²-22*(n+1)+1` -/
def P17226037302329081485.Spec : Prop :=
  ∀ n, P17226037302329081485.a n = A195318 (n + 1)

theorem P17226037302329081485.correct : P17226037302329081485.Spec := by
  intro n
  simp only [A195318, Nat.add_sub_cancel]

end A195318

/-! ## A195318.P6476292617776128438

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=45, a(2)=133`
-/

namespace A195318.P6476292617776128438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 45, 133] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A195318.P6476292617776128438

namespace A195318

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P6476292617776128438.Spec : Prop :=
  ∀ n, P6476292617776128438.a n = A195318 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P6476292617776128438.correct : P6476292617776128438.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A195318, Nat.add_sub_cancel, A195318.P6476292617776128438.a, A195318.P17226037302329081485.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A195318, Nat.add_sub_cancel, A195318.P6476292617776128438.a, A195318.P17226037302329081485.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A195318

/-! ## A195318.P10178941766109946016

`or(1, ∑[44*n])`
-/

namespace A195318.P10178941766109946016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  44 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195318.P10178941766109946016

namespace A195318

/-- `or(1, ∑[44*n])` -/
def P10178941766109946016.Spec : Prop :=
  ∀ n, (P10178941766109946016.a n : ℤ) = A195318 (n + 1)

end A195318

/-! ## A195318.P4964779272773212930

`xor(1, ∑[44*n])`
-/

namespace A195318.P4964779272773212930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  44 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195318.P4964779272773212930

namespace A195318

/-- `xor(1, ∑[44*n])` -/
def P4964779272773212930.Spec : Prop :=
  ∀ n, (P4964779272773212930.a n : ℤ) = A195318 (n + 1)

end A195318

/-! ## A195318.P3424851366154532018

`44*C(n+1, 2)+1`
-/

namespace A195318.P3424851366154532018
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  44 * Nat.choose (n + 1) 2 + 1

end

end A195318.P3424851366154532018

namespace A195318

/-- `44*C(n+1, 2)+1` -/
def P3424851366154532018.Spec : Prop :=
  ∀ n, (P3424851366154532018.a n : ℤ) = A195318 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3424851366154532018.correct : P3424851366154532018.Spec := by
  intro n
  simp only [A195318, Nat.add_sub_cancel, A195318.P3424851366154532018.a, A195318.P17226037302329081485.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A195318

/-! ## A195318.P11277640775246180474

`22*lcm(n, n+1)+1`
-/

namespace A195318.P11277640775246180474
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  22 * Nat.lcm n (n + 1) + 1

end

end A195318.P11277640775246180474

namespace A195318

/-- `22*lcm(n, n+1)+1` -/
def P11277640775246180474.Spec : Prop :=
  ∀ n, (P11277640775246180474.a n : ℤ) = A195318 (n + 1)

end A195318

/-! ## A195318.P1186507892744691080

`∑[a(n-1)+44]` with `a(0)=1, a(1)=44`
-/

namespace A195318.P1186507892744691080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 44] fun n f1 =>
  f1 (n - 1) + 44

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P1186507892744691080

namespace A195318

/-- `∑[a(n-1)+44]` -/
def P1186507892744691080.Spec : Prop :=
  ∀ n, (P1186507892744691080.a n : ℤ) = A195318 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1186507892744691080.correct : P1186507892744691080.Spec := by
  sequence_tactic Tactics.keepers_merged [A195318] [A195318.P1186507892744691080.f1, A195318.P1186507892744691080.a, A195318.P17226037302329081485.a] []

end A195318

/-! ## A195318.P5313282285993749707

`a(n-1)+44*n` with `a(0)=1`
-/

namespace A195318.P5313282285993749707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 44 * n

end

end A195318.P5313282285993749707

namespace A195318

/-- `a(n-1)+44*n` -/
def P5313282285993749707.Spec : Prop :=
  ∀ n, (P5313282285993749707.a n : ℤ) = A195318 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P5313282285993749707.correct : P5313282285993749707.Spec := by
  intro n
  induction n with
  | zero => simp [A195318, A195318.P5313282285993749707.a, A195318.P17226037302329081485.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A195318, Nat.add_sub_cancel, A195318.P5313282285993749707.a, A195318.P17226037302329081485.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A195318

/-! ## A195318.P2984576224440881576

`∑[1-(n-45*n)-A057427(n)]`
-/

namespace A195318.P2984576224440881576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((n : ℤ) - (45 * n : ℤ)) - A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P2984576224440881576

namespace A195318

/-- `∑[1-(n-45*n)-A057427(n)]` -/
def P2984576224440881576.Spec : Prop :=
  ∀ n, P2984576224440881576.a n = A195318 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2984576224440881576.correct : P2984576224440881576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195318] [A195318.P2984576224440881576.f1, A195318.P2984576224440881576.a, A195318.P17226037302329081485.a] [A057427, A057427.P17645173493419391152.a]

end A195318

/-! ## A195318.P4552244934338530132

`A195149(Δ[n²])`
-/

namespace A195318.P4552244934338530132
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195149 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A195318.P4552244934338530132

namespace A195318

/-- `A195149(Δ[n²])` -/
def P4552244934338530132.Spec : Prop :=
  ∀ n, P4552244934338530132.a n = A195318 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4552244934338530132.correct : P4552244934338530132.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195318] [A195318.P4552244934338530132.f1, A195318.P4552244934338530132.a, A195318.P17226037302329081485.a] [A195149, A195149.P11963823612132181127.a]

end A195318

/-! ## A195318.P9113544197650262391

`∑[A008706(A008591(n))-n]`
-/

namespace A195318.P9113544197650262391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 (A008591 n).toNat - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P9113544197650262391

namespace A195318

/-- `∑[A008706(A008591(n))-n]` -/
def P9113544197650262391.Spec : Prop :=
  ∀ n, P9113544197650262391.a n = A195318 (n + 1)

end A195318

/-! ## A195318.P2846478836654458523

`∑[A312981(10*n)]`
-/

namespace A195318.P2846478836654458523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A312981 (10 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P2846478836654458523

namespace A195318

/-- `∑[A312981(10*n)]` -/
def P2846478836654458523.Spec : Prop :=
  ∀ n, P2846478836654458523.a n = A195318 (n + 1)

end A195318

/-! ## A195318.P1341586687979587491

`∑[A008574(11*n)]`
-/

namespace A195318.P1341586687979587491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (11 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P1341586687979587491

namespace A195318

/-- `∑[A008574(11*n)]` -/
def P1341586687979587491.Spec : Prop :=
  ∀ n, P1341586687979587491.a n = A195318 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1341586687979587491.correct : P1341586687979587491.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195318] [A195318.P1341586687979587491.f1, A195318.P1341586687979587491.a, A195318.P17226037302329081485.a] [A008574, A008574.P1300280032690682112.a]

end A195318

/-! ## A195318.P5044922891824001873

`∑[A063214(A028310(12*n))]`
-/

namespace A195318.P5044922891824001873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063214 (A028310 (12 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P5044922891824001873

namespace A195318

/-- `∑[A063214(A028310(12*n))]` -/
def P5044922891824001873.Spec : Prop :=
  ∀ n, P5044922891824001873.a n = A195318 (n + 1)

end A195318

/-! ## A195318.P14278940422973390421

`∑[A004277(2*11*n)]`
-/

namespace A195318.P14278940422973390421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * (11 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P14278940422973390421

namespace A195318

/-- `∑[A004277(2*11*n)]` -/
def P14278940422973390421.Spec : Prop :=
  ∀ n, P14278940422973390421.a n = A195318 (n + 1)

end A195318

/-! ## A195318.P6407841138628035246

`∑[A314151(8*n)]`
-/

namespace A195318.P6407841138628035246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314151 (8 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P6407841138628035246

namespace A195318

/-- `∑[A314151(8*n)]` -/
def P6407841138628035246.Spec : Prop :=
  ∀ n, P6407841138628035246.a n = A195318 (n + 1)

end A195318

/-! ## A195318.P2192615971296920347

`∑[A313392(9*n)]`
-/

namespace A195318.P2192615971296920347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313392 (9 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195318.P2192615971296920347

namespace A195318

/-- `∑[A313392(9*n)]` -/
def P2192615971296920347.Spec : Prop :=
  ∀ n, P2192615971296920347.a n = A195318 (n + 1)

end A195318

/-! ## A195318.P17741959185165129506

`A161709(∑[2*n])`
-/

namespace A195318.P17741959185165129506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161709 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A195318.P17741959185165129506

namespace A195318

/-- `A161709(∑[2*n])` -/
def P17741959185165129506.Spec : Prop :=
  ∀ n, P17741959185165129506.a n = A195318 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17741959185165129506.correct : P17741959185165129506.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195318] [A195318.P17741959185165129506.f1, A195318.P17741959185165129506.a, A195318.P17226037302329081485.a] [A161709, A161709.P7473715427958799161.a]

end A195318

/-! ## A195318.P8189750136244386283

`∩[A161709(n), A195149(n)]`
-/

namespace A195318.P8189750136244386283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161709 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195149 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195318.P8189750136244386283

namespace A195318

/-- `∩[A161709(n), A195149(n)]` -/
def P8189750136244386283.Spec : Prop :=
  ∀ n, (P8189750136244386283.a n : ℤ) = A195318 (n + 1)

end A195318

/-!
# A195319: Three times second hexagonal numbers: 3*n*(2*n+1).

The programs for A195319, the canonical program `A195319.P14159989131175070761` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195319 has offset 0).

The definition of A195319 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n*(2*n+1)` (program `A195319.P14159989131175070761`, by `A195319.P14159989131175070761.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195319.P11127906847434196727

`6*n²+3*n`
-/

namespace A195319.P11127906847434196727
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n ^ 2 + 3 * n

end

end A195319.P11127906847434196727

namespace A195319

/-- `6*n²+3*n` -/
def P11127906847434196727.Spec : Prop :=
  ∀ n, (P11127906847434196727.a n : ℤ) = A195319 n

/-- Found by the tactic `unfold_ring`. -/
theorem P11127906847434196727.correct : P11127906847434196727.Spec := by
  intro n
  simp only [A195319, Nat.add_sub_cancel, A195319.P11127906847434196727.a, A195319.P14159989131175070761.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A195319

/-! ## A195319.P14159989131175070761

`3*n*(2*n+1)`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195319

/-- `3*n*(2*n+1)` -/
def P14159989131175070761.Spec : Prop :=
  ∀ n, (P14159989131175070761.a n : ℤ) = A195319 n

theorem P14159989131175070761.correct : P14159989131175070761.Spec := by
  intro n
  simp only [A195319]

end A195319

/-! ## A195319.P11123422659715908040

`ogf((9x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A195319.P11123422659715908040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 3] [1, -3, 3, -1] n

end

end A195319.P11123422659715908040

namespace A195319

/-- `ogf((9x+3x^2)/(1-3x+3x^2-x^3))` -/
def P11123422659715908040.Spec : Prop :=
  ∀ n, P11123422659715908040.a n = A195319 n

/-- Found by the tactic `generating_function`. -/
theorem P11123422659715908040.correct : P11123422659715908040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195319, Nat.add_sub_cancel, A195319.P11123422659715908040.a, A195319.P14159989131175070761.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195319

/-! ## A195319.P9651623151125405766

`3*C(Δ[n²], 2)`
-/

namespace A195319.P9651623151125405766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2

end

end A195319.P9651623151125405766

namespace A195319

/-- `3*C(Δ[n²], 2)` -/
def P9651623151125405766.Spec : Prop :=
  ∀ n, (P9651623151125405766.a n : ℤ) = A195319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9651623151125405766.correct : P9651623151125405766.Spec := by
  sequence_tactic Tactics.keepers_merged [A195319] [A195319.P9651623151125405766.f1, A195319.P9651623151125405766.a, A195319.P14159989131175070761.a] []

end A195319

/-! ## A195319.P4575672695232869730

`3*lcm(n, Δ[n²])`
-/

namespace A195319.P4575672695232869730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Int.lcm (n : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A195319.P4575672695232869730

namespace A195319

/-- `3*lcm(n, Δ[n²])` -/
def P4575672695232869730.Spec : Prop :=
  ∀ n, (P4575672695232869730.a n : ℤ) = A195319 n

end A195319

/-! ## A195319.P16217370510460143824

`C(2*n+1, 2)*3`
-/

namespace A195319.P16217370510460143824
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 1) 2 * 3

end

end A195319.P16217370510460143824

namespace A195319

/-- `C(2*n+1, 2)*3` -/
def P16217370510460143824.Spec : Prop :=
  ∀ n, (P16217370510460143824.a n : ℤ) = A195319 n

/-- Found by the tactic `unfold_references`. -/
theorem P16217370510460143824.correct : P16217370510460143824.Spec := by
  intro n
  simp only [A195319, Nat.add_sub_cancel, A195319.P16217370510460143824.a, A195319.P14159989131175070761.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A195319

/-! ## A195319.P12419944957014951797

`∑[a(n-1)+12]` with `a(0)=0, a(1)=9`
-/

namespace A195319.P12419944957014951797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 9] fun n f1 =>
  f1 (n - 1) + 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195319.P12419944957014951797

namespace A195319

/-- `∑[a(n-1)+12]` -/
def P12419944957014951797.Spec : Prop :=
  ∀ n, (P12419944957014951797.a n : ℤ) = A195319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12419944957014951797.correct : P12419944957014951797.Spec := by
  sequence_tactic Tactics.keepers_merged [A195319] [A195319.P12419944957014951797.f1, A195319.P12419944957014951797.a, A195319.P14159989131175070761.a] []

end A195319

/-! ## A195319.P15491127271648467454

`∑[ogf((9x+3x^2)/(1-2x+x^2))]`
-/

namespace A195319.P15491127271648467454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 9, 3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195319.P15491127271648467454

namespace A195319

/-- `∑[ogf((9x+3x^2)/(1-2x+x^2))]` -/
def P15491127271648467454.Spec : Prop :=
  ∀ n, P15491127271648467454.a n = A195319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15491127271648467454.correct : P15491127271648467454.Spec := by
  sequence_tactic Tactics.keepers_merged [A195319] [A195319.P15491127271648467454.f1, A195319.P15491127271648467454.a, A195319.P14159989131175070761.a] []

end A195319

/-! ## A195319.P5506078781197119922

`3-∑[a(n-1)-12]` with `a(0)=3`
-/

namespace A195319.P5506078781197119922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) - 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195319.P5506078781197119922

namespace A195319

/-- `3-∑[a(n-1)-12]` -/
def P5506078781197119922.Spec : Prop :=
  ∀ n, P5506078781197119922.a n = A195319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5506078781197119922.correct : P5506078781197119922.Spec := by
  sequence_tactic Tactics.keepers_merged [A195319] [A195319.P5506078781197119922.f1, A195319.P5506078781197119922.a, A195319.P14159989131175070761.a] []

end A195319

/-! ## A195319.P6635077588129472001

`Δ[n*C(2*n, 2)-∑[n]]`
-/

namespace A195319.P6635077588129472001
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * Nat.choose (2 * n) 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A195319.P6635077588129472001

namespace A195319

/-- `Δ[n*C(2*n, 2)-∑[n]]` -/
def P6635077588129472001.Spec : Prop :=
  ∀ n, P6635077588129472001.a n = A195319 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6635077588129472001.correct : P6635077588129472001.Spec := by
  sequence_tactic Tactics.keepers_merged [A195319] [A195319.P6635077588129472001.f2, A195319.P6635077588129472001.f1, A195319.P6635077588129472001.a, A195319.P14159989131175070761.a] []

end A195319

/-! ## A195319.P4642959923030412193

`a(n-1)-3*(1-4*n)` with `a(0)=0`
-/

namespace A195319.P4642959923030412193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - 3 * (1 - (4 * n : ℤ))

end

end A195319.P4642959923030412193

namespace A195319

/-- `a(n-1)-3*(1-4*n)` -/
def P4642959923030412193.Spec : Prop :=
  ∀ n, P4642959923030412193.a n = A195319 n

/-- Found by the tactic `induction_first_order`. -/
theorem P4642959923030412193.correct : P4642959923030412193.Spec := by
  intro n
  induction n with
  | zero => simp [A195319, A195319.P4642959923030412193.a, A195319.P14159989131175070761.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A195319, Nat.add_sub_cancel, A195319.P4642959923030412193.a, A195319.P14159989131175070761.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A195319

/-! ## A195319.P8602421848662355301

`(A396290(n)+n)/2`
-/

namespace A195319.P8602421848662355301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A396290 n + (n : ℤ) : ℚ) / 2

end

end A195319.P8602421848662355301

namespace A195319

/-- `(A396290(n)+n)/2` -/
def P8602421848662355301.Spec : Prop :=
  ∀ n, P8602421848662355301.a n = (A195319 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8602421848662355301.correct : P8602421848662355301.Spec := by
  intro n
  simp only [A195319, Nat.add_sub_cancel, A195319.P8602421848662355301.a, A195319.P14159989131175070761.a, A396290, A396290.P13947745858028629092.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A195319

/-! ## A195319.P5977923513032315636

`A033572(n)%A014634(n)`
-/

namespace A195319.P5977923513032315636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033572 n) (A014634 n)

end

end A195319.P5977923513032315636

namespace A195319

/-- `A033572(n)%A014634(n)` -/
def P5977923513032315636.Spec : Prop :=
  ∀ n, P5977923513032315636.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5977923513032315636.correct : P5977923513032315636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P5977923513032315636.a, A195319.P14159989131175070761.a] [A014634, A014634.P13834563675282914036.a, A033572, A033572.P9937606357578850850.a]

end A195319

/-! ## A195319.P16323604294572462913

`A014641(n)%A033570(n)`
-/

namespace A195319.P16323604294572462913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014641 n) (A033570 n)

end

end A195319.P16323604294572462913

namespace A195319

/-- `A014641(n)%A033570(n)` -/
def P16323604294572462913.Spec : Prop :=
  ∀ n, P16323604294572462913.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16323604294572462913.correct : P16323604294572462913.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P16323604294572462913.a, A195319.P14159989131175070761.a] [A014641, A014641.P17401664217162026339.a, A033570, A033570.P8308357737011808276.a]

end A195319

/-! ## A195319.P16971991006741349509

`A033573(n)%A014641(n)`
-/

namespace A195319.P16971991006741349509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033573 n) (A014641 n)

end

end A195319.P16971991006741349509

namespace A195319

/-- `A033573(n)%A014641(n)` -/
def P16971991006741349509.Spec : Prop :=
  ∀ n, P16971991006741349509.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16971991006741349509.correct : P16971991006741349509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P16971991006741349509.a, A195319.P14159989131175070761.a] [A014641, A014641.P17401664217162026339.a, A033573, A033573.P5635402715111793120.a]

end A195319

/-! ## A195319.P15604085174750962362

`A028993(n)%A033571(n)`
-/

namespace A195319.P15604085174750962362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028993 n) (A033571 n)

end

end A195319.P15604085174750962362

namespace A195319

/-- `A028993(n)%A033571(n)` -/
def P15604085174750962362.Spec : Prop :=
  ∀ n, P15604085174750962362.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15604085174750962362.correct : P15604085174750962362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P15604085174750962362.a, A195319.P14159989131175070761.a] [A028993, A028993.P16249693597712452027.a, A033571, A033571.P11165558806189646725.a]

end A195319

/-! ## A195319.P14756707668795680124

`A033575(n)%A028993(n)`
-/

namespace A195319.P14756707668795680124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033575 n) (A028993 n)

end

end A195319.P14756707668795680124

namespace A195319

/-- `A033575(n)%A028993(n)` -/
def P14756707668795680124.Spec : Prop :=
  ∀ n, P14756707668795680124.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14756707668795680124.correct : P14756707668795680124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P14756707668795680124.a, A195319.P14159989131175070761.a] [A028993, A028993.P16249693597712452027.a, A033575, A033575.P16220226138320304507.a]

end A195319

/-! ## A195319.P8929177583088692232

`A033574(n)%A033572(n)`
-/

namespace A195319.P8929177583088692232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033574 n) (A033572 n)

end

end A195319.P8929177583088692232

namespace A195319

/-- `A033574(n)%A033572(n)` -/
def P8929177583088692232.Spec : Prop :=
  ∀ n, P8929177583088692232.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8929177583088692232.correct : P8929177583088692232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P8929177583088692232.a, A195319.P14159989131175070761.a] [A033572, A033572.P9937606357578850850.a, A033574, A033574.P17979063128835907106.a]

end A195319

/-! ## A195319.P15129627861806530677

`A033576(n)%A033573(n)`
-/

namespace A195319.P15129627861806530677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033576 n) (A033573 n)

end

end A195319.P15129627861806530677

namespace A195319

/-- `A033576(n)%A033573(n)` -/
def P15129627861806530677.Spec : Prop :=
  ∀ n, P15129627861806530677.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15129627861806530677.correct : P15129627861806530677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P15129627861806530677.a, A195319.P14159989131175070761.a] [A033573, A033573.P5635402715111793120.a, A033576, A033576.P4702801893956750476.a]

end A195319

/-! ## A195319.P16062409097202123597

`A016814(n)%A080860(n)`
-/

namespace A195319.P16062409097202123597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016814 n) (A080860 n)

end

end A195319.P16062409097202123597

namespace A195319

/-- `A016814(n)%A080860(n)` -/
def P16062409097202123597.Spec : Prop :=
  ∀ n, P16062409097202123597.a n = A195319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16062409097202123597.correct : P16062409097202123597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195319] [A195319.P16062409097202123597.a, A195319.P14159989131175070761.a] [A016814, A016814.P5668709183610020667.a, A080860, A080860.P16619193845645420021.a]

end A195319

/-!
# A195320: 7 times hexagonal numbers: a(n) = 7*n*(2*n-1).

The programs for A195320, the canonical program `A195320.P13388806394777680698` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195320 has offset 0).

The definition of A195320 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*n*(2*n-1)` (program `A195320.P13388806394777680698`, by `A195320.P13388806394777680698.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195320.P4733645175510963858

`14*n²-7*n`
-/

namespace A195320.P4733645175510963858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (14 * n ^ 2 : ℤ) - (7 * n : ℤ)

end

end A195320.P4733645175510963858

namespace A195320

/-- `14*n²-7*n` -/
def P4733645175510963858.Spec : Prop :=
  ∀ n, P4733645175510963858.a n = A195320 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4733645175510963858.correct : P4733645175510963858.Spec := by
  intro n
  simp only [A195320, Nat.add_sub_cancel, A195320.P4733645175510963858.a, A195320.P13388806394777680698.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A195320

/-! ## A195320.P13388806394777680698

`7*n*(2*n-1)`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195320

/-- `7*n*(2*n-1)` -/
def P13388806394777680698.Spec : Prop :=
  ∀ n, P13388806394777680698.a n = A195320 n

theorem P13388806394777680698.correct : P13388806394777680698.Spec := by
  intro n
  simp only [A195320]

end A195320

/-! ## A195320.P174906000353823004

`ogf((7x+21x^2)/(1-3x+3x^2-x^3))`
-/

namespace A195320.P174906000353823004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7, 21] [1, -3, 3, -1] n

end

end A195320.P174906000353823004

namespace A195320

/-- `ogf((7x+21x^2)/(1-3x+3x^2-x^3))` -/
def P174906000353823004.Spec : Prop :=
  ∀ n, P174906000353823004.a n = A195320 n

/-- Found by the tactic `generating_function`. -/
theorem P174906000353823004.correct : P174906000353823004.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195320, Nat.add_sub_cancel, A195320.P174906000353823004.a, A195320.P13388806394777680698.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A195320

/-! ## A195320.P14112713955459437436

`7*C(2*n, 2)`
-/

namespace A195320.P14112713955459437436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * Nat.choose (2 * n) 2

end

end A195320.P14112713955459437436

namespace A195320

/-- `7*C(2*n, 2)` -/
def P14112713955459437436.Spec : Prop :=
  ∀ n, (P14112713955459437436.a n : ℤ) = A195320 n

/-- Found by the tactic `unfold_references`. -/
theorem P14112713955459437436.correct : P14112713955459437436.Spec := by
  intro n
  simp only [A195320, Nat.add_sub_cancel, A195320.P14112713955459437436.a, A195320.P13388806394777680698.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A195320

/-! ## A195320.P1348901963881201537

`∑[a(n-1)+28]` with `a(0)=0, a(1)=7`
-/

namespace A195320.P1348901963881201537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 7] fun n f1 =>
  f1 (n - 1) + 28

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195320.P1348901963881201537

namespace A195320

/-- `∑[a(n-1)+28]` -/
def P1348901963881201537.Spec : Prop :=
  ∀ n, (P1348901963881201537.a n : ℤ) = A195320 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1348901963881201537.correct : P1348901963881201537.Spec := by
  sequence_tactic Tactics.keepers_merged [A195320] [A195320.P1348901963881201537.f1, A195320.P1348901963881201537.a, A195320.P13388806394777680698.a] []

end A195320

/-! ## A195320.P9602082066446246307

`7*n*record[3*n*and(1, n)]/3`
-/

namespace A195320.P9602082066446246307
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n * Nat.land 1 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 3

end

end A195320.P9602082066446246307

namespace A195320

/-- `7*n*record[3*n*and(1, n)]/3` -/
def P9602082066446246307.Spec : Prop :=
  ∀ n, P9602082066446246307.a n = (A195320 n : ℚ)

end A195320

/-! ## A195320.P12203789962383766765

`A158558(n)%A143839(n+1)`
-/

namespace A195320.P12203789962383766765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158558 n) (A143839 (n + 1))

end

end A195320.P12203789962383766765

namespace A195320

/-- `A158558(n)%A143839(n+1)` -/
def P12203789962383766765.Spec : Prop :=
  ∀ n, P12203789962383766765.a n = A195320 n

end A195320

/-! ## A195320.P897019673279590369

`record[7*n*A001057(n)]`
-/

namespace A195320.P897019673279590369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * ((n : ℤ) * A001057 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195320.P897019673279590369

namespace A195320

/-- `record[7*n*A001057(n)]` -/
def P897019673279590369.Spec : Prop :=
  ∀ n, P897019673279590369.a n = A195320 n

end A195320

/-! ## A195320.P17173481750598556617

`A024966(A004273(n))`
-/

namespace A195320.P17173481750598556617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024966 (A004273 n).toNat

end

end A195320.P17173481750598556617

namespace A195320

/-- `A024966(A004273(n))` -/
def P17173481750598556617.Spec : Prop :=
  ∀ n, P17173481750598556617.a n = A195320 n

end A195320

/-! ## A195320.P13234420662425111768

`A195020(A130824(n))`
-/

namespace A195320.P13234420662425111768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195020 (A130824 n).toNat

end

end A195320.P13234420662425111768

namespace A195320

/-- `A195020(A130824(n))` -/
def P13234420662425111768.Spec : Prop :=
  ∀ n, P13234420662425111768.a n = A195320 n

end A195320

/-! ## A195320.P3031815197071557387

`A194236(A133655(n))`
-/

namespace A195320.P3031815197071557387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194236 (A133655 n).toNat

end

end A195320.P3031815197071557387

namespace A195320

/-- `A194236(A133655(n))` -/
def P3031815197071557387.Spec : Prop :=
  ∀ n, P3031815197071557387.a n = A195320 n

end A195320

/-!
# A195321: a(n) = 18*n^2.

The programs for A195321, the canonical program `A195321.P9690014683711486293` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195321 has offset 0).

The definition of A195321 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `18*n²` (program `A195321.P9690014683711486293`, by `A195321.P9690014683711486293.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195321.P9690014683711486293

`18*n²`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195321

/-- `18*n²` -/
def P9690014683711486293.Spec : Prop :=
  ∀ n, (P9690014683711486293.a n : ℤ) = A195321 n

theorem P9690014683711486293.correct : P9690014683711486293.Spec := by
  intro n
  simp only [A195321]

end A195321

/-!
# A195322: a(n) = 20*n^2.

The programs for A195322, the canonical program `A195322.P14642345599838426870` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195322 has offset 0).

The definition of A195322 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `20*n²` (program `A195322.P14642345599838426870`, by `A195322.P14642345599838426870.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195322.P14642345599838426870

`20*n²`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195322

/-- `20*n²` -/
def P14642345599838426870.Spec : Prop :=
  ∀ n, (P14642345599838426870.a n : ℤ) = A195322 n

theorem P14642345599838426870.correct : P14642345599838426870.Spec := by
  intro n
  simp only [A195322]

end A195322

/-!
# A195323: a(n) = 22*n^2.

The programs for A195323, the canonical program `A195323.P14881551293216845039` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195323 has offset 0).

The definition of A195323 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `22*n²` (program `A195323.P14881551293216845039`, by `A195323.P14881551293216845039.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195323.P14881551293216845039

`22*n²`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195323

/-- `22*n²` -/
def P14881551293216845039.Spec : Prop :=
  ∀ n, (P14881551293216845039.a n : ℤ) = A195323 n

theorem P14881551293216845039.correct : P14881551293216845039.Spec := by
  intro n
  simp only [A195323]

end A195323

/-!
# A195327: Number of bases to which terms of A194946 are pseudoprime.

The programs for A195327, there is no canonical definition to state claims against.
-/

/-! ## A195327.P14090409664829347267

`A348259(A194946(n+1))+1`
-/

namespace A195327.P14090409664829347267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348259 (A194946 (n + 1)).toNat + 1

end

end A195327.P14090409664829347267

/-! ## A195327.P2593844161350851850

`A063994(A194946(n+1))`
-/

namespace A195327.P2593844161350851850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063994 (A194946 (n + 1)).toNat

end

end A195327.P2593844161350851850

/-!
# A195328: Number of bases to which terms of A141768 are strong pseudoprimes.

The programs for A195328, there is no canonical definition to state claims against.
-/

/-! ## A195328.P16475683021243108152

`A071294(floor(A141768(n+1)/2))`
-/

namespace A195328.P16475683021243108152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071294 ⌊(A141768 (n + 1) : ℚ) / 2⌋.toNat

end

end A195328.P16475683021243108152

/-! ## A195328.P2821750596742389942

`record[A071294(n+1)%A130509(n+1)]`
-/

namespace A195328.P2821750596742389942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A071294 (n + 1)) (A130509 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195328.P2821750596742389942

/-! ## A195328.P8875684930527429280

`∩[A285514(n+1), A377308(n+1)]`
-/

namespace A195328.P8875684930527429280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285514 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377308 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195328.P8875684930527429280

/-!
# A195329: Records of A195325.

The programs for A195329, there is no canonical definition to state claims against.
-/

/-! ## A195329.P10425789180198972023

`record[A195325(1+n)]`
-/

namespace A195329.P10425789180198972023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195325 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195329.P10425789180198972023

/-! ## A195329.P3383232160871461872

`record[A195325(A158416(n))-and(1, n)]`
-/

namespace A195329.P3383232160871461872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195325 (A158416 n).toNat - (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195329.P3383232160871461872

/-! ## A195329.P7043706385253502191

`record[A195325(A158416(n))-A000035(n)]`
-/

namespace A195329.P7043706385253502191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195325 (A158416 n).toNat - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195329.P7043706385253502191

/-! ## A195329.P11615662152778535063

`record[A057979(n)*A195325(A158416(n))]`
-/

namespace A195329.P11615662152778535063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n * A195325 (A158416 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195329.P11615662152778535063

/-!
# A195330: Numbers n such that A080670(n) < n.

The programs for A195330, there is no canonical definition to state claims against.
-/

/-! ## A195330.P15562704295051412135

`lt[A080670(n+1), n]+1`
-/

namespace A195330.P15562704295051412135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080670 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A195330.P15562704295051412135

/-! ## A195330.P3884993034081363835

`lt[A080670(A028310(n)), n]`
-/

namespace A195330.P3884993034081363835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080670 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A195330.P3884993034081363835

/-! ## A195330.P2240394690509513686

`A020725(lt[A080670(n+1), n])`
-/

namespace A195330.P2240394690509513686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080670 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A195330.P2240394690509513686

/-! ## A195330.P2191445021433784844

`lt[A080670(A000038(n)+n), n]`
-/

namespace A195330.P2191445021433784844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080670 (A000038 n + (n : ℤ)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A195330.P2191445021433784844

/-! ## A195330.P17398937679060608056

`A376254(A062399(n+1))`
-/

namespace A195330.P17398937679060608056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376254 (A062399 (n + 1)).toNat

end

end A195330.P17398937679060608056

/-!
# A195331: A080670 applied to A195330(n).

The programs for A195331, there is no canonical definition to state claims against.
-/

/-! ## A195331.P5982303223353396158

`A080670(A195330(1+n))`
-/

namespace A195331.P5982303223353396158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080670 (A195330 (1 + n)).toNat

end

end A195331.P5982303223353396158

/-! ## A195331.P10406709685064405913

`A376294(lcm(A195330(n+1), A376254(n+1)))`
-/

namespace A195331.P10406709685064405913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376294 (Int.lcm (A195330 (n + 1)) (A376254 (n + 1)))

end

end A195331.P10406709685064405913

/-!
# A195332: Numbers such that the sum of the cube of the odd divisors is prime.

The programs for A195332, there is no canonical definition to state claims against.
-/

/-! ## A195332.P12100590234782219448

`∩[A072502(n+1), A230193(n+1)]`
-/

namespace A195332.P12100590234782219448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072502 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230193 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A195332.P12100590234782219448

/-! ## A195332.P8321022826423783232

`eq[8, A336996(A030101(n))]`
-/

namespace A195332.P8321022826423783232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336996 (A030101 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A195332.P8321022826423783232

/-! ## A195332.P16449552374004712107

`eq[A002487(n), A019428(A000377(n))]`
-/

namespace A195332.P16449552374004712107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019428 (A000377 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195332.P16449552374004712107

/-! ## A195332.P11526648003793564651

`eq[A360288(n)-4, A036555(3*n)]`
-/

namespace A195332.P11526648003793564651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360288 n - 4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036555 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A195332.P11526648003793564651

/-! ## A195332.P10301662751943080703

`eq[18, A126759(A318934(n+1))]`
-/

namespace A195332.P10301662751943080703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126759 (A318934 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A195332.P10301662751943080703

/-!
# A195334: Numbers the sum of whose even divisors is 2 times a prime.

The programs for A195334, there is no canonical definition to state claims against.
-/

/-! ## A195334.P13670677173227122678

`2*A023194(n+1)`
-/

namespace A195334.P13670677173227122678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023194 (n + 1)

end

end A195334.P13670677173227122678

/-! ## A195334.P15534312380280163522

`1+A292446(n+1)`
-/

namespace A195334.P15534312380280163522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A292446 (n + 1)

end

end A195334.P15534312380280163522

/-! ## A195334.P7158487365164978369

`2*(A270413(1+n)-1)`
-/

namespace A195334.P7158487365164978369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A270413 (1 + n) - 1)

end

end A195334.P7158487365164978369

/-! ## A195334.P14315156540055854146

`A023194(n+1)+A023194(1+n)`
-/

namespace A195334.P14315156540055854146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023194 (n + 1) + A023194 (1 + n)

end

end A195334.P14315156540055854146

/-!
# A195338: a(n) = A091137(n) / A016116(n).

The programs for A195338, the canonical program `A195338.P8446042870619548961` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195338 has offset 0).

The definition of A195338 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A091137, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A195338.P8446042870619548961

`A091137(n)/A016116(n)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A195338

/-- `A091137(n)/A016116(n)` -/
def P8446042870619548961.Spec : Prop :=
  ∀ n, P8446042870619548961.a n = (A195338 n : ℚ)

end A195338

/-! ## A195338.P12228950774117044494

`∏[A141459(n)+n%2]`
-/

namespace A195338.P12228950774117044494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141459 n + ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A195338.P12228950774117044494

namespace A195338

/-- `∏[A141459(n)+n%2]` -/
def P12228950774117044494.Spec : Prop :=
  ∀ n, P12228950774117044494.a n = A195338 n

end A195338

/-! ## A195338.P17882842834187751391

`lcm(∏[∏{p}[1+n, #]], A165636(n))`
-/

namespace A195338.P17882842834187751391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A165636 n)

end

end A195338.P17882842834187751391

namespace A195338

/-- `lcm(∏[∏{p}[1+n, #]], A165636(n))` -/
def P17882842834187751391.Spec : Prop :=
  ∀ n, (P17882842834187751391.a n : ℤ) = A195338 n

end A195338

/-! ## A195338.P5743156827884938750

`∏[A027642(n)]/gcd(2, ∏{p}[n, #])`
-/

namespace A195338.P5743156827884938750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (Nat.gcd 2 (∏ p ∈ Nat.primeFactors (f2 n), p) : ℚ)

end

end A195338.P5743156827884938750

namespace A195338

/-- `∏[A027642(n)]/gcd(2, ∏{p}[n, #])` -/
def P5743156827884938750.Spec : Prop :=
  ∀ n, P5743156827884938750.a n = (A195338 n : ℚ)

end A195338

/-! ## A195338.P15069810897154437340

`a(n-2)*A051717(n)` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A195338.P15069810897154437340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 6] fun n a =>
  a (n - 2) * A051717 n

end

end A195338.P15069810897154437340

namespace A195338

/-- `a(n-2)*A051717(n)` -/
def P15069810897154437340.Spec : Prop :=
  ∀ n, P15069810897154437340.a n = A195338 n

end A195338

/-!
# A195339: Expansion of 1/(1-4*x+2*x^3+x^4).

The programs for A195339, the canonical program `A195339.P13834176241920242888` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195339 has offset 0).

The definition of A195339 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+2x^3+x^4))` (program `A195339.P13834176241920242888`, by `A195339.P13834176241920242888.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195339.P13834176241920242888

`ogf(1/(1-4x+2x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195339

/-- `ogf(1/(1-4x+2x^3+x^4))` -/
def P13834176241920242888.Spec : Prop :=
  ∀ n, P13834176241920242888.a n = A195339 n

theorem P13834176241920242888.correct : P13834176241920242888.Spec := by
  intro n
  simp only [A195339]

end A195339

/-! ## A195339.P2941948326611674109

`4*a(n-1)-2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=16, a(3)=62`
-/

namespace A195339.P2941948326611674109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 16, 62] fun n a =>
  4 * a (n - 1) - 2 * a (n - 3) - a (n - 4)

end

end A195339.P2941948326611674109

namespace A195339

/-- `4*a(n-1)-2*a(n-3)-a(n-4)` -/
def P2941948326611674109.Spec : Prop :=
  ∀ n, P2941948326611674109.a n = A195339 n

/-- Found by the tactic `generating_function`. -/
theorem P2941948326611674109.correct : P2941948326611674109.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195339, Nat.add_sub_cancel, A195339.P2941948326611674109.a, A195339.P13834176241920242888.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A195339

/-! ## A195339.P12594886889913555233

`ceil(a(n-1)/(2^(1/3)-1))` with `a(0)=1`
-/

namespace A195339.P12594886889913555233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈(a (n - 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℚ) / 3 : ℝ) - 1)⌉

end

end A195339.P12594886889913555233

namespace A195339

/-- `ceil(a(n-1)/(2^(1/3)-1))` -/
def P12594886889913555233.Spec : Prop :=
  ∀ n, P12594886889913555233.a n = A195339 n

end A195339

/-! ## A195339.P4103217413344983989

`floor(a(n-1)/(2^(1/3)-1))+1` with `a(0)=1`
-/

namespace A195339.P4103217413344983989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℚ) / 3 : ℝ) - 1)⌋ + 1

end

end A195339.P4103217413344983989

namespace A195339

/-- `floor(a(n-1)/(2^(1/3)-1))+1` -/
def P4103217413344983989.Spec : Prop :=
  ∀ n, P4103217413344983989.a n = A195339 n

end A195339

/-! ## A195339.P6201235093302689953

`∑[A108368(1+n)]`
-/

namespace A195339.P6201235093302689953
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108368 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195339.P6201235093302689953

namespace A195339

/-- `∑[A108368(1+n)]` -/
def P6201235093302689953.Spec : Prop :=
  ∀ n, P6201235093302689953.a n = A195339 n

end A195339

/-! ## A195339.P11538729420572897116

`∑[∑[record[A109529(n)]]]`
-/

namespace A195339.P11538729420572897116
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109529 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195339.P11538729420572897116

namespace A195339

/-- `∑[∑[record[A109529(n)]]]` -/
def P11538729420572897116.Spec : Prop :=
  ∀ n, P11538729420572897116.a n = A195339 n

end A195339

/-! ## A195339.P12607028818539272616

`∑[∑[A237988(3*n+1)]]`
-/

namespace A195339.P12607028818539272616
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237988 (3 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195339.P12607028818539272616

namespace A195339

/-- `∑[∑[A237988(3*n+1)]]` -/
def P12607028818539272616.Spec : Prop :=
  ∀ n, P12607028818539272616.a n = A195339 n

end A195339

/-! ## A195339.P6392864267722816131

`Δ[A195350(n+1)]-A301483(n+1)`
-/

namespace A195339.P6392864267722816131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195350 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A301483 (n + 1)

end

end A195339.P6392864267722816131

namespace A195339

/-- `Δ[A195350(n+1)]-A301483(n+1)` -/
def P6392864267722816131.Spec : Prop :=
  ∀ n, P6392864267722816131.a n = A195339 n

end A195339

/-! ## A195339.P12818925256668039261

`(A301483(n+2)-A195350(n+1))/2`
-/

namespace A195339.P12818925256668039261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A301483 (n + 2) - A195350 (n + 1) : ℚ) / 2

end

end A195339.P12818925256668039261

namespace A195339

/-- `(A301483(n+2)-A195350(n+1))/2` -/
def P12818925256668039261.Spec : Prop :=
  ∀ n, P12818925256668039261.a n = (A195339 n : ℚ)

end A195339

/-!
# A195350: Expansion of (1 - 3*x - x^2)/(1 - 4*x + 2*x^3 + x^4).

The programs for A195350, the canonical program `A195350.P14487404060478248188` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A195350 has offset 0).

The definition of A195350 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x-x^2)/(1-4x+2x^3+x^4))` (program `A195350.P14487404060478248188`, by `A195350.P14487404060478248188.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A195350.P14487404060478248188

`ogf((1-3x-x^2)/(1-4x+2x^3+x^4))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A195350

/-- `ogf((1-3x-x^2)/(1-4x+2x^3+x^4))` -/
def P14487404060478248188.Spec : Prop :=
  ∀ n, P14487404060478248188.a n = A195350 n

theorem P14487404060478248188.correct : P14487404060478248188.Spec := by
  intro n
  simp only [A195350]

end A195350

/-! ## A195350.P15222193403480726268

`4*a(n-1)-2*a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=10`
-/

namespace A195350.P15222193403480726268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 10] fun n a =>
  4 * a (n - 1) - 2 * a (n - 3) - a (n - 4)

end

end A195350.P15222193403480726268

namespace A195350

/-- `4*a(n-1)-2*a(n-3)-a(n-4)` -/
def P15222193403480726268.Spec : Prop :=
  ∀ n, P15222193403480726268.a n = A195350 n

/-- Found by the tactic `generating_function`. -/
theorem P15222193403480726268.correct : P15222193403480726268.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195350, Nat.add_sub_cancel, A195350.P15222193403480726268.a, A195350.P14487404060478248188.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A195350

/-! ## A195350.P14424397538306313335

`∑[ogf((-1+3x+x^2)/(-1+3x+3x^2+x^3))]`
-/

namespace A195350.P14424397538306313335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -1] [1, -3, -3, -1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195350.P14424397538306313335

namespace A195350

/-- `∑[ogf((-1+3x+x^2)/(-1+3x+3x^2+x^3))]` -/
def P14424397538306313335.Spec : Prop :=
  ∀ n, P14424397538306313335.a n = A195350 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14424397538306313335.correct : P14424397538306313335.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A195350, Nat.add_sub_cancel, A195350.P14424397538306313335.f1, A195350.P14424397538306313335.a, A195350.P14487404060478248188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1] [1, -4, 0, 2, 1] [1] [1, -4, 0, 2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -3, -1] [1, -3, -3, -1] [1] [1, -3, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A195350

/-! ## A195350.P7853803502533344125

`A108368(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A195350.P7853803502533344125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A108368 n + (1 - a (n - 1))

end

end A195350.P7853803502533344125

namespace A195350

/-- `A108368(n)+1-a(n-1)` -/
def P7853803502533344125.Spec : Prop :=
  ∀ n, P7853803502533344125.a n = A195350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7853803502533344125.correct : P7853803502533344125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195350] [A195350.P7853803502533344125.a, A195350.P14487404060478248188.a] [A108368, A108368.P8854178705552761750.a]

end A195350

/-! ## A195350.P5755999396728164843

`ceil(A377314(n)/2)`
-/

namespace A195350.P5755999396728164843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A377314 n : ℚ) / 2⌉

end

end A195350.P5755999396728164843

namespace A195350

/-- `ceil(A377314(n)/2)` -/
def P5755999396728164843.Spec : Prop :=
  ∀ n, P5755999396728164843.a n = A195350 n

end A195350

/-! ## A195350.P3177886117105550846

`∑[A237988(3*n+1)-A237988(3*n)]`
-/

namespace A195350.P3177886117105550846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237988 (3 * n + 1) - A237988 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A195350.P3177886117105550846

namespace A195350

/-- `∑[A237988(3*n+1)-A237988(3*n)]` -/
def P3177886117105550846.Spec : Prop :=
  ∀ n, P3177886117105550846.a n = A195350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3177886117105550846.correct : P3177886117105550846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A195350] [A195350.P3177886117105550846.f1, A195350.P3177886117105550846.a, A195350.P14487404060478248188.a] [A237988, A237988.P14902175178545943520.a]

end A195350

/-!
# A195351: Numbers k such that there are no primes in the range [2^k-k, 2^k+k].

The programs for A195351, there is no canonical definition to state claims against.
-/

/-! ## A195351.P17960664584876413203

`lt[n², A059959(n)²]`
-/

namespace A195351.P17960664584876413203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059959 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A195351.P17960664584876413203

/-! ## A195351.P11545240245472624974

`eq[0, A192454(n)]`
-/

namespace A195351.P11545240245472624974
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192454 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A195351.P11545240245472624974

/-! ## A195351.P5668710993430414937

`lt[A192454(n), A054977(n)]`
-/

namespace A195351.P5668710993430414937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192454 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A195351.P5668710993430414937

/-! ## A195351.P16193716658132374802

`lt[A192454(n), A000038(n)!]`
-/

namespace A195351.P16193716658132374802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192454 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A000038 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A195351.P16193716658132374802

/-! ## A195351.P10025526914911008341

`lt[A192454(n), acot(A001844(n))]`
-/

namespace A195351.P10025526914911008341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192454 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (A001844 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A195351.P10025526914911008341

/-!
# A195352: Smallest prime p such that 2*n+1 = 2*p + q for some odd prime q.

The programs for A195352, there is no canonical definition to state claims against.
-/

/-! ## A195352.P16240123566940112035

`A004526(A020744(n)-A302564(n+3))`
-/

namespace A195352.P16240123566940112035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A020744 n - A302564 (n + 3)).toNat

end

end A195352.P16240123566940112035

/-! ## A195352.P2051611863360440391

`A004525(A020744(n)-(A302564(n+3)+1))`
-/

namespace A195352.P2051611863360440391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A020744 n - (A302564 (n + 3) + 1)).toNat

end

end A195352.P2051611863360440391

/-! ## A195352.P4466788910766874102

`A006530(A020744(n)-(A302564(n+3)+1))`
-/

namespace A195352.P4466788910766874102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A020744 n - (A302564 (n + 3) + 1)).toNat

end

end A195352.P4466788910766874102

/-! ## A195352.P13372313266704612965

`A142150(A020744(n)-(A302564(n+3)+1))`
-/

namespace A195352.P13372313266704612965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A020744 n - (A302564 (n + 3) + 1)).toNat

end

end A195352.P13372313266704612965

/-! ## A195352.P9247143432623578484

`A052938(A020744(n)-A302564(n+3)-3)`
-/

namespace A195352.P9247143432623578484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (A020744 n - A302564 (n + 3) - 3).toNat

end

end A195352.P9247143432623578484

/-!
# A195353: Odd numbers n>5 in the representation n=2*p+q, p, q prime, q maximal, at which a larger p than for any smaller n is needed. A195354 gives values of p.

The programs for A195353, there is no canonical definition to state claims against.
-/

/-! ## A195353.P14025596379418408031

`A356736(∑[A007716(n)]+1)+1`
-/

namespace A195353.P14025596379418408031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356736 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat + 1

end

end A195353.P14025596379418408031

/-!
# A195354: Records of primes p in the representation of odd n>5 by n=2*p+q, p, q prime, q maximal. A195353 gives the values of n at which an increase of p is required.

The programs for A195354, there is no canonical definition to state claims against.
-/

/-! ## A195354.P4252596243035012445

`record[A195352(n+3)]`
-/

namespace A195354.P4252596243035012445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195352 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195354.P4252596243035012445

/-! ## A195354.P14161273403296474248

`A195352(floor(A195353(n+1)/2))`
-/

namespace A195354.P14161273403296474248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195352 ⌊(A195353 (n + 1) : ℚ) / 2⌋.toNat

end

end A195354.P14161273403296474248

/-! ## A195354.P14770135176192080845

`p?[lt[A198337(n+1), A198337(n+3)]]`
-/

namespace A195354.P14770135176192080845
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198337 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198337 (n + 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A195354.P14770135176192080845

/-! ## A195354.P6618223393956237734

`record[A051698(A349061(2*n+1)%A312161(n))]`
-/

namespace A195354.P6618223393956237734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051698 (Int.tmod (A349061 (2 * n + 1)) (A312161 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195354.P6618223393956237734

/-!
# A195364: Number of partitions of n plus number of divisors of n.

The programs for A195364, there is no canonical definition to state claims against.
-/

/-! ## A195364.P6695839549997303208

`A000041(n+1)+A000005(n+1)`
-/

namespace A195364.P6695839549997303208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + A000005 (n + 1)

end

end A195364.P6695839549997303208

/-! ## A195364.P1682355540581503031

`∑{d}[1+n, A000837(#)+1]`
-/

namespace A195364.P1682355540581503031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000837 d + 1)

end

end A195364.P1682355540581503031

/-! ## A195364.P4030608191379728079

`A000041(n+1)+∏{e}[n+1, #+1]`
-/

namespace A195364.P4030608191379728079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + ((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℤ)

end

end A195364.P4030608191379728079

/-! ## A195364.P7273410175698819601

`A000041(1+n)+∑{d}[n+1, gcd(n, #)]`
-/

namespace A195364.P7273410175698819601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (1 + n) + ((∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d : ℕ) : ℤ)

end

end A195364.P7273410175698819601

/-! ## A195364.P4052316364426675540

`A000041(n+1)+Δ[A054519(n)]`
-/

namespace A195364.P4052316364426675540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (f1 (n + 1) - f1 n)

end

end A195364.P4052316364426675540

/-! ## A195364.P7147183184204966883

`A086738(n+1)+A007503(n+1)`
-/

namespace A195364.P7147183184204966883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086738 (n + 1) + A007503 (n + 1)

end

end A195364.P7147183184204966883

/-! ## A195364.P2870332364274911171

`A086739(n+1)+A061468(n+1)`
-/

namespace A195364.P2870332364274911171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086739 (n + 1) + A061468 (n + 1)

end

end A195364.P2870332364274911171

/-! ## A195364.P5575834505623265994

`A144300(n+1)+A062011(n+1)`
-/

namespace A195364.P5575834505623265994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144300 (n + 1) + A062011 (n + 1)

end

end A195364.P5575834505623265994

/-! ## A195364.P15315485102292574304

`A183151(n+1)+A082514(n+1)`
-/

namespace A195364.P15315485102292574304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183151 (n + 1) + A082514 (n + 1)

end

end A195364.P15315485102292574304

/-! ## A195364.P2888188365905991441

`A282467(n+1)+A099777(n+1)`
-/

namespace A195364.P2888188365905991441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282467 (n + 1) + A099777 (n + 1)

end

end A195364.P2888188365905991441

/-! ## A195364.P4500882449810758229

`A144300(n+1)+2*A000005(n+1)`
-/

namespace A195364.P4500882449810758229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144300 (n + 1) + 2 * A000005 (n + 1)

end

end A195364.P4500882449810758229

/-! ## A195364.P1900126134468748496

`A000041(n+1)+A006218(n+1)-A006218(n)`
-/

namespace A195364.P1900126134468748496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A006218 (n + 1) - A006218 n)

end

end A195364.P1900126134468748496

/-! ## A195364.P14421356786416632362

`A000005(n+1)+A018783(n+1)+A000837(n+1)`
-/

namespace A195364.P14421356786416632362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A018783 (n + 1) + A000837 (n + 1))

end

end A195364.P14421356786416632362

/-! ## A195364.P11580790165321938636

`A086739(n+1)+A000010(n+1)+A000005(n+1)`
-/

namespace A195364.P11580790165321938636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086739 (n + 1) + A000010 (n + 1) + A000005 (n + 1)

end

end A195364.P11580790165321938636

/-! ## A195364.P6804062242068790403

`A000005(n+1)+A183151(n+1)+A000720(n+1)`
-/

namespace A195364.P6804062242068790403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A183151 (n + 1) + A000720 (n + 1))

end

end A195364.P6804062242068790403

/-! ## A195364.P6086886333757444614

`A000041(n+1)+A000041(n+1)-A144300(n+1)`
-/

namespace A195364.P6086886333757444614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A000041 (n + 1) - A144300 (n + 1))

end

end A195364.P6086886333757444614

/-! ## A195364.P5660001817403802884

`A000041(n+1)+A265250(n+1)-A002133(n+1)`
-/

namespace A195364.P5660001817403802884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A265250 (n + 1) - A002133 (n + 1))

end

end A195364.P5660001817403802884

/-! ## A195364.P9871807493296582974

`A000041(n+1)+A167932(n+1)-A111133(n+1)`
-/

namespace A195364.P9871807493296582974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A167932 (n + 1) - A111133 (n + 1))

end

end A195364.P9871807493296582974

/-! ## A195364.P13694327140490186481

`A000005(n+1)+A168015(n+1)-A168014(n+1)`
-/

namespace A195364.P13694327140490186481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) + (A168015 (n + 1) - A168014 (n + 1))

end

end A195364.P13694327140490186481

/-! ## A195364.P17767985875311095605

`A000005(n+1)+A141667(n+1)/A000005(n+1)`
-/

namespace A195364.P17767985875311095605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (n + 1) : ℚ) + (A141667 (n + 1) : ℚ) / (A000005 (n + 1) : ℚ)

end

end A195364.P17767985875311095605

/-!
# A195371: Decimal expansion of shortest length, (C), of segment from side CA through incenter to side CB in right triangle ABC with sidelengths (a,b,c)=(1,sqrt(2),sqrt(3)).

The programs for A195371, there is no canonical definition to state claims against.
-/

/-! ## A195371.P1231575442243406815

`9-A120683(n+1)`
-/

namespace A195371.P1231575442243406815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A120683 (n + 1 + 1)

end

end A195371.P1231575442243406815

/-!
# A195376: Parity of EKG sequence A064413.

The programs for A195376, there is no canonical definition to state claims against.
-/

/-! ## A195376.P2831557902504201896

`A064413(n+1)%2`
-/

namespace A195376.P2831557902504201896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064413 (n + 1)) 2

end

end A195376.P2831557902504201896

/-! ## A195376.P15330336997469580473

`A000035(A064413(n+1))`
-/

namespace A195376.P15330336997469580473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A064413 (n + 1)).toNat

end

end A195376.P15330336997469580473

/-! ## A195376.P14853933502174341185

`Δ[A065057(n)]%2`
-/

namespace A195376.P14853933502174341185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065057 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2

end

end A195376.P14853933502174341185

/-! ## A195376.P17364553162877605985

`A104125(1+n)%2`
-/

namespace A195376.P17364553162877605985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A104125 (1 + n)) 2

end

end A195376.P17364553162877605985

/-! ## A195376.P4544574863488581462

`A348470(1+n)%2`
-/

namespace A195376.P4544574863488581462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A348470 (1 + n)) 2

end

end A195376.P4544574863488581462

/-! ## A195376.P11439602778891187292

`floor(acot(A064301(n+1)))`
-/

namespace A195376.P11439602778891187292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (A064301 (n + 1) : ℝ)⌋

end

end A195376.P11439602778891187292

/-! ## A195376.P13026699385446320726

`Δ[fp[A064957(n+1)]]`
-/

namespace A195376.P13026699385446320726
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064957 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A195376.P13026699385446320726

/-! ## A195376.P17711508913834331645

`char[fp[A064952(n+1)]]`
-/

namespace A195376.P17711508913834331645
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064952 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A195376.P17711508913834331645

/-! ## A195376.P3245655962185356014

`1-char[A064472(n+1)]`
-/

namespace A195376.P3245655962185356014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064472 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A195376.P3245655962185356014

/-! ## A195376.P11804825641579715235

`char[A064421(2*n+1)]`
-/

namespace A195376.P11804825641579715235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064421 (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A195376.P11804825641579715235

/-! ## A195376.P17222968958934504906

`1-char[A064953(n+1)-1]`
-/

namespace A195376.P17222968958934504906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064953 (n + 1) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A195376.P17222968958934504906

/-! ## A195376.P16168904925055251867

`A064413(Δ[n²]-n)²%2`
-/

namespace A195376.P16168904925055251867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064413 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n : ℤ)).toNat ^ 2) 2

end

end A195376.P16168904925055251867

/-! ## A195376.P13304855016372728099

`and(1, A064426(n)+a(n-1))` with `a(0)=1`
-/

namespace A195376.P13304855016372728099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land 1 (A064426 n + a (n - 1))

end

end A195376.P13304855016372728099

/-! ## A195376.P8695442857424372946

`A000007(A064301(n+1))`
-/

namespace A195376.P8695442857424372946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A064301 (n + 1)).toNat

end

end A195376.P8695442857424372946

/-! ## A195376.P3707176766783204621

`A034178(A348470(n+1))`
-/

namespace A195376.P3707176766783204621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034178 (A348470 (n + 1)).toNat

end

end A195376.P3707176766783204621

/-! ## A195376.P3676082426190420871

`A130713(A064301(n+1)+2)`
-/

namespace A195376.P3676082426190420871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130713 (A064301 (n + 1) + 2).toNat

end

end A195376.P3676082426190420871

/-! ## A195376.P7748430780337204703

`A263013(A064301(n+1)+2)`
-/

namespace A195376.P7748430780337204703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263013 (A064301 (n + 1) + 2).toNat

end

end A195376.P7748430780337204703

/-! ## A195376.P17237983793926259818

`A099894(2*A064301(n+1))`
-/

namespace A195376.P17237983793926259818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099894 (2 * A064301 (n + 1)).toNat

end

end A195376.P17237983793926259818

/-! ## A195376.P15135090917165190879

`A130706(2*A064301(n+1))`
-/

namespace A195376.P15135090917165190879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130706 (2 * A064301 (n + 1)).toNat

end

end A195376.P15135090917165190879

/-! ## A195376.P16662214015998052282

`A169585(2*A064301(n+1))`
-/

namespace A195376.P16662214015998052282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169585 (2 * A064301 (n + 1)).toNat

end

end A195376.P16662214015998052282

/-!
# A195377: 2.5-gap primes: Prime p is a term if there is no prime between 2.5*p and 2.5*q, where q is the next prime after p.

The programs for A195377, there is no canonical definition to state claims against.
-/

/-! ## A195377.P3942126966013796349

`A156112(lt[A156145(2*(n+2)), A156139(2*n+3)])`
-/

namespace A195377.P3942126966013796349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156145 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156139 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156112 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A195377.P3942126966013796349

/-!
# A195379: 3.5-gap primes: Primes prime(k) such that there is no prime between 7*prime(k)/2 and 7*prime(k+1)/2.

The programs for A195379, there is no canonical definition to state claims against.
-/

/-! ## A195379.P6077638674221678311

`A270225(3*n+4)%A270231(A093143(n))`
-/

namespace A195379.P6077638674221678311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A270225 (3 * n + 4)) (A270231 (A093143 n).toNat)

end

end A195379.P6077638674221678311

/-!
# A195390: a(n) = (6*n)!.

The programs for A195390, there is no canonical definition to state claims against.
-/

/-! ## A195390.P15456896303945039020

`(6*n)!`
-/

namespace A195390.P15456896303945039020
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (6 * n)

end

end A195390.P15456896303945039020

/-! ## A195390.P5619437171375520765

`record[val((n+1)^6, 2)!]`
-/

namespace A195390.P5619437171375520765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation ((n + 1) ^ 6) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195390.P5619437171375520765

/-! ## A195390.P2819350978087817568

`A100732(2*n)`
-/

namespace A195390.P2819350978087817568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100732 (2 * n)

end

end A195390.P2819350978087817568

/-! ## A195390.P2147769657437455341

`A010050(3*n)`
-/

namespace A195390.P2147769657437455341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010050 (3 * n)

end

end A195390.P2147769657437455341

/-! ## A195390.P2203494340504308958

`A000142(6*n)`
-/

namespace A195390.P2203494340504308958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (6 * n)

end

end A195390.P2203494340504308958

/-!
# A195391: a(n) = (7*n)!.

The programs for A195391, there is no canonical definition to state claims against.
-/

/-! ## A195391.P8709685181256930977

`(7*n)!`
-/

namespace A195391.P8709685181256930977
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (7 * n)

end

end A195391.P8709685181256930977

/-! ## A195391.P2937068786071337356

`record[val((n+1)^7, 2)!]`
-/

namespace A195391.P2937068786071337356
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation ((n + 1) ^ 7) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195391.P2937068786071337356

/-! ## A195391.P18019989491254266404

`A000142(7*n)`
-/

namespace A195391.P18019989491254266404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (7 * n)

end

end A195391.P18019989491254266404

/-! ## A195391.P17220704907320685531

`A052565(7*n)`
-/

namespace A195391.P17220704907320685531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052565 (7 * n)

end

end A195391.P17220704907320685531

/-! ## A195391.P14026133237264867914

`A052596(7*n)`
-/

namespace A195391.P14026133237264867914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052596 (7 * n)

end

end A195391.P14026133237264867914

/-!
# A195392: a(n) = (8*n)!.

The programs for A195392, there is no canonical definition to state claims against.
-/

/-! ## A195392.P16332652238711725973

`(8*n)!`
-/

namespace A195392.P16332652238711725973
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (8 * n)

end

end A195392.P16332652238711725973

/-! ## A195392.P13045113319483266459

`record[(lcm(4, n+1)-4)!]`
-/

namespace A195392.P13045113319483266459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((Nat.lcm 4 (n + 1) : ℤ) - 4).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195392.P13045113319483266459

/-! ## A195392.P4237160332545373270

`record[val((n+1)^8, 2)!]`
-/

namespace A195392.P4237160332545373270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation ((n + 1) ^ 8) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195392.P4237160332545373270

/-! ## A195392.P13157970706437279846

`record[and(n, -(n+1)^3)!]`
-/

namespace A195392.P13157970706437279846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.land (n : ℤ) (-((n + 1) ^ 3 : ℤ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195392.P13157970706437279846

/-! ## A195392.P12638868472404757815

`A100733(2*n)`
-/

namespace A195392.P12638868472404757815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100733 (2 * n)

end

end A195392.P12638868472404757815

/-!
# A195393: a(n) = (9*n)!.

The programs for A195393, there is no canonical definition to state claims against.
-/

/-! ## A195393.P4618234072192610498

`(9*n)!`
-/

namespace A195393.P4618234072192610498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (9 * n)

end

end A195393.P4618234072192610498

/-! ## A195393.P11832423415100439148

`record[n!/n^dr(n)]`
-/

namespace A195393.P11832423415100439148
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) / (n ^ SequenceMachineLib.digitalRoot (n : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195393.P11832423415100439148

/-! ## A195393.P11297470678571397310

`record[val((n+1)^9, 2)!]`
-/

namespace A195393.P11297470678571397310
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.valuation ((n + 1) ^ 9) 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195393.P11297470678571397310

/-! ## A195393.P13210959121697555494

`record[n!^(2-dr(n+1))]`
-/

namespace A195393.P13210959121697555494
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) ^ (2 - (SequenceMachineLib.digitalRoot (n + 1 : ℤ) : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195393.P13210959121697555494

/-!
# A195394: a(n) = (10*n)!

The programs for A195394, there is no canonical definition to state claims against.
-/

/-! ## A195394.P10923593600247700618

`(10*n)!`
-/

namespace A195394.P10923593600247700618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (10 * n)

end

end A195394.P10923593600247700618

/-! ## A195394.P7134951793089979995

`record[(n-∏{digits}[n, #])!]`
-/

namespace A195394.P7134951793089979995
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((n : ℤ) - ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).prod : ℕ) : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195394.P7134951793089979995

/-! ## A195394.P9917700837950656354

`record[Δ[∑[n]+or(1, n)²]!]`
-/

namespace A195394.P9917700837950656354
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + Nat.lor 1 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A195394.P9917700837950656354

