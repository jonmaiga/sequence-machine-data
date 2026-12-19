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
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
import Seq.B007.C000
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
# A002200: Primes of the form 2^q*3^r*5^s + 1.

The programs for A002200, there is no canonical definition to state claims against.
-/

/-! ## A002200.P7314557283029502420

`∪[A005109(n+1), A061599(n+1)]`
-/

namespace A002200.P7314557283029502420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061599 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A002200.P7314557283029502420

/-! ## A002200.P3388998925521360405

`∩[A051037(n+1)+1, A219669(n+1)]`
-/

namespace A002200.P3388998925521360405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219669 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A002200.P3388998925521360405

/-! ## A002200.P1836622514320797251

`∩[A051037(n+1)+1, A219697(n+1)]`
-/

namespace A002200.P1836622514320797251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219697 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A002200.P1836622514320797251

/-! ## A002200.P10048041807307939301

`∩[A219697(n+1), A219794(n)+a(n-1)]` with `a(0)=2`
-/

namespace A002200.P10048041807307939301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219697 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A219794 n + f2 (n - 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A002200.P10048041807307939301

/-! ## A002200.P5094252421888670595

`p?[A051037(n+1)+1]`
-/

namespace A002200.P5094252421888670595
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051037 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002200.P5094252421888670595

/-! ## A002200.P12903193689672543868

`p?[A219794(n)+a(n-1)]` with `a(0)=2`
-/

namespace A002200.P12903193689672543868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A219794 n + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002200.P12903193689672543868

/-! ## A002200.P2512317629698515819

`record[A006530(A051037(n+1)+1)]`
-/

namespace A002200.P2512317629698515819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A051037 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002200.P2512317629698515819

/-!
# A002201: Superior highly composite numbers: integers n > 1 for which there is an e > 0 such that d(n)/n^e >= d(k)/k^e for all k > 1, where the function d(n) counts the divisors of n (A000005).

The programs for A002201, there is no canonical definition to state claims against.
-/

/-! ## A002201.P10313566133784323957

`∏[A000705(1+n)]`
-/

namespace A002201.P10313566133784323957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000705 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A002201.P10313566133784323957

/-! ## A002201.P3596102729723767566

`A000705(n+1)*a(n-1)` with `a(0)=2`
-/

namespace A002201.P3596102729723767566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A000705 (n + 1) * a (n - 1)

end

end A002201.P3596102729723767566

/-! ## A002201.P3849521458206988703

`a(n-1)*A000705(A005408(n)-n)` with `a(0)=2`
-/

namespace A002201.P3849521458206988703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) * A000705 (A005408 n - (n : ℤ)).toNat

end

end A002201.P3849521458206988703

/-! ## A002201.P2634056944949954860

`A061799(A098895(n+1))`
-/

namespace A002201.P2634056944949954860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061799 (A098895 (n + 1)).toNat

end

end A002201.P2634056944949954860

/-!
# A002202: Values taken by totient function phi(m) (A000010).

The programs for A002202, there is no canonical definition to state claims against.
-/

/-! ## A002202.P5459655991362092145

`A083533(n)+a(n-1)` with `a(0)=1`
-/

namespace A002202.P5459655991362092145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A083533 n + a (n - 1)

end

end A002202.P5459655991362092145

/-! ## A002202.P6571434427466778580

`∑[A083533(round(sqrt(n²+1)))]`
-/

namespace A002202.P6571434427466778580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083533 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002202.P6571434427466778580

/-! ## A002202.P12943506138193209411

`A000010(A002181(n+1))`
-/

namespace A002202.P12943506138193209411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A002181 (n + 1)).toNat

end

end A002202.P12943506138193209411

/-! ## A002202.P14290521620920207457

`∪[A058825(n+1), A058827(n+1)]`
-/

namespace A002202.P14290521620920207457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058825 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058827 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A002202.P14290521620920207457

/-! ## A002202.P8037104896790496914

`∪[A049225(n+1), A303745(n+1)]`
-/

namespace A002202.P8037104896790496914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303745 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A002202.P8037104896790496914

/-! ## A002202.P15825274030200667342

`∑[A083533(n+1)]+1-A083533(n+1)`
-/

namespace A002202.P15825274030200667342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083533 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A083533 (n + 1))

end

end A002202.P15825274030200667342

/-! ## A002202.P1353316052949881337

`lt[1, A322310(n+1)]+1`
-/

namespace A002202.P1353316052949881337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322310 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P1353316052949881337

/-! ## A002202.P10183866571510442648

`lt[n, A319048(n+1)]+1`
-/

namespace A002202.P10183866571510442648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319048 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P10183866571510442648

/-! ## A002202.P10497117298209767748

`record[A000010(A319048(n+1))]`
-/

namespace A002202.P10497117298209767748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A319048 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002202.P10497117298209767748

/-! ## A002202.P5552408397462878503

`lt[1, A001316(A323169(n+1))]+1`
-/

namespace A002202.P5552408397462878503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001316 (A323169 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P5552408397462878503

/-! ## A002202.P11097307187381476434

`fp[A264810(n+1)]+1`
-/

namespace A002202.P11097307187381476434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264810 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A002202.P11097307187381476434

/-! ## A002202.P9712589092177349966

`lt[0, A014197(1+n)]+1`
-/

namespace A002202.P9712589092177349966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014197 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P9712589092177349966

/-! ## A002202.P8631070818999693124

`lt[0, A049283(n+1)]+1`
-/

namespace A002202.P8631070818999693124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049283 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P8631070818999693124

/-! ## A002202.P13799989717608064059

`lt[0, A057635(n+1)]+1`
-/

namespace A002202.P13799989717608064059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057635 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P13799989717608064059

/-! ## A002202.P13446645108182027721

`lt[0, A215240(n+1)]+1`
-/

namespace A002202.P13446645108182027721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215240 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P13446645108182027721

/-! ## A002202.P2150206479355521809

`eq[1, A264739(n+1)]+1`
-/

namespace A002202.P2150206479355521809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264739 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A002202.P2150206479355521809

/-! ## A002202.P6034859646599768219

`lt[1, A316665(n+1)]+1`
-/

namespace A002202.P6034859646599768219
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316665 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A002202.P6034859646599768219

/-! ## A002202.P4974348488027717144

`filter[A004277(n), A264739(#)]`
-/

namespace A002202.P4974348488027717144
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A264739 (f1 j).toNat = 1) n)

end

end A002202.P4974348488027717144

/-! ## A002202.P11468875037231202264

`filter[A004279(n), A264739(#)]`
-/

namespace A002202.P11468875037231202264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004279 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A264739 (f1 j).toNat = 1) n)

end

end A002202.P11468875037231202264

/-! ## A002202.P10236508210587607019

`filter[A089088(n), A264739(#)]`
-/

namespace A002202.P10236508210587607019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A264739 (f1 j).toNat = 1) n)

end

end A002202.P10236508210587607019

/-!
# A002203: Companion Pell numbers: a(n) = 2*a(n-1) + a(n-2), a(0) = a(1) = 2.

The programs for A002203, the canonical program `A002203.P17775519618444720850` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002203 has offset 0).

The definition of A002203 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(n-2)` (program `A002203.P17775519618444720850`, by `A002203.P17775519618444720850.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002203.P14822894339845971598

`ogf((2-2x)/(1-2x-x^2))`
-/

namespace A002203.P14822894339845971598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2] [1, -2, -1] n

end

end A002203.P14822894339845971598

namespace A002203

/-- `ogf((2-2x)/(1-2x-x^2))` -/
def P14822894339845971598.Spec : Prop :=
  ∀ n, P14822894339845971598.a n = A002203 n

/-- Found by the tactic `generating_function`. -/
theorem P14822894339845971598.correct : P14822894339845971598.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002203, Nat.add_sub_cancel, A002203.P14822894339845971598.a, A002203.P17775519618444720850.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002203

/-! ## A002203.P17775519618444720850

`2*a(n-1)+a(n-2)` with `a(0)=2, a(1)=2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002203

/-- `2*a(n-1)+a(n-2)` -/
def P17775519618444720850.Spec : Prop :=
  ∀ n, (P17775519618444720850.a n : ℤ) = A002203 n

theorem P17775519618444720850.correct : P17775519618444720850.Spec := by
  intro n
  simp only [A002203]

end A002203

/-! ## A002203.P12326329672296621139

`A100227(n)+1`
-/

namespace A002203.P12326329672296621139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100227 n + 1

end

end A002203.P12326329672296621139

namespace A002203

/-- `A100227(n)+1` -/
def P12326329672296621139.Spec : Prop :=
  ∀ n, P12326329672296621139.a n = A002203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12326329672296621139.correct : P12326329672296621139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002203] [A002203.P12326329672296621139.a, A002203.P17775519618444720850.a] [A100227, A100227.P4741395309030612941.a]

end A002203

/-! ## A002203.P16491351199672739006

`2*A001333(n)`
-/

namespace A002203.P16491351199672739006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001333 n

end

end A002203.P16491351199672739006

namespace A002203

/-- `2*A001333(n)` -/
def P16491351199672739006.Spec : Prop :=
  ∀ n, P16491351199672739006.a n = A002203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16491351199672739006.correct : P16491351199672739006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002203] [A002203.P16491351199672739006.a, A002203.P17775519618444720850.a] [A001333, A001333.P7655660048620087713.a]

end A002203

/-! ## A002203.P13041486664128531805

`2*(A000129(n+1)-A000129(n))`
-/

namespace A002203.P13041486664128531805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000129 (n + 1) - A000129 n)

end

end A002203.P13041486664128531805

namespace A002203

/-- `2*(A000129(n+1)-A000129(n))` -/
def P13041486664128531805.Spec : Prop :=
  ∀ n, P13041486664128531805.a n = A002203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13041486664128531805.correct : P13041486664128531805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002203] [A002203.P13041486664128531805.a, A002203.P17775519618444720850.a] [A000129, A000129.P3563729298025900801.a]

end A002203

/-! ## A002203.P2272590823825055585

`a(n-2)+lcm(4, a(n-1))` with `a(0)=2, a(1)=2`
-/

namespace A002203.P2272590823825055585
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 2) + Nat.lcm 4 (a (n - 1))

end

end A002203.P2272590823825055585

namespace A002203

/-- `a(n-2)+lcm(4, a(n-1))` -/
def P2272590823825055585.Spec : Prop :=
  ∀ n, (P2272590823825055585.a n : ℤ) = A002203 n

end A002203

/-! ## A002203.P6924808495061047748

`(1+sqrt(2))^n+(1-sqrt(2))^n`
-/

namespace A002203.P6924808495061047748
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (1 + Real.sqrt (2 : ℝ)) ^ n + (1 - Real.sqrt (2 : ℝ)) ^ n

end

end A002203.P6924808495061047748

namespace A002203

/-- `(1+sqrt(2))^n+(1-sqrt(2))^n` -/
def P6924808495061047748.Spec : Prop :=
  ∀ n, P6924808495061047748.a n = (A002203 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6924808495061047748.correct : P6924808495061047748.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002203, Nat.add_sub_cancel, A002203.P6924808495061047748.a, A002203.P17775519618444720850.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002203, Nat.add_sub_cancel, A002203.P6924808495061047748.a, A002203.P17775519618444720850.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A002203

/-! ## A002203.P16521094998491007941

`a(n-1)+a(n-2)+a(n-1)` with `a(0)=2, a(1)=2`
-/

namespace A002203.P16521094998491007941
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2] fun n a =>
  a (n - 1) + (a (n - 2) + a (n - 1))

end

end A002203.P16521094998491007941

namespace A002203

/-- `a(n-1)+a(n-2)+a(n-1)` -/
def P16521094998491007941.Spec : Prop :=
  ∀ n, (P16521094998491007941.a n : ℤ) = A002203 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16521094998491007941.correct : P16521094998491007941.Spec := by
  intro n
  simp only [A002203, Nat.add_sub_cancel, A002203.P16521094998491007941.a, A002203.P17775519618444720850.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A002203

/-! ## A002203.P16240311595433566548

`2*∑{#}[floor(n/2), C(n, 2*#)*2^#]`
-/

namespace A002203.P16240311595433566548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n (2 * k) * 2 ^ k)

end

end A002203.P16240311595433566548

namespace A002203

/-- `2*∑{#}[floor(n/2), C(n, 2*#)*2^#]` -/
def P16240311595433566548.Spec : Prop :=
  ∀ n, (P16240311595433566548.a n : ℤ) = A002203 n

end A002203

/-! ## A002203.P2227612469287058564

`3*a(n-1)-(a(n-1)-a(n-2))` with `a(0)=2, a(1)=2`
-/

namespace A002203.P2227612469287058564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  3 * a (n - 1) - (a (n - 1) - a (n - 2))

end

end A002203.P2227612469287058564

namespace A002203

/-- `3*a(n-1)-(a(n-1)-a(n-2))` -/
def P2227612469287058564.Spec : Prop :=
  ∀ n, P2227612469287058564.a n = A002203 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2227612469287058564.correct : P2227612469287058564.Spec := by
  sequence_tactic Tactics.keepers_merged [A002203] [A002203.P2227612469287058564.a, A002203.P17775519618444720850.a] []

end A002203

/-! ## A002203.P6339741241191169724

`∑{#}[n, C(n, #)*2^((n-#)/2)*(1+(-1)^(n-#))]`
-/

namespace A002203.P6339741241191169724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℝ) * (2 : ℝ) ^ (((n : ℤ) - (k : ℤ) : ℚ) / 2 : ℝ) * (1 + (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) : ℝ)

end

end A002203.P6339741241191169724

namespace A002203

/-- `∑{#}[n, C(n, #)*2^((n-#)/2)*(1+(-1)^(n-#))]` -/
def P6339741241191169724.Spec : Prop :=
  ∀ n, P6339741241191169724.a n = (A002203 n : ℝ)

end A002203

/-! ## A002203.P8098416836800986780

`lcm(2, A099425(n))`
-/

namespace A002203.P8098416836800986780
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 (A099425 n)

end

end A002203.P8098416836800986780

namespace A002203

/-- `lcm(2, A099425(n))` -/
def P8098416836800986780.Spec : Prop :=
  ∀ n, (P8098416836800986780.a n : ℤ) = A002203 n

end A002203

/-! ## A002203.P9201987613895027169

`abs(2*A123335(n))`
-/

namespace A002203.P9201987613895027169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 * A123335 n|

end

end A002203.P9201987613895027169

namespace A002203

/-- `abs(2*A123335(n))` -/
def P9201987613895027169.Spec : Prop :=
  ∀ n, P9201987613895027169.a n = A002203 n

end A002203

/-! ## A002203.P17541630817735565868

`2*Δ[A000129(n)]`
-/

namespace A002203.P17541630817735565868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n)

end

end A002203.P17541630817735565868

namespace A002203

/-- `2*Δ[A000129(n)]` -/
def P17541630817735565868.Spec : Prop :=
  ∀ n, P17541630817735565868.a n = A002203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17541630817735565868.correct : P17541630817735565868.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002203] [A002203.P17541630817735565868.f1, A002203.P17541630817735565868.a, A002203.P17775519618444720850.a] [A000129, A000129.P3563729298025900801.a]

end A002203

/-!
# A002204: An ill-conditioned determinant.

The programs for A002204, the canonical program `A002204.P17054321189343424438` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002204 has offset 1).

The definition of A002204 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002204.P17054321189343424438

`C(2*(n+1)-2, n-1)*C(2*(n+1)-2, n)*(2*(n+1)-1)*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002204

/-- `C(2*(n+1)-2, n-1)*C(2*(n+1)-2, n)*(2*(n+1)-1)*a(n-1)` -/
def P17054321189343424438.Spec : Prop :=
  ∀ n, P17054321189343424438.a n = A002204 (n + 1)

theorem P17054321189343424438.correct : P17054321189343424438.Spec := by
  intro n
  simp only [A002204, Nat.add_sub_cancel]

end A002204

/-! ## A002204.P12648947203839202407

`record[A135451(n)]/(n+1)`
-/

namespace A002204.P12648947203839202407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135451 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (n + 1 : ℚ)

end

end A002204.P12648947203839202407

namespace A002204

/-- `record[A135451(n)]/(n+1)` -/
def P12648947203839202407.Spec : Prop :=
  ∀ n, P12648947203839202407.a n = (A002204 (n + 1) : ℚ)

end A002204

/-! ## A002204.P17715976511638364334

`A005249(n+1)/(n+1)`
-/

namespace A002204.P17715976511638364334
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005249 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A002204.P17715976511638364334

namespace A002204

/-- `A005249(n+1)/(n+1)` -/
def P17715976511638364334.Spec : Prop :=
  ∀ n, P17715976511638364334.a n = (A002204 (n + 1) : ℚ)

end A002204

/-! ## A002204.P780553696788482429

`A135451(∑[n+1])/(n+1)`
-/

namespace A002204.P780553696788482429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135451 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (n + 1 : ℚ)

end

end A002204.P780553696788482429

namespace A002204

/-- `A135451(∑[n+1])/(n+1)` -/
def P780553696788482429.Spec : Prop :=
  ∀ n, P780553696788482429.a n = (A002204 (n + 1) : ℚ)

end A002204

/-! ## A002204.P12439383548033919085

`A163085(2*n+1)/(n+1)`
-/

namespace A002204.P12439383548033919085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163085 (2 * n + 1) : ℚ) / (n + 1 : ℚ)

end

end A002204.P12439383548033919085

namespace A002204

/-- `A163085(2*n+1)/(n+1)` -/
def P12439383548033919085.Spec : Prop :=
  ∀ n, P12439383548033919085.a n = (A002204 (n + 1) : ℚ)

end A002204

/-!
# A002206: Numerators of logarithmic numbers (also of Gregory coefficients G(n)).

The programs for A002206, there is no canonical definition to state claims against.
-/

/-! ## A002206.P11194929022190166166

`A006232(n)/gcd(A000142(n), A006232(n))`
-/

namespace A002206.P11194929022190166166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006232 n : ℚ) / (Int.gcd (A000142 n) (A006232 n) : ℚ)

end

end A002206.P11194929022190166166

/-! ## A002206.P5478253358924370557

`A006232(n)/A294787(A136252(n))`
-/

namespace A002206.P5478253358924370557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006232 n : ℚ) / (A294787 (A136252 n).toNat : ℚ)

end

end A002206.P5478253358924370557

/-! ## A002206.P16151552081134897385

`A006232(n)/A351347(A006248(n+1))`
-/

namespace A002206.P16151552081134897385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006232 n : ℚ) / (A351347 (A006248 (n + 1)).toNat : ℚ)

end

end A002206.P16151552081134897385

/-! ## A002206.P3606711515828557995

`A006232(n)/A262611(A261049(n))`
-/

namespace A002206.P3606711515828557995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006232 n : ℚ) / (A262611 (A261049 n).toNat : ℚ)

end

end A002206.P3606711515828557995

/-!
# A002207: Denominators of logarithmic numbers (also of Gregory coefficients G(n)).

The programs for A002207, there is no canonical definition to state claims against.
-/

/-! ## A002207.P12110126155663785383

`A002397(n)/gcd(A002397(n), A002405(n))`
-/

namespace A002207.P12110126155663785383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002397 n : ℚ) / (Int.gcd (A002397 n) (A002405 n) : ℚ)

end

end A002207.P12110126155663785383

/-! ## A002207.P169563557195061005

`A091137(n)/gcd(A002209(n), A141417(n))`
-/

namespace A002207.P169563557195061005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091137 n : ℚ) / (Int.gcd (A002209 n) (A141417 n) : ℚ)

end

end A002207.P169563557195061005

/-! ## A002207.P7433321412970724217

`gcd(A091137(A056143(n)), A132097(n))`
-/

namespace A002207.P7433321412970724217
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A091137 (A056143 n).toNat) (A132097 n)

end

end A002207.P7433321412970724217

/-! ## A002207.P4287589411302614473

`gcd(A132097(A056143(n)), A248771(6*(n+1)))`
-/

namespace A002207.P4287589411302614473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A132097 (A056143 n).toNat) (A248771 (6 * (n + 1)))

end

end A002207.P4287589411302614473

/-!
# A002208: Numerators of coefficients for numerical integration.

The programs for A002208, there is no canonical definition to state claims against.
-/

/-! ## A002208.P290360261351463021

`A002657(n)/gcd(A000142(n), A002657(n))`
-/

namespace A002208.P290360261351463021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002657 n : ℚ) / (Int.gcd (A000142 n) (A002657 n) : ℚ)

end

end A002208.P290360261351463021

/-! ## A002208.P12587623099919913251

`A002401(n)/gcd(A002397(n), A002401(n))`
-/

namespace A002208.P12587623099919913251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002401 n : ℚ) / (Int.gcd (A002397 n) (A002401 n) : ℚ)

end

end A002208.P12587623099919913251

/-! ## A002208.P6383549556974368220

`lcm(A002657(n), A091137(n))/A091137(n)`
-/

namespace A002208.P6383549556974368220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A002657 n) (A091137 n) : ℚ) / (A091137 n : ℚ)

end

end A002208.P6383549556974368220

/-! ## A002208.P14607882810115349760

`A002657(A098755(n))/A093178(n)`
-/

namespace A002208.P14607882810115349760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002657 (A098755 n).toNat : ℚ) / (A093178 n : ℚ)

end

end A002208.P14607882810115349760

/-!
# A002209: Denominators of coefficients for numerical integration.

The programs for A002209, there is no canonical definition to state claims against.
-/

/-! ## A002209.P12082610728377873583

`A002397(n)/gcd(A002397(n), A002401(n))`
-/

namespace A002209.P12082610728377873583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002397 n : ℚ) / (Int.gcd (A002397 n) (A002401 n) : ℚ)

end

end A002209.P12082610728377873583

/-! ## A002209.P12454538320210173336

`A002208(n)*A002397(n)/A002401(n)`
-/

namespace A002209.P12454538320210173336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002208 n * A002397 n : ℚ) / (A002401 n : ℚ)

end

end A002209.P12454538320210173336

/-! ## A002209.P15109925821401018926

`A232853(∑[n])/A093178(n)`
-/

namespace A002209.P15109925821401018926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232853 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ) / (A093178 n : ℚ)

end

end A002209.P15109925821401018926

/-!
# A002212: Number of restricted hexagonal polyominoes with n cells.

The programs for A002212, the canonical program `A002212.P1343919783186949336` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002212 has offset 0).

The definition of A002212 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002212.P1343919783186949336

`(3*(2*n-1)*a(n-1)-5*(n-2)*a(n-2))/(n+1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002212

/-- `(3*(2*n-1)*a(n-1)-5*(n-2)*a(n-2))/(n+1)` -/
def P1343919783186949336.Spec : Prop :=
  ∀ n, P1343919783186949336.a n = (A002212 n : ℚ)

end A002212

/-! ## A002212.P17579365570347867602

`∑[∑[A277969(n)]]`
-/

namespace A002212.P17579365570347867602
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277969 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002212.P17579365570347867602

namespace A002212

/-- `∑[∑[A277969(n)]]` -/
def P17579365570347867602.Spec : Prop :=
  ∀ n, P17579365570347867602.a n = A002212 n

end A002212

/-! ## A002212.P1009836576607098162

`∑{#}[n, C(n, #)*A032357(#)]`
-/

namespace A002212.P1009836576607098162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A032357 k

end

end A002212.P1009836576607098162

namespace A002212

/-- `∑{#}[n, C(n, #)*A032357(#)]` -/
def P1009836576607098162.Spec : Prop :=
  ∀ n, P1009836576607098162.a n = A002212 n

end A002212

/-! ## A002212.P2224143741021271129

`A025238(round(sqrt(n²+1))+1)`
-/

namespace A002212.P2224143741021271129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025238 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + 1).toNat

end

end A002212.P2224143741021271129

namespace A002212

/-- `A025238(round(sqrt(n²+1))+1)` -/
def P2224143741021271129.Spec : Prop :=
  ∀ n, P2224143741021271129.a n = A002212 n

end A002212

/-! ## A002212.P10210255349229041870

`A002215(2*round(sqrt(n²+1)))`
-/

namespace A002212.P10210255349229041870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002215 (2 * SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A002212.P10210255349229041870

namespace A002212

/-- `A002215(2*round(sqrt(n²+1)))` -/
def P10210255349229041870.Spec : Prop :=
  ∀ n, P10210255349229041870.a n = A002212 n

end A002212

/-! ## A002212.P9439827111881579553

`A025238(n+1)^ceil(sin(n)²)`
-/

namespace A002212.P9439827111881579553
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025238 (n + 1) : ℚ) ^ (⌈Real.sin (n : ℝ) ^ 2⌉ : ℤ)

end

end A002212.P9439827111881579553

namespace A002212

/-- `A025238(n+1)^ceil(sin(n)²)` -/
def P9439827111881579553.Spec : Prop :=
  ∀ n, P9439827111881579553.a n = (A002212 n : ℚ)

end A002212

/-! ## A002212.P15035244250930512973

`A045868(n-1)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A002212.P15035244250930512973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A045868 (n - 1) + a (n - 1)

end

end A002212.P15035244250930512973

namespace A002212

/-- `A045868(n-1)+a(n-1)` -/
def P15035244250930512973.Spec : Prop :=
  ∀ n, P15035244250930512973.a n = A002212 n

end A002212

/-! ## A002212.P17697022190560690997

`A128714(n)+A033321(n)`
-/

namespace A002212.P17697022190560690997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128714 n + A033321 n

end

end A002212.P17697022190560690997

namespace A002212

/-- `A128714(n)+A033321(n)` -/
def P17697022190560690997.Spec : Prop :=
  ∀ n, P17697022190560690997.a n = A002212 n

end A002212

/-! ## A002212.P13708655848636301507

`A025238(n+1)-A000038(n)`
-/

namespace A002212.P13708655848636301507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025238 (n + 1) - A000038 n

end

end A002212.P13708655848636301507

namespace A002212

/-- `A025238(n+1)-A000038(n)` -/
def P13708655848636301507.Spec : Prop :=
  ∀ n, P13708655848636301507.a n = A002212 n

end A002212

/-! ## A002212.P5879589750680299988

`and(A025238(n+1), A260196(n))`
-/

namespace A002212.P5879589750680299988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025238 (n + 1)) (A260196 n)

end

end A002212.P5879589750680299988

namespace A002212

/-- `and(A025238(n+1), A260196(n))` -/
def P5879589750680299988.Spec : Prop :=
  ∀ n, P5879589750680299988.a n = A002212 n

end A002212

/-! ## A002212.P15040559686725964662

`A038392(n+1)+A030529(n+2)`
-/

namespace A002212.P15040559686725964662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038392 (n + 1) + A030529 (n + 2)

end

end A002212.P15040559686725964662

namespace A002212

/-- `A038392(n+1)+A030529(n+2)` -/
def P15040559686725964662.Spec : Prop :=
  ∀ n, P15040559686725964662.a n = A002212 n

end A002212

/-! ## A002212.P15220068923907858124

`and(A025238(n+1), A153881(n+1))`
-/

namespace A002212.P15220068923907858124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A025238 (n + 1)) (A153881 (n + 1))

end

end A002212.P15220068923907858124

namespace A002212

/-- `and(A025238(n+1), A153881(n+1))` -/
def P15220068923907858124.Spec : Prop :=
  ∀ n, P15220068923907858124.a n = A002212 n

end A002212

/-! ## A002212.P14008067334588923373

`A181768(n)+A039919(A000007(n)+n)`
-/

namespace A002212.P14008067334588923373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n + A039919 (A000007 n + (n : ℤ)).toNat

end

end A002212.P14008067334588923373

namespace A002212

/-- `A181768(n)+A039919(A000007(n)+n)` -/
def P14008067334588923373.Spec : Prop :=
  ∀ n, P14008067334588923373.a n = A002212 n

end A002212

/-! ## A002212.P3751289431762048008

`ceil(A002215(2*n+1)/2)`
-/

namespace A002212.P3751289431762048008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A002215 (2 * n + 1) : ℚ) / 2⌉

end

end A002212.P3751289431762048008

namespace A002212

/-- `ceil(A002215(2*n+1)/2)` -/
def P3751289431762048008.Spec : Prop :=
  ∀ n, P3751289431762048008.a n = A002212 n

end A002212

/-! ## A002212.P7309952734396854492

`Δ[record[n%2*A055879(n+1)]]`
-/

namespace A002212.P7309952734396854492
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A055879 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002212.P7309952734396854492

namespace A002212

/-- `Δ[record[n%2*A055879(n+1)]]` -/
def P7309952734396854492.Spec : Prop :=
  ∀ n, P7309952734396854492.a n = A002212 n

end A002212

/-! ## A002212.P8092598967851732416

`A000007(n)+Δ[A181768(n)]`
-/

namespace A002212.P8092598967851732416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A002212.P8092598967851732416

namespace A002212

/-- `A000007(n)+Δ[A181768(n)]` -/
def P8092598967851732416.Spec : Prop :=
  ∀ n, P8092598967851732416.a n = A002212 n

end A002212

/-! ## A002212.P6561599082882112019

`Δ[A181768(n)+A040000(n)]`
-/

namespace A002212.P6561599082882112019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002212.P6561599082882112019

namespace A002212

/-- `Δ[A181768(n)+A040000(n)]` -/
def P6561599082882112019.Spec : Prop :=
  ∀ n, P6561599082882112019.a n = A002212 n

end A002212

/-! ## A002212.P12812489007691651796

`Δ[A181768(n)+A057427(n)]`
-/

namespace A002212.P12812489007691651796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 n + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002212.P12812489007691651796

namespace A002212

/-- `Δ[A181768(n)+A057427(n)]` -/
def P12812489007691651796.Spec : Prop :=
  ∀ n, P12812489007691651796.a n = A002212 n

end A002212

/-! ## A002212.P12534097361553587272

`Δ[A044045(n)]-A044046(n)`
-/

namespace A002212.P12534097361553587272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A044046 n

end

end A002212.P12534097361553587272

namespace A002212

/-- `Δ[A044045(n)]-A044046(n)` -/
def P12534097361553587272.Spec : Prop :=
  ∀ n, P12534097361553587272.a n = A002212 n

end A002212

/-! ## A002212.P9063655347409685381

`Δ[A129167(n)-A128714(n)]`
-/

namespace A002212.P9063655347409685381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129167 n - A128714 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002212.P9063655347409685381

namespace A002212

/-- `Δ[A129167(n)-A128714(n)]` -/
def P9063655347409685381.Spec : Prop :=
  ∀ n, P9063655347409685381.a n = A002212 n

end A002212

/-!
# A002213: Number of tree-like polyhexes rooted at a hexagon and containing n hexagons.

The programs for A002213, there is no canonical definition to state claims against.
-/

/-! ## A002213.P10841860367886707318

`A325404(floor(7*(n/2)²)+(n+1)/∏{p}[n+1, #^val(n+1, #²)])`
-/

namespace A002213.P10841860367886707318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325404 (SequenceMachineLib.roundAway ((⌊7 * ((n : ℚ) / 2) ^ 2⌋ : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) (p ^ 2) : ℕ) : ℚ))).toNat

end

end A002213.P10841860367886707318

/-! ## A002213.P8876306159087659645

`A008647(A163070(n))`
-/

namespace A002213.P8876306159087659645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008647 (A163070 n).toNat

end

end A002213.P8876306159087659645

/-!
# A002214: Number of unrooted hexagonal polyominoes with n cells and no reflections allowed.

The programs for A002214, there is no canonical definition to state claims against.
-/

/-! ## A002214.P15630089604821673122

`2*A002216(n+1)-A002215(n+1)`
-/

namespace A002214.P15630089604821673122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002216 (n + 1) - A002215 (n + 1)

end

end A002214.P15630089604821673122

/-! ## A002214.P7702446467855021274

`A005843(A002216(n+1))-A002215(n+1)`
-/

namespace A002214.P7702446467855021274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A002216 (n + 1)).toNat - A002215 (n + 1)

end

end A002214.P7702446467855021274

/-! ## A002214.P14422800056507197938

`xor(A007454(n+1), A010051(A335744(n+1)))`
-/

namespace A002214.P14422800056507197938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A007454 (n + 1)) (A010051 (A335744 (n + 1)).toNat)

end

end A002214.P14422800056507197938

/-! ## A002214.P985896629789156157

`xor(A007454(n+1), A059841(A298234(n+1)))`
-/

namespace A002214.P985896629789156157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A007454 (n + 1)) (A059841 (A298234 (n + 1)).toNat)

end

end A002214.P985896629789156157

/-!
# A002215: Number of polyhexes with n hexagons, having reflectional symmetry (see Harary and Read for precise definition).

The programs for A002215, the canonical program `A002215.P493053246518222214` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002215 has offset 1).

The definition of A002215 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 296 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A002215.P17049731932948441759

`A002212(ceil(n/2))*A040001(n)`
-/

namespace A002215.P17049731932948441759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 ⌈(n : ℚ) / 2⌉.toNat * A040001 n

end

end A002215.P17049731932948441759

namespace A002215

/-- `A002212(ceil(n/2))*A040001(n)` -/
def P17049731932948441759.Spec : Prop :=
  ∀ n, P17049731932948441759.a n = A002215 (n + 1)

end A002215

/-! ## A002215.P493053246518222214

`A055879(n+1)+A039919(A065033(n))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A002215

/-- `A055879(n+1)+A039919(A065033(n))` -/
def P493053246518222214.Spec : Prop :=
  ∀ n, P493053246518222214.a n = A002215 (n + 1)

theorem P493053246518222214.correct : P493053246518222214.Spec := by
  intro n
  simp only [A002215, Nat.add_sub_cancel]

end A002215

/-! ## A002215.P6425757976773470429

`A039919(A065033(n))+A007317(A008619(n))`
-/

namespace A002215.P6425757976773470429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039919 (A065033 n).toNat + A007317 (A008619 n).toNat

end

end A002215.P6425757976773470429

namespace A002215

/-- `A039919(A065033(n))+A007317(A008619(n))` -/
def P6425757976773470429.Spec : Prop :=
  ∀ n, P6425757976773470429.a n = A002215 (n + 1)

end A002215

/-! ## A002215.P16177941579443578188

`2*A002216(n+1)-A002214(n+1)`
-/

namespace A002215.P16177941579443578188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002216 (n + 1) - A002214 (n + 1)

end

end A002215.P16177941579443578188

namespace A002215

/-- `2*A002216(n+1)-A002214(n+1)` -/
def P16177941579443578188.Spec : Prop :=
  ∀ n, P16177941579443578188.a n = A002215 (n + 1)

end A002215

/-! ## A002215.P6681684423806226955

`A007562(A061497(n+2))`
-/

namespace A002215.P6681684423806226955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007562 (A061497 (n + 2)).toNat

end

end A002215.P6681684423806226955

namespace A002215

/-- `A007562(A061497(n+2))` -/
def P6681684423806226955.Spec : Prop :=
  ∀ n, P6681684423806226955.a n = A002215 (n + 1)

end A002215

/-!
# A002216: Harary-Read numbers: restricted hexagonal polyominoes (cata-polyhexes) with n cells.

The programs for A002216, there is no canonical definition to state claims against.
-/

/-! ## A002216.P16756646138769219925

`A185712(∑[∑[A245889(n+1)]])`
-/

namespace A002216.P16756646138769219925
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245889 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185712 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A002216.P16756646138769219925

/-! ## A002216.P11029534332236347310

`A033182(A027480(n)+A000984(n))`
-/

namespace A002216.P11029534332236347310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033182 (A027480 n + A000984 n).toNat

end

end A002216.P11029534332236347310

/-! ## A002216.P4488378433479733139

`A008651(A071728(n))+A003056(n)`
-/

namespace A002216.P4488378433479733139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A071728 n).toNat + A003056 n

end

end A002216.P4488378433479733139

/-! ## A002216.P5838383784133066417

`A089616(A278815(n)+A155212(n))`
-/

namespace A002216.P5838383784133066417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089616 (A278815 n + A155212 n).toNat

end

end A002216.P5838383784133066417

/-!
# A002217: Starting with n, repeatedly calculate the sum of prime factors (with repetition) of the previous term, until reaching 0 or a fixed point: a(n) is the number of terms in the resulting sequence.

The programs for A002217, there is no canonical definition to state claims against.
-/

/-! ## A002217.P14428145788751609681

`2-(A010051(n+1)-A274718(n+1)%(n+1))`
-/

namespace A002217.P14428145788751609681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (A010051 (n + 1) - Int.tmod (A274718 (n + 1)) (n + 1 : ℤ))

end

end A002217.P14428145788751609681

/-! ## A002217.P9742466781146463758

`A013632(n)-A203568(A206607(n+1))`
-/

namespace A002217.P9742466781146463758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013632 n - A203568 (A206607 (n + 1)).toNat

end

end A002217.P9742466781146463758

/-! ## A002217.P9612374703191149347

`A066099(or(floor(2^(n-1)), A246350(n+4)))`
-/

namespace A002217.P9612374703191149347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066099 (Int.lor ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ (A246350 (n + 4))).toNat

end

end A002217.P9612374703191149347

/-! ## A002217.P5253270030884646757

`A001221(A291642((∏{p}[n+1, 1-#]+1+n)²))`
-/

namespace A002217.P5253270030884646757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A291642 ((∏ p ∈ Nat.primeFactors (f1 n), (1 - (p : ℤ)) + 1 + (n : ℤ)) ^ 2).toNat).toNat

end

end A002217.P5253270030884646757

/-! ## A002217.P12631270895357084261

`A008441(A119660(3*n+5))+A001221(n+1)`
-/

namespace A002217.P12631270895357084261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008441 (A119660 (3 * n + 5)).toNat + A001221 (n + 1)

end

end A002217.P12631270895357084261

/-!
# A002218: Number of unlabeled nonseparable (or 2-connected) graphs (or blocks) with n nodes.

The programs for A002218, there is no canonical definition to state claims against.
-/

/-! ## A002218.P6259269967550270745

`A325111(∑[1+a(n-1)])` with `a(0)=2, a(1)=1, a(2)=3`
-/

namespace A002218.P6259269967550270745
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 3] fun n f1 =>
  1 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325111 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002218.P6259269967550270745

/-! ## A002218.P9737902889543378238

`A327805(A037203(n)+A000124(n+1))`
-/

namespace A002218.P9737902889543378238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327805 (A037203 n + A000124 (n + 1)).toNat

end

end A002218.P9737902889543378238

/-! ## A002218.P8777569588480684569

`A325111(A000217(n+1))%A000420(n)`
-/

namespace A002218.P8777569588480684569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A325111 (A000217 (n + 1)).toNat) (A000420 n)

end

end A002218.P8777569588480684569

/-!
# A002219: a(n) is the number of partitions of 2n that can be obtained by adding together two (not necessarily distinct) partitions of n.

The programs for A002219, there is no canonical definition to state claims against.
-/

/-! ## A002219.P5075063956029884672

`A000041(2*(n+1))-A006827(n+1)`
-/

namespace A002219.P5075063956029884672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (2 * (n + 1)) - A006827 (n + 1)

end

end A002219.P5075063956029884672

/-! ## A002219.P13029625103077275474

`A276107(2*(n+1))`
-/

namespace A002219.P13029625103077275474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276107 (2 * (n + 1))

end

end A002219.P13029625103077275474

/-! ## A002219.P5363787301214834261

`A058696(n+1)-A006827(n+1)`
-/

namespace A002219.P5363787301214834261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058696 (n + 1) - A006827 (n + 1)

end

end A002219.P5363787301214834261

/-! ## A002219.P5468377993642386874

`A035363(Δ[A001844(n)])-A006827(n+1)`
-/

namespace A002219.P5468377993642386874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (f1 (n + 1) - f1 n).toNat - A006827 (n + 1)

end

end A002219.P5468377993642386874

/-! ## A002219.P45839164381636818

`A114099(A008458(3*(n+1)))-A006827(n+1)`
-/

namespace A002219.P45839164381636818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114099 (A008458 (3 * (n + 1))).toNat - A006827 (n + 1)

end

end A002219.P45839164381636818

/-! ## A002219.P14424960681245342874

`A000041(n+1)+A182616(n+1)-A006827(n+1)`
-/

namespace A002219.P14424960681245342874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) + (A182616 (n + 1) - A006827 (n + 1))

end

end A002219.P14424960681245342874

/-! ## A002219.P6649140101693994768

`record[A276107(xor(1, n)+1)]`
-/

namespace A002219.P6649140101693994768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276107 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002219.P6649140101693994768

/-!
# A002220: a(n) is the number of partitions of 3n that can be obtained by adding together three (not necessarily distinct) partitions of n.

The programs for A002220, there is no canonical definition to state claims against.
-/

/-! ## A002220.P14061457456253824251

`A213086(∑[n+3]+7)`
-/

namespace A002220.P14061457456253824251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213086 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A002220.P14061457456253824251

/-! ## A002220.P13237087594111810559

`record[gcd(A213086(n+5), A286653(n))]`
-/

namespace A002220.P13237087594111810559
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A213086 (n + 5)) (A286653 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002220.P13237087594111810559

/-!
# A002221: a(n) is the number of partitions of 4n that can be obtained by adding together four (not necessarily distinct) partitions of n.

The programs for A002221, there is no canonical definition to state claims against.
-/

/-! ## A002221.P6534127139101789468

`A213086(A155212(n)+13)`
-/

namespace A002221.P6534127139101789468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213086 (A155212 n + 13).toNat

end

end A002221.P6534127139101789468

/-! ## A002221.P13376414593061387665

`A100437(A241725(n+1))`
-/

namespace A002221.P13376414593061387665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100437 (A241725 (n + 1 + 28)).toNat

end

end A002221.P13376414593061387665

/-!
# A002222: a(n) is the number of partitions of 5n that can be obtained by adding together five (not necessarily distinct) partitions of n.

The programs for A002222, there is no canonical definition to state claims against.
-/

/-! ## A002222.P499210091059799561

`A213086(A056115(n)+21)`
-/

namespace A002222.P499210091059799561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213086 (A056115 n + 21).toNat

end

end A002222.P499210091059799561

/-! ## A002222.P8695406335140764730

`A284988(A241725(n+1))`
-/

namespace A002222.P8695406335140764730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284988 (A241725 (n + 1 + 28)).toNat

end

end A002222.P8695406335140764730

/-!
# A002223: Smallest prime p of form p = 8k-1 such that first n primes (p_1=2, ..., p_n) are quadratic residues mod p.

The programs for A002223, there is no canonical definition to state claims against.
-/

/-! ## A002223.P4884000155081344072

`p?[A045535(n)]`
-/

namespace A002223.P4884000155081344072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045535 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002223.P4884000155081344072

/-! ## A002223.P5389873699254889347

`p?[A062241(n+1)]`
-/

namespace A002223.P5389873699254889347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062241 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002223.P5389873699254889347

/-! ## A002223.P11675615322797479725

`p?[A402376(n+1)]`
-/

namespace A002223.P11675615322797479725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A402376 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002223.P11675615322797479725

/-! ## A002223.P2806676719814706431

`A045535(A106000(n))`
-/

namespace A002223.P2806676719814706431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045535 (A106000 n).toNat

end

end A002223.P2806676719814706431

/-!
# A002224: Smallest prime p of form p = 8k+1 such that first n primes (p_1=2, ..., p_n) are quadratic residues mod p.

The programs for A002224, there is no canonical definition to state claims against.
-/

/-! ## A002224.P8989324465121820423

`min(A096637(n), A096637(n+1))`
-/

namespace A002224.P8989324465121820423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A096637 n) (A096637 (n + 1))

end

end A002224.P8989324465121820423

/-! ## A002224.P5625754461641790801

`A096637(A327450(n+1)+n)`
-/

namespace A002224.P5625754461641790801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096637 (A327450 (n + 1) + (n : ℤ)).toNat

end

end A002224.P5625754461641790801

/-! ## A002224.P18258732973490915129

`A096637(A048309(n))`
-/

namespace A002224.P18258732973490915129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096637 (A048309 n).toNat

end

end A002224.P18258732973490915129

/-! ## A002224.P9920549816253400004

`A102295(A382083(n+1))`
-/

namespace A002224.P9920549816253400004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102295 (A382083 (n + 1)).toNat

end

end A002224.P9920549816253400004

/-! ## A002224.P3546779869454006807

`filter[A102295(n+1), A373139(#)]`
-/

namespace A002224.P3546779869454006807
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102295 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373139 (f1 j).toNat = 1) n)

end

end A002224.P3546779869454006807

/-!
# A002229: Primitive roots that go with the primes in A002230.

The programs for A002229, there is no canonical definition to state claims against.
-/

/-! ## A002229.P2029323578688967291

`record[A001918(n+1)]`
-/

namespace A002229.P2029323578688967291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001918 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002229.P2029323578688967291

/-! ## A002229.P10429809643112556396

`A001918(A114885(n+1))`
-/

namespace A002229.P10429809643112556396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001918 (A114885 (n + 1)).toNat

end

end A002229.P10429809643112556396

/-! ## A002229.P8341260041931457702

`record[gcd(A074780(n+1), A330154(n+1))]`
-/

namespace A002229.P8341260041931457702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A074780 (n + 1)) (A330154 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002229.P8341260041931457702

/-! ## A002229.P14839548046136447194

`A046145(A002230(n+1))`
-/

namespace A002229.P14839548046136447194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046145 (A002230 (n + 1)).toNat

end

end A002229.P14839548046136447194

/-!
# A002230: Primes with record values of the least positive primitive root.

The programs for A002230, there is no canonical definition to state claims against.
-/

/-! ## A002230.P6803838467911730906

`A023048(A002229(1+n))`
-/

namespace A002230.P6803838467911730906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023048 (A002229 (1 + n)).toNat

end

end A002230.P6803838467911730906

/-! ## A002230.P5530070962353499250

`A000040(A114885(1+n))`
-/

namespace A002230.P5530070962353499250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A114885 (1 + n)).toNat

end

end A002230.P5530070962353499250

/-! ## A002230.P8359843363993723519

`A008578(A114885(n+1)+1)`
-/

namespace A002230.P8359843363993723519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A114885 (n + 1) + 1).toNat

end

end A002230.P8359843363993723519

/-! ## A002230.P18015669981686087163

`A158611(A114885(n+1)+2)`
-/

namespace A002230.P18015669981686087163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A114885 (n + 1) + 2).toNat

end

end A002230.P18015669981686087163

/-!
# A002231: Primitive roots that go with the primes in A029932.

The programs for A002231, there is no canonical definition to state claims against.
-/

/-! ## A002231.P10235350369873523539

`record[A002233(n+2)]`
-/

namespace A002231.P10235350369873523539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002233 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002231.P10235350369873523539

/-! ## A002231.P7627465614438581966

`record[A122028(n+2)]`
-/

namespace A002231.P7627465614438581966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122028 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002231.P7627465614438581966

/-! ## A002231.P3055094909704436463

`p?[lt[A222417(3*n+4), 9]]`
-/

namespace A002231.P3055094909704436463
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222417 (3 * n + 4)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A002231.P3055094909704436463

/-! ## A002231.P6672771842882428963

`A000040(eq[A004070(n), A299756(3*n+2)])`
-/

namespace A002231.P6672771842882428963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004070 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299756 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A002231.P6672771842882428963

/-!
# A002232: 8th powers written backwards.

The programs for A002232, there is no canonical definition to state claims against.
-/

/-! ## A002232.P12674531826379639298

`A002108(A253909(n))-floor(acot(n))`
-/

namespace A002232.P12674531826379639298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 (A253909 n).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A002232.P12674531826379639298

/-! ## A002232.P922816950407971866

`A002108((A000007(n)+n)²)-floor(acot(n))`
-/

namespace A002232.P922816950407971866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 ((A000007 n + (n : ℤ)) ^ 2).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A002232.P922816950407971866

/-! ## A002232.P10488224139792176712

`A002108((A004273(n)+1-n)²)-floor(acot(n))`
-/

namespace A002232.P10488224139792176712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 ((A004273 n + (1 - (n : ℤ))) ^ 2).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A002232.P10488224139792176712

/-! ## A002232.P5259478207284846706

`A002108((A036987(2*n)+n)²)-floor(acot(n))`
-/

namespace A002232.P5259478207284846706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 ((A036987 (2 * n) + (n : ℤ)) ^ 2).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A002232.P5259478207284846706

/-! ## A002232.P7089271891522799313

`A002108(A253909(n))-A000007(n)`
-/

namespace A002232.P7089271891522799313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 (A253909 n).toNat - A000007 n

end

end A002232.P7089271891522799313

/-! ## A002232.P6715708482936819757

`A002108(A253909(n))*A057427(n)`
-/

namespace A002232.P6715708482936819757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 (A253909 n).toNat * A057427 n

end

end A002232.P6715708482936819757

/-! ## A002232.P2149883772409668349

`A002108(A253909(n))*A178334(n)`
-/

namespace A002232.P2149883772409668349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 (A253909 n).toNat * A178334 n

end

end A002232.P2149883772409668349

/-! ## A002232.P12239970659103208442

`lcm(A002108(A253909(n)), A062157(n))`
-/

namespace A002232.P12239970659103208442
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A002108 (A253909 n).toNat) (A062157 n)

end

end A002232.P12239970659103208442

/-! ## A002232.P6818439520536803776

`and(A002108(A253909(n)), A057428(n))`
-/

namespace A002232.P6818439520536803776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A002108 (A253909 n).toNat) (A057428 n)

end

end A002232.P6818439520536803776

/-! ## A002232.P9105774180949302228

`A002108(A253909(n))-A127802(2*n)`
-/

namespace A002232.P9105774180949302228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 (A253909 n).toNat - A127802 (2 * n)

end

end A002232.P9105774180949302228

/-! ## A002232.P4927699550597980111

`A002108(A253909(n))-A001316(n)%2`
-/

namespace A002232.P4927699550597980111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002108 (A253909 n).toNat - Int.tmod (A001316 n) 2

end

end A002232.P4927699550597980111

/-! ## A002232.P17436857951328847292

`A000040(n+1)%2*A002108(A253909(n))`
-/

namespace A002232.P17436857951328847292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A002108 (A253909 n).toNat

end

end A002232.P17436857951328847292

/-! ## A002232.P2949768148199323198

`A000040(Δ[n²])%2+A002108(A253909(n))-1`
-/

namespace A002232.P2949768148199323198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat) 2 + (A002108 (A253909 n).toNat - 1)

end

end A002232.P2949768148199323198

/-!
# A002233: a(1) = 1; for n > 1, a(n) = least positive prime primitive root of n-th prime.

The programs for A002233, there is no canonical definition to state claims against.
-/

/-! ## A002233.P7686688981385728998

`A122028(1+n)%(n+2)`
-/

namespace A002233.P7686688981385728998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122028 (1 + n)) (n + 2 : ℤ)

end

end A002233.P7686688981385728998

/-! ## A002233.P9594057197981278683

`min(A122028(n+1), n+1)`
-/

namespace A002233.P9594057197981278683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A122028 (n + 1)) (n + 1 : ℤ)

end

end A002233.P9594057197981278683

/-! ## A002233.P3846840940432219789

`A122028(1+n)-A000038(n)`
-/

namespace A002233.P3846840940432219789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122028 (1 + n) - A000038 n

end

end A002233.P3846840940432219789

/-! ## A002233.P2207923335396969487

`gcd(A000038(n), A122028(n+1))`
-/

namespace A002233.P2207923335396969487
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A122028 (n + 1))

end

end A002233.P2207923335396969487

/-! ## A002233.P7797920929586941039

`gcd(A122028(1+n), A130706(n))`
-/

namespace A002233.P7797920929586941039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A122028 (1 + n)) (A130706 n)

end

end A002233.P7797920929586941039

/-! ## A002233.P15937689540540527705

`floor(A122028(n+1)/A054977(n))`
-/

namespace A002233.P15937689540540527705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A122028 (n + 1) : ℚ) / (A054977 n : ℚ)⌋

end

end A002233.P15937689540540527705

/-! ## A002233.P699036328072021465

`A122028(n+1)-2*A000007(n)`
-/

namespace A002233.P699036328072021465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122028 (n + 1) - 2 * A000007 n

end

end A002233.P699036328072021465

/-! ## A002233.P8089726938398699827

`and(A112714(n+1), A122028(n+1))`
-/

namespace A002233.P8089726938398699827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A112714 (n + 1)) (A122028 (n + 1))

end

end A002233.P8089726938398699827

/-! ## A002233.P18351907843595108784

`and(A122028(n+1), A153881(n+1))`
-/

namespace A002233.P18351907843595108784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A122028 (n + 1)) (A153881 (n + 1))

end

end A002233.P18351907843595108784

/-! ## A002233.P6723824478774958188

`A122028(n+1)-C(2, A161764(n+1)²)`
-/

namespace A002233.P6723824478774958188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122028 (n + 1) - (Nat.choose 2 (A161764 (n + 1) ^ 2).toNat : ℤ)

end

end A002233.P6723824478774958188

/-! ## A002233.P16116914256001569233

`A122028(n+1)/A001222(a(n-1))!` with `a(0)=1`
-/

namespace A002233.P16116914256001569233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A122028 (n + 1) : ℚ) / (Nat.factorial (A001222 (SequenceMachineLib.roundAway (a (n - 1))).toNat).toNat : ℚ)

end

end A002233.P16116914256001569233

/-! ## A002233.P8503558598751013485

`A122028(n+1)^(A020639(A004277(n))-1)`
-/

namespace A002233.P8503558598751013485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122028 (n + 1) : ℚ) ^ (A020639 (A004277 n).toNat - 1 : ℤ)

end

end A002233.P8503558598751013485

/-! ## A002233.P6583769684353240118

`A122028(n+1)+A001222(A001222(a(n-1))!)` with `a(0)=1`
-/

namespace A002233.P6583769684353240118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A122028 (n + 1) + A001222 (Nat.factorial (A001222 (a (n - 1)).toNat).toNat)

end

end A002233.P6583769684353240118

/-! ## A002233.P1079203971151337172

`A122028(n+1)/A001222(A122028(a(n-1)+1))` with `a(0)=1`
-/

namespace A002233.P1079203971151337172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A122028 (n + 1) : ℚ) / (A001222 (A122028 (SequenceMachineLib.roundAway (a (n - 1) + 1)).toNat).toNat : ℚ)

end

end A002233.P1079203971151337172

/-! ## A002233.P16623873350834549307

`A122028(n+1)/C(A014963(4*n+2)+1, 2)`
-/

namespace A002233.P16623873350834549307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122028 (n + 1) : ℚ) / (Nat.choose (A014963 (4 * n + 2) + 1).toNat 2 : ℚ)

end

end A002233.P16623873350834549307

/-! ## A002233.P16179821507780847327

`A122028(n+1)/A039739(A014963(4*n+2)+2)`
-/

namespace A002233.P16179821507780847327
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122028 (n + 1) : ℚ) / (A039739 (A014963 (4 * n + 2) + 2).toNat : ℚ)

end

end A002233.P16179821507780847327

/-! ## A002233.P3734378279787013348

`min(A223942(n+1), n+1)`
-/

namespace A002233.P3734378279787013348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A223942 (n + 1)) (n + 1 : ℤ)

end

end A002233.P3734378279787013348

/-! ## A002233.P14650138972499214415

`A223942(n+1)-A000007(n)`
-/

namespace A002233.P14650138972499214415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223942 (n + 1) - A000007 n

end

end A002233.P14650138972499214415

/-! ## A002233.P17786730863793825268

`A223942(n+1)/A054977(n)`
-/

namespace A002233.P17786730863793825268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A223942 (n + 1) : ℚ) / (A054977 n : ℚ)

end

end A002233.P17786730863793825268

/-! ## A002233.P18396290035786952407

`A223942(n+1)-A130706(2*n)`
-/

namespace A002233.P18396290035786952407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223942 (n + 1) - A130706 (2 * n)

end

end A002233.P18396290035786952407

/-!
# A002234: Numbers k such that the Woodall number k*2^k - 1 is prime.

The programs for A002234, there is no canonical definition to state claims against.
-/

/-! ## A002234.P16437133719988693838

`eq[1, A288158(n+1)]+1`
-/

namespace A002234.P16437133719988693838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288158 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A002234.P16437133719988693838

/-! ## A002234.P17983885821832428058

`eq[1, A288158(A028310(n))]`
-/

namespace A002234.P17983885821832428058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288158 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A002234.P17983885821832428058

/-! ## A002234.P10293302123260655614

`A020725(eq[1, A288158(n+1)])`
-/

namespace A002234.P10293302123260655614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288158 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A002234.P10293302123260655614

/-! ## A002234.P7377728279669022828

`eq[1, A257379(n+1)]+1`
-/

namespace A002234.P7377728279669022828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257379 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A002234.P7377728279669022828

/-! ## A002234.P13729786967464424362

`A020725(eq[1, A257379(n+1)])`
-/

namespace A002234.P13729786967464424362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257379 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A002234.P13729786967464424362

/-!
# A002235: Numbers m such that 3*2^m - 1 is prime.

The programs for A002235, there is no canonical definition to state claims against.
-/

/-! ## A002235.P10485952578534938578

`A091997(1+n)-1`
-/

namespace A002235.P10485952578534938578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091997 (1 + n) - 1

end

end A002235.P10485952578534938578

/-! ## A002235.P6704864836025991028

`record[A091997(A133310(n))-1]`
-/

namespace A002235.P6704864836025991028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091997 (A133310 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002235.P6704864836025991028

/-! ## A002235.P7938950239591073331

`eq[3, A264097(n)]`
-/

namespace A002235.P7938950239591073331
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264097 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A002235.P7938950239591073331

/-! ## A002235.P8911340541773615328

`eq[3, A126715(n)]`
-/

namespace A002235.P8911340541773615328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126715 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A002235.P8911340541773615328

/-!
# A002236: Numbers k such that 9*2^k - 1 is prime.

The programs for A002236, there is no canonical definition to state claims against.
-/

/-! ## A002236.P8535634932000282853

`2*A091996(n+1)-1`
-/

namespace A002236.P8535634932000282853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A091996 (n + 1) - 1

end

end A002236.P8535634932000282853

/-! ## A002236.P6064752871750136912

`A004273(A091996(n+1))`
-/

namespace A002236.P6064752871750136912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A091996 (n + 1)).toNat

end

end A002236.P6064752871750136912

/-!
# A002237: Numbers k such that 15*2^k - 1 is prime.

The programs for A002237, there is no canonical definition to state claims against.
-/

/-! ## A002237.P1590076040164232507

`val(A196940(n+1)+1, 2)`
-/

namespace A002237.P1590076040164232507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A196940 (n + 1) + 1).toNat 2

end

end A002237.P1590076040164232507

/-! ## A002237.P11155447272800236981

`A023445(floor(log2(A196940(n+1))))`
-/

namespace A002237.P11155447272800236981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (Nat.log 2 (A196940 (n + 1)).toNat)

end

end A002237.P11155447272800236981

/-! ## A002237.P8346619075822112477

`eq[A000079(n), A337881(n+3)]+1`
-/

namespace A002237.P8346619075822112477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337881 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A002237.P8346619075822112477

/-! ## A002237.P6143715547205439625

`A055178(Δ[A124617(n)])`
-/

namespace A002237.P6143715547205439625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124617 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055178 (f1 (n + 1) - f1 n).toNat

end

end A002237.P6143715547205439625

/-!
# A002238: Numbers k such that 21*2^k - 1 is prime.

The programs for A002238, there is no canonical definition to state claims against.
-/

/-! ## A002238.P1648694829135748046

`A025147(2*(n+2))+A001221(A341283(n+4))`
-/

namespace A002238.P1648694829135748046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025147 (2 * (n + 2)) + A001221 (A341283 (n + 4)).toNat

end

end A002238.P1648694829135748046

/-! ## A002238.P3240484215262440386

`A036445(A225078(n+2))`
-/

namespace A002238.P3240484215262440386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036445 (A225078 (n + 2)).toNat

end

end A002238.P3240484215262440386

/-! ## A002238.P9482324280364352534

`∑[A328114(∑[A150078(n)])]`
-/

namespace A002238.P9482324280364352534
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A150078 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328114 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002238.P9482324280364352534

/-!
# A002239: 9th powers written backwards.

The programs for A002239, there is no canonical definition to state claims against.
-/

/-! ## A002239.P4040677153832469274

`A319603(A000578(n))-n^9`
-/

namespace A002239.P4040677153832469274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319603 (A000578 n).toNat - (n ^ 9 : ℤ)

end

end A002239.P4040677153832469274

/-!
# A002241: 10th powers written backwards.

The programs for A002241, there is no canonical definition to state claims against.
-/

/-! ## A002241.P3928271035269018802

`A002118(A004086(A004086(n²)))`
-/

namespace A002241.P3928271035269018802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002118 (A004086 (A004086 (n ^ 2)).toNat).toNat

end

end A002241.P3928271035269018802

/-! ## A002241.P2231620991791848084

`A002118(n²)`
-/

namespace A002241.P2231620991791848084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002118 (n ^ 2)

end

end A002241.P2231620991791848084

/-!
# A002242: Numbers k such that 45*2^k - 1 is prime.

The programs for A002242, there is no canonical definition to state claims against.
-/

/-! ## A002242.P17515125624477147501

`val(A230168(n+1)+1, 2)`
-/

namespace A002242.P17515125624477147501
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A230168 (n + 1) + 1).toNat 2

end

end A002242.P17515125624477147501

/-! ## A002242.P3482155092230964494

`val(Δ[A230168(n+1)], 2)`
-/

namespace A002242.P3482155092230964494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230168 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A002242.P3482155092230964494

/-!
# A002243: Numbers that are not the sum of 3 distinct triangular numbers.

The programs for A002243, there is no canonical definition to state claims against.
-/

/-! ## A002243.P18154639081893090093

`lt[n*A224326(n), n]`
-/

namespace A002243.P18154639081893090093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A224326 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A002243.P18154639081893090093

/-! ## A002243.P13497118080194221840

`eq[0, A224326(n+1)]+1`
-/

namespace A002243.P13497118080194221840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224326 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A002243.P13497118080194221840

/-! ## A002243.P3887856230892544481

`eq[floor(acot(n)), A025442(8*n+3)]`
-/

namespace A002243.P3887856230892544481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025442 (8 * n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002243.P3887856230892544481

/-! ## A002243.P16128766504291835295

`eq[A000007(n), A224326(n)]`
-/

namespace A002243.P16128766504291835295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224326 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002243.P16128766504291835295

/-! ## A002243.P9829113844686170904

`eq[A000038(n), A224326(n)]`
-/

namespace A002243.P9829113844686170904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224326 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002243.P9829113844686170904

/-!
# A002244: Numbers that are not the sum of 3 distinct nonzero triangular numbers.

The programs for A002244, there is no canonical definition to state claims against.
-/

/-! ## A002244.P1655141560125889972

`eq[A224326(n+1), A307597(n+1)]+1`
-/

namespace A002244.P1655141560125889972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224326 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A002244.P1655141560125889972

/-! ## A002244.P8582646939688254725

`eq[A224326(n)+A000007(n), A307597(n)]`
-/

namespace A002244.P8582646939688254725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224326 n + A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002244.P8582646939688254725

/-! ## A002244.P13151672596939808315

`eq[A224326(n)+A000038(n), A307597(n)]`
-/

namespace A002244.P13151672596939808315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224326 n + A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002244.P13151672596939808315

/-! ## A002244.P6600458288133888867

`lt[A224326(n), A307597(n)+A057427(n)]`
-/

namespace A002244.P6600458288133888867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224326 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n + A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A002244.P6600458288133888867

/-! ## A002244.P4661412011831101600

`eq[A307380(n+1)+A224326(n), A307597(n)]`
-/

namespace A002244.P4661412011831101600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307380 (n + 1) + A224326 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307597 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002244.P4661412011831101600

/-!
# A002246: a(1) = 3; for n > 1, a(n) = 4*phi(n); given a rational number r = p/q, where q>0, (p,q)=1, define its height to be max{|p|,q}; then a(n) = number of rational numbers of height n.

The programs for A002246, the canonical program `A002246.P240694436588019048` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002246 has offset 1).

The definition of A002246 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A002246.P16757873983549725526

`(4-C(2, n+2))*A000010(n+1)`
-/

namespace A002246.P16757873983549725526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - (Nat.choose 2 (n + 2) : ℤ)) * A000010 (n + 1)

end

end A002246.P16757873983549725526

namespace A002246

/-- `(4-C(2, n+2))*A000010(n+1)` -/
def P16757873983549725526.Spec : Prop :=
  ∀ n, P16757873983549725526.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P8740289238633913442

`Δ[a(n-1)+4*A000010(n)]` with `a(0)=0, a(1)=3`
-/

namespace A002246.P8740289238633913442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  f1 (n - 1) + 4 * A000010 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002246.P8740289238633913442

namespace A002246

/-- `Δ[a(n-1)+4*A000010(n)]` -/
def P8740289238633913442.Spec : Prop :=
  ∀ n, P8740289238633913442.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P484715448020442699

`A002618(n+1)*(round(n/(n+1))+3)/(n+1)`
-/

namespace A002246.P484715448020442699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002618 (n + 1) * (SequenceMachineLib.roundAway ((n : ℚ) / (n + 1 : ℚ)) + 3) : ℚ) / (n + 1 : ℚ)

end

end A002246.P484715448020442699

namespace A002246

/-- `A002618(n+1)*(round(n/(n+1))+3)/(n+1)` -/
def P484715448020442699.Spec : Prop :=
  ∀ n, P484715448020442699.a n = (A002246 (n + 1) : ℚ)

end A002246

/-! ## A002246.P8514506631892239960

`Δ[A100449(n)]-A000007(n)`
-/

namespace A002246.P8514506631892239960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100449 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000007 n

end

end A002246.P8514506631892239960

namespace A002246

/-- `Δ[A100449(n)]-A000007(n)` -/
def P8514506631892239960.Spec : Prop :=
  ∀ n, P8514506631892239960.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P11035171701293606623

`Δ[A100449(n)-A040000(n)]`
-/

namespace A002246.P11035171701293606623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100449 n - A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002246.P11035171701293606623

namespace A002246

/-- `Δ[A100449(n)-A040000(n)]` -/
def P11035171701293606623.Spec : Prop :=
  ∀ n, P11035171701293606623.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P11038666269022841302

`A000010(n+1)*A255176(n)`
-/

namespace A002246.P11038666269022841302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) * A255176 n

end

end A002246.P11038666269022841302

namespace A002246

/-- `A000010(n+1)*A255176(n)` -/
def P11038666269022841302.Spec : Prop :=
  ∀ n, P11038666269022841302.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P16542352687007806210

`Δ[A005728(n)]*(A057427(n)+3)`
-/

namespace A002246.P16542352687007806210
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (A057427 n + 3)

end

end A002246.P16542352687007806210

namespace A002246

/-- `Δ[A005728(n)]*(A057427(n)+3)` -/
def P16542352687007806210.Spec : Prop :=
  ∀ n, P16542352687007806210.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P1249112424257250084

`(2+A040000(n))*A000010(n+1)`
-/

namespace A002246.P1249112424257250084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 + A040000 n) * A000010 (n + 1)

end

end A002246.P1249112424257250084

namespace A002246

/-- `(2+A040000(n))*A000010(n+1)` -/
def P1249112424257250084.Spec : Prop :=
  ∀ n, P1249112424257250084.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P240694436588019048

`A000007(n)+2*A140434(n+1)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A002246

/-- `A000007(n)+2*A140434(n+1)` -/
def P240694436588019048.Spec : Prop :=
  ∀ n, P240694436588019048.a n = A002246 (n + 1)

theorem P240694436588019048.correct : P240694436588019048.Spec := by
  intro n
  simp only [A002246, Nat.add_sub_cancel]

end A002246

/-! ## A002246.P5909583424800772501

`(A157532(n+1)+1)*A000010(n+1)`
-/

namespace A002246.P5909583424800772501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A157532 (n + 1) + 1) * A000010 (n + 1)

end

end A002246.P5909583424800772501

namespace A002246

/-- `(A157532(n+1)+1)*A000010(n+1)` -/
def P5909583424800772501.Spec : Prop :=
  ∀ n, P5909583424800772501.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P17422981037340499667

`A140434(n+1)+2*A000010(n+1)`
-/

namespace A002246.P17422981037340499667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140434 (n + 1) + 2 * A000010 (n + 1)

end

end A002246.P17422981037340499667

namespace A002246

/-- `A140434(n+1)+2*A000010(n+1)` -/
def P17422981037340499667.Spec : Prop :=
  ∀ n, P17422981037340499667.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P1940476587007856400

`A319998(2*(n+1))+A140434(n+1)`
-/

namespace A002246.P1940476587007856400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319998 (2 * (n + 1)) + A140434 (n + 1)

end

end A002246.P1940476587007856400

namespace A002246

/-- `A319998(2*(n+1))+A140434(n+1)` -/
def P1940476587007856400.Spec : Prop :=
  ∀ n, P1940476587007856400.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P1835063275924844087

`(floor(atan(A046092(n)))+3)*A000010(n+1)`
-/

namespace A002246.P1835063275924844087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊Real.arctan (A046092 n : ℝ)⌋ + 3) * A000010 (n + 1)

end

end A002246.P1835063275924844087

namespace A002246

/-- `(floor(atan(A046092(n)))+3)*A000010(n+1)` -/
def P1835063275924844087.Spec : Prop :=
  ∀ n, P1835063275924844087.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P15256283402381618269

`(gcd(2, A000010(n+2))+2)*A000010(n+1)`
-/

namespace A002246.P15256283402381618269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000010 (n + 2)) + 2 : ℤ) * A000010 (n + 1)

end

end A002246.P15256283402381618269

namespace A002246

/-- `(gcd(2, A000010(n+2))+2)*A000010(n+1)` -/
def P15256283402381618269.Spec : Prop :=
  ∀ n, P15256283402381618269.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P9229379208714975775

`(A000032(C(2, n+2))+2)*A000010(n+1)`
-/

namespace A002246.P9229379208714975775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000032 (Nat.choose 2 (n + 2)) + 2) * A000010 (n + 1)

end

end A002246.P9229379208714975775

namespace A002246

/-- `(A000032(C(2, n+2))+2)*A000010(n+1)` -/
def P9229379208714975775.Spec : Prop :=
  ∀ n, P9229379208714975775.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P6235621393248940893

`4*A000010(A008683(a(n-1))+n+1)` with `a(0)=3`
-/

namespace A002246.P6235621393248940893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  4 * A000010 (A008683 (a (n - 1)).toNat + (n + 1 : ℤ)).toNat

end

end A002246.P6235621393248940893

namespace A002246

/-- `4*A000010(A008683(a(n-1))+n+1)` -/
def P6235621393248940893.Spec : Prop :=
  ∀ n, P6235621393248940893.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P13862410549137559533

`∑{d}[n+1, A004767(#-1)*A008683((n+1)/#)]`
-/

namespace A002246.P13862410549137559533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A004767 (d - 1) * A008683 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A002246.P13862410549137559533

namespace A002246

/-- `∑{d}[n+1, A004767(#-1)*A008683((n+1)/#)]` -/
def P13862410549137559533.Spec : Prop :=
  ∀ n, P13862410549137559533.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P2139901886058451170

`(A020639(A004277(n))+2)*A000010(n+1)`
-/

namespace A002246.P2139901886058451170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020639 (A004277 n).toNat + 2) * A000010 (n + 1)

end

end A002246.P2139901886058451170

namespace A002246

/-- `(A020639(A004277(n))+2)*A000010(n+1)` -/
def P2139901886058451170.Spec : Prop :=
  ∀ n, P2139901886058451170.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P966189461401057302

`(A020639(A008458(n))+2)*A000010(n+1)`
-/

namespace A002246.P966189461401057302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020639 (A008458 n).toNat + 2) * A000010 (n + 1)

end

end A002246.P966189461401057302

namespace A002246

/-- `(A020639(A008458(n))+2)*A000010(n+1)` -/
def P966189461401057302.Spec : Prop :=
  ∀ n, P966189461401057302.a n = A002246 (n + 1)

end A002246

/-! ## A002246.P12910802203162585999

`(A020639(A008574(n))+2)*A000010(n+1)`
-/

namespace A002246.P12910802203162585999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A020639 (A008574 n).toNat + 2) * A000010 (n + 1)

end

end A002246.P12910802203162585999

namespace A002246

/-- `(A020639(A008574(n))+2)*A000010(n+1)` -/
def P12910802203162585999.Spec : Prop :=
  ∀ n, P12910802203162585999.a n = A002246 (n + 1)

end A002246

/-!
# A002247: A (6,2)-sequence.

The programs for A002247, there is no canonical definition to state claims against.
-/

/-! ## A002247.P3027502605409284418

`A008723(A008831(n+1)+9)`
-/

namespace A002247.P3027502605409284418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008723 (A008831 (n + 1) + 9).toNat

end

end A002247.P3027502605409284418

/-!
# A002248: Number of points on y^2 + xy = x^3 + x^2 + x over GF(2^n).

The programs for A002248, the canonical program `A002248.P10819311282227729342` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002248 has offset 1).

The definition of A002248 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002248.P4356844486958622514

`ogf((2-4x^2)/(1-4x+7x^2-8x^3+4x^4))`
-/

namespace A002248.P4356844486958622514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -4] [1, -4, 7, -8, 4] n

end

end A002248.P4356844486958622514

namespace A002248

/-- `ogf((2-4x^2)/(1-4x+7x^2-8x^3+4x^4))` -/
def P4356844486958622514.Spec : Prop :=
  ∀ n, P4356844486958622514.a n = A002248 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4356844486958622514.correct : P4356844486958622514.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002248, Nat.add_sub_cancel, A002248.P4356844486958622514.a, A002248.P10819311282227729342.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002248

/-! ## A002248.P10819311282227729342

`4*a(n-1)-7*a(n-2)+8*a(n-3)-4*a(n-4)` with `a(0)=2, a(1)=8, a(2)=14, a(3)=16`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002248

/-- `4*a(n-1)-7*a(n-2)+8*a(n-3)-4*a(n-4)` -/
def P10819311282227729342.Spec : Prop :=
  ∀ n, P10819311282227729342.a n = A002248 (n + 1)

theorem P10819311282227729342.correct : P10819311282227729342.Spec := by
  intro n
  simp only [A002248, Nat.add_sub_cancel]

end A002248

/-! ## A002248.P11996102916578045219

`2*A215458(1+n)`
-/

namespace A002248.P11996102916578045219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A215458 (1 + n)

end

end A002248.P11996102916578045219

namespace A002248

/-- `2*A215458(1+n)` -/
def P11996102916578045219.Spec : Prop :=
  ∀ n, P11996102916578045219.a n = A002248 (n + 1)

end A002248

/-! ## A002248.P2948816342131745394

`2*(A105579(n)+2^n-1)`
-/

namespace A002248.P2948816342131745394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A105579 n + ((2 ^ n : ℤ) - 1))

end

end A002248.P2948816342131745394

namespace A002248

/-- `2*(A105579(n)+2^n-1)` -/
def P2948816342131745394.Spec : Prop :=
  ∀ n, P2948816342131745394.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2948816342131745394.correct : P2948816342131745394.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P2948816342131745394.a, A002248.P10819311282227729342.a] [A105579, A105579.P4170235721536417545.a]

end A002248

/-! ## A002248.P10183015875569977226

`A048578(n)-A002249(n+1)`
-/

namespace A002248.P10183015875569977226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048578 n - A002249 (n + 1)

end

end A002248.P10183015875569977226

namespace A002248

/-- `A048578(n)-A002249(n+1)` -/
def P10183015875569977226.Spec : Prop :=
  ∀ n, P10183015875569977226.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10183015875569977226.correct : P10183015875569977226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P10183015875569977226.a, A002248.P10819311282227729342.a] [A002249, A002249.P8449786654288110356.a, A048578, A048578.P13686089786535013419.a]

end A002248

/-! ## A002248.P9838014731737599481

`A215458(n+1)+A215458(n+1)`
-/

namespace A002248.P9838014731737599481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215458 (n + 1) + A215458 (n + 1)

end

end A002248.P9838014731737599481

namespace A002248

/-- `A215458(n+1)+A215458(n+1)` -/
def P9838014731737599481.Spec : Prop :=
  ∀ n, P9838014731737599481.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9838014731737599481.correct : P9838014731737599481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P9838014731737599481.a, A002248.P10819311282227729342.a] [A215458, A215458.P5573742734780270137.a]

end A002248

/-! ## A002248.P14490052568247139383

`A000051(n+1)-A002249(n+1)`
-/

namespace A002248.P14490052568247139383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 1) - A002249 (n + 1)

end

end A002248.P14490052568247139383

namespace A002248

/-- `A000051(n+1)-A002249(n+1)` -/
def P14490052568247139383.Spec : Prop :=
  ∀ n, P14490052568247139383.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14490052568247139383.correct : P14490052568247139383.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P14490052568247139383.a, A002248.P10819311282227729342.a] [A000051, A000051.P14067217022188782580.a, A002249, A002249.P8449786654288110356.a]

end A002248

/-! ## A002248.P971283843264484263

`∑[A000079(n)]+2-A002249(n+1)`
-/

namespace A002248.P971283843264484263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A002249 (n + 1))

end

end A002248.P971283843264484263

namespace A002248

/-- `∑[A000079(n)]+2-A002249(n+1)` -/
def P971283843264484263.Spec : Prop :=
  ∀ n, P971283843264484263.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P971283843264484263.correct : P971283843264484263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P971283843264484263.f1, A002248.P971283843264484263.a, A002248.P10819311282227729342.a] [A000079, A000079.P10855139691139572931.a, A002249, A002249.P8449786654288110356.a]

end A002248

/-! ## A002248.P4440511003422371035

`A000079(n+1)+1-A002249(n+1)`
-/

namespace A002248.P4440511003422371035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) + (1 - A002249 (n + 1))

end

end A002248.P4440511003422371035

namespace A002248

/-- `A000079(n+1)+1-A002249(n+1)` -/
def P4440511003422371035.Spec : Prop :=
  ∀ n, P4440511003422371035.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4440511003422371035.correct : P4440511003422371035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P4440511003422371035.a, A002248.P10819311282227729342.a] [A000079, A000079.P10855139691139572931.a, A002249, A002249.P8449786654288110356.a]

end A002248

/-! ## A002248.P15282371955900263449

`A048578(n)-A002249(n)-Δ[A002249(n)]`
-/

namespace A002248.P15282371955900263449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002249 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048578 n - A002249 n - (f1 (n + 1) - f1 n)

end

end A002248.P15282371955900263449

namespace A002248

/-- `A048578(n)-A002249(n)-Δ[A002249(n)]` -/
def P15282371955900263449.Spec : Prop :=
  ∀ n, P15282371955900263449.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15282371955900263449.correct : P15282371955900263449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P15282371955900263449.f1, A002248.P15282371955900263449.a, A002248.P10819311282227729342.a] [A002249, A002249.P8449786654288110356.a, A048578, A048578.P13686089786535013419.a]

end A002248

/-! ## A002248.P16422444046723049315

`A002249(n+1)+A048635(n+1)+A002249(n+1)`
-/

namespace A002248.P16422444046723049315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002249 (n + 1) + (A048635 (n + 1) + A002249 (n + 1))

end

end A002248.P16422444046723049315

namespace A002248

/-- `A002249(n+1)+A048635(n+1)+A002249(n+1)` -/
def P16422444046723049315.Spec : Prop :=
  ∀ n, P16422444046723049315.a n = A002248 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16422444046723049315.correct : P16422444046723049315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002248] [A002248.P16422444046723049315.a, A002248.P10819311282227729342.a] [A002249, A002249.P8449786654288110356.a, A048635, A048635.P7304203680119451702.a]

end A002248

/-!
# A002249: a(n) = a(n-1) - 2*a(n-2) with a(0) = 2, a(1) = 1.

The programs for A002249, the canonical program `A002249.P8449786654288110356` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002249 has offset 0).

The definition of A002249 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)-2*a(n-2)` (program `A002249.P8449786654288110356`, by `A002249.P8449786654288110356.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002249.P11503677030199042086

`ogf((2-x)/(1-x+2x^2))`
-/

namespace A002249.P11503677030199042086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1] [1, -1, 2] n

end

end A002249.P11503677030199042086

namespace A002249

/-- `ogf((2-x)/(1-x+2x^2))` -/
def P11503677030199042086.Spec : Prop :=
  ∀ n, P11503677030199042086.a n = A002249 n

/-- Found by the tactic `generating_function`. -/
theorem P11503677030199042086.correct : P11503677030199042086.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002249, Nat.add_sub_cancel, A002249.P11503677030199042086.a, A002249.P8449786654288110356.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002249

/-! ## A002249.P8449786654288110356

`a(n-1)-2*a(n-2)` with `a(0)=2, a(1)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002249

/-- `a(n-1)-2*a(n-2)` -/
def P8449786654288110356.Spec : Prop :=
  ∀ n, P8449786654288110356.a n = A002249 n

theorem P8449786654288110356.correct : P8449786654288110356.Spec := by
  intro n
  simp only [A002249]

end A002249

/-! ## A002249.P7104968304951066806

`(-1)^n*(2*A110512(n)-A001607(n))`
-/

namespace A002249.P7104968304951066806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (2 * A110512 n - A001607 n)

end

end A002249.P7104968304951066806

namespace A002249

/-- `(-1)^n*(2*A110512(n)-A001607(n))` -/
def P7104968304951066806.Spec : Prop :=
  ∀ n, P7104968304951066806.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7104968304951066806.correct : P7104968304951066806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P7104968304951066806.a, A002249.P8449786654288110356.a] [A001607, A001607.P10841151072452066061.a, A110512, A110512.P2242454992035774943.a]

end A002249

/-! ## A002249.P14733090587333453605

`(A107920(n+1)+2*A107920(n+2)-A107920(n+3))/2`
-/

namespace A002249.P14733090587333453605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107920 (n + 1) + 2 * A107920 (n + 2) - A107920 (n + 3) : ℚ) / 2

end

end A002249.P14733090587333453605

namespace A002249

/-- `(A107920(n+1)+2*A107920(n+2)-A107920(n+3))/2` -/
def P14733090587333453605.Spec : Prop :=
  ∀ n, P14733090587333453605.a n = (A002249 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14733090587333453605.correct : P14733090587333453605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P14733090587333453605.a, A002249.P8449786654288110356.a] [A107920, A107920.P1612071859933460530.a]

end A002249

/-! ## A002249.P9665524604875512786

`a(n-1)-(a(n-2)+a(n-2))` with `a(0)=2, a(1)=1`
-/

namespace A002249.P9665524604875512786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  a (n - 1) - (a (n - 2) + a (n - 2))

end

end A002249.P9665524604875512786

namespace A002249

/-- `a(n-1)-(a(n-2)+a(n-2))` -/
def P9665524604875512786.Spec : Prop :=
  ∀ n, P9665524604875512786.a n = A002249 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9665524604875512786.correct : P9665524604875512786.Spec := by
  intro n
  simp only [A002249, Nat.add_sub_cancel, A002249.P9665524604875512786.a, A002249.P8449786654288110356.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A002249

/-! ## A002249.P4122117250525934170

`a(n-1)-a(n-2)-a(n-2)` with `a(0)=2, a(1)=1`
-/

namespace A002249.P4122117250525934170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1] fun n a =>
  a (n - 1) - a (n - 2) - a (n - 2)

end

end A002249.P4122117250525934170

namespace A002249

/-- `a(n-1)-a(n-2)-a(n-2)` -/
def P4122117250525934170.Spec : Prop :=
  ∀ n, P4122117250525934170.a n = A002249 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4122117250525934170.correct : P4122117250525934170.Spec := by
  intro n
  simp only [A002249, Nat.add_sub_cancel, A002249.P4122117250525934170.a, A002249.P8449786654288110356.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A002249

/-! ## A002249.P13355349935731431006

`Δ[A105579(n)]`
-/

namespace A002249.P13355349935731431006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105579 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002249.P13355349935731431006

namespace A002249

/-- `Δ[A105579(n)]` -/
def P13355349935731431006.Spec : Prop :=
  ∀ n, P13355349935731431006.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13355349935731431006.correct : P13355349935731431006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P13355349935731431006.f1, A002249.P13355349935731431006.a, A002249.P8449786654288110356.a] [A105579, A105579.P4170235721536417545.a]

end A002249

/-! ## A002249.P15297558150576114814

`Δ[-A105225(n)]`
-/

namespace A002249.P15297558150576114814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A105225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002249.P15297558150576114814

namespace A002249

/-- `Δ[-A105225(n)]` -/
def P15297558150576114814.Spec : Prop :=
  ∀ n, P15297558150576114814.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15297558150576114814.correct : P15297558150576114814.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P15297558150576114814.f1, A002249.P15297558150576114814.a, A002249.P8449786654288110356.a] [A105225, A105225.P189293686482375148.a]

end A002249

/-! ## A002249.P7172411977795916599

`Δ[Δ[A105225(n+1)/2]]`
-/

namespace A002249.P7172411977795916599
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105225 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002249.P7172411977795916599

namespace A002249

/-- `Δ[Δ[A105225(n+1)/2]]` -/
def P7172411977795916599.Spec : Prop :=
  ∀ n, P7172411977795916599.a n = (A002249 n : ℚ)

end A002249

/-! ## A002249.P16068262293280775517

`A078020(n)+∑[A078020(n)]`
-/

namespace A002249.P16068262293280775517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078020 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078020 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002249.P16068262293280775517

namespace A002249

/-- `A078020(n)+∑[A078020(n)]` -/
def P16068262293280775517.Spec : Prop :=
  ∀ n, P16068262293280775517.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16068262293280775517.correct : P16068262293280775517.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P16068262293280775517.f1, A002249.P16068262293280775517.a, A002249.P8449786654288110356.a] [A078020, A078020.P7054773901734507042.a]

end A002249

/-! ## A002249.P962526315398645955

`A107920(n+1)+A078020(n)`
-/

namespace A002249.P962526315398645955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107920 (n + 1) + A078020 n

end

end A002249.P962526315398645955

namespace A002249

/-- `A107920(n+1)+A078020(n)` -/
def P962526315398645955.Spec : Prop :=
  ∀ n, P962526315398645955.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P962526315398645955.correct : P962526315398645955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P962526315398645955.a, A002249.P8449786654288110356.a] [A078020, A078020.P7054773901734507042.a, A107920, A107920.P1612071859933460530.a]

end A002249

/-! ## A002249.P13115350299476836133

`A105225(n)-A105225(n+1)`
-/

namespace A002249.P13115350299476836133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105225 n - A105225 (n + 1)

end

end A002249.P13115350299476836133

namespace A002249

/-- `A105225(n)-A105225(n+1)` -/
def P13115350299476836133.Spec : Prop :=
  ∀ n, P13115350299476836133.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13115350299476836133.correct : P13115350299476836133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P13115350299476836133.a, A002249.P8449786654288110356.a] [A105225, A105225.P189293686482375148.a]

end A002249

/-! ## A002249.P5673401837306902437

`A105579(n+1)-A105579(n)`
-/

namespace A002249.P5673401837306902437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105579 (n + 1) - A105579 n

end

end A002249.P5673401837306902437

namespace A002249

/-- `A105579(n+1)-A105579(n)` -/
def P5673401837306902437.Spec : Prop :=
  ∀ n, P5673401837306902437.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5673401837306902437.correct : P5673401837306902437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P5673401837306902437.a, A002249.P8449786654288110356.a] [A105579, A105579.P4170235721536417545.a]

end A002249

/-! ## A002249.P16838055700115025736

`A105578(n)-A105578(n+3)`
-/

namespace A002249.P16838055700115025736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105578 n - A105578 (n + 3)

end

end A002249.P16838055700115025736

namespace A002249

/-- `A105578(n)-A105578(n+3)` -/
def P16838055700115025736.Spec : Prop :=
  ∀ n, P16838055700115025736.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16838055700115025736.correct : P16838055700115025736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P16838055700115025736.a, A002249.P8449786654288110356.a] [A105578, A105578.P12844340327487295390.a]

end A002249

/-! ## A002249.P16633084838604691717

`A107920(n+1)+Δ[A107920(n)]`
-/

namespace A002249.P16633084838604691717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107920 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107920 (n + 1) + (f1 (n + 1) - f1 n)

end

end A002249.P16633084838604691717

namespace A002249

/-- `A107920(n+1)+Δ[A107920(n)]` -/
def P16633084838604691717.Spec : Prop :=
  ∀ n, P16633084838604691717.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16633084838604691717.correct : P16633084838604691717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P16633084838604691717.f1, A002249.P16633084838604691717.a, A002249.P8449786654288110356.a] [A107920, A107920.P1612071859933460530.a]

end A002249

/-! ## A002249.P7389019272606667716

`2*A078020(n)-Δ[A105578(n)]`
-/

namespace A002249.P7389019272606667716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105578 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078020 n - (f1 (n + 1) - f1 n)

end

end A002249.P7389019272606667716

namespace A002249

/-- `2*A078020(n)-Δ[A105578(n)]` -/
def P7389019272606667716.Spec : Prop :=
  ∀ n, P7389019272606667716.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7389019272606667716.correct : P7389019272606667716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P7389019272606667716.f1, A002249.P7389019272606667716.a, A002249.P8449786654288110356.a] [A078020, A078020.P7054773901734507042.a, A105578, A105578.P12844340327487295390.a]

end A002249

/-! ## A002249.P6459480706951730578

`Δ[-(A105578(n)+A078020(n+1))]`
-/

namespace A002249.P6459480706951730578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A105578 n + A078020 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002249.P6459480706951730578

namespace A002249

/-- `Δ[-(A105578(n)+A078020(n+1))]` -/
def P6459480706951730578.Spec : Prop :=
  ∀ n, P6459480706951730578.a n = A002249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6459480706951730578.correct : P6459480706951730578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P6459480706951730578.f1, A002249.P6459480706951730578.a, A002249.P8449786654288110356.a] [A078020, A078020.P7054773901734507042.a, A105578, A105578.P12844340327487295390.a]

end A002249

/-! ## A002249.P16909107821594614816

`(A107920(n+1)-A167433(n+1))/2`
-/

namespace A002249.P16909107821594614816
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107920 (n + 1) - A167433 (n + 1) : ℚ) / 2

end

end A002249.P16909107821594614816

namespace A002249

/-- `(A107920(n+1)-A167433(n+1))/2` -/
def P16909107821594614816.Spec : Prop :=
  ∀ n, P16909107821594614816.a n = (A002249 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16909107821594614816.correct : P16909107821594614816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002249] [A002249.P16909107821594614816.a, A002249.P8449786654288110356.a] [A107920, A107920.P1612071859933460530.a, A167433, A167433.P13464093342049053221.a]

end A002249

/-! ## A002249.P5345903654818952790

`∑{#}[n, (-1)^(n-#)*C(n, #)*A247563(#)]`
-/

namespace A002249.P5345903654818952790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A247563 k : ℚ)

end

end A002249.P5345903654818952790

namespace A002249

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A247563(#)]` -/
def P5345903654818952790.Spec : Prop :=
  ∀ n, P5345903654818952790.a n = (A002249 n : ℚ)

end A002249

/-!
# A002250: a(n) = 4^n - 2*3^n.

The programs for A002250, the canonical program `A002250.P15900526212734195691` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002250 has offset 0).

The definition of A002250 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^n-2*3^n` (program `A002250.P15900526212734195691`, by `A002250.P15900526212734195691.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002250.P6473190715695250547

`ogf((-1+5x)/(1-7x+12x^2))`
-/

namespace A002250.P6473190715695250547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 5] [1, -7, 12] n

end

end A002250.P6473190715695250547

namespace A002250

/-- `ogf((-1+5x)/(1-7x+12x^2))` -/
def P6473190715695250547.Spec : Prop :=
  ∀ n, P6473190715695250547.a n = A002250 n

/-- Found by the tactic `generating_function`. -/
theorem P6473190715695250547.correct : P6473190715695250547.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002250, Nat.add_sub_cancel, A002250.P6473190715695250547.a, A002250.P15900526212734195691.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A002250

/-! ## A002250.P15900526212734195691

`4^n-2*3^n`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002250

/-- `4^n-2*3^n` -/
def P15900526212734195691.Spec : Prop :=
  ∀ n, P15900526212734195691.a n = A002250 n

theorem P15900526212734195691.correct : P15900526212734195691.Spec := by
  intro n
  simp only [A002250]

end A002250

/-! ## A002250.P238333660425774728

`7*a(n-1)-12*a(n-2)` with `a(0)=-1, a(1)=-2`
-/

namespace A002250.P238333660425774728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, -2] fun n a =>
  7 * a (n - 1) - 12 * a (n - 2)

end

end A002250.P238333660425774728

namespace A002250

/-- `7*a(n-1)-12*a(n-2)` -/
def P238333660425774728.Spec : Prop :=
  ∀ n, P238333660425774728.a n = A002250 n

/-- Found by the tactic `recursion_induction`. -/
theorem P238333660425774728.correct : P238333660425774728.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002250, Nat.add_sub_cancel, A002250.P238333660425774728.a, A002250.P15900526212734195691.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002250, Nat.add_sub_cancel, A002250.P238333660425774728.a, A002250.P15900526212734195691.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002250

/-! ## A002250.P7350599345282589931

`∑{#}[n, C(n, #)*A003063(#+1)]`
-/

namespace A002250.P7350599345282589931
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A003063 (k + 1)

end

end A002250.P7350599345282589931

namespace A002250

/-- `∑{#}[n, C(n, #)*A003063(#+1)]` -/
def P7350599345282589931.Spec : Prop :=
  ∀ n, P7350599345282589931.a n = A002250 n

end A002250

/-! ## A002250.P9936381894917169999

`Δ[A002450(n)-3^n]`
-/

namespace A002250.P9936381894917169999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002450 n - (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002250.P9936381894917169999

namespace A002250

/-- `Δ[A002450(n)-3^n]` -/
def P9936381894917169999.Spec : Prop :=
  ∀ n, P9936381894917169999.a n = A002250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9936381894917169999.correct : P9936381894917169999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P9936381894917169999.f1, A002250.P9936381894917169999.a, A002250.P15900526212734195691.a] [A002450, A002450.P11965591501849022414.a]

end A002250

/-! ## A002250.P7090998709804950752

`Δ[A163834(n)-3^n]`
-/

namespace A002250.P7090998709804950752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163834 n - (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002250.P7090998709804950752

namespace A002250

/-- `Δ[A163834(n)-3^n]` -/
def P7090998709804950752.Spec : Prop :=
  ∀ n, P7090998709804950752.a n = A002250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7090998709804950752.correct : P7090998709804950752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P7090998709804950752.f1, A002250.P7090998709804950752.a, A002250.P15900526212734195691.a] [A163834, A163834.P1451913190177672379.a]

end A002250

/-! ## A002250.P16582926029217347755

`Δ[A163868(n)-3^n]`
-/

namespace A002250.P16582926029217347755
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163868 n - (3 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002250.P16582926029217347755

namespace A002250

/-- `Δ[A163868(n)-3^n]` -/
def P16582926029217347755.Spec : Prop :=
  ∀ n, P16582926029217347755.a n = A002250 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16582926029217347755.correct : P16582926029217347755.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P16582926029217347755.f1, A002250.P16582926029217347755.a, A002250.P15900526212734195691.a] [A163868, A163868.P9811514758966808677.a]

end A002250

/-! ## A002250.P18109155487220032186

`Δ[A001045(2*n)-A000244(n)]`
-/

namespace A002250.P18109155487220032186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (2 * n) - A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002250.P18109155487220032186

namespace A002250

/-- `Δ[A001045(2*n)-A000244(n)]` -/
def P18109155487220032186.Spec : Prop :=
  ∀ n, P18109155487220032186.a n = A002250 n

end A002250

/-! ## A002250.P13159980887528923881

`(2*A000079(n)²-A003946(n+1))/2`
-/

namespace A002250.P13159980887528923881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000079 n ^ 2 - A003946 (n + 1) : ℚ) / 2

end

end A002250.P13159980887528923881

namespace A002250

/-- `(2*A000079(n)²-A003946(n+1))/2` -/
def P13159980887528923881.Spec : Prop :=
  ∀ n, P13159980887528923881.a n = (A002250 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13159980887528923881.correct : P13159980887528923881.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P13159980887528923881.a, A002250.P15900526212734195691.a] [A000079, A000079.P10855139691139572931.a, A003946, A003946.P16906267465822723131.a]

end A002250

/-! ## A002250.P15490655637411722560

`(A000079(2*n+1)-A003946(n+1))/2`
-/

namespace A002250.P15490655637411722560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n + 1) - A003946 (n + 1) : ℚ) / 2

end

end A002250.P15490655637411722560

namespace A002250

/-- `(A000079(2*n+1)-A003946(n+1))/2` -/
def P15490655637411722560.Spec : Prop :=
  ∀ n, P15490655637411722560.a n = (A002250 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15490655637411722560.correct : P15490655637411722560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P15490655637411722560.a, A002250.P15900526212734195691.a] [A000079, A000079.P10855139691139572931.a, A003946, A003946.P16906267465822723131.a]

end A002250

/-! ## A002250.P11804881747515422552

`(A155559(2*n+1)-A003946(n+1))/2`
-/

namespace A002250.P11804881747515422552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155559 (2 * n + 1) - A003946 (n + 1) : ℚ) / 2

end

end A002250.P11804881747515422552

namespace A002250

/-- `(A155559(2*n+1)-A003946(n+1))/2` -/
def P11804881747515422552.Spec : Prop :=
  ∀ n, P11804881747515422552.a n = (A002250 n : ℚ)

end A002250

/-! ## A002250.P10521187037220201614

`(2*A000079(n)²-A162766(2*n+1))/2`
-/

namespace A002250.P10521187037220201614
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000079 n ^ 2 - A162766 (2 * n + 1) : ℚ) / 2

end

end A002250.P10521187037220201614

namespace A002250

/-- `(2*A000079(n)²-A162766(2*n+1))/2` -/
def P10521187037220201614.Spec : Prop :=
  ∀ n, P10521187037220201614.a n = (A002250 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10521187037220201614.correct : P10521187037220201614.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P10521187037220201614.a, A002250.P15900526212734195691.a] [A000079, A000079.P10855139691139572931.a, A162766, A162766.P11281384142803682103.a]

end A002250

/-! ## A002250.P14692913700132719283

`(2*A000079(n)²-A166552(2*(n+1)))/2`
-/

namespace A002250.P14692913700132719283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A000079 n ^ 2 - A166552 (2 * (n + 1)) : ℚ) / 2

end

end A002250.P14692913700132719283

namespace A002250

/-- `(2*A000079(n)²-A166552(2*(n+1)))/2` -/
def P14692913700132719283.Spec : Prop :=
  ∀ n, P14692913700132719283.a n = (A002250 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14692913700132719283.correct : P14692913700132719283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P14692913700132719283.a, A002250.P15900526212734195691.a] [A000079, A000079.P10855139691139572931.a, A166552, A166552.P11253070480868410150.a]

end A002250

/-! ## A002250.P6815825234900159018

`(A000079(2*n+1)-A162766(2*n+1))/2`
-/

namespace A002250.P6815825234900159018
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n + 1) - A162766 (2 * n + 1) : ℚ) / 2

end

end A002250.P6815825234900159018

namespace A002250

/-- `(A000079(2*n+1)-A162766(2*n+1))/2` -/
def P6815825234900159018.Spec : Prop :=
  ∀ n, P6815825234900159018.a n = (A002250 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6815825234900159018.correct : P6815825234900159018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P6815825234900159018.a, A002250.P15900526212734195691.a] [A000079, A000079.P10855139691139572931.a, A162766, A162766.P11281384142803682103.a]

end A002250

/-! ## A002250.P14886066253469076313

`(A000079(2*n+1)-A166552(2*(n+1)))/2`
-/

namespace A002250.P14886066253469076313
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n + 1) - A166552 (2 * (n + 1)) : ℚ) / 2

end

end A002250.P14886066253469076313

namespace A002250

/-- `(A000079(2*n+1)-A166552(2*(n+1)))/2` -/
def P14886066253469076313.Spec : Prop :=
  ∀ n, P14886066253469076313.a n = (A002250 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14886066253469076313.correct : P14886066253469076313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002250] [A002250.P14886066253469076313.a, A002250.P15900526212734195691.a] [A000079, A000079.P10855139691139572931.a, A166552, A166552.P11253070480868410150.a]

end A002250

/-! ## A002250.P16815774620510754120

`Δ[A000975(2*n+1)-Δ[A036557(2*n+1)]]`
-/

namespace A002250.P16815774620510754120
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036557 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000975 (2 * n + 1) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002250.P16815774620510754120

namespace A002250

/-- `Δ[A000975(2*n+1)-Δ[A036557(2*n+1)]]` -/
def P16815774620510754120.Spec : Prop :=
  ∀ n, P16815774620510754120.a n = A002250 n

end A002250

/-!
# A002251: Start with the nonnegative integers; then swap L(k) and U(k) for all k >= 1, where L = A000201, U = A001950 (lower and upper Wythoff sequences).

The programs for A002251, the canonical program `A002251.P8899938186717577679` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002251 has offset 0).

The definition of A002251 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A019444, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A002251.P8899938186717577679

`A019444(n+1)-1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A002251

/-- `A019444(n+1)-1` -/
def P8899938186717577679.Spec : Prop :=
  ∀ n, P8899938186717577679.a n = A002251 n

theorem P8899938186717577679.correct : P8899938186717577679.Spec := by
  intro n
  simp only [A002251]

end A002251

/-! ## A002251.P1733685414681052671

`Δ[floor(n/ϕ)*n]`
-/

namespace A002251.P1733685414681052671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋ * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002251.P1733685414681052671

namespace A002251

/-- `Δ[floor(n/ϕ)*n]` -/
def P1733685414681052671.Spec : Prop :=
  ∀ n, P1733685414681052671.a n = A002251 n

end A002251

/-! ## A002251.P541037990494786280

`row(C(Δ[ceil(n/ϕ)*n], 2))`
-/

namespace A002251.P541037990494786280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉ * (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (f1 (n + 1) - f1 n).toNat 2)

end

end A002251.P541037990494786280

namespace A002251

/-- `row(C(Δ[ceil(n/ϕ)*n], 2))` -/
def P541037990494786280.Spec : Prop :=
  ∀ n, (P541037990494786280.a n : ℤ) = A002251 n

end A002251

/-! ## A002251.P12285578769197193604

`Δ[ceil(n/ϕ)*n]-Δ[ceil(n/ϕ)]!`
-/

namespace A002251.P12285578769197193604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉ * (n : ℤ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (Nat.factorial (f2 (n + 1) - f2 n).toNat : ℤ)

end

end A002251.P12285578769197193604

namespace A002251

/-- `Δ[ceil(n/ϕ)*n]-Δ[ceil(n/ϕ)]!` -/
def P12285578769197193604.Spec : Prop :=
  ∀ n, P12285578769197193604.a n = A002251 n

end A002251

/-! ## A002251.P2943116806286570685

`A000027(Δ[n*ceil(n/ϕ)])-1`
-/

namespace A002251.P2943116806286570685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (f1 (n + 1) - f1 n).toNat - 1

end

end A002251.P2943116806286570685

namespace A002251

/-- `A000027(Δ[n*ceil(n/ϕ)])-1` -/
def P2943116806286570685.Spec : Prop :=
  ∀ n, P2943116806286570685.a n = A002251 n

end A002251

/-! ## A002251.P10894688870396773257

`A005206(n)+n*A096270(n)`
-/

namespace A002251.P10894688870396773257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 n + (n : ℤ) * A096270 n

end

end A002251.P10894688870396773257

namespace A002251

/-- `A005206(n)+n*A096270(n)` -/
def P10894688870396773257.Spec : Prop :=
  ∀ n, P10894688870396773257.a n = A002251 n

end A002251

/-! ## A002251.P667418187328063112

`A005206(n)+n*A114986(n)`
-/

namespace A002251.P667418187328063112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 n + (n : ℤ) * A114986 n

end

end A002251.P667418187328063112

namespace A002251

/-- `A005206(n)+n*A114986(n)` -/
def P667418187328063112.Spec : Prop :=
  ∀ n, P667418187328063112.a n = A002251 n

end A002251

/-! ## A002251.P907498763685624497

`A293688(n)-n*A060143(n)`
-/

namespace A002251.P907498763685624497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293688 n - (n : ℤ) * A060143 n

end

end A002251.P907498763685624497

namespace A002251

/-- `A293688(n)-n*A060143(n)` -/
def P907498763685624497.Spec : Prop :=
  ∀ n, P907498763685624497.a n = A002251 n

end A002251

/-! ## A002251.P12070451999741272892

`A005206(n)+n*char[A000201(n+1)]`
-/

namespace A002251.P12070451999741272892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 n + ((n * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ)

end

end A002251.P12070451999741272892

namespace A002251

/-- `A005206(n)+n*char[A000201(n+1)]` -/
def P12070451999741272892.Spec : Prop :=
  ∀ n, P12070451999741272892.a n = A002251 n

end A002251

/-! ## A002251.P17398864928319343868

`A001478(n+1)+A019444(n+1)+n`
-/

namespace A002251.P17398864928319343868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A019444 (n + 1) + (n : ℤ))

end

end A002251.P17398864928319343868

namespace A002251

/-- `A001478(n+1)+A019444(n+1)+n` -/
def P17398864928319343868.Spec : Prop :=
  ∀ n, P17398864928319343868.a n = A002251 n

/-- Found by the tactic `unfold_references`. -/
theorem P17398864928319343868.correct : P17398864928319343868.Spec := by
  intro n
  simp only [A002251, Nat.add_sub_cancel, A002251.P17398864928319343868.a, A002251.P8899938186717577679.a, A001478, A001478.P11279598861711037921.a, A019444, A019444.P809029338349565677.f1, A019444.P809029338349565677.a, A114986, A114986.P15200504815217216274.f1, A114986.P15200504815217216274.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A002251

/-! ## A002251.P292678176323118536

`A022342(n+1)-n*char[A001950(n+1)]`
-/

namespace A002251.P292678176323118536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022342 (n + 1) - ((n * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ)

end

end A002251.P292678176323118536

namespace A002251

/-- `A022342(n+1)-n*char[A001950(n+1)]` -/
def P292678176323118536.Spec : Prop :=
  ∀ n, P292678176323118536.a n = A002251 n

end A002251

/-! ## A002251.P815114802710572518

`A060143(n+1)+n*A189479(n+2)`
-/

namespace A002251.P815114802710572518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (n + 1) + (n : ℤ) * A189479 (n + 2)

end

end A002251.P815114802710572518

namespace A002251

/-- `A060143(n+1)+n*A189479(n+2)` -/
def P815114802710572518.Spec : Prop :=
  ∀ n, P815114802710572518.a n = A002251 n

end A002251

/-! ## A002251.P11054913102578398557

`A023443(A019444(n+1))`
-/

namespace A002251.P11054913102578398557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A019444 (n + 1)).toNat

end

end A002251.P11054913102578398557

namespace A002251

/-- `A023443(A019444(n+1))` -/
def P11054913102578398557.Spec : Prop :=
  ∀ n, P11054913102578398557.a n = A002251 n

end A002251

/-! ## A002251.P6367593462551853512

`A001950(A026242(A026355(n+1)))-(n+2)`
-/

namespace A002251.P6367593462551853512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A026242 (A026355 (n + 1)).toNat).toNat - (n + 2 : ℤ)

end

end A002251.P6367593462551853512

namespace A002251

/-- `A001950(A026242(A026355(n+1)))-(n+2)` -/
def P6367593462551853512.Spec : Prop :=
  ∀ n, P6367593462551853512.a n = A002251 n

end A002251

/-! ## A002251.P6145619089032823439

`A001950(A026242(A099267(n+1)))-(n+2)`
-/

namespace A002251.P6145619089032823439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001950 (A026242 (A099267 (n + 1)).toNat).toNat - (n + 2 : ℤ)

end

end A002251.P6145619089032823439

namespace A002251

/-- `A001950(A026242(A099267(n+1)))-(n+2)` -/
def P6145619089032823439.Spec : Prop :=
  ∀ n, P6145619089032823439.a n = A002251 n

end A002251

/-! ## A002251.P377894634604228701

`A003603(A047924(n))-1`
-/

namespace A002251.P377894634604228701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003603 (A047924 n).toNat - 1

end

end A002251.P377894634604228701

namespace A002251

/-- `A003603(A047924(n))-1` -/
def P377894634604228701.Spec : Prop :=
  ∀ n, P377894634604228701.a n = A002251 n

end A002251

/-! ## A002251.P3105710996173421426

`A005206(n)+n*A003849(A007066(n+1))`
-/

namespace A002251.P3105710996173421426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 n + (n : ℤ) * A003849 (A007066 (n + 1)).toNat

end

end A002251.P3105710996173421426

namespace A002251

/-- `A005206(n)+n*A003849(A007066(n+1))` -/
def P3105710996173421426.Spec : Prop :=
  ∀ n, P3105710996173421426.a n = A002251 n

end A002251

/-! ## A002251.P3825963016177097617

`ceil(ϕ*n)%A050411(ceil(ϕ*n+1+n))`
-/

namespace A002251.P3825963016177097617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌈Real.goldenRatio * (n : ℝ)⌉ (A050411 ⌈Real.goldenRatio * (n : ℝ) + 1 + (n : ℝ)⌉.toNat)

end

end A002251.P3825963016177097617

namespace A002251

/-- `ceil(ϕ*n)%A050411(ceil(ϕ*n+1+n))` -/
def P3825963016177097617.Spec : Prop :=
  ∀ n, P3825963016177097617.a n = A002251 n

end A002251

/-! ## A002251.P4727217983289813561

`A019586(A047924(n))`
-/

namespace A002251.P4727217983289813561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019586 (A047924 n).toNat

end

end A002251.P4727217983289813561

namespace A002251

/-- `A019586(A047924(n))` -/
def P4727217983289813561.Spec : Prop :=
  ∀ n, P4727217983289813561.a n = A002251 n

end A002251

/-! ## A002251.P10979732704120850917

`A026272(A026352(A026351(n)))-(n+1)`
-/

namespace A002251.P10979732704120850917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026272 (A026352 (A026351 n).toNat).toNat - (n + 1 : ℤ)

end

end A002251.P10979732704120850917

namespace A002251

/-- `A026272(A026352(A026351(n)))-(n+1)` -/
def P10979732704120850917.Spec : Prop :=
  ∀ n, P10979732704120850917.a n = A002251 n

end A002251

/-!
# A002252: Order of letters on standard U.S. typewriter keyboard.

The programs for A002252, there is no canonical definition to state claims against.
-/

/-! ## A002252.P2354499711865235921

`A286898(n+1)%32`
-/

namespace A002252.P2354499711865235921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286898 (n + 1)) 32

end

end A002252.P2354499711865235921

/-! ## A002252.P15034857283571989162

`fo[A086710(n+1)-1]+1`
-/

namespace A002252.P15034857283571989162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086710 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A002252.P15034857283571989162

/-! ## A002252.P9639266364082483060

`A053645(A286898(n+1))`
-/

namespace A002252.P9639266364082483060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A286898 (n + 1)).toNat

end

end A002252.P9639266364082483060

/-! ## A002252.P12990563640540980155

`A062050(A286898(n+1)-1)`
-/

namespace A002252.P12990563640540980155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062050 (A286898 (n + 1) - 1).toNat

end

end A002252.P12990563640540980155

/-! ## A002252.P9630792156485369102

`A286898(A000027(n+1))-64`
-/

namespace A002252.P9630792156485369102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286898 (A000027 (n + 1)).toNat - 64

end

end A002252.P9630792156485369102

/-!
# A002253: Numbers k such that 3*2^k + 1 is prime.

The programs for A002253, there is no canonical definition to state claims against.
-/

/-! ## A002253.P16998515850801859950

`floor(log2(A039687(n+1)/3))`
-/

namespace A002253.P16998515850801859950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 ((A039687 (n + 1) : ℚ) / 3 : ℝ)⌋

end

end A002253.P16998515850801859950

/-! ## A002253.P5139791784444313142

`log2((A039687(n+1)-1)/3)`
-/

namespace A002253.P5139791784444313142
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((A039687 (n + 1) - 1 : ℚ) / 3 : ℝ)

end

end A002253.P5139791784444313142

/-! ## A002253.P9573160891627789935

`eq[3, A263046(n)]`
-/

namespace A002253.P9573160891627789935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A002253.P9573160891627789935

/-! ## A002253.P11488404299291545991

`eq[A051886(n), A158799(n)]`
-/

namespace A002253.P11488404299291545991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051886 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158799 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002253.P11488404299291545991

/-! ## A002253.P15661999334904076922

`eq[A264098(n+1), A267896(A264098(n+1))]+1`
-/

namespace A002253.P15661999334904076922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264098 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267896 (A264098 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A002253.P15661999334904076922

/-!
# A002254: Numbers k such that 5*2^k + 1 is prime.

The programs for A002254, there is no canonical definition to state claims against.
-/

/-! ## A002254.P13038227275049698095

`eq[A168092(n), A263046(n)]`
-/

namespace A002254.P13038227275049698095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168092 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002254.P13038227275049698095

/-! ## A002254.P2892547811496777275

`eq[A128999(n+1), A263046(n)]`
-/

namespace A002254.P2892547811496777275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128999 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263046 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002254.P2892547811496777275

/-! ## A002254.P13635919916933294691

`eq[A334296(n)+3, A168092(n)]`
-/

namespace A002254.P13635919916933294691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334296 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168092 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002254.P13635919916933294691

/-! ## A002254.P10243473211954257842

`eq[A334296(n)+3, A128999(n+1)]`
-/

namespace A002254.P10243473211954257842
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334296 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128999 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002254.P10243473211954257842

/-! ## A002254.P10890771864725747019

`eq[A025581(A055999(n)), A057778(n)]`
-/

namespace A002254.P10890771864725747019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A055999 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057778 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A002254.P10890771864725747019

/-!
# A002255: Numbers k such that 7*4^k + 1 is prime.

The programs for A002255, there is no canonical definition to state claims against.
-/

/-! ## A002255.P7887691156623147241

`A032353(n+1)/2`
-/

namespace A002255.P7887691156623147241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032353 (n + 1) : ℚ) / 2

end

end A002255.P7887691156623147241

/-! ## A002255.P13578488241039433732

`record[A032353(A324347(n))/2]`
-/

namespace A002255.P13578488241039433732
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032353 (A324347 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002255.P13578488241039433732

/-! ## A002255.P94487830474387638

`record[A032353(A344180(n))/2]`
-/

namespace A002255.P94487830474387638
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032353 (A344180 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002255.P94487830474387638

/-! ## A002255.P17123080410509094604

`A014682(A032353(n+1))`
-/

namespace A002255.P17123080410509094604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A032353 (n + 1)).toNat

end

end A002255.P17123080410509094604

/-! ## A002255.P1279742161321533242

`A001281(A032353(n+1))`
-/

namespace A002255.P1279742161321533242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A032353 (n + 1)).toNat

end

end A002255.P1279742161321533242

/-!
# A002256: Numbers k such that 9*2^k + 1 is prime.

The programs for A002256, there is no canonical definition to state claims against.
-/

/-! ## A002256.P15896902851795924015

`val(A050528(n+1)-1, 2)`
-/

namespace A002256.P15896902851795924015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A050528 (n + 1) - 1).toNat 2

end

end A002256.P15896902851795924015

/-! ## A002256.P9722066914428396102

`val(Δ[A050528(n+1)], 2)`
-/

namespace A002256.P9722066914428396102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050528 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A002256.P9722066914428396102

/-! ## A002256.P17872204401550929455

`A000452(A066283(2*n+3)+A000452(n+1))`
-/

namespace A002256.P17872204401550929455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000452 (A066283 (2 * n + 3) + A000452 (n + 1)).toNat

end

end A002256.P17872204401550929455

/-! ## A002256.P13774351184141873999

`floor(A141443(n+1)/13)+n+1`
-/

namespace A002256.P13774351184141873999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A141443 (n + 1) : ℚ) / 13⌋ + (n + 1 : ℤ)

end

end A002256.P13774351184141873999

/-! ## A002256.P7242983208472863551

`record[A338687(∑[A241555(n)])]`
-/

namespace A002256.P7242983208472863551
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241555 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338687 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002256.P7242983208472863551

/-!
# A002257: Numbers k such that 13*4^k + 1 is prime.

The programs for A002257, there is no canonical definition to state claims against.
-/

/-! ## A002257.P14914208678600356932

`A032356(n+1)/2`
-/

namespace A002257.P14914208678600356932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032356 (n + 1) : ℚ) / 2

end

end A002257.P14914208678600356932

/-! ## A002257.P2792175516844762472

`record[A032356(A324347(n))/2]`
-/

namespace A002257.P2792175516844762472
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032356 (A324347 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002257.P2792175516844762472

/-! ## A002257.P5055313288806733929

`record[A032356(A344180(n))/2]`
-/

namespace A002257.P5055313288806733929
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032356 (A344180 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002257.P5055313288806733929

/-! ## A002257.P12803649432015693216

`A014682(A032356(n+1))`
-/

namespace A002257.P12803649432015693216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A032356 (n + 1)).toNat

end

end A002257.P12803649432015693216

/-! ## A002257.P1399156303897938177

`A273943(lcm(2, A032356(n+1)))`
-/

namespace A002257.P1399156303897938177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (Int.lcm 2 (A032356 (n + 1)))

end

end A002257.P1399156303897938177

/-!
# A002258: Numbers k such that 15*2^k + 1 is prime.

The programs for A002258, there is no canonical definition to state claims against.
-/

/-! ## A002258.P11665651745117982534

`A023445(floor(log2(A195745(n+1))))`
-/

namespace A002258.P11665651745117982534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (Nat.log 2 (A195745 (n + 1)).toNat)

end

end A002258.P11665651745117982534

/-! ## A002258.P6842013005190106262

`eq[A000079(n), A337882(n+3)]+1`
-/

namespace A002258.P6842013005190106262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337882 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A002258.P6842013005190106262

/-!
# A002259: Numbers k such that 17*2^k + 1 is prime.

The programs for A002259, there is no canonical definition to state claims against.
-/

/-! ## A002259.P1366184327592582899

`val(A300407(n+1)-1, 2)`
-/

namespace A002259.P1366184327592582899
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A300407 (n + 1) - 1).toNat 2

end

end A002259.P1366184327592582899

/-! ## A002259.P11996942722364591214

`val(Δ[A300407(n+1)], 2)`
-/

namespace A002259.P11996942722364591214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300407 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A002259.P11996942722364591214

/-!
# A002260: Triangle read by rows: T(n,k) = k for n >= 1, k = 1..n.

The programs for A002260, the canonical program `A002260.P9170571874073898642` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002260 has offset 1).

The definition of A002260 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)+1` (program `A002260.P9170571874073898642`, by `A002260.P9170571874073898642.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002260.P9170571874073898642

`col(n)+1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002260

/-- `col(n)+1` -/
def P9170571874073898642.Spec : Prop :=
  ∀ n, (P9170571874073898642.a n : ℤ) = A002260 (n + 1)

theorem P9170571874073898642.correct : P9170571874073898642.Spec := by
  intro n
  simp only [A002260, Nat.add_sub_cancel]

end A002260

/-! ## A002260.P9050102812904490144

`n+1-C(floor(1/2+sqrt(2*(n+1))), 2)`
-/

namespace A002260.P9050102812904490144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Nat.choose ⌊((1 : ℚ) / 2 : ℝ) + Real.sqrt (2 * (n + 1) : ℝ)⌋.toNat 2 : ℤ)

end

end A002260.P9050102812904490144

namespace A002260

/-- `n+1-C(floor(1/2+sqrt(2*(n+1))), 2)` -/
def P9050102812904490144.Spec : Prop :=
  ∀ n, P9050102812904490144.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P2098012780231064952

`(2*(n+1)+round(sqrt(2*(n+1)))-round(sqrt(2*(n+1)))²)/2`
-/

namespace A002260.P2098012780231064952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) + SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 : ℚ) / 2

end

end A002260.P2098012780231064952

namespace A002260

/-- `(2*(n+1)+round(sqrt(2*(n+1)))-round(sqrt(2*(n+1)))²)/2` -/
def P2098012780231064952.Spec : Prop :=
  ∀ n, P2098012780231064952.a n = (A002260 (n + 1) : ℚ)

end A002260

/-! ## A002260.P769748059679640451

`1+A002262(n)`
-/

namespace A002260.P769748059679640451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A002262 n

end

end A002260.P769748059679640451

namespace A002260

/-- `1+A002262(n)` -/
def P769748059679640451.Spec : Prop :=
  ∀ n, P769748059679640451.a n = A002260 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P769748059679640451.correct : P769748059679640451.Spec := by
  intro n
  simp only [A002260, Nat.add_sub_cancel, A002260.P769748059679640451.a, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A002260

/-! ## A002260.P809863733980011919

`A001511(A118413(n+1))`
-/

namespace A002260.P809863733980011919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A118413 (n + 1)).toNat

end

end A002260.P809863733980011919

namespace A002260

/-- `A001511(A118413(n+1))` -/
def P809863733980011919.Spec : Prop :=
  ∀ n, P809863733980011919.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P7095341371173384963

`A003602(A118416(n+1))`
-/

namespace A002260.P7095341371173384963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (A118416 (n + 1)).toNat

end

end A002260.P7095341371173384963

namespace A002260

/-- `A003602(A118416(n+1))` -/
def P7095341371173384963.Spec : Prop :=
  ∀ n, P7095341371173384963.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P13846657828917250745

`1+T(n-1,k-1)` with `a(0)=1`
-/

namespace A002260.P13846657828917250745
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + SequenceMachineLib.triUpLeft a n

end

end A002260.P13846657828917250745

namespace A002260

/-- `1+T(n-1,k-1)` -/
def P13846657828917250745.Spec : Prop :=
  ∀ n, (P13846657828917250745.a n : ℤ) = A002260 (n + 1)

end A002260

/-! ## A002260.P9627333972504994409

`1+T(n,k-1)` with `a(0)=1`
-/

namespace A002260.P9627333972504994409
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + SequenceMachineLib.triLeft a n

end

end A002260.P9627333972504994409

namespace A002260

/-- `1+T(n,k-1)` -/
def P9627333972504994409.Spec : Prop :=
  ∀ n, (P9627333972504994409.a n : ℤ) = A002260 (n + 1)

end A002260

/-! ## A002260.P17833660929817663015

`val(2*2^col(n), 2)`
-/

namespace A002260.P17833660929817663015
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (2 * 2 ^ SequenceMachineLib.triCol n) 2

end

end A002260.P17833660929817663015

namespace A002260

/-- `val(2*2^col(n), 2)` -/
def P17833660929817663015.Spec : Prop :=
  ∀ n, (P17833660929817663015.a n : ℤ) = A002260 (n + 1)

end A002260

/-! ## A002260.P5143163181602961927

`n+1-C(fp[∑[n]], 2)`
-/

namespace A002260.P5143163181602961927
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (Nat.choose (SequenceMachineLib.nth (fun j => n < f1 j) 0) 2 : ℤ)

end

end A002260.P5143163181602961927

namespace A002260

/-- `n+1-C(fp[∑[n]], 2)` -/
def P5143163181602961927.Spec : Prop :=
  ∀ n, P5143163181602961927.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P15648687934319888521

`or(1, 2*col(n))-col(n)`
-/

namespace A002260.P15648687934319888521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (2 * SequenceMachineLib.triCol n) : ℤ) - (SequenceMachineLib.triCol n : ℤ)

end

end A002260.P15648687934319888521

namespace A002260

/-- `or(1, 2*col(n))-col(n)` -/
def P15648687934319888521.Spec : Prop :=
  ∀ n, P15648687934319888521.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P5445137708384588271

`xor(1, 2*col(n))-col(n)`
-/

namespace A002260.P5445137708384588271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 1 (2 * SequenceMachineLib.triCol n) : ℤ) - (SequenceMachineLib.triCol n : ℤ)

end

end A002260.P5445137708384588271

namespace A002260

/-- `xor(1, 2*col(n))-col(n)` -/
def P5445137708384588271.Spec : Prop :=
  ∀ n, P5445137708384588271.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P6294199663809574352

`1-C(∑[char[∑[n]]], 2)+n`
-/

namespace A002260.P6294199663809574352
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ)

end

end A002260.P6294199663809574352

namespace A002260

/-- `1-C(∑[char[∑[n]]], 2)+n` -/
def P6294199663809574352.Spec : Prop :=
  ∀ n, P6294199663809574352.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P10504109152359152137

`1-(C(∑[char[∑[n]]], 2)-n)`
-/

namespace A002260.P10504109152359152137
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) - (n : ℤ))

end

end A002260.P10504109152359152137

namespace A002260

/-- `1-(C(∑[char[∑[n]]], 2)-n)` -/
def P10504109152359152137.Spec : Prop :=
  ∀ n, P10504109152359152137.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P2722950017922003927

`1-(1-T(n-1,k))*(T(n-1,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A002260.P2722950017922003927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n)

end

end A002260.P2722950017922003927

namespace A002260

/-- `1-(1-T(n-1,k))*(T(n-1,k)-T(n-1,k-1))` -/
def P2722950017922003927.Spec : Prop :=
  ∀ n, P2722950017922003927.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P8970060571774857971

`1-(1-T(n-1,k))*(T(n-1,k)-T(n,k-1))` with `a(0)=1`
-/

namespace A002260.P8970060571774857971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triLeft a n)

end

end A002260.P8970060571774857971

namespace A002260

/-- `1-(1-T(n-1,k))*(T(n-1,k)-T(n,k-1))` -/
def P8970060571774857971.Spec : Prop :=
  ∀ n, P8970060571774857971.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P15610652640142026064

`1-(1-T(n-2,k))*(T(n-2,k)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A002260.P15610652640142026064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp2 a n) * (SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUpLeft a n)

end

end A002260.P15610652640142026064

namespace A002260

/-- `1-(1-T(n-2,k))*(T(n-2,k)-T(n-1,k-1))` -/
def P15610652640142026064.Spec : Prop :=
  ∀ n, P15610652640142026064.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P17109837385912789812

`1-(1-T(n-2,k))*(T(n-2,k)-T(n,k-1))` with `a(0)=1`
-/

namespace A002260.P17109837385912789812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp2 a n) * (SequenceMachineLib.triUp2 a n - SequenceMachineLib.triLeft a n)

end

end A002260.P17109837385912789812

namespace A002260

/-- `1-(1-T(n-2,k))*(T(n-2,k)-T(n,k-1))` -/
def P17109837385912789812.Spec : Prop :=
  ∀ n, P17109837385912789812.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P2451962773327020682

`1-(1-T(n-1,k))*(T(n-1,k)-col(n))` with `a(0)=1`
-/

namespace A002260.P2451962773327020682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triUp a n - (SequenceMachineLib.triCol n : ℤ))

end

end A002260.P2451962773327020682

namespace A002260

/-- `1-(1-T(n-1,k))*(T(n-1,k)-col(n))` -/
def P2451962773327020682.Spec : Prop :=
  ∀ n, P2451962773327020682.a n = A002260 (n + 1)

end A002260

/-! ## A002260.P9858389184694127395

`1-(1-T(n-2,k))*(T(n-2,k)-col(n))` with `a(0)=1`
-/

namespace A002260.P9858389184694127395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - (1 - SequenceMachineLib.triUp2 a n) * (SequenceMachineLib.triUp2 a n - (SequenceMachineLib.triCol n : ℤ))

end

end A002260.P9858389184694127395

namespace A002260

/-- `1-(1-T(n-2,k))*(T(n-2,k)-col(n))` -/
def P9858389184694127395.Spec : Prop :=
  ∀ n, P9858389184694127395.a n = A002260 (n + 1)

end A002260

/-!
# A002261: Numbers k such that 11*2^k + 1 is prime.

The programs for A002261, there is no canonical definition to state claims against.
-/

/-! ## A002261.P13900316050932939243

`val(Δ[A050529(n+1)], 2)`
-/

namespace A002261.P13900316050932939243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050529 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A002261.P13900316050932939243

/-!
# A002262: Triangle read by rows: T(n,k) = k, 0 <= k <= n, in which row n lists the first n+1 nonnegative integers.

The programs for A002262, the canonical program `A002262.P17823619022233514403` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002262 has offset 0).

The definition of A002262 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)` (program `A002262.P17823619022233514403`, by `A002262.P17823619022233514403.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002262.P17823619022233514403

`col(n)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002262

/-- `col(n)` -/
def P17823619022233514403.Spec : Prop :=
  ∀ n, (P17823619022233514403.a n : ℤ) = A002262 n

theorem P17823619022233514403.correct : P17823619022233514403.Spec := by
  intro n
  simp only [A002262]

end A002262

/-! ## A002262.P13632707007299188550

`n-C(round(sqrt(2+2*n)), 2)`
-/

namespace A002262.P13632707007299188550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 + 2 * n : ℝ))).toNat 2 : ℤ)

end

end A002262.P13632707007299188550

namespace A002262

/-- `n-C(round(sqrt(2+2*n)), 2)` -/
def P13632707007299188550.Spec : Prop :=
  ∀ n, P13632707007299188550.a n = A002262 n

end A002262

/-! ## A002262.P12129691700837801527

`n-A057944(n)`
-/

namespace A002262.P12129691700837801527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A057944 n

end

end A002262.P12129691700837801527

namespace A002262

/-- `n-A057944(n)` -/
def P12129691700837801527.Spec : Prop :=
  ∀ n, P12129691700837801527.a n = A002262 n

end A002262

/-! ## A002262.P8544505522571487181

`A002260(n+1)-1`
-/

namespace A002262.P8544505522571487181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) - 1

end

end A002262.P8544505522571487181

namespace A002262

/-- `A002260(n+1)-1` -/
def P8544505522571487181.Spec : Prop :=
  ∀ n, P8544505522571487181.a n = A002262 n

/-- Found by the tactic `unfold_references`. -/
theorem P8544505522571487181.correct : P8544505522571487181.Spec := by
  intro n
  simp only [A002262, Nat.add_sub_cancel, A002262.P8544505522571487181.a, A002262.P17823619022233514403.a, A002260, A002260.P9170571874073898642.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A002262

/-! ## A002262.P9974967083710301454

`n-A000217(A003056(n))`
-/

namespace A002262.P9974967083710301454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A000217 (A003056 n).toNat

end

end A002262.P9974967083710301454

namespace A002262

/-- `n-A000217(A003056(n))` -/
def P9974967083710301454.Spec : Prop :=
  ∀ n, P9974967083710301454.a n = A002262 n

end A002262

/-! ## A002262.P16892494343691437459

`A140129(A023758(n+2))`
-/

namespace A002262.P16892494343691437459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140129 (A023758 (n + 2)).toNat

end

end A002262.P16892494343691437459

namespace A002262

/-- `A140129(A023758(n+2))` -/
def P16892494343691437459.Spec : Prop :=
  ∀ n, P16892494343691437459.a n = A002262 n

end A002262

/-! ## A002262.P9248367245824605004

`n-C(fp[∑[n]], 2)`
-/

namespace A002262.P9248367245824605004
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose (SequenceMachineLib.nth (fun j => n < f1 j) 0) 2 : ℤ)

end

end A002262.P9248367245824605004

namespace A002262

/-- `n-C(fp[∑[n]], 2)` -/
def P9248367245824605004.Spec : Prop :=
  ∀ n, P9248367245824605004.a n = A002262 n

end A002262

/-! ## A002262.P3002911692468778261

`(n+1)%(C(∑[char[∑[n]]], 2)+1)`
-/

namespace A002262.P3002911692468778261
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 + 1)

end

end A002262.P3002911692468778261

namespace A002262

/-- `(n+1)%(C(∑[char[∑[n]]], 2)+1)` -/
def P3002911692468778261.Spec : Prop :=
  ∀ n, (P3002911692468778261.a n : ℤ) = A002262 n

end A002262

/-! ## A002262.P1286188282674677581

`abs(C(comp[∑[n-1]]-n, 2)-n)`
-/

namespace A002262.P1286188282674677581
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)|

end

end A002262.P1286188282674677581

namespace A002262

/-- `abs(C(comp[∑[n-1]]-n, 2)-n)` -/
def P1286188282674677581.Spec : Prop :=
  ∀ n, P1286188282674677581.a n = A002262 n

end A002262

/-! ## A002262.P10386121302748768777

`Δ[n²]-lt[(ceil(sqrt(n))²-n)², n]`
-/

namespace A002262.P10386121302748768777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌈Real.sqrt (n : ℝ)⌉ ^ 2 - (n : ℤ)) ^ 2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n : ℤ)

end

end A002262.P10386121302748768777

namespace A002262

/-- `Δ[n²]-lt[(ceil(sqrt(n))²-n)², n]` -/
def P10386121302748768777.Spec : Prop :=
  ∀ n, P10386121302748768777.a n = A002262 n

end A002262

/-! ## A002262.P3474776678475669004

`2*n-comp[C(comp[∑[n]]-n, 2)+n]`
-/

namespace A002262.P3474776678475669004
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)

end

end A002262.P3474776678475669004

namespace A002262

/-- `2*n-comp[C(comp[∑[n]]-n, 2)+n]` -/
def P3474776678475669004.Spec : Prop :=
  ∀ n, P3474776678475669004.a n = A002262 n

end A002262

/-! ## A002262.P1754108747518358881

`n-1/2*floor((sqrt(8*n+1)-1)/2)*floor((sqrt(8*n+1)+1)/2)`
-/

namespace A002262.P1754108747518358881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) - (1 : ℚ) / 2 * (⌊(Real.sqrt (8 * n + 1 : ℝ) - 1) / 2⌋ : ℚ) * (⌊(Real.sqrt (8 * n + 1 : ℝ) + 1) / 2⌋ : ℚ)

end

end A002262.P1754108747518358881

namespace A002262

/-- `n-1/2*floor((sqrt(8*n+1)-1)/2)*floor((sqrt(8*n+1)+1)/2)` -/
def P1754108747518358881.Spec : Prop :=
  ∀ n, P1754108747518358881.a n = (A002262 n : ℚ)

end A002262

/-! ## A002262.P4435992495885987053

`sqrt(A143844(n))`
-/

namespace A002262.P4435992495885987053
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A143844 n : ℝ)

end

end A002262.P4435992495885987053

namespace A002262

/-- `sqrt(A143844(n))` -/
def P4435992495885987053.Spec : Prop :=
  ∀ n, P4435992495885987053.a n = (A002262 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4435992495885987053.correct : P4435992495885987053.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002262] [A002262.P4435992495885987053.a, A002262.P17823619022233514403.a] [A143844, A143844.P13341456288637914710.a]

end A002262

/-! ## A002262.P303110978462892250

`log2(A059268(n))`
-/

namespace A002262.P303110978462892250
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A059268 n : ℝ)

end

end A002262.P303110978462892250

namespace A002262

/-- `log2(A059268(n))` -/
def P303110978462892250.Spec : Prop :=
  ∀ n, P303110978462892250.a n = (A002262 n : ℝ)

end A002262

/-! ## A002262.P16762439489131139570

`val(A130328(n), 2)`
-/

namespace A002262.P16762439489131139570
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A130328 n).toNat 2

end

end A002262.P16762439489131139570

namespace A002262

/-- `val(A130328(n), 2)` -/
def P16762439489131139570.Spec : Prop :=
  ∀ n, (P16762439489131139570.a n : ℤ) = A002262 n

end A002262

/-! ## A002262.P3481170944285401559

`val(A130329(n), 2)`
-/

namespace A002262.P3481170944285401559
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A130329 n).toNat 2

end

end A002262.P3481170944285401559

namespace A002262

/-- `val(A130329(n), 2)` -/
def P3481170944285401559.Spec : Prop :=
  ∀ n, (P3481170944285401559.a n : ℤ) = A002262 n

end A002262

/-! ## A002262.P435999854468645071

`val(A175840(n), 2)`
-/

namespace A002262.P435999854468645071
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A175840 n).toNat 2

end

end A002262.P435999854468645071

namespace A002262

/-- `val(A175840(n), 2)` -/
def P435999854468645071.Spec : Prop :=
  ∀ n, (P435999854468645071.a n : ℤ) = A002262 n

end A002262

/-! ## A002262.P11020409414631735894

`val(A193859(n), 2)`
-/

namespace A002262.P11020409414631735894
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A193859 n).toNat 2

end

end A002262.P11020409414631735894

namespace A002262

/-- `val(A193859(n), 2)` -/
def P11020409414631735894.Spec : Prop :=
  ∀ n, (P11020409414631735894.a n : ℤ) = A002262 n

end A002262

/-! ## A002262.P2375667889300255985

`val(A247936(n), 2)`
-/

namespace A002262.P2375667889300255985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A247936 n).toNat 2

end

end A002262.P2375667889300255985

namespace A002262

/-- `val(A247936(n), 2)` -/
def P2375667889300255985.Spec : Prop :=
  ∀ n, (P2375667889300255985.a n : ℤ) = A002262 n

end A002262

/-! ## A002262.P4415103090220826518

`val(A036561(n), 3)`
-/

namespace A002262.P4415103090220826518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A036561 n).toNat 3

end

end A002262.P4415103090220826518

namespace A002262

/-- `val(A036561(n), 3)` -/
def P4415103090220826518.Spec : Prop :=
  ∀ n, (P4415103090220826518.a n : ℤ) = A002262 n

end A002262

/-!
# A002263: Numbers k such that 25*4^k + 1 is prime.

The programs for A002263, there is no canonical definition to state claims against.
-/

/-! ## A002263.P7663364716063246417

`A032362(n+1)/2`
-/

namespace A002263.P7663364716063246417
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032362 (n + 1) : ℚ) / 2

end

end A002263.P7663364716063246417

/-! ## A002263.P15505062440332554403

`A001281(A032362(n+1))`
-/

namespace A002263.P15505062440332554403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A032362 (n + 1)).toNat

end

end A002263.P15505062440332554403

/-! ## A002263.P1543359918670240732

`record[A032362(A324347(n))/2]`
-/

namespace A002263.P1543359918670240732
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032362 (A324347 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002263.P1543359918670240732

/-! ## A002263.P5194959108812119293

`record[A032362(A344180(n))/2]`
-/

namespace A002263.P5194959108812119293
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A032362 (A344180 n).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002263.P5194959108812119293

/-! ## A002263.P8677688030478360022

`A004524(A032362(n+1)+1)`
-/

namespace A002263.P8677688030478360022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A032362 (n + 1) + 1).toNat

end

end A002263.P8677688030478360022

/-!
# A002264: Nonnegative integers repeated 3 times.

The programs for A002264, the canonical program `A002264.P5647656940077635922` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002264 has offset 0).

The definition of A002264 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002264.P5647656940077635922

`floor(n/3)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002264

/-- `floor(n/3)` -/
def P5647656940077635922.Spec : Prop :=
  ∀ n, P5647656940077635922.a n = A002264 n

theorem P5647656940077635922.correct : P5647656940077635922.Spec := by
  intro n
  simp only [A002264]

end A002264

/-! ## A002264.P16007077139004276271

`ogf(x^3/(1-x-x^3+x^4))`
-/

namespace A002264.P16007077139004276271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1] [1, -1, 0, -1, 1] n

end

end A002264.P16007077139004276271

namespace A002264

/-- `ogf(x^3/(1-x-x^3+x^4))` -/
def P16007077139004276271.Spec : Prop :=
  ∀ n, P16007077139004276271.a n = A002264 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P16007077139004276271.correct : P16007077139004276271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002264, Nat.add_sub_cancel, A002264.P16007077139004276271.a, A002264.P5647656940077635922.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A002264

/-! ## A002264.P12436086865884302039

`n-2-a(n-1)-a(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A002264.P12436086865884302039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  (n : ℤ) - 2 - a (n - 1) - a (n - 2)

end

end A002264.P12436086865884302039

namespace A002264

/-- `n-2-a(n-1)-a(n-2)` -/
def P12436086865884302039.Spec : Prop :=
  ∀ n, P12436086865884302039.a n = A002264 n

end A002264

/-! ## A002264.P14636595655822861034

`(n-1+2*sin(4*(n+2)*π/3)/sqrt(3))/3`
-/

namespace A002264.P14636595655822861034
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1 : ℝ) + 2 * Real.sin ((4 * (n + 2) : ℝ) * Real.pi / 3) / Real.sqrt (3 : ℝ)) / 3

end

end A002264.P14636595655822861034

namespace A002264

/-- `(n-1+2*sin(4*(n+2)*π/3)/sqrt(3))/3` -/
def P14636595655822861034.Spec : Prop :=
  ∀ n, P14636595655822861034.a n = (A002264 n : ℝ)

end A002264

/-! ## A002264.P6119477115918383921

`(n-A010872(n))/3`
-/

namespace A002264.P6119477115918383921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A010872 n : ℚ) / 3

end

end A002264.P6119477115918383921

namespace A002264

/-- `(n-A010872(n))/3` -/
def P6119477115918383921.Spec : Prop :=
  ∀ n, P6119477115918383921.a n = (A002264 n : ℚ)

end A002264

/-! ## A002264.P598821133662074976

`A004526(n)-A008615(n)`
-/

namespace A002264.P598821133662074976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n - A008615 n

end

end A002264.P598821133662074976

namespace A002264

/-- `A004526(n)-A008615(n)` -/
def P598821133662074976.Spec : Prop :=
  ∀ n, P598821133662074976.a n = A002264 n

/-- Found by the tactic `unfold_references`. -/
theorem P598821133662074976.correct : P598821133662074976.Spec := by
  intro n
  simp only [A002264, Nat.add_sub_cancel, A002264.P598821133662074976.a, A002264.P5647656940077635922.a, A004526, A004526.P10084182425416171735.a, A008615, A008615.P10410393553474300613.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A002264

/-! ## A002264.P18101500271138350072

`comp[or(3, n)]-n`
-/

namespace A002264.P18101500271138350072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A002264.P18101500271138350072

namespace A002264

/-- `comp[or(3, n)]-n` -/
def P18101500271138350072.Spec : Prop :=
  ∀ n, P18101500271138350072.a n = A002264 n

end A002264

/-! ## A002264.P17803992212898199365

`∑[C(dr(n²), 9)]`
-/

namespace A002264.P17803992212898199365
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.digitalRoot (n ^ 2 : ℤ)) 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002264.P17803992212898199365

namespace A002264

/-- `∑[C(dr(n²), 9)]` -/
def P17803992212898199365.Spec : Prop :=
  ∀ n, (P17803992212898199365.a n : ℤ) = A002264 n

end A002264

/-! ## A002264.P15227357761151473859

`∑[∑{p}[n, val(#, 3)]]`
-/

namespace A002264.P15227357761151473859
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002264.P15227357761151473859

namespace A002264

/-- `∑[∑{p}[n, val(#, 3)]]` -/
def P15227357761151473859.Spec : Prop :=
  ∀ n, (P15227357761151473859.a n : ℤ) = A002264 n

end A002264

/-! ## A002264.P17711739986440174341

`∑[val(∏{p}[n, #], 3)]`
-/

namespace A002264.P17711739986440174341
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f2 n), p) 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002264.P17711739986440174341

namespace A002264

/-- `∑[val(∏{p}[n, #], 3)]` -/
def P17711739986440174341.Spec : Prop :=
  ∀ n, (P17711739986440174341.a n : ℤ) = A002264 n

end A002264

/-! ## A002264.P12568467822626396178

`(n-n%3)/3`
-/

namespace A002264.P12568467822626396178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - ((n % 3 : ℕ) : ℤ) : ℚ) / 3

end

end A002264.P12568467822626396178

namespace A002264

/-- `(n-n%3)/3` -/
def P12568467822626396178.Spec : Prop :=
  ∀ n, P12568467822626396178.a n = (A002264 n : ℚ)

end A002264

/-! ## A002264.P16490894936515665782

`round(cos(2)+n/3)`
-/

namespace A002264.P16490894936515665782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (2 : ℝ) + ((n : ℚ) / 3 : ℝ))

end

end A002264.P16490894936515665782

namespace A002264

/-- `round(cos(2)+n/3)` -/
def P16490894936515665782.Spec : Prop :=
  ∀ n, P16490894936515665782.a n = A002264 n

end A002264

/-! ## A002264.P5896998025322458871

`ceil(cos(3)+n/3)`
-/

namespace A002264.P5896998025322458871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (3 : ℝ) + ((n : ℚ) / 3 : ℝ)⌉

end

end A002264.P5896998025322458871

namespace A002264

/-- `ceil(cos(3)+n/3)` -/
def P5896998025322458871.Spec : Prop :=
  ∀ n, P5896998025322458871.a n = A002264 n

end A002264

/-! ## A002264.P14112383054280102883

`round((n-cos(1))/3)`
-/

namespace A002264.P14112383054280102883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.cos (1 : ℝ)) / 3)

end

end A002264.P14112383054280102883

namespace A002264

/-- `round((n-cos(1))/3)` -/
def P14112383054280102883.Spec : Prop :=
  ∀ n, P14112383054280102883.a n = A002264 n

end A002264

/-! ## A002264.P14596431757113844327

`ceil(n/3-sin(1))`
-/

namespace A002264.P14596431757113844327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 3 : ℝ) - Real.sin (1 : ℝ)⌉

end

end A002264.P14596431757113844327

namespace A002264

/-- `ceil(n/3-sin(1))` -/
def P14596431757113844327.Spec : Prop :=
  ∀ n, P14596431757113844327.a n = A002264 n

end A002264

/-! ## A002264.P18365079743550985396

`ceil((tan(2)+n)/3)`
-/

namespace A002264.P18365079743550985396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.tan (2 : ℝ) + (n : ℝ)) / 3⌉

end

end A002264.P18365079743550985396

namespace A002264

/-- `ceil((tan(2)+n)/3)` -/
def P18365079743550985396.Spec : Prop :=
  ∀ n, P18365079743550985396.a n = A002264 n

end A002264

/-! ## A002264.P2562064127849218306

`round((n-sin(1))/3)`
-/

namespace A002264.P2562064127849218306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.sin (1 : ℝ)) / 3)

end

end A002264.P2562064127849218306

namespace A002264

/-- `round((n-sin(1))/3)` -/
def P2562064127849218306.Spec : Prop :=
  ∀ n, P2562064127849218306.a n = A002264 n

end A002264

/-! ## A002264.P17962732188168802966

`ceil(sin(4)+n/3)`
-/

namespace A002264.P17962732188168802966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (4 : ℝ) + ((n : ℚ) / 3 : ℝ)⌉

end

end A002264.P17962732188168802966

namespace A002264

/-- `ceil(sin(4)+n/3)` -/
def P17962732188168802966.Spec : Prop :=
  ∀ n, P17962732188168802966.a n = A002264 n

end A002264

/-! ## A002264.P11470019260524327421

`round((sin(4)+n)/3)`
-/

namespace A002264.P11470019260524327421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.sin (4 : ℝ) + (n : ℝ)) / 3)

end

end A002264.P11470019260524327421

namespace A002264

/-- `round((sin(4)+n)/3)` -/
def P11470019260524327421.Spec : Prop :=
  ∀ n, P11470019260524327421.a n = A002264 n

end A002264

/-! ## A002264.P8559573443784025298

`ceil(n/3-atan(1))`
-/

namespace A002264.P8559573443784025298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 3 : ℝ) - Real.arctan (1 : ℝ)⌉

end

end A002264.P8559573443784025298

namespace A002264

/-- `ceil(n/3-atan(1))` -/
def P8559573443784025298.Spec : Prop :=
  ∀ n, P8559573443784025298.a n = A002264 n

end A002264

/-!
# A002265: Nonnegative integers repeated 4 times.

The programs for A002265, the canonical program `A002265.P2157561802369677908` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002265 has offset 0).

The definition of A002265 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002265.P2157561802369677908

`floor(n/4)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002265

/-- `floor(n/4)` -/
def P2157561802369677908.Spec : Prop :=
  ∀ n, P2157561802369677908.a n = A002265 n

theorem P2157561802369677908.correct : P2157561802369677908.Spec := by
  intro n
  simp only [A002265]

end A002265

/-! ## A002265.P7977362396428903742

`a(n-4)+1` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A002265.P7977362396428903742
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0] fun n a =>
  a (n - 4) + 1

end

end A002265.P7977362396428903742

namespace A002265

/-- `a(n-4)+1` -/
def P7977362396428903742.Spec : Prop :=
  ∀ n, (P7977362396428903742.a n : ℤ) = A002265 n

end A002265

/-! ## A002265.P11776454158130977933

`ogf(x^4/(1-x-x^4+x^5))`
-/

namespace A002265.P11776454158130977933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -1, 0, 0, -1, 1] n

end

end A002265.P11776454158130977933

namespace A002265

/-- `ogf(x^4/(1-x-x^4+x^5))` -/
def P11776454158130977933.Spec : Prop :=
  ∀ n, P11776454158130977933.a n = A002265 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P11776454158130977933.correct : P11776454158130977933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002265, Nat.add_sub_cancel, A002265.P11776454158130977933.a, A002265.P2157561802369677908.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 := ⟨m / 4, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A002265

/-! ## A002265.P12827604094928818905

`(2*n-(3-(-1)^n-2*sin(π/4*(2*n+1+(-1)^n))))/8`
-/

namespace A002265.P12827604094928818905
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 * n : ℝ) - ((3 - (-1) ^ n : ℝ) - 2 * Real.sin (Real.pi / 4 * ((2 * n + 1 : ℤ) + (-1) ^ n : ℝ)))) / 8

end

end A002265.P12827604094928818905

namespace A002265

/-- `(2*n-(3-(-1)^n-2*sin(π/4*(2*n+1+(-1)^n))))/8` -/
def P12827604094928818905.Spec : Prop :=
  ∀ n, P12827604094928818905.a n = (A002265 n : ℝ)

end A002265

/-! ## A002265.P17109642947117614090

`n-A057353(n+1)`
-/

namespace A002265.P17109642947117614090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A057353 (n + 1)

end

end A002265.P17109642947117614090

namespace A002265

/-- `n-A057353(n+1)` -/
def P17109642947117614090.Spec : Prop :=
  ∀ n, P17109642947117614090.a n = A002265 n

end A002265

/-! ## A002265.P4046627414694875879

`(n-A010873(n))/4`
-/

namespace A002265.P4046627414694875879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A010873 n : ℚ) / 4

end

end A002265.P4046627414694875879

namespace A002265

/-- `(n-A010873(n))/4` -/
def P4046627414694875879.Spec : Prop :=
  ∀ n, P4046627414694875879.a n = (A002265 n : ℚ)

end A002265

/-! ## A002265.P9179163835189723278

`A004526(A004526(n))`
-/

namespace A002265.P9179163835189723278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A004526 n).toNat

end

end A002265.P9179163835189723278

namespace A002265

/-- `A004526(A004526(n))` -/
def P9179163835189723278.Spec : Prop :=
  ∀ n, P9179163835189723278.a n = A002265 n

end A002265

/-! ## A002265.P10486774111908848909

`A173562(n)-A000290(n)`
-/

namespace A002265.P10486774111908848909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173562 n - A000290 n

end

end A002265.P10486774111908848909

namespace A002265

/-- `A173562(n)-A000290(n)` -/
def P10486774111908848909.Spec : Prop :=
  ∀ n, P10486774111908848909.a n = A002265 n

/-- Found by the tactic `unfold_references`. -/
theorem P10486774111908848909.correct : P10486774111908848909.Spec := by
  intro n
  simp only [A002265, Nat.add_sub_cancel, A002265.P10486774111908848909.a, A002265.P2157561802369677908.a, A000290, A000290.P12206242496348924484.a, A173562, A173562.P3856815624657338522.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A002265

/-! ## A002265.P5470662530199489514

`and(n, -4)/4`
-/

namespace A002265.P5470662530199489514
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-4) : ℚ) / 4

end

end A002265.P5470662530199489514

namespace A002265

/-- `and(n, -4)/4` -/
def P5470662530199489514.Spec : Prop :=
  ∀ n, P5470662530199489514.a n = (A002265 n : ℚ)

end A002265

/-! ## A002265.P2448133738694901005

`(or(3, n)-3)/4`
-/

namespace A002265.P2448133738694901005
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lor 3 n : ℤ) - 3 : ℚ) / 4

end

end A002265.P2448133738694901005

namespace A002265

/-- `(or(3, n)-3)/4` -/
def P2448133738694901005.Spec : Prop :=
  ∀ n, P2448133738694901005.a n = (A002265 n : ℚ)

end A002265

/-! ## A002265.P16106983107384761872

`xor(3, or(3, n))/4`
-/

namespace A002265.P16106983107384761872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 (Nat.lor 3 n) : ℚ) / 4

end

end A002265.P16106983107384761872

namespace A002265

/-- `xor(3, or(3, n))/4` -/
def P16106983107384761872.Spec : Prop :=
  ∀ n, P16106983107384761872.a n = (A002265 n : ℚ)

end A002265

/-! ## A002265.P14882229949705707672

`(n-n%4)/4`
-/

namespace A002265.P14882229949705707672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - ((n % 4 : ℕ) : ℤ) : ℚ) / 4

end

end A002265.P14882229949705707672

namespace A002265

/-- `(n-n%4)/4` -/
def P14882229949705707672.Spec : Prop :=
  ∀ n, P14882229949705707672.a n = (A002265 n : ℚ)

end A002265

/-! ## A002265.P2761614250433769991

`(n-and(3, n))/4`
-/

namespace A002265.P2761614250433769991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (Nat.land 3 n : ℤ) : ℚ) / 4

end

end A002265.P2761614250433769991

namespace A002265

/-- `(n-and(3, n))/4` -/
def P2761614250433769991.Spec : Prop :=
  ∀ n, P2761614250433769991.a n = (A002265 n : ℚ)

end A002265

/-! ## A002265.P18198965061530341248

`round(cos(2)+n/4)`
-/

namespace A002265.P18198965061530341248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (2 : ℝ) + ((n : ℚ) / 4 : ℝ))

end

end A002265.P18198965061530341248

namespace A002265

/-- `round(cos(2)+n/4)` -/
def P18198965061530341248.Spec : Prop :=
  ∀ n, P18198965061530341248.a n = A002265 n

end A002265

/-! ## A002265.P14090777083145167918

`ceil(cos(3)+n/4)`
-/

namespace A002265.P14090777083145167918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (3 : ℝ) + ((n : ℚ) / 4 : ℝ)⌉

end

end A002265.P14090777083145167918

namespace A002265

/-- `ceil(cos(3)+n/4)` -/
def P14090777083145167918.Spec : Prop :=
  ∀ n, P14090777083145167918.a n = A002265 n

end A002265

/-! ## A002265.P5021381341200867094

`ceil(n/4-sin(1))`
-/

namespace A002265.P5021381341200867094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 4 : ℝ) - Real.sin (1 : ℝ)⌉

end

end A002265.P5021381341200867094

namespace A002265

/-- `ceil(n/4-sin(1))` -/
def P5021381341200867094.Spec : Prop :=
  ∀ n, P5021381341200867094.a n = A002265 n

end A002265

/-! ## A002265.P13899127759275937568

`ceil(sin(4)+n/4)`
-/

namespace A002265.P13899127759275937568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (4 : ℝ) + ((n : ℚ) / 4 : ℝ)⌉

end

end A002265.P13899127759275937568

namespace A002265

/-- `ceil(sin(4)+n/4)` -/
def P13899127759275937568.Spec : Prop :=
  ∀ n, P13899127759275937568.a n = A002265 n

end A002265

/-! ## A002265.P4827153287892700812

`round((n-acos(0))/4)`
-/

namespace A002265.P4827153287892700812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.arccos (0 : ℝ)) / 4)

end

end A002265.P4827153287892700812

namespace A002265

/-- `round((n-acos(0))/4)` -/
def P4827153287892700812.Spec : Prop :=
  ∀ n, P4827153287892700812.a n = A002265 n

end A002265

/-! ## A002265.P8330412544902416746

`round((n-tan(1))/4)`
-/

namespace A002265.P8330412544902416746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.tan (1 : ℝ)) / 4)

end

end A002265.P8330412544902416746

namespace A002265

/-- `round((n-tan(1))/4)` -/
def P8330412544902416746.Spec : Prop :=
  ∀ n, P8330412544902416746.a n = A002265 n

end A002265

/-! ## A002265.P7253309765639455286

`ceil((tan(5)+n)/4)`
-/

namespace A002265.P7253309765639455286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.tan (5 : ℝ) + (n : ℝ)) / 4⌉

end

end A002265.P7253309765639455286

namespace A002265

/-- `ceil((tan(5)+n)/4)` -/
def P7253309765639455286.Spec : Prop :=
  ∀ n, P7253309765639455286.a n = A002265 n

end A002265

/-!
# A002266: Integers repeated 5 times.

The programs for A002266, the canonical program `A002266.P12055520221930490546` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002266 has offset 0).

The definition of A002266 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002266.P12055520221930490546

`floor(n/5)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002266

/-- `floor(n/5)` -/
def P12055520221930490546.Spec : Prop :=
  ∀ n, P12055520221930490546.a n = A002266 n

theorem P12055520221930490546.correct : P12055520221930490546.Spec := by
  intro n
  simp only [A002266]

end A002266

/-! ## A002266.P14777621546138043169

`ogf(x^5/(1-x-x^5+x^6))`
-/

namespace A002266.P14777621546138043169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 1] [1, -1, 0, 0, 0, -1, 1] n

end

end A002266.P14777621546138043169

namespace A002266

/-- `ogf(x^5/(1-x-x^5+x^6))` -/
def P14777621546138043169.Spec : Prop :=
  ∀ n, P14777621546138043169.a n = A002266 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P14777621546138043169.correct : P14777621546138043169.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002266, Nat.add_sub_cancel, A002266.P14777621546138043169.a, A002266.P12055520221930490546.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 5 * k ∨ m = 5 * k + 1 ∨ m = 5 * k + 2 ∨ m = 5 * k + 3 ∨ m = 5 * k + 4 := ⟨m / 5, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A002266

/-! ## A002266.P9208179966503403541

`(n-A010874(n))/5`
-/

namespace A002266.P9208179966503403541
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A010874 n : ℚ) / 5

end

end A002266.P9208179966503403541

namespace A002266

/-- `(n-A010874(n))/5` -/
def P9208179966503403541.Spec : Prop :=
  ∀ n, P9208179966503403541.a n = (A002266 n : ℚ)

end A002266

/-! ## A002266.P7943538027592079238

`∑[∑{p}[n, val(#, 5)]]`
-/

namespace A002266.P7943538027592079238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002266.P7943538027592079238

namespace A002266

/-- `∑[∑{p}[n, val(#, 5)]]` -/
def P7943538027592079238.Spec : Prop :=
  ∀ n, (P7943538027592079238.a n : ℤ) = A002266 n

end A002266

/-! ## A002266.P3762369479249000272

`∑[val(∏{p}[n, #], 5)]`
-/

namespace A002266.P3762369479249000272
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f2 n), p) 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002266.P3762369479249000272

namespace A002266

/-- `∑[val(∏{p}[n, #], 5)]` -/
def P3762369479249000272.Spec : Prop :=
  ∀ n, (P3762369479249000272.a n : ℤ) = A002266 n

end A002266

/-! ## A002266.P11535761789679085726

`(n-n%5)/5`
-/

namespace A002266.P11535761789679085726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - ((n % 5 : ℕ) : ℤ) : ℚ) / 5

end

end A002266.P11535761789679085726

namespace A002266

/-- `(n-n%5)/5` -/
def P11535761789679085726.Spec : Prop :=
  ∀ n, P11535761789679085726.a n = (A002266 n : ℚ)

end A002266

/-! ## A002266.P18162621111324400934

`round(cos(2)+n/5)`
-/

namespace A002266.P18162621111324400934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (2 : ℝ) + ((n : ℚ) / 5 : ℝ))

end

end A002266.P18162621111324400934

namespace A002266

/-- `round(cos(2)+n/5)` -/
def P18162621111324400934.Spec : Prop :=
  ∀ n, P18162621111324400934.a n = A002266 n

end A002266

/-! ## A002266.P6083410774763490156

`ceil(cos(3)+n/5)`
-/

namespace A002266.P6083410774763490156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cos (3 : ℝ) + ((n : ℚ) / 5 : ℝ)⌉

end

end A002266.P6083410774763490156

namespace A002266

/-- `ceil(cos(3)+n/5)` -/
def P6083410774763490156.Spec : Prop :=
  ∀ n, P6083410774763490156.a n = A002266 n

end A002266

/-! ## A002266.P2673693820058555746

`ceil(n/5-sin(1))`
-/

namespace A002266.P2673693820058555746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 5 : ℝ) - Real.sin (1 : ℝ)⌉

end

end A002266.P2673693820058555746

namespace A002266

/-- `ceil(n/5-sin(1))` -/
def P2673693820058555746.Spec : Prop :=
  ∀ n, P2673693820058555746.a n = A002266 n

end A002266

/-! ## A002266.P18135061497274832249

`round((tan(2)+n)/5)`
-/

namespace A002266.P18135061497274832249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.tan (2 : ℝ) + (n : ℝ)) / 5)

end

end A002266.P18135061497274832249

namespace A002266

/-- `round((tan(2)+n)/5)` -/
def P18135061497274832249.Spec : Prop :=
  ∀ n, P18135061497274832249.a n = A002266 n

end A002266

/-! ## A002266.P5230382366089522388

`round((n-acos(0))/5)`
-/

namespace A002266.P5230382366089522388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.arccos (0 : ℝ)) / 5)

end

end A002266.P5230382366089522388

namespace A002266

/-- `round((n-acos(0))/5)` -/
def P5230382366089522388.Spec : Prop :=
  ∀ n, P5230382366089522388.a n = A002266 n

end A002266

/-! ## A002266.P3653396342638101218

`round((n-tan(1))/5)`
-/

namespace A002266.P3653396342638101218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.tan (1 : ℝ)) / 5)

end

end A002266.P3653396342638101218

namespace A002266

/-- `round((n-tan(1))/5)` -/
def P3653396342638101218.Spec : Prop :=
  ∀ n, P3653396342638101218.a n = A002266 n

end A002266

/-! ## A002266.P755228725898260008

`ceil(sin(5)+n/5)`
-/

namespace A002266.P755228725898260008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin (5 : ℝ) + ((n : ℚ) / 5 : ℝ)⌉

end

end A002266.P755228725898260008

namespace A002266

/-- `ceil(sin(5)+n/5)` -/
def P755228725898260008.Spec : Prop :=
  ∀ n, P755228725898260008.a n = A002266 n

end A002266

/-! ## A002266.P8299731439702937515

`round((n-asin(1))/5)`
-/

namespace A002266.P8299731439702937515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.arcsin (1 : ℝ)) / 5)

end

end A002266.P8299731439702937515

namespace A002266

/-- `round((n-asin(1))/5)` -/
def P8299731439702937515.Spec : Prop :=
  ∀ n, P8299731439702937515.a n = A002266 n

end A002266

/-! ## A002266.P8269164251817398977

`ceil(n/5-cos(6))`
-/

namespace A002266.P8269164251817398977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 5 : ℝ) - Real.cos (6 : ℝ)⌉

end

end A002266.P8269164251817398977

namespace A002266

/-- `ceil(n/5-cos(6))` -/
def P8269164251817398977.Spec : Prop :=
  ∀ n, P8269164251817398977.a n = A002266 n

end A002266

/-! ## A002266.P7307403122907496352

`∑[char[lcm(5, n+1)]]`
-/

namespace A002266.P7307403122907496352
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 5 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002266.P7307403122907496352

namespace A002266

/-- `∑[char[lcm(5, n+1)]]` -/
def P7307403122907496352.Spec : Prop :=
  ∀ n, (P7307403122907496352.a n : ℤ) = A002266 n

end A002266

/-! ## A002266.P3398237172060032203

`round((n-cosh(1))/5)`
-/

namespace A002266.P3398237172060032203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℝ) - Real.cosh (1 : ℝ)) / 5)

end

end A002266.P3398237172060032203

namespace A002266

/-- `round((n-cosh(1))/5)` -/
def P3398237172060032203.Spec : Prop :=
  ∀ n, P3398237172060032203.a n = A002266 n

end A002266

/-! ## A002266.P2425346874380029412

`ceil(n/5-tan(7))`
-/

namespace A002266.P2425346874380029412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 5 : ℝ) - Real.tan (7 : ℝ)⌉

end

end A002266.P2425346874380029412

namespace A002266

/-- `ceil(n/5-tan(7))` -/
def P2425346874380029412.Spec : Prop :=
  ∀ n, P2425346874380029412.a n = A002266 n

end A002266

/-! ## A002266.P14422488118217487530

`ceil(n/5-tanh(2))`
-/

namespace A002266.P14422488118217487530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 5 : ℝ) - Real.tanh (2 : ℝ)⌉

end

end A002266.P14422488118217487530

namespace A002266

/-- `ceil(n/5-tanh(2))` -/
def P14422488118217487530.Spec : Prop :=
  ∀ n, P14422488118217487530.a n = A002266 n

end A002266

/-! ## A002266.P9603450656165600088

`round(cot(2)+n/5)`
-/

namespace A002266.P9603450656165600088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cot (2 : ℝ) + ((n : ℚ) / 5 : ℝ))

end

end A002266.P9603450656165600088

namespace A002266

/-- `round(cot(2)+n/5)` -/
def P9603450656165600088.Spec : Prop :=
  ∀ n, P9603450656165600088.a n = A002266 n

end A002266

/-!
# A002267: The 15 supersingular primes: primes dividing order of Monster simple group.

The programs for A002267, there is no canonical definition to state claims against.
-/

/-! ## A002267.P1220580883664423645

`p?[A174670(n+1)]`
-/

namespace A002267.P1220580883664423645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002267.P1220580883664423645

/-! ## A002267.P4019977535292250178

`p?[A212554(n+1)]`
-/

namespace A002267.P4019977535292250178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212554 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002267.P4019977535292250178

/-! ## A002267.P12273923301308240283

`p?[A276181(n+1)]`
-/

namespace A002267.P12273923301308240283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276181 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002267.P12273923301308240283

/-! ## A002267.P5259999760002706789

`p?[A367141(n+1)]`
-/

namespace A002267.P5259999760002706789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367141 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002267.P5259999760002706789

/-! ## A002267.P4265945493509249211

`p?[record[A269524(n+1)]]`
-/

namespace A002267.P4265945493509249211
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269524 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A002267.P4265945493509249211

/-!
# A002271: Numbers m such that all odd numbers k, 1 < k < m, relatively prime to m are primes.

The programs for A002271, there is no canonical definition to state claims against.
-/

/-! ## A002271.P14463209756549225775

`A141109(n+1)/2`
-/

namespace A002271.P14463209756549225775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141109 (n + 1) : ℚ) / 2

end

end A002271.P14463209756549225775

/-! ## A002271.P16740823511129561378

`∩[2*n, A141340(n+4)]/2`
-/

namespace A002271.P16740823511129561378
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141340 (n + 4)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A002271.P16740823511129561378

/-! ## A002271.P12119968058095548906

`A001281(A141109(n+1))`
-/

namespace A002271.P12119968058095548906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A141109 (n + 1)).toNat

end

end A002271.P12119968058095548906

/-! ## A002271.P12425997114898744215

`A004526(A141109(n+1)+1)`
-/

namespace A002271.P12425997114898744215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A141109 (n + 1) + 1).toNat

end

end A002271.P12425997114898744215

/-! ## A002271.P297966296143252309

`A123108(A141109(n+1)+1)`
-/

namespace A002271.P297966296143252309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A141109 (n + 1) + 1).toNat

end

end A002271.P297966296143252309

/-!
# A002272: Theta series of 32-dimensional Quebbemann lattice Q_32.

The programs for A002272, there is no canonical definition to state claims against.
-/

/-! ## A002272.P1943969694906377304

`A071044(A002280(n))*A109145(n)`
-/

namespace A002272.P1943969694906377304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071044 (A002280 n).toNat * A109145 n

end

end A002272.P1943969694906377304

/-!
# A002273: Theta series of 28-dimensional Quebbemann lattice.

The programs for A002273, there is no canonical definition to state claims against.
-/

/-! ## A002273.P12483880656137564187

`A002520(2*n)`
-/

namespace A002273.P12483880656137564187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002520 (2 * n)

end

end A002273.P12483880656137564187

/-! ## A002273.P14874032082869856086

`A002520(A004277(n))+A000007(n)`
-/

namespace A002273.P14874032082869856086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002520 (A004277 n).toNat + A000007 n

end

end A002273.P14874032082869856086

/-! ## A002273.P9984227534236516683

`A010894(n)+A002520(A004277(n))`
-/

namespace A002273.P9984227534236516683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010894 (n + 21) + A002520 (A004277 n).toNat

end

end A002273.P9984227534236516683

/-! ## A002273.P16624146979135998651

`A164972(2*n)`
-/

namespace A002273.P16624146979135998651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164972 (2 * n)

end

end A002273.P16624146979135998651

/-!
# A002275: Repunits: (10^n - 1)/9. Often denoted by R_n.

The programs for A002275, the canonical program `A002275.P11331712682657475845` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002275 has offset 0).

The definition of A002275 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(10^n-1)/9` (program `A002275.P14686821048833844636`, by `A002275.P14686821048833844636.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002275.P14686821048833844636

`(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002275.P14686821048833844636
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1 : ℚ) / 9

end

end A002275.P14686821048833844636

namespace A002275

/-- `(10^n-1)/9` -/
def P14686821048833844636.Spec : Prop :=
  ∀ n, P14686821048833844636.a n = (A002275 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P14686821048833844636.correct : P14686821048833844636.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A002275, Nat.add_sub_cancel, A002275.P14686821048833844636.a, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A002275, Nat.add_sub_cancel, A002275.P14686821048833844636.a, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002275

/-! ## A002275.P11049415269675079912

`ogf(x/(1-11x+10x^2))`
-/

namespace A002275.P11049415269675079912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -11, 10] n

end

end A002275.P11049415269675079912

namespace A002275

/-- `ogf(x/(1-11x+10x^2))` -/
def P11049415269675079912.Spec : Prop :=
  ∀ n, P11049415269675079912.a n = A002275 n

/-- Found by the tactic `generating_function`. -/
theorem P11049415269675079912.correct : P11049415269675079912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002275, Nat.add_sub_cancel, A002275.P11049415269675079912.a, A002275.P11331712682657475845.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002275

/-! ## A002275.P11331712682657475845

`10*a(n-1)+1` with `a(0)=0`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002275

/-- `10*a(n-1)+1` -/
def P11331712682657475845.Spec : Prop :=
  ∀ n, (P11331712682657475845.a n : ℤ) = A002275 n

theorem P11331712682657475845.correct : P11331712682657475845.Spec := by
  intro n
  simp only [A002275]

end A002275

/-! ## A002275.P15134538049462454235

`a(n-1)+10^(n-1)` with `a(0)=0`
-/

namespace A002275.P15134538049462454235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002275.P15134538049462454235

namespace A002275

/-- `a(n-1)+10^(n-1)` -/
def P15134538049462454235.Spec : Prop :=
  ∀ n, P15134538049462454235.a n = (A002275 n : ℚ)

end A002275

/-! ## A002275.P13454547129769838235

`record[1+10*T(n-1,k)]` with `a(0)=0`
-/

namespace A002275.P13454547129769838235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  1 + 10 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002275.P13454547129769838235

namespace A002275

/-- `record[1+10*T(n-1,k)]` -/
def P13454547129769838235.Spec : Prop :=
  ∀ n, (P13454547129769838235.a n : ℤ) = A002275 n

end A002275

/-! ## A002275.P12219690501679169856

`record[1+10*T(n-1,k-1)]` with `a(0)=0`
-/

namespace A002275.P12219690501679169856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  1 + 10 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002275.P12219690501679169856

namespace A002275

/-- `record[1+10*T(n-1,k-1)]` -/
def P12219690501679169856.Spec : Prop :=
  ∀ n, (P12219690501679169856.a n : ℤ) = A002275 n

end A002275

/-! ## A002275.P11063202058970630241

`record[or(1, 10*T(n-1,k-1))]` with `a(0)=0`
-/

namespace A002275.P11063202058970630241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.lor 1 (10 * SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002275.P11063202058970630241

namespace A002275

/-- `record[or(1, 10*T(n-1,k-1))]` -/
def P11063202058970630241.Spec : Prop :=
  ∀ n, (P11063202058970630241.a n : ℤ) = A002275 n

end A002275

/-! ## A002275.P17594142631506801455

`round(and(10^n, -2)/9)`
-/

namespace A002275.P17594142631506801455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Int.land (10 ^ n : ℤ) (-2) : ℚ) / 9)

end

end A002275.P17594142631506801455

namespace A002275

/-- `round(and(10^n, -2)/9)` -/
def P17594142631506801455.Spec : Prop :=
  ∀ n, P17594142631506801455.a n = A002275 n

end A002275

/-! ## A002275.P3709949757070498092

`∑[and(10^n, -2)/10]`
-/

namespace A002275.P3709949757070498092
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (10 ^ n : ℤ) (-2) : ℚ) / 10

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002275.P3709949757070498092

namespace A002275

/-- `∑[and(10^n, -2)/10]` -/
def P3709949757070498092.Spec : Prop :=
  ∀ n, P3709949757070498092.a n = (A002275 n : ℚ)

end A002275

/-! ## A002275.P5476300087586293699

`lcm(10, a(n-1))+1` with `a(0)=0`
-/

namespace A002275.P5476300087586293699
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 10 (a (n - 1)) + 1

end

end A002275.P5476300087586293699

namespace A002275

/-- `lcm(10, a(n-1))+1` -/
def P5476300087586293699.Spec : Prop :=
  ∀ n, (P5476300087586293699.a n : ℤ) = A002275 n

end A002275

/-! ## A002275.P2122187480723739856

`or(1, 10*a(n-1))` with `a(0)=0`
-/

namespace A002275.P2122187480723739856
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lor 1 (10 * a (n - 1))

end

end A002275.P2122187480723739856

namespace A002275

/-- `or(1, 10*a(n-1))` -/
def P2122187480723739856.Spec : Prop :=
  ∀ n, (P2122187480723739856.a n : ℤ) = A002275 n

end A002275

/-! ## A002275.P9081580685080501300

`xor(1, 10*a(n-1))` with `a(0)=0`
-/

namespace A002275.P9081580685080501300
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.xor 1 (10 * a (n - 1))

end

end A002275.P9081580685080501300

namespace A002275

/-- `xor(1, 10*a(n-1))` -/
def P9081580685080501300.Spec : Prop :=
  ∀ n, (P9081580685080501300.a n : ℤ) = A002275 n

end A002275

/-! ## A002275.P4810295622560808693

`∑[10*a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A002275.P4810295622560808693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002275.P4810295622560808693

namespace A002275

/-- `∑[10*a(n-1)]` -/
def P4810295622560808693.Spec : Prop :=
  ∀ n, (P4810295622560808693.a n : ℤ) = A002275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4810295622560808693.correct : P4810295622560808693.Spec := by
  sequence_tactic Tactics.keepers_merged [A002275] [A002275.P4810295622560808693.f1, A002275.P4810295622560808693.a, A002275.P11331712682657475845.a] []

end A002275

/-! ## A002275.P10539387591360776491

`round(∑[10^((n-1)%(n+2))])`
-/

namespace A002275.P10539387591360776491
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) (n + 2 : ℤ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002275.P10539387591360776491

namespace A002275

/-- `round(∑[10^((n-1)%(n+2))])` -/
def P10539387591360776491.Spec : Prop :=
  ∀ n, P10539387591360776491.a n = A002275 n

end A002275

/-! ## A002275.P14846033965925961204

`∑{#}[n-1, 10^(n-(#+1))]`
-/

namespace A002275.P14846033965925961204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (10 : ℚ) ^ ((n : ℤ) - (k + 1 : ℤ) : ℤ)

end

end A002275.P14846033965925961204

namespace A002275

/-- `∑{#}[n-1, 10^(n-(#+1))]` -/
def P14846033965925961204.Spec : Prop :=
  ∀ n, P14846033965925961204.a n = (A002275 n : ℚ)

end A002275

/-! ## A002275.P18397263553979415794

`3-2*(1-5*a(n-1))` with `a(0)=0`
-/

namespace A002275.P18397263553979415794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  3 - 2 * (1 - 5 * a (n - 1))

end

end A002275.P18397263553979415794

namespace A002275

/-- `3-2*(1-5*a(n-1))` -/
def P18397263553979415794.Spec : Prop :=
  ∀ n, P18397263553979415794.a n = A002275 n

/-- Found by the tactic `keepers_merged`. -/
theorem P18397263553979415794.correct : P18397263553979415794.Spec := by
  sequence_tactic Tactics.keepers_merged [A002275] [A002275.P18397263553979415794.a, A002275.P11331712682657475845.a] []

end A002275

/-! ## A002275.P16140997774423022082

`A071762(∑[n])`
-/

namespace A002275.P16140997774423022082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071762 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002275.P16140997774423022082

namespace A002275

/-- `A071762(∑[n])` -/
def P16140997774423022082.Spec : Prop :=
  ∀ n, P16140997774423022082.a n = A002275 n

end A002275

/-! ## A002275.P17709207311237127874

`∑[A178501(n)]`
-/

namespace A002275.P17709207311237127874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178501 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002275.P17709207311237127874

namespace A002275

/-- `∑[A178501(n)]` -/
def P17709207311237127874.Spec : Prop :=
  ∀ n, P17709207311237127874.a n = A002275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17709207311237127874.correct : P17709207311237127874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002275] [A002275.P17709207311237127874.f1, A002275.P17709207311237127874.a, A002275.P11331712682657475845.a] [A178501, A178501.P17615775985067343271.a]

end A002275

/-! ## A002275.P2040577272522818785

`A047855(n)-1`
-/

namespace A002275.P2040577272522818785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047855 n - 1

end

end A002275.P2040577272522818785

namespace A002275

/-- `A047855(n)-1` -/
def P2040577272522818785.Spec : Prop :=
  ∀ n, P2040577272522818785.a n = A002275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2040577272522818785.correct : P2040577272522818785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002275] [A002275.P2040577272522818785.a, A002275.P11331712682657475845.a] [A047855, A047855.P16954364043766656981.a]

end A002275

/-! ## A002275.P16655443231611413150

`A098406(n)-2`
-/

namespace A002275.P16655443231611413150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098406 n - 2

end

end A002275.P16655443231611413150

namespace A002275

/-- `A098406(n)-2` -/
def P16655443231611413150.Spec : Prop :=
  ∀ n, P16655443231611413150.a n = A002275 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16655443231611413150.correct : P16655443231611413150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002275] [A002275.P16655443231611413150.a, A002275.P11331712682657475845.a] [A098406, A098406.P16729558480417905386.a]

end A002275

/-!
# A002276: a(n) = 2*(10^n - 1)/9.

The programs for A002276, the canonical program `A002276.P5858072646950609456` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002276 has offset 0).

The definition of A002276 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(10^n-1)/9` (program `A002276.P635565925209830132`, by `A002276.P635565925209830132.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002276.P2926083303084542076

`ogf(2x/(1-11x+10x^2))`
-/

namespace A002276.P2926083303084542076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -11, 10] n

end

end A002276.P2926083303084542076

namespace A002276

/-- `ogf(2x/(1-11x+10x^2))` -/
def P2926083303084542076.Spec : Prop :=
  ∀ n, P2926083303084542076.a n = A002276 n

/-- Found by the tactic `generating_function`. -/
theorem P2926083303084542076.correct : P2926083303084542076.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002276, Nat.add_sub_cancel, A002276.P2926083303084542076.a, A002276.P5858072646950609456.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002276

/-! ## A002276.P14913626985356616382

`a(n-1)+2*10^(n-1)` with `a(0)=0`
-/

namespace A002276.P14913626985356616382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 2 * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002276.P14913626985356616382

namespace A002276

/-- `a(n-1)+2*10^(n-1)` -/
def P14913626985356616382.Spec : Prop :=
  ∀ n, P14913626985356616382.a n = (A002276 n : ℚ)

end A002276

/-! ## A002276.P5858072646950609456

`11*a(n-1)-10*a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002276

/-- `11*a(n-1)-10*a(n-2)` -/
def P5858072646950609456.Spec : Prop :=
  ∀ n, P5858072646950609456.a n = A002276 n

theorem P5858072646950609456.correct : P5858072646950609456.Spec := by
  intro n
  simp only [A002276]

end A002276

/-! ## A002276.P13993534247050605801

`2*A002275(n)`
-/

namespace A002276.P13993534247050605801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002275 n

end

end A002276.P13993534247050605801

namespace A002276

/-- `2*A002275(n)` -/
def P13993534247050605801.Spec : Prop :=
  ∀ n, P13993534247050605801.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13993534247050605801.correct : P13993534247050605801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P13993534247050605801.a, A002276.P5858072646950609456.a] [A002275, A002275.P11331712682657475845.a]

end A002276

/-! ## A002276.P635565925209830132

`2*(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002276.P635565925209830132
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * ((10 ^ n : ℤ) - 1) : ℚ) / 9

end

end A002276.P635565925209830132

namespace A002276

/-- `2*(10^n-1)/9` -/
def P635565925209830132.Spec : Prop :=
  ∀ n, P635565925209830132.a n = (A002276 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P635565925209830132.correct : P635565925209830132.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002276, Nat.add_sub_cancel, A002276.P635565925209830132.a, A002276.P5858072646950609456.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002276, Nat.add_sub_cancel, A002276.P635565925209830132.a, A002276.P5858072646950609456.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002276

/-! ## A002276.P17540972678478363913

`lcm(2, floor(10^n/9))`
-/

namespace A002276.P17540972678478363913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ⌊(10 ^ n : ℚ) / 9⌋

end

end A002276.P17540972678478363913

namespace A002276

/-- `lcm(2, floor(10^n/9))` -/
def P17540972678478363913.Spec : Prop :=
  ∀ n, (P17540972678478363913.a n : ℤ) = A002276 n

end A002276

/-! ## A002276.P15743726853178860055

`2+a(n-1)*10` with `a(0)=0`
-/

namespace A002276.P15743726853178860055
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  2 + a (n - 1) * 10

end

end A002276.P15743726853178860055

namespace A002276

/-- `2+a(n-1)*10` -/
def P15743726853178860055.Spec : Prop :=
  ∀ n, (P15743726853178860055.a n : ℤ) = A002276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15743726853178860055.correct : P15743726853178860055.Spec := by
  sequence_tactic Tactics.keepers_merged [A002276] [A002276.P15743726853178860055.a, A002276.P5858072646950609456.a] []

end A002276

/-! ## A002276.P16739054464469029308

`or(2, 10*a(n-1))` with `a(0)=0`
-/

namespace A002276.P16739054464469029308
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lor 2 (10 * a (n - 1))

end

end A002276.P16739054464469029308

namespace A002276

/-- `or(2, 10*a(n-1))` -/
def P16739054464469029308.Spec : Prop :=
  ∀ n, (P16739054464469029308.a n : ℤ) = A002276 n

end A002276

/-! ## A002276.P9315703828278527613

`xor(2, 10*a(n-1))` with `a(0)=0`
-/

namespace A002276.P9315703828278527613
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.xor 2 (10 * a (n - 1))

end

end A002276.P9315703828278527613

namespace A002276

/-- `xor(2, 10*a(n-1))` -/
def P9315703828278527613.Spec : Prop :=
  ∀ n, (P9315703828278527613.a n : ℤ) = A002276 n

end A002276

/-! ## A002276.P11089084942281026519

`lcm(20, a(n-1))+2` with `a(0)=0`
-/

namespace A002276.P11089084942281026519
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 20 (a (n - 1)) + 2

end

end A002276.P11089084942281026519

namespace A002276

/-- `lcm(20, a(n-1))+2` -/
def P11089084942281026519.Spec : Prop :=
  ∀ n, (P11089084942281026519.a n : ℤ) = A002276 n

end A002276

/-! ## A002276.P988101317989386350

`∑[10*a(n-1)]` with `a(0)=0, a(1)=2`
-/

namespace A002276.P988101317989386350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002276.P988101317989386350

namespace A002276

/-- `∑[10*a(n-1)]` -/
def P988101317989386350.Spec : Prop :=
  ∀ n, (P988101317989386350.a n : ℤ) = A002276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P988101317989386350.correct : P988101317989386350.Spec := by
  sequence_tactic Tactics.keepers_merged [A002276] [A002276.P988101317989386350.f1, A002276.P988101317989386350.a, A002276.P5858072646950609456.a] []

end A002276

/-! ## A002276.P17911997399919549454

`4-2*(1-5*a(n-1))` with `a(0)=0`
-/

namespace A002276.P17911997399919549454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  4 - 2 * (1 - 5 * a (n - 1))

end

end A002276.P17911997399919549454

namespace A002276

/-- `4-2*(1-5*a(n-1))` -/
def P17911997399919549454.Spec : Prop :=
  ∀ n, P17911997399919549454.a n = A002276 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17911997399919549454.correct : P17911997399919549454.Spec := by
  sequence_tactic Tactics.keepers_merged [A002276] [A002276.P17911997399919549454.a, A002276.P5858072646950609456.a] []

end A002276

/-! ## A002276.P119135447771080089

`A093135(n)-1`
-/

namespace A002276.P119135447771080089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093135 n - 1

end

end A002276.P119135447771080089

namespace A002276

/-- `A093135(n)-1` -/
def P119135447771080089.Spec : Prop :=
  ∀ n, P119135447771080089.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P119135447771080089.correct : P119135447771080089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P119135447771080089.a, A002276.P5858072646950609456.a] [A093135, A093135.P9929825520349986098.a]

end A002276

/-! ## A002276.P3677580564478667525

`A094626(2*n)`
-/

namespace A002276.P3677580564478667525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094626 (2 * n)

end

end A002276.P3677580564478667525

namespace A002276

/-- `A094626(2*n)` -/
def P3677580564478667525.Spec : Prop :=
  ∀ n, P3677580564478667525.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3677580564478667525.correct : P3677580564478667525.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P3677580564478667525.a, A002276.P5858072646950609456.a] [A094626, A094626.P9020000745882011372.a]

end A002276

/-! ## A002276.P7549352282953489329

`A322925(2*n)`
-/

namespace A002276.P7549352282953489329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322925 (2 * n)

end

end A002276.P7549352282953489329

namespace A002276

/-- `A322925(2*n)` -/
def P7549352282953489329.Spec : Prop :=
  ∀ n, P7549352282953489329.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7549352282953489329.correct : P7549352282953489329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P7549352282953489329.a, A002276.P5858072646950609456.a] [A322925, A322925.P17865531283267094280.a]

end A002276

/-! ## A002276.P14302299829613925159

`A092900(Δ[n²])`
-/

namespace A002276.P14302299829613925159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092900 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A002276.P14302299829613925159

namespace A002276

/-- `A092900(Δ[n²])` -/
def P14302299829613925159.Spec : Prop :=
  ∀ n, P14302299829613925159.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14302299829613925159.correct : P14302299829613925159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P14302299829613925159.f1, A002276.P14302299829613925159.a, A002276.P5858072646950609456.a] [A092900, A092900.P10379168394471564114.a]

end A002276

/-! ## A002276.P2045649676284227033

`∑[A093136(n)]-1`
-/

namespace A002276.P2045649676284227033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093136 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A002276.P2045649676284227033

namespace A002276

/-- `∑[A093136(n)]-1` -/
def P2045649676284227033.Spec : Prop :=
  ∀ n, P2045649676284227033.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2045649676284227033.correct : P2045649676284227033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P2045649676284227033.f1, A002276.P2045649676284227033.a, A002276.P5858072646950609456.a] [A093136, A093136.P5013562672639239419.a]

end A002276

/-! ## A002276.P9278117353873083215

`Δ[A036544(n)]-2`
-/

namespace A002276.P9278117353873083215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036544 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2

end

end A002276.P9278117353873083215

namespace A002276

/-- `Δ[A036544(n)]-2` -/
def P9278117353873083215.Spec : Prop :=
  ∀ n, P9278117353873083215.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9278117353873083215.correct : P9278117353873083215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P9278117353873083215.f1, A002276.P9278117353873083215.a, A002276.P5858072646950609456.a] [A036544, A036544.P9728092277201156022.a]

end A002276

/-! ## A002276.P14533969649480994325

`2*A071762(∑[n])`
-/

namespace A002276.P14533969649480994325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A071762 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002276.P14533969649480994325

namespace A002276

/-- `2*A071762(∑[n])` -/
def P14533969649480994325.Spec : Prop :=
  ∀ n, P14533969649480994325.a n = A002276 n

end A002276

/-! ## A002276.P11348533897914507570

`2*(A047855(n)-1)`
-/

namespace A002276.P11348533897914507570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A047855 n - 1)

end

end A002276.P11348533897914507570

namespace A002276

/-- `2*(A047855(n)-1)` -/
def P11348533897914507570.Spec : Prop :=
  ∀ n, P11348533897914507570.a n = A002276 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11348533897914507570.correct : P11348533897914507570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002276] [A002276.P11348533897914507570.a, A002276.P5858072646950609456.a] [A047855, A047855.P16954364043766656981.a]

end A002276

/-!
# A002277: a(n) = 3*(10^n - 1)/9.

The programs for A002277, the canonical program `A002277.P12879065700277818312` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002277 has offset 0).

The definition of A002277 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*(10^n-1)/9` (program `A002277.P8077375527230119686`, by `A002277.P8077375527230119686.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002277.P7004318462075511993

`(10^n-1)/3`
-/

namespace A002277.P7004318462075511993
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ n : ℤ) - 1 : ℚ) / 3

end

end A002277.P7004318462075511993

namespace A002277

/-- `(10^n-1)/3` -/
def P7004318462075511993.Spec : Prop :=
  ∀ n, P7004318462075511993.a n = (A002277 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7004318462075511993.correct : P7004318462075511993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002277, Nat.add_sub_cancel, A002277.P7004318462075511993.a, A002277.P12879065700277818312.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002277, Nat.add_sub_cancel, A002277.P7004318462075511993.a, A002277.P12879065700277818312.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002277

/-! ## A002277.P18373586660725718190

`ogf(3x/(1-11x+10x^2))`
-/

namespace A002277.P18373586660725718190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3] [1, -11, 10] n

end

end A002277.P18373586660725718190

namespace A002277

/-- `ogf(3x/(1-11x+10x^2))` -/
def P18373586660725718190.Spec : Prop :=
  ∀ n, P18373586660725718190.a n = A002277 n

/-- Found by the tactic `generating_function`. -/
theorem P18373586660725718190.correct : P18373586660725718190.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002277, Nat.add_sub_cancel, A002277.P18373586660725718190.a, A002277.P12879065700277818312.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002277

/-! ## A002277.P13030119497983852490

`a(n-1)+3*10^(n-1)` with `a(0)=0`
-/

namespace A002277.P13030119497983852490
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 3 * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002277.P13030119497983852490

namespace A002277

/-- `a(n-1)+3*10^(n-1)` -/
def P13030119497983852490.Spec : Prop :=
  ∀ n, P13030119497983852490.a n = (A002277 n : ℚ)

end A002277

/-! ## A002277.P12879065700277818312

`11*a(n-1)-10*a(n-2)` with `a(0)=0, a(1)=3`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002277

/-- `11*a(n-1)-10*a(n-2)` -/
def P12879065700277818312.Spec : Prop :=
  ∀ n, P12879065700277818312.a n = A002277 n

theorem P12879065700277818312.correct : P12879065700277818312.Spec := by
  intro n
  simp only [A002277]

end A002277

/-! ## A002277.P4044027349206097955

`3*A002275(n)`
-/

namespace A002277.P4044027349206097955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002275 n

end

end A002277.P4044027349206097955

namespace A002277

/-- `3*A002275(n)` -/
def P4044027349206097955.Spec : Prop :=
  ∀ n, P4044027349206097955.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4044027349206097955.correct : P4044027349206097955.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P4044027349206097955.a, A002277.P12879065700277818312.a] [A002275, A002275.P11331712682657475845.a]

end A002277

/-! ## A002277.P8077375527230119686

`3*(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002277.P8077375527230119686
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * ((10 ^ n : ℤ) - 1) : ℚ) / 9

end

end A002277.P8077375527230119686

namespace A002277

/-- `3*(10^n-1)/9` -/
def P8077375527230119686.Spec : Prop :=
  ∀ n, P8077375527230119686.a n = (A002277 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8077375527230119686.correct : P8077375527230119686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002277, Nat.add_sub_cancel, A002277.P8077375527230119686.a, A002277.P12879065700277818312.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002277, Nat.add_sub_cancel, A002277.P8077375527230119686.a, A002277.P12879065700277818312.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002277

/-! ## A002277.P9018334144799576851

`lcm(3, round(10^n/3))`
-/

namespace A002277.P9018334144799576851
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (SequenceMachineLib.roundAway ((10 ^ n : ℚ) / 3))

end

end A002277.P9018334144799576851

namespace A002277

/-- `lcm(3, round(10^n/3))` -/
def P9018334144799576851.Spec : Prop :=
  ∀ n, (P9018334144799576851.a n : ℤ) = A002277 n

end A002277

/-! ## A002277.P15504287812160341856

`round(and(10^n, -2)/3)`
-/

namespace A002277.P15504287812160341856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Int.land (10 ^ n : ℤ) (-2) : ℚ) / 3)

end

end A002277.P15504287812160341856

namespace A002277

/-- `round(and(10^n, -2)/3)` -/
def P15504287812160341856.Spec : Prop :=
  ∀ n, P15504287812160341856.a n = A002277 n

end A002277

/-! ## A002277.P13332833760952152578

`10*a(n-1)+3` with `a(0)=0`
-/

namespace A002277.P13332833760952152578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 * a (n - 1) + 3

end

end A002277.P13332833760952152578

namespace A002277

/-- `10*a(n-1)+3` -/
def P13332833760952152578.Spec : Prop :=
  ∀ n, (P13332833760952152578.a n : ℤ) = A002277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13332833760952152578.correct : P13332833760952152578.Spec := by
  sequence_tactic Tactics.keepers_merged [A002277] [A002277.P13332833760952152578.a, A002277.P12879065700277818312.a] []

end A002277

/-! ## A002277.P13697582410933397668

`lcm(10, a(n-1))+3` with `a(0)=0`
-/

namespace A002277.P13697582410933397668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 10 (a (n - 1)) + 3

end

end A002277.P13697582410933397668

namespace A002277

/-- `lcm(10, a(n-1))+3` -/
def P13697582410933397668.Spec : Prop :=
  ∀ n, (P13697582410933397668.a n : ℤ) = A002277 n

end A002277

/-! ## A002277.P6628245351910260483

`∑[10*a(n-1)]` with `a(0)=0, a(1)=3`
-/

namespace A002277.P6628245351910260483
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002277.P6628245351910260483

namespace A002277

/-- `∑[10*a(n-1)]` -/
def P6628245351910260483.Spec : Prop :=
  ∀ n, (P6628245351910260483.a n : ℤ) = A002277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6628245351910260483.correct : P6628245351910260483.Spec := by
  sequence_tactic Tactics.keepers_merged [A002277] [A002277.P6628245351910260483.f1, A002277.P6628245351910260483.a, A002277.P12879065700277818312.a] []

end A002277

/-! ## A002277.P9589059675934489818

`5-2*(1-5*a(n-1))` with `a(0)=0`
-/

namespace A002277.P9589059675934489818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  5 - 2 * (1 - 5 * a (n - 1))

end

end A002277.P9589059675934489818

namespace A002277

/-- `5-2*(1-5*a(n-1))` -/
def P9589059675934489818.Spec : Prop :=
  ∀ n, P9589059675934489818.a n = A002277 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9589059675934489818.correct : P9589059675934489818.Spec := by
  sequence_tactic Tactics.keepers_merged [A002277] [A002277.P9589059675934489818.a, A002277.P12879065700277818312.a] []

end A002277

/-! ## A002277.P11019494517308909338

`Δ[A133462(n)]`
-/

namespace A002277.P11019494517308909338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002277.P11019494517308909338

namespace A002277

/-- `Δ[A133462(n)]` -/
def P11019494517308909338.Spec : Prop :=
  ∀ n, P11019494517308909338.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11019494517308909338.correct : P11019494517308909338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P11019494517308909338.f1, A002277.P11019494517308909338.a, A002277.P12879065700277818312.a] [A133462, A133462.P1780519613399122244.a]

end A002277

/-! ## A002277.P15377959080663104470

`A323639(n)+1`
-/

namespace A002277.P15377959080663104470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323639 n + 1

end

end A002277.P15377959080663104470

namespace A002277

/-- `A323639(n)+1` -/
def P15377959080663104470.Spec : Prop :=
  ∀ n, P15377959080663104470.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15377959080663104470.correct : P15377959080663104470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P15377959080663104470.a, A002277.P12879065700277818312.a] [A323639, A323639.P161917603830792097.a]

end A002277

/-! ## A002277.P3429143052774429440

`A093137(n)-1`
-/

namespace A002277.P3429143052774429440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093137 n - 1

end

end A002277.P3429143052774429440

namespace A002277

/-- `A093137(n)-1` -/
def P3429143052774429440.Spec : Prop :=
  ∀ n, P3429143052774429440.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3429143052774429440.correct : P3429143052774429440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P3429143052774429440.a, A002277.P12879065700277818312.a] [A093137, A093137.P11781080347520605932.a]

end A002277

/-! ## A002277.P5338646940197812688

`A133473(n)-2`
-/

namespace A002277.P5338646940197812688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133473 n - 2

end

end A002277.P5338646940197812688

namespace A002277

/-- `A133473(n)-2` -/
def P5338646940197812688.Spec : Prop :=
  ∀ n, P5338646940197812688.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5338646940197812688.correct : P5338646940197812688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P5338646940197812688.a, A002277.P12879065700277818312.a] [A133473, A133473.P4710182806496016135.a]

end A002277

/-! ## A002277.P15353754962910459322

`A133201(3*n)`
-/

namespace A002277.P15353754962910459322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133201 (3 * n)

end

end A002277.P15353754962910459322

namespace A002277

/-- `A133201(3*n)` -/
def P15353754962910459322.Spec : Prop :=
  ∀ n, P15353754962910459322.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15353754962910459322.correct : P15353754962910459322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P15353754962910459322.a, A002277.P12879065700277818312.a] [A133201, A133201.P1823863629005679127.a]

end A002277

/-! ## A002277.P9520525351442711411

`∑[A093138(n)]-1`
-/

namespace A002277.P9520525351442711411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A002277.P9520525351442711411

namespace A002277

/-- `∑[A093138(n)]-1` -/
def P9520525351442711411.Spec : Prop :=
  ∀ n, P9520525351442711411.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9520525351442711411.correct : P9520525351442711411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P9520525351442711411.f1, A002277.P9520525351442711411.a, A002277.P12879065700277818312.a] [A093138, A093138.P3564856560100504317.a]

end A002277

/-! ## A002277.P9973832745726036411

`3*A071762(∑[n])`
-/

namespace A002277.P9973832745726036411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A071762 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002277.P9973832745726036411

namespace A002277

/-- `3*A071762(∑[n])` -/
def P9973832745726036411.Spec : Prop :=
  ∀ n, P9973832745726036411.a n = A002277 n

end A002277

/-! ## A002277.P6423114583560121354

`3*(A047855(n)-1)`
-/

namespace A002277.P6423114583560121354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A047855 n - 1)

end

end A002277.P6423114583560121354

namespace A002277

/-- `3*(A047855(n)-1)` -/
def P6423114583560121354.Spec : Prop :=
  ∀ n, P6423114583560121354.a n = A002277 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6423114583560121354.correct : P6423114583560121354.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002277] [A002277.P6423114583560121354.a, A002277.P12879065700277818312.a] [A047855, A047855.P16954364043766656981.a]

end A002277

/-!
# A002278: a(n) = 4*(10^n - 1)/9.

The programs for A002278, the canonical program `A002278.P8453858393094762641` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002278 has offset 0).

The definition of A002278 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*(10^n-1)/9` (program `A002278.P8133127641389081574`, by `A002278.P8133127641389081574.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002278.P2525909823618425683

`ogf(4x/(1-11x+10x^2))`
-/

namespace A002278.P2525909823618425683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -11, 10] n

end

end A002278.P2525909823618425683

namespace A002278

/-- `ogf(4x/(1-11x+10x^2))` -/
def P2525909823618425683.Spec : Prop :=
  ∀ n, P2525909823618425683.a n = A002278 n

/-- Found by the tactic `generating_function`. -/
theorem P2525909823618425683.correct : P2525909823618425683.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002278, Nat.add_sub_cancel, A002278.P2525909823618425683.a, A002278.P8453858393094762641.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002278

/-! ## A002278.P3959938051024215744

`a(n-1)+4*10^(n-1)` with `a(0)=0`
-/

namespace A002278.P3959938051024215744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 4 * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002278.P3959938051024215744

namespace A002278

/-- `a(n-1)+4*10^(n-1)` -/
def P3959938051024215744.Spec : Prop :=
  ∀ n, P3959938051024215744.a n = (A002278 n : ℚ)

end A002278

/-! ## A002278.P8453858393094762641

`11*a(n-1)-10*a(n-2)` with `a(0)=0, a(1)=4`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002278

/-- `11*a(n-1)-10*a(n-2)` -/
def P8453858393094762641.Spec : Prop :=
  ∀ n, P8453858393094762641.a n = A002278 n

theorem P8453858393094762641.correct : P8453858393094762641.Spec := by
  intro n
  simp only [A002278]

end A002278

/-! ## A002278.P15286757554780897567

`4*A002275(n)`
-/

namespace A002278.P15286757554780897567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002275 n

end

end A002278.P15286757554780897567

namespace A002278

/-- `4*A002275(n)` -/
def P15286757554780897567.Spec : Prop :=
  ∀ n, P15286757554780897567.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15286757554780897567.correct : P15286757554780897567.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P15286757554780897567.a, A002278.P8453858393094762641.a] [A002275, A002275.P11331712682657475845.a]

end A002278

/-! ## A002278.P8133127641389081574

`4*(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002278.P8133127641389081574
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * ((10 ^ n : ℤ) - 1) : ℚ) / 9

end

end A002278.P8133127641389081574

namespace A002278

/-- `4*(10^n-1)/9` -/
def P8133127641389081574.Spec : Prop :=
  ∀ n, P8133127641389081574.a n = (A002278 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P8133127641389081574.correct : P8133127641389081574.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002278, Nat.add_sub_cancel, A002278.P8133127641389081574.a, A002278.P8453858393094762641.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002278, Nat.add_sub_cancel, A002278.P8133127641389081574.a, A002278.P8453858393094762641.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002278

/-! ## A002278.P4415468619458694632

`10*a(n-1)+4` with `a(0)=0`
-/

namespace A002278.P4415468619458694632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 * a (n - 1) + 4

end

end A002278.P4415468619458694632

namespace A002278

/-- `10*a(n-1)+4` -/
def P4415468619458694632.Spec : Prop :=
  ∀ n, (P4415468619458694632.a n : ℤ) = A002278 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4415468619458694632.correct : P4415468619458694632.Spec := by
  sequence_tactic Tactics.keepers_merged [A002278] [A002278.P4415468619458694632.a, A002278.P8453858393094762641.a] []

end A002278

/-! ## A002278.P18053235626686975622

`or(4, 10*a(n-1))` with `a(0)=0`
-/

namespace A002278.P18053235626686975622
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lor 4 (10 * a (n - 1))

end

end A002278.P18053235626686975622

namespace A002278

/-- `or(4, 10*a(n-1))` -/
def P18053235626686975622.Spec : Prop :=
  ∀ n, (P18053235626686975622.a n : ℤ) = A002278 n

end A002278

/-! ## A002278.P350696217915305592

`xor(4, 10*a(n-1))` with `a(0)=0`
-/

namespace A002278.P350696217915305592
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.xor 4 (10 * a (n - 1))

end

end A002278.P350696217915305592

namespace A002278

/-- `xor(4, 10*a(n-1))` -/
def P350696217915305592.Spec : Prop :=
  ∀ n, (P350696217915305592.a n : ℤ) = A002278 n

end A002278

/-! ## A002278.P5493387385545132868

`∑[10*a(n-1)]` with `a(0)=0, a(1)=4`
-/

namespace A002278.P5493387385545132868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 4] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002278.P5493387385545132868

namespace A002278

/-- `∑[10*a(n-1)]` -/
def P5493387385545132868.Spec : Prop :=
  ∀ n, (P5493387385545132868.a n : ℤ) = A002278 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5493387385545132868.correct : P5493387385545132868.Spec := by
  sequence_tactic Tactics.keepers_merged [A002278] [A002278.P5493387385545132868.f1, A002278.P5493387385545132868.a, A002278.P8453858393094762641.a] []

end A002278

/-! ## A002278.P450338700415338228

`lcm(4, lcm(5, a(n-1))+2)` with `a(0)=0`
-/

namespace A002278.P450338700415338228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 4 (Nat.lcm 5 (a (n - 1)) + 2)

end

end A002278.P450338700415338228

namespace A002278

/-- `lcm(4, lcm(5, a(n-1))+2)` -/
def P450338700415338228.Spec : Prop :=
  ∀ n, (P450338700415338228.a n : ℤ) = A002278 n

end A002278

/-! ## A002278.P9438618856838612358

`4-(a(n-1)-11*a(n-1))` with `a(0)=0`
-/

namespace A002278.P9438618856838612358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  4 - (a (n - 1) - 11 * a (n - 1))

end

end A002278.P9438618856838612358

namespace A002278

/-- `4-(a(n-1)-11*a(n-1))` -/
def P9438618856838612358.Spec : Prop :=
  ∀ n, P9438618856838612358.a n = A002278 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9438618856838612358.correct : P9438618856838612358.Spec := by
  sequence_tactic Tactics.keepers_merged [A002278] [A002278.P9438618856838612358.a, A002278.P8453858393094762641.a] []

end A002278

/-! ## A002278.P1172307466955500908

`A093140(n)-1`
-/

namespace A002278.P1172307466955500908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093140 n - 1

end

end A002278.P1172307466955500908

namespace A002278

/-- `A093140(n)-1` -/
def P1172307466955500908.Spec : Prop :=
  ∀ n, P1172307466955500908.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1172307466955500908.correct : P1172307466955500908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P1172307466955500908.a, A002278.P8453858393094762641.a] [A093140, A093140.P6519660077975942834.a]

end A002278

/-! ## A002278.P14174539803233754067

`2*A002276(n)`
-/

namespace A002278.P14174539803233754067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002276 n

end

end A002278.P14174539803233754067

namespace A002278

/-- `2*A002276(n)` -/
def P14174539803233754067.Spec : Prop :=
  ∀ n, P14174539803233754067.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14174539803233754067.correct : P14174539803233754067.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P14174539803233754067.a, A002278.P8453858393094762641.a] [A002276, A002276.P5858072646950609456.a]

end A002278

/-! ## A002278.P16957708712900141411

`A173776(n)-5`
-/

namespace A002278.P16957708712900141411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173776 n - 5

end

end A002278.P16957708712900141411

namespace A002278

/-- `A173776(n)-5` -/
def P16957708712900141411.Spec : Prop :=
  ∀ n, P16957708712900141411.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16957708712900141411.correct : P16957708712900141411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P16957708712900141411.a, A002278.P8453858393094762641.a] [A173776, A173776.P3419304508535140340.a]

end A002278

/-! ## A002278.P6951257858344581329

`4*A071762(∑[n])`
-/

namespace A002278.P6951257858344581329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A071762 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002278.P6951257858344581329

namespace A002278

/-- `4*A071762(∑[n])` -/
def P6951257858344581329.Spec : Prop :=
  ∀ n, P6951257858344581329.a n = A002278 n

end A002278

/-! ## A002278.P16724173405422362571

`2*(A093135(n)-1)`
-/

namespace A002278.P16724173405422362571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A093135 n - 1)

end

end A002278.P16724173405422362571

namespace A002278

/-- `2*(A093135(n)-1)` -/
def P16724173405422362571.Spec : Prop :=
  ∀ n, P16724173405422362571.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16724173405422362571.correct : P16724173405422362571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P16724173405422362571.a, A002278.P8453858393094762641.a] [A093135, A093135.P9929825520349986098.a]

end A002278

/-! ## A002278.P984809084291217048

`4*(A047855(n)-1)`
-/

namespace A002278.P984809084291217048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A047855 n - 1)

end

end A002278.P984809084291217048

namespace A002278

/-- `4*(A047855(n)-1)` -/
def P984809084291217048.Spec : Prop :=
  ∀ n, P984809084291217048.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P984809084291217048.correct : P984809084291217048.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P984809084291217048.a, A002278.P8453858393094762641.a] [A047855, A047855.P16954364043766656981.a]

end A002278

/-! ## A002278.P16520593378347217633

`2*A094626(2*n)`
-/

namespace A002278.P16520593378347217633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A094626 (2 * n)

end

end A002278.P16520593378347217633

namespace A002278

/-- `2*A094626(2*n)` -/
def P16520593378347217633.Spec : Prop :=
  ∀ n, P16520593378347217633.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16520593378347217633.correct : P16520593378347217633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P16520593378347217633.a, A002278.P8453858393094762641.a] [A094626, A094626.P9020000745882011372.a]

end A002278

/-! ## A002278.P11151193621433528618

`2*A322925(2*n)`
-/

namespace A002278.P11151193621433528618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A322925 (2 * n)

end

end A002278.P11151193621433528618

namespace A002278

/-- `2*A322925(2*n)` -/
def P11151193621433528618.Spec : Prop :=
  ∀ n, P11151193621433528618.a n = A002278 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11151193621433528618.correct : P11151193621433528618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002278] [A002278.P11151193621433528618.a, A002278.P8453858393094762641.a] [A322925, A322925.P17865531283267094280.a]

end A002278

/-!
# A002279: a(n) = 5*(10^n - 1)/9.

The programs for A002279, the canonical program `A002279.P353217221656750870` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002279 has offset 0).

The definition of A002279 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*(10^n-1)/9` (program `A002279.P15538906598064774217`, by `A002279.P15538906598064774217.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002279.P2222768151278097439

`ogf(5x/(1-11x+10x^2))`
-/

namespace A002279.P2222768151278097439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -11, 10] n

end

end A002279.P2222768151278097439

namespace A002279

/-- `ogf(5x/(1-11x+10x^2))` -/
def P2222768151278097439.Spec : Prop :=
  ∀ n, P2222768151278097439.a n = A002279 n

/-- Found by the tactic `generating_function`. -/
theorem P2222768151278097439.correct : P2222768151278097439.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002279, Nat.add_sub_cancel, A002279.P2222768151278097439.a, A002279.P353217221656750870.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002279

/-! ## A002279.P10315742170194063117

`a(n-1)+5*10^(n-1)` with `a(0)=0`
-/

namespace A002279.P10315742170194063117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 5 * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002279.P10315742170194063117

namespace A002279

/-- `a(n-1)+5*10^(n-1)` -/
def P10315742170194063117.Spec : Prop :=
  ∀ n, P10315742170194063117.a n = (A002279 n : ℚ)

end A002279

/-! ## A002279.P353217221656750870

`11*a(n-1)-10*a(n-2)` with `a(0)=0, a(1)=5`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002279

/-- `11*a(n-1)-10*a(n-2)` -/
def P353217221656750870.Spec : Prop :=
  ∀ n, P353217221656750870.a n = A002279 n

theorem P353217221656750870.correct : P353217221656750870.Spec := by
  intro n
  simp only [A002279]

end A002279

/-! ## A002279.P11461900835291481565

`5*A002275(n)`
-/

namespace A002279.P11461900835291481565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A002275 n

end

end A002279.P11461900835291481565

namespace A002279

/-- `5*A002275(n)` -/
def P11461900835291481565.Spec : Prop :=
  ∀ n, P11461900835291481565.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11461900835291481565.correct : P11461900835291481565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P11461900835291481565.a, A002279.P353217221656750870.a] [A002275, A002275.P11331712682657475845.a]

end A002279

/-! ## A002279.P15538906598064774217

`5*(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002279.P15538906598064774217
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 * ((10 ^ n : ℤ) - 1) : ℚ) / 9

end

end A002279.P15538906598064774217

namespace A002279

/-- `5*(10^n-1)/9` -/
def P15538906598064774217.Spec : Prop :=
  ∀ n, P15538906598064774217.a n = (A002279 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P15538906598064774217.correct : P15538906598064774217.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002279, Nat.add_sub_cancel, A002279.P15538906598064774217.a, A002279.P353217221656750870.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002279, Nat.add_sub_cancel, A002279.P15538906598064774217.a, A002279.P353217221656750870.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002279

/-! ## A002279.P2472296934073260352

`lcm(5, floor(10^n/9))`
-/

namespace A002279.P2472296934073260352
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 5 ⌊(10 ^ n : ℚ) / 9⌋

end

end A002279.P2472296934073260352

namespace A002279

/-- `lcm(5, floor(10^n/9))` -/
def P2472296934073260352.Spec : Prop :=
  ∀ n, (P2472296934073260352.a n : ℤ) = A002279 n

end A002279

/-! ## A002279.P7678217338310220990

`10*a(n-1)+5` with `a(0)=0`
-/

namespace A002279.P7678217338310220990
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 * a (n - 1) + 5

end

end A002279.P7678217338310220990

namespace A002279

/-- `10*a(n-1)+5` -/
def P7678217338310220990.Spec : Prop :=
  ∀ n, (P7678217338310220990.a n : ℤ) = A002279 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7678217338310220990.correct : P7678217338310220990.Spec := by
  sequence_tactic Tactics.keepers_merged [A002279] [A002279.P7678217338310220990.a, A002279.P353217221656750870.a] []

end A002279

/-! ## A002279.P10364446986314039737

`∑[10*a(n-1)]` with `a(0)=0, a(1)=5`
-/

namespace A002279.P10364446986314039737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002279.P10364446986314039737

namespace A002279

/-- `∑[10*a(n-1)]` -/
def P10364446986314039737.Spec : Prop :=
  ∀ n, (P10364446986314039737.a n : ℤ) = A002279 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10364446986314039737.correct : P10364446986314039737.Spec := by
  sequence_tactic Tactics.keepers_merged [A002279] [A002279.P10364446986314039737.f1, A002279.P10364446986314039737.a, A002279.P353217221656750870.a] []

end A002279

/-! ## A002279.P9980604769946682298

`5*or(1, 2*a(n-1))` with `a(0)=0`
-/

namespace A002279.P9980604769946682298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  5 * Nat.lor 1 (2 * a (n - 1))

end

end A002279.P9980604769946682298

namespace A002279

/-- `5*or(1, 2*a(n-1))` -/
def P9980604769946682298.Spec : Prop :=
  ∀ n, (P9980604769946682298.a n : ℤ) = A002279 n

end A002279

/-! ## A002279.P14888223004142532285

`5*xor(1, 2*a(n-1))` with `a(0)=0`
-/

namespace A002279.P14888223004142532285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  5 * Nat.xor 1 (2 * a (n - 1))

end

end A002279.P14888223004142532285

namespace A002279

/-- `5*xor(1, 2*a(n-1))` -/
def P14888223004142532285.Spec : Prop :=
  ∀ n, (P14888223004142532285.a n : ℤ) = A002279 n

end A002279

/-! ## A002279.P5346849109869279137

`5*(3-2*(1-a(n-1)))` with `a(0)=0`
-/

namespace A002279.P5346849109869279137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  5 * (3 - 2 * (1 - a (n - 1)))

end

end A002279.P5346849109869279137

namespace A002279

/-- `5*(3-2*(1-a(n-1)))` -/
def P5346849109869279137.Spec : Prop :=
  ∀ n, P5346849109869279137.a n = A002279 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5346849109869279137.correct : P5346849109869279137.Spec := by
  sequence_tactic Tactics.keepers_merged [A002279] [A002279.P5346849109869279137.a, A002279.P353217221656750870.a] []

end A002279

/-! ## A002279.P12210474980985169500

`A093142(n)-1`
-/

namespace A002279.P12210474980985169500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093142 n - 1

end

end A002279.P12210474980985169500

namespace A002279

/-- `A093142(n)-1` -/
def P12210474980985169500.Spec : Prop :=
  ∀ n, P12210474980985169500.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12210474980985169500.correct : P12210474980985169500.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P12210474980985169500.a, A002279.P353217221656750870.a] [A093142, A093142.P4498703461574976086.a]

end A002279

/-! ## A002279.P13745501377642452352

`A178769(n)-2`
-/

namespace A002279.P13745501377642452352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178769 n - 2

end

end A002279.P13745501377642452352

namespace A002279

/-- `A178769(n)-2` -/
def P13745501377642452352.Spec : Prop :=
  ∀ n, P13745501377642452352.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13745501377642452352.correct : P13745501377642452352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P13745501377642452352.a, A002279.P353217221656750870.a] [A178769, A178769.P17793131679519031593.a]

end A002279

/-! ## A002279.P2461973988534690746

`A322927(2*n)`
-/

namespace A002279.P2461973988534690746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322927 (2 * n)

end

end A002279.P2461973988534690746

namespace A002279

/-- `A322927(2*n)` -/
def P2461973988534690746.Spec : Prop :=
  ∀ n, P2461973988534690746.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2461973988534690746.correct : P2461973988534690746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P2461973988534690746.a, A002279.P353217221656750870.a] [A322927, A322927.P8022655591787721998.a]

end A002279

/-! ## A002279.P8804042961761766200

`∑[A093143(n)]-1`
-/

namespace A002279.P8804042961761766200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093143 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A002279.P8804042961761766200

namespace A002279

/-- `∑[A093143(n)]-1` -/
def P8804042961761766200.Spec : Prop :=
  ∀ n, P8804042961761766200.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8804042961761766200.correct : P8804042961761766200.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P8804042961761766200.f1, A002279.P8804042961761766200.a, A002279.P353217221656750870.a] [A093143, A093143.P12805157431638662158.a]

end A002279

/-! ## A002279.P10332388464277919147

`5*A071762(∑[n])`
-/

namespace A002279.P10332388464277919147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A071762 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002279.P10332388464277919147

namespace A002279

/-- `5*A071762(∑[n])` -/
def P10332388464277919147.Spec : Prop :=
  ∀ n, P10332388464277919147.a n = A002279 n

end A002279

/-! ## A002279.P4431962928092826422

`5*(A047855(n)-1)`
-/

namespace A002279.P4431962928092826422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A047855 n - 1)

end

end A002279.P4431962928092826422

namespace A002279

/-- `5*(A047855(n)-1)` -/
def P4431962928092826422.Spec : Prop :=
  ∀ n, P4431962928092826422.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4431962928092826422.correct : P4431962928092826422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P4431962928092826422.a, A002279.P353217221656750870.a] [A047855, A047855.P16954364043766656981.a]

end A002279

/-! ## A002279.P4916386940942515526

`5*(A098406(n)-2)`
-/

namespace A002279.P4916386940942515526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A098406 n - 2)

end

end A002279.P4916386940942515526

namespace A002279

/-- `5*(A098406(n)-2)` -/
def P4916386940942515526.Spec : Prop :=
  ∀ n, P4916386940942515526.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4916386940942515526.correct : P4916386940942515526.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P4916386940942515526.a, A002279.P353217221656750870.a] [A098406, A098406.P16729558480417905386.a]

end A002279

/-! ## A002279.P569226856069136181

`5*A081857(2*n)`
-/

namespace A002279.P569226856069136181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A081857 (2 * n)

end

end A002279.P569226856069136181

namespace A002279

/-- `5*A081857(2*n)` -/
def P569226856069136181.Spec : Prop :=
  ∀ n, P569226856069136181.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P569226856069136181.correct : P569226856069136181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P569226856069136181.a, A002279.P353217221656750870.a] [A081857, A081857.P13674883407381429939.a]

end A002279

/-! ## A002279.P10580925385303892448

`5*(A173735(n)-3)`
-/

namespace A002279.P10580925385303892448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A173735 n - 3)

end

end A002279.P10580925385303892448

namespace A002279

/-- `5*(A173735(n)-3)` -/
def P10580925385303892448.Spec : Prop :=
  ∀ n, P10580925385303892448.a n = A002279 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10580925385303892448.correct : P10580925385303892448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002279] [A002279.P10580925385303892448.a, A002279.P353217221656750870.a] [A173735, A173735.P15068889902444485158.a]

end A002279

/-!
# A002280: a(n) = 6*(10^n - 1)/9.

The programs for A002280, the canonical program `A002280.P16042412326128935504` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002280 has offset 0).

The definition of A002280 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*(10^n-1)/9` (program `A002280.P10832444779031116941`, by `A002280.P10832444779031116941.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002280.P10937623110393349661

`ogf(6x/(1-11x+10x^2))`
-/

namespace A002280.P10937623110393349661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -11, 10] n

end

end A002280.P10937623110393349661

namespace A002280

/-- `ogf(6x/(1-11x+10x^2))` -/
def P10937623110393349661.Spec : Prop :=
  ∀ n, P10937623110393349661.a n = A002280 n

/-- Found by the tactic `generating_function`. -/
theorem P10937623110393349661.correct : P10937623110393349661.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002280, Nat.add_sub_cancel, A002280.P10937623110393349661.a, A002280.P16042412326128935504.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002280

/-! ## A002280.P6887107999654155743

`a(n-1)+6*10^(n-1)` with `a(0)=0`
-/

namespace A002280.P6887107999654155743
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 6 * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002280.P6887107999654155743

namespace A002280

/-- `a(n-1)+6*10^(n-1)` -/
def P6887107999654155743.Spec : Prop :=
  ∀ n, P6887107999654155743.a n = (A002280 n : ℚ)

end A002280

/-! ## A002280.P16042412326128935504

`11*a(n-1)-10*a(n-2)` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002280

/-- `11*a(n-1)-10*a(n-2)` -/
def P16042412326128935504.Spec : Prop :=
  ∀ n, P16042412326128935504.a n = A002280 n

theorem P16042412326128935504.correct : P16042412326128935504.Spec := by
  intro n
  simp only [A002280]

end A002280

/-! ## A002280.P8067499513239467528

`6*A002275(n)`
-/

namespace A002280.P8067499513239467528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A002275 n

end

end A002280.P8067499513239467528

namespace A002280

/-- `6*A002275(n)` -/
def P8067499513239467528.Spec : Prop :=
  ∀ n, P8067499513239467528.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8067499513239467528.correct : P8067499513239467528.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P8067499513239467528.a, A002280.P16042412326128935504.a] [A002275, A002275.P11331712682657475845.a]

end A002280

/-! ## A002280.P10832444779031116941

`6*(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002280.P10832444779031116941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 * ((10 ^ n : ℤ) - 1) : ℚ) / 9

end

end A002280.P10832444779031116941

namespace A002280

/-- `6*(10^n-1)/9` -/
def P10832444779031116941.Spec : Prop :=
  ∀ n, P10832444779031116941.a n = (A002280 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10832444779031116941.correct : P10832444779031116941.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002280, Nat.add_sub_cancel, A002280.P10832444779031116941.a, A002280.P16042412326128935504.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002280, Nat.add_sub_cancel, A002280.P10832444779031116941.a, A002280.P16042412326128935504.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002280

/-! ## A002280.P16318028986558637569

`lcm(2, floor(10^n/3))`
-/

namespace A002280.P16318028986558637569
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 2 ⌊(10 ^ n : ℚ) / 3⌋

end

end A002280.P16318028986558637569

namespace A002280

/-- `lcm(2, floor(10^n/3))` -/
def P16318028986558637569.Spec : Prop :=
  ∀ n, (P16318028986558637569.a n : ℤ) = A002280 n

end A002280

/-! ## A002280.P7324341616261985902

`10*a(n-1)+6` with `a(0)=0`
-/

namespace A002280.P7324341616261985902
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 * a (n - 1) + 6

end

end A002280.P7324341616261985902

namespace A002280

/-- `10*a(n-1)+6` -/
def P7324341616261985902.Spec : Prop :=
  ∀ n, (P7324341616261985902.a n : ℤ) = A002280 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7324341616261985902.correct : P7324341616261985902.Spec := by
  sequence_tactic Tactics.keepers_merged [A002280] [A002280.P7324341616261985902.a, A002280.P16042412326128935504.a] []

end A002280

/-! ## A002280.P15098319154220350188

`∑[10*a(n-1)]` with `a(0)=0, a(1)=6`
-/

namespace A002280.P15098319154220350188
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002280.P15098319154220350188

namespace A002280

/-- `∑[10*a(n-1)]` -/
def P15098319154220350188.Spec : Prop :=
  ∀ n, (P15098319154220350188.a n : ℤ) = A002280 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15098319154220350188.correct : P15098319154220350188.Spec := by
  sequence_tactic Tactics.keepers_merged [A002280] [A002280.P15098319154220350188.f1, A002280.P15098319154220350188.a, A002280.P16042412326128935504.a] []

end A002280

/-! ## A002280.P17440875574863268710

`lcm(20, a(n-1))+6` with `a(0)=0, a(1)=6`
-/

namespace A002280.P17440875574863268710
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n a =>
  Nat.lcm 20 (a (n - 1)) + 6

end

end A002280.P17440875574863268710

namespace A002280

/-- `lcm(20, a(n-1))+6` -/
def P17440875574863268710.Spec : Prop :=
  ∀ n, (P17440875574863268710.a n : ℤ) = A002280 n

end A002280

/-! ## A002280.P15996277107785918916

`10-2*(2-5*a(n-1))` with `a(0)=0`
-/

namespace A002280.P15996277107785918916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  10 - 2 * (2 - 5 * a (n - 1))

end

end A002280.P15996277107785918916

namespace A002280

/-- `10-2*(2-5*a(n-1))` -/
def P15996277107785918916.Spec : Prop :=
  ∀ n, P15996277107785918916.a n = A002280 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15996277107785918916.correct : P15996277107785918916.Spec := by
  sequence_tactic Tactics.keepers_merged [A002280] [A002280.P15996277107785918916.a, A002280.P16042412326128935504.a] []

end A002280

/-! ## A002280.P18373066929499815633

`2*A002277(n)`
-/

namespace A002280.P18373066929499815633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002277 n

end

end A002280.P18373066929499815633

namespace A002280

/-- `2*A002277(n)` -/
def P18373066929499815633.Spec : Prop :=
  ∀ n, P18373066929499815633.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18373066929499815633.correct : P18373066929499815633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P18373066929499815633.a, A002280.P16042412326128935504.a] [A002277, A002277.P12879065700277818312.a]

end A002280

/-! ## A002280.P18014193991830085854

`3*A002276(n)`
-/

namespace A002280.P18014193991830085854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002276 n

end

end A002280.P18014193991830085854

namespace A002280

/-- `3*A002276(n)` -/
def P18014193991830085854.Spec : Prop :=
  ∀ n, P18014193991830085854.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18014193991830085854.correct : P18014193991830085854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P18014193991830085854.a, A002280.P16042412326128935504.a] [A002276, A002276.P5858072646950609456.a]

end A002280

/-! ## A002280.P16993615404478372063

`∑[A090019(n)]-1`
-/

namespace A002280.P16993615404478372063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090019 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A002280.P16993615404478372063

namespace A002280

/-- `∑[A090019(n)]-1` -/
def P16993615404478372063.Spec : Prop :=
  ∀ n, P16993615404478372063.a n = A002280 n

end A002280

/-! ## A002280.P8180235544469562377

`Δ[2*A133462(n)]`
-/

namespace A002280.P8180235544469562377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A133462 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A002280.P8180235544469562377

namespace A002280

/-- `Δ[2*A133462(n)]` -/
def P8180235544469562377.Spec : Prop :=
  ∀ n, P8180235544469562377.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8180235544469562377.correct : P8180235544469562377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P8180235544469562377.f1, A002280.P8180235544469562377.a, A002280.P16042412326128935504.a] [A133462, A133462.P1780519613399122244.a]

end A002280

/-! ## A002280.P925475882060014458

`A067275(n+1)-1`
-/

namespace A002280.P925475882060014458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067275 (n + 1) - 1

end

end A002280.P925475882060014458

namespace A002280

/-- `A067275(n+1)-1` -/
def P925475882060014458.Spec : Prop :=
  ∀ n, P925475882060014458.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P925475882060014458.correct : P925475882060014458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P925475882060014458.a, A002280.P16042412326128935504.a] [A067275, A067275.P9874333317425327769.a]

end A002280

/-! ## A002280.P11171247350922241019

`2*(A323639(n)+1)`
-/

namespace A002280.P11171247350922241019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A323639 n + 1)

end

end A002280.P11171247350922241019

namespace A002280

/-- `2*(A323639(n)+1)` -/
def P11171247350922241019.Spec : Prop :=
  ∀ n, P11171247350922241019.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11171247350922241019.correct : P11171247350922241019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P11171247350922241019.a, A002280.P16042412326128935504.a] [A323639, A323639.P161917603830792097.a]

end A002280

/-! ## A002280.P10632219528892815774

`2*(A093137(n)-1)`
-/

namespace A002280.P10632219528892815774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A093137 n - 1)

end

end A002280.P10632219528892815774

namespace A002280

/-- `2*(A093137(n)-1)` -/
def P10632219528892815774.Spec : Prop :=
  ∀ n, P10632219528892815774.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10632219528892815774.correct : P10632219528892815774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P10632219528892815774.a, A002280.P16042412326128935504.a] [A093137, A093137.P11781080347520605932.a]

end A002280

/-! ## A002280.P7167040902754065239

`A289006(3*n+1)`
-/

namespace A002280.P7167040902754065239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289006 (3 * n + 1)

end

end A002280.P7167040902754065239

namespace A002280

/-- `A289006(3*n+1)` -/
def P7167040902754065239.Spec : Prop :=
  ∀ n, P7167040902754065239.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7167040902754065239.correct : P7167040902754065239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P7167040902754065239.a, A002280.P16042412326128935504.a] [A289006, A289006.P4105836352211906280.a]

end A002280

/-! ## A002280.P13855376626554679446

`3*(A093135(n)-1)`
-/

namespace A002280.P13855376626554679446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A093135 n - 1)

end

end A002280.P13855376626554679446

namespace A002280

/-- `3*(A093135(n)-1)` -/
def P13855376626554679446.Spec : Prop :=
  ∀ n, P13855376626554679446.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13855376626554679446.correct : P13855376626554679446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P13855376626554679446.a, A002280.P16042412326128935504.a] [A093135, A093135.P9929825520349986098.a]

end A002280

/-! ## A002280.P6795243239692270242

`2*(A133473(n)-2)`
-/

namespace A002280.P6795243239692270242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A133473 n - 2)

end

end A002280.P6795243239692270242

namespace A002280

/-- `2*(A133473(n)-2)` -/
def P6795243239692270242.Spec : Prop :=
  ∀ n, P6795243239692270242.a n = A002280 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6795243239692270242.correct : P6795243239692270242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002280] [A002280.P6795243239692270242.a, A002280.P16042412326128935504.a] [A133473, A133473.P4710182806496016135.a]

end A002280

/-!
# A002281: a(n) = 7*(10^n - 1)/9.

The programs for A002281, the canonical program `A002281.P10588741059418973815` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002281 has offset 0).

The definition of A002281 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*(10^n-1)/9` (program `A002281.P17585489159388756891`, by `A002281.P17585489159388756891.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002281.P6424791290391945439

`ogf(7x/(1-11x+10x^2))`
-/

namespace A002281.P6424791290391945439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 7] [1, -11, 10] n

end

end A002281.P6424791290391945439

namespace A002281

/-- `ogf(7x/(1-11x+10x^2))` -/
def P6424791290391945439.Spec : Prop :=
  ∀ n, P6424791290391945439.a n = A002281 n

/-- Found by the tactic `generating_function`. -/
theorem P6424791290391945439.correct : P6424791290391945439.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002281, Nat.add_sub_cancel, A002281.P6424791290391945439.a, A002281.P10588741059418973815.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002281

/-! ## A002281.P4695450323177859806

`a(n-1)+7*10^(n-1)` with `a(0)=0`
-/

namespace A002281.P4695450323177859806
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 7 * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002281.P4695450323177859806

namespace A002281

/-- `a(n-1)+7*10^(n-1)` -/
def P4695450323177859806.Spec : Prop :=
  ∀ n, P4695450323177859806.a n = (A002281 n : ℚ)

end A002281

/-! ## A002281.P10588741059418973815

`11*a(n-1)-10*a(n-2)` with `a(0)=0, a(1)=7`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002281

/-- `11*a(n-1)-10*a(n-2)` -/
def P10588741059418973815.Spec : Prop :=
  ∀ n, P10588741059418973815.a n = A002281 n

theorem P10588741059418973815.correct : P10588741059418973815.Spec := by
  intro n
  simp only [A002281]

end A002281

/-! ## A002281.P4754797505407973561

`7*A002275(n)`
-/

namespace A002281.P4754797505407973561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A002275 n

end

end A002281.P4754797505407973561

namespace A002281

/-- `7*A002275(n)` -/
def P4754797505407973561.Spec : Prop :=
  ∀ n, P4754797505407973561.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4754797505407973561.correct : P4754797505407973561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P4754797505407973561.a, A002281.P10588741059418973815.a] [A002275, A002275.P11331712682657475845.a]

end A002281

/-! ## A002281.P17585489159388756891

`7*(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002281.P17585489159388756891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * ((10 ^ n : ℤ) - 1) : ℚ) / 9

end

end A002281.P17585489159388756891

namespace A002281

/-- `7*(10^n-1)/9` -/
def P17585489159388756891.Spec : Prop :=
  ∀ n, P17585489159388756891.a n = (A002281 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17585489159388756891.correct : P17585489159388756891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002281, Nat.add_sub_cancel, A002281.P17585489159388756891.a, A002281.P10588741059418973815.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002281, Nat.add_sub_cancel, A002281.P17585489159388756891.a, A002281.P10588741059418973815.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002281

/-! ## A002281.P17496075048498927308

`10*a(n-1)+7` with `a(0)=0`
-/

namespace A002281.P17496075048498927308
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 * a (n - 1) + 7

end

end A002281.P17496075048498927308

namespace A002281

/-- `10*a(n-1)+7` -/
def P17496075048498927308.Spec : Prop :=
  ∀ n, (P17496075048498927308.a n : ℤ) = A002281 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17496075048498927308.correct : P17496075048498927308.Spec := by
  sequence_tactic Tactics.keepers_merged [A002281] [A002281.P17496075048498927308.a, A002281.P10588741059418973815.a] []

end A002281

/-! ## A002281.P2717573032605828039

`lcm(10, a(n-1))+7` with `a(0)=0`
-/

namespace A002281.P2717573032605828039
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 10 (a (n - 1)) + 7

end

end A002281.P2717573032605828039

namespace A002281

/-- `lcm(10, a(n-1))+7` -/
def P2717573032605828039.Spec : Prop :=
  ∀ n, (P2717573032605828039.a n : ℤ) = A002281 n

end A002281

/-! ## A002281.P635487483074948744

`∑[10*a(n-1)]` with `a(0)=0, a(1)=7`
-/

namespace A002281.P635487483074948744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 7] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002281.P635487483074948744

namespace A002281

/-- `∑[10*a(n-1)]` -/
def P635487483074948744.Spec : Prop :=
  ∀ n, (P635487483074948744.a n : ℤ) = A002281 n

/-- Found by the tactic `keepers_merged`. -/
theorem P635487483074948744.correct : P635487483074948744.Spec := by
  sequence_tactic Tactics.keepers_merged [A002281] [A002281.P635487483074948744.f1, A002281.P635487483074948744.a, A002281.P10588741059418973815.a] []

end A002281

/-! ## A002281.P8255745809994393402

`∑[lcm(7, floor(10^(n-1)))]`
-/

namespace A002281.P8255745809994393402
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 7 ⌊(10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002281.P8255745809994393402

namespace A002281

/-- `∑[lcm(7, floor(10^(n-1)))]` -/
def P8255745809994393402.Spec : Prop :=
  ∀ n, (P8255745809994393402.a n : ℤ) = A002281 n

end A002281

/-! ## A002281.P2084711702502646320

`∑[A196662(n)]-1`
-/

namespace A002281.P2084711702502646320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A002281.P2084711702502646320

namespace A002281

/-- `∑[A196662(n)]-1` -/
def P2084711702502646320.Spec : Prop :=
  ∀ n, P2084711702502646320.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2084711702502646320.correct : P2084711702502646320.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P2084711702502646320.f1, A002281.P2084711702502646320.a, A002281.P10588741059418973815.a] [A196662, A196662.P16049701418617446153.a]

end A002281

/-! ## A002281.P16062824809577533434

`7*A081857(2*n)`
-/

namespace A002281.P16062824809577533434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A081857 (2 * n)

end

end A002281.P16062824809577533434

namespace A002281

/-- `7*A081857(2*n)` -/
def P16062824809577533434.Spec : Prop :=
  ∀ n, P16062824809577533434.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16062824809577533434.correct : P16062824809577533434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P16062824809577533434.a, A002281.P10588741059418973815.a] [A081857, A081857.P13674883407381429939.a]

end A002281

/-! ## A002281.P4166883225884621686

`A002278(n)+A002277(n)`
-/

namespace A002281.P4166883225884621686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002278 n + A002277 n

end

end A002281.P4166883225884621686

namespace A002281

/-- `A002278(n)+A002277(n)` -/
def P4166883225884621686.Spec : Prop :=
  ∀ n, P4166883225884621686.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4166883225884621686.correct : P4166883225884621686.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P4166883225884621686.a, A002281.P10588741059418973815.a] [A002277, A002277.P12879065700277818312.a, A002278, A002278.P8453858393094762641.a]

end A002281

/-! ## A002281.P2583455424881651534

`A002279(n)+A002276(n)`
-/

namespace A002281.P2583455424881651534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002279 n + A002276 n

end

end A002281.P2583455424881651534

namespace A002281

/-- `A002279(n)+A002276(n)` -/
def P2583455424881651534.Spec : Prop :=
  ∀ n, P2583455424881651534.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2583455424881651534.correct : P2583455424881651534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P2583455424881651534.a, A002281.P10588741059418973815.a] [A002276, A002276.P5858072646950609456.a, A002279, A002279.P353217221656750870.a]

end A002281

/-! ## A002281.P12756695652719221805

`A002280(n)+A002275(n)`
-/

namespace A002281.P12756695652719221805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002280 n + A002275 n

end

end A002281.P12756695652719221805

namespace A002281

/-- `A002280(n)+A002275(n)` -/
def P12756695652719221805.Spec : Prop :=
  ∀ n, P12756695652719221805.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12756695652719221805.correct : P12756695652719221805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P12756695652719221805.a, A002281.P10588741059418973815.a] [A002275, A002275.P11331712682657475845.a, A002280, A002280.P16042412326128935504.a]

end A002281

/-! ## A002281.P5930789025095104894

`A002282(n)-A002275(n)`
-/

namespace A002281.P5930789025095104894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002282 n - A002275 n

end

end A002281.P5930789025095104894

namespace A002281

/-- `A002282(n)-A002275(n)` -/
def P5930789025095104894.Spec : Prop :=
  ∀ n, P5930789025095104894.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5930789025095104894.correct : P5930789025095104894.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P5930789025095104894.a, A002281.P10588741059418973815.a] [A002275, A002275.P11331712682657475845.a, A002282, A002282.P11594694327652366288.a]

end A002281

/-! ## A002281.P7360986999713700269

`A002283(n)-A002276(n)`
-/

namespace A002281.P7360986999713700269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002283 n - A002276 n

end

end A002281.P7360986999713700269

namespace A002281

/-- `A002283(n)-A002276(n)` -/
def P7360986999713700269.Spec : Prop :=
  ∀ n, P7360986999713700269.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7360986999713700269.correct : P7360986999713700269.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P7360986999713700269.a, A002281.P10588741059418973815.a] [A002276, A002276.P5858072646950609456.a, A002283, A002283.P2252111154706607536.a]

end A002281

/-! ## A002281.P228311294742557884

`A011557(n)-A093135(n)`
-/

namespace A002281.P228311294742557884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n - A093135 n

end

end A002281.P228311294742557884

namespace A002281

/-- `A011557(n)-A093135(n)` -/
def P228311294742557884.Spec : Prop :=
  ∀ n, P228311294742557884.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P228311294742557884.correct : P228311294742557884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P228311294742557884.a, A002281.P10588741059418973815.a] [A011557, A011557.P11220211478167790856.a, A093135, A093135.P9929825520349986098.a]

end A002281

/-! ## A002281.P7542373585570542597

`A011557(n)-∑[A093136(n)]`
-/

namespace A002281.P7542373585570542597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093136 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002281.P7542373585570542597

namespace A002281

/-- `A011557(n)-∑[A093136(n)]` -/
def P7542373585570542597.Spec : Prop :=
  ∀ n, P7542373585570542597.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7542373585570542597.correct : P7542373585570542597.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P7542373585570542597.f1, A002281.P7542373585570542597.a, A002281.P10588741059418973815.a] [A011557, A011557.P11220211478167790856.a, A093136, A093136.P5013562672639239419.a]

end A002281

/-! ## A002281.P8931409261806892751

`A002283(n)-A322925(2*n)`
-/

namespace A002281.P8931409261806892751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002283 n - A322925 (2 * n)

end

end A002281.P8931409261806892751

namespace A002281

/-- `A002283(n)-A322925(2*n)` -/
def P8931409261806892751.Spec : Prop :=
  ∀ n, P8931409261806892751.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8931409261806892751.correct : P8931409261806892751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P8931409261806892751.a, A002281.P10588741059418973815.a] [A002283, A002283.P2252111154706607536.a, A322925, A322925.P17865531283267094280.a]

end A002281

/-! ## A002281.P7521929274790035115

`A002275(n)+A002277(n)+A002277(n)`
-/

namespace A002281.P7521929274790035115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 n + (A002277 n + A002277 n)

end

end A002281.P7521929274790035115

namespace A002281

/-- `A002275(n)+A002277(n)+A002277(n)` -/
def P7521929274790035115.Spec : Prop :=
  ∀ n, P7521929274790035115.a n = A002281 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7521929274790035115.correct : P7521929274790035115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002281] [A002281.P7521929274790035115.a, A002281.P10588741059418973815.a] [A002275, A002275.P11331712682657475845.a, A002277, A002277.P12879065700277818312.a]

end A002281

/-!
# A002282: a(n) = 8*(10^n - 1)/9.

The programs for A002282, the canonical program `A002282.P11594694327652366288` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002282 has offset 0).

The definition of A002282 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*(10^n-1)/9` (program `A002282.P4838157422692561214`, by `A002282.P4838157422692561214.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002282.P16491845156247073676

`ogf(8x/(1-11x+10x^2))`
-/

namespace A002282.P16491845156247073676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8] [1, -11, 10] n

end

end A002282.P16491845156247073676

namespace A002282

/-- `ogf(8x/(1-11x+10x^2))` -/
def P16491845156247073676.Spec : Prop :=
  ∀ n, P16491845156247073676.a n = A002282 n

/-- Found by the tactic `generating_function`. -/
theorem P16491845156247073676.correct : P16491845156247073676.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002282, Nat.add_sub_cancel, A002282.P16491845156247073676.a, A002282.P11594694327652366288.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A002282

/-! ## A002282.P8506443753847990415

`a(n-1)+8*10^(n-1)` with `a(0)=0`
-/

namespace A002282.P8506443753847990415
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + 8 * (10 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A002282.P8506443753847990415

namespace A002282

/-- `a(n-1)+8*10^(n-1)` -/
def P8506443753847990415.Spec : Prop :=
  ∀ n, P8506443753847990415.a n = (A002282 n : ℚ)

end A002282

/-! ## A002282.P11594694327652366288

`11*a(n-1)-10*a(n-2)` with `a(0)=0, a(1)=8`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002282

/-- `11*a(n-1)-10*a(n-2)` -/
def P11594694327652366288.Spec : Prop :=
  ∀ n, P11594694327652366288.a n = A002282 n

theorem P11594694327652366288.correct : P11594694327652366288.Spec := by
  intro n
  simp only [A002282]

end A002282

/-! ## A002282.P16326920109035614587

`8*A002275(n)`
-/

namespace A002282.P16326920109035614587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A002275 n

end

end A002282.P16326920109035614587

namespace A002282

/-- `8*A002275(n)` -/
def P16326920109035614587.Spec : Prop :=
  ∀ n, P16326920109035614587.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16326920109035614587.correct : P16326920109035614587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P16326920109035614587.a, A002282.P11594694327652366288.a] [A002275, A002275.P11331712682657475845.a]

end A002282

/-! ## A002282.P9239500003022547657

`A002283(n)-A002275(n)`
-/

namespace A002282.P9239500003022547657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002283 n - A002275 n

end

end A002282.P9239500003022547657

namespace A002282

/-- `A002283(n)-A002275(n)` -/
def P9239500003022547657.Spec : Prop :=
  ∀ n, P9239500003022547657.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9239500003022547657.correct : P9239500003022547657.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P9239500003022547657.a, A002282.P11594694327652366288.a] [A002275, A002275.P11331712682657475845.a, A002283, A002283.P2252111154706607536.a]

end A002282

/-! ## A002282.P9757008886988810698

`floor(8*10^n/9)`
-/

namespace A002282.P9757008886988810698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 * 10 ^ n : ℚ) / 9⌋

end

end A002282.P9757008886988810698

namespace A002282

/-- `floor(8*10^n/9)` -/
def P9757008886988810698.Spec : Prop :=
  ∀ n, P9757008886988810698.a n = A002282 n

end A002282

/-! ## A002282.P4838157422692561214

`8*(10^n-1)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002282.P4838157422692561214
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (8 * ((10 ^ n : ℤ) - 1) : ℚ) / 9

end

end A002282.P4838157422692561214

namespace A002282

/-- `8*(10^n-1)/9` -/
def P4838157422692561214.Spec : Prop :=
  ∀ n, P4838157422692561214.a n = (A002282 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4838157422692561214.correct : P4838157422692561214.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A002282, Nat.add_sub_cancel, A002282.P4838157422692561214.a, A002282.P11594694327652366288.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A002282, Nat.add_sub_cancel, A002282.P4838157422692561214.a, A002282.P11594694327652366288.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A002282

/-! ## A002282.P4992830612170705107

`lcm(8, floor(10^n/9))`
-/

namespace A002282.P4992830612170705107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 8 ⌊(10 ^ n : ℚ) / 9⌋

end

end A002282.P4992830612170705107

namespace A002282

/-- `lcm(8, floor(10^n/9))` -/
def P4992830612170705107.Spec : Prop :=
  ∀ n, (P4992830612170705107.a n : ℤ) = A002282 n

end A002282

/-! ## A002282.P147393753253232008

`10*a(n-1)+8` with `a(0)=0`
-/

namespace A002282.P147393753253232008
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  10 * a (n - 1) + 8

end

end A002282.P147393753253232008

namespace A002282

/-- `10*a(n-1)+8` -/
def P147393753253232008.Spec : Prop :=
  ∀ n, (P147393753253232008.a n : ℤ) = A002282 n

/-- Found by the tactic `keepers_merged`. -/
theorem P147393753253232008.correct : P147393753253232008.Spec := by
  sequence_tactic Tactics.keepers_merged [A002282] [A002282.P147393753253232008.a, A002282.P11594694327652366288.a] []

end A002282

/-! ## A002282.P4794235396980795846

`or(8, 10*a(n-1))` with `a(0)=0`
-/

namespace A002282.P4794235396980795846
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lor 8 (10 * a (n - 1))

end

end A002282.P4794235396980795846

namespace A002282

/-- `or(8, 10*a(n-1))` -/
def P4794235396980795846.Spec : Prop :=
  ∀ n, (P4794235396980795846.a n : ℤ) = A002282 n

end A002282

/-! ## A002282.P16538073377505441295

`xor(8, 10*a(n-1))` with `a(0)=0`
-/

namespace A002282.P16538073377505441295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.xor 8 (10 * a (n - 1))

end

end A002282.P16538073377505441295

namespace A002282

/-- `xor(8, 10*a(n-1))` -/
def P16538073377505441295.Spec : Prop :=
  ∀ n, (P16538073377505441295.a n : ℤ) = A002282 n

end A002282

/-! ## A002282.P17318871344163950410

`∑[10*a(n-1)]` with `a(0)=0, a(1)=8`
-/

namespace A002282.P17318871344163950410
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 8] fun n f1 =>
  10 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002282.P17318871344163950410

namespace A002282

/-- `∑[10*a(n-1)]` -/
def P17318871344163950410.Spec : Prop :=
  ∀ n, (P17318871344163950410.a n : ℤ) = A002282 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17318871344163950410.correct : P17318871344163950410.Spec := by
  sequence_tactic Tactics.keepers_merged [A002282] [A002282.P17318871344163950410.f1, A002282.P17318871344163950410.a, A002282.P11594694327652366288.a] []

end A002282

/-! ## A002282.P13196136335243621224

`A059482(n)-1`
-/

namespace A002282.P13196136335243621224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059482 n - 1

end

end A002282.P13196136335243621224

namespace A002282

/-- `A059482(n)-1` -/
def P13196136335243621224.Spec : Prop :=
  ∀ n, P13196136335243621224.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13196136335243621224.correct : P13196136335243621224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P13196136335243621224.a, A002282.P11594694327652366288.a] [A059482, A059482.P3144517274054644298.a]

end A002282

/-! ## A002282.P14906065250981709367

`2*A002278(n)`
-/

namespace A002282.P14906065250981709367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002278 n

end

end A002282.P14906065250981709367

namespace A002282

/-- `2*A002278(n)` -/
def P14906065250981709367.Spec : Prop :=
  ∀ n, P14906065250981709367.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14906065250981709367.correct : P14906065250981709367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P14906065250981709367.a, A002282.P11594694327652366288.a] [A002278, A002278.P8453858393094762641.a]

end A002282

/-! ## A002282.P9412616644379020206

`4*A002276(n)`
-/

namespace A002282.P9412616644379020206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002276 n

end

end A002282.P9412616644379020206

namespace A002282

/-- `4*A002276(n)` -/
def P9412616644379020206.Spec : Prop :=
  ∀ n, P9412616644379020206.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9412616644379020206.correct : P9412616644379020206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P9412616644379020206.a, A002282.P11594694327652366288.a] [A002276, A002276.P5858072646950609456.a]

end A002282

/-! ## A002282.P8123582094117348974

`∑[A346178(n)]-1`
-/

namespace A002282.P8123582094117348974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346178 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A002282.P8123582094117348974

namespace A002282

/-- `∑[A346178(n)]-1` -/
def P8123582094117348974.Spec : Prop :=
  ∀ n, P8123582094117348974.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8123582094117348974.correct : P8123582094117348974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P8123582094117348974.f1, A002282.P8123582094117348974.a, A002282.P11594694327652366288.a] [A346178, A346178.P3119445699311968599.a]

end A002282

/-! ## A002282.P17630298736778978321

`2*(A093140(n)-1)`
-/

namespace A002282.P17630298736778978321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A093140 n - 1)

end

end A002282.P17630298736778978321

namespace A002282

/-- `2*(A093140(n)-1)` -/
def P17630298736778978321.Spec : Prop :=
  ∀ n, P17630298736778978321.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17630298736778978321.correct : P17630298736778978321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P17630298736778978321.a, A002282.P11594694327652366288.a] [A093140, A093140.P6519660077975942834.a]

end A002282

/-! ## A002282.P12184366225288402319

`A328333(2*n)-1`
-/

namespace A002282.P12184366225288402319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328333 (2 * n) - 1

end

end A002282.P12184366225288402319

namespace A002282

/-- `A328333(2*n)-1` -/
def P12184366225288402319.Spec : Prop :=
  ∀ n, P12184366225288402319.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12184366225288402319.correct : P12184366225288402319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P12184366225288402319.a, A002282.P11594694327652366288.a] [A328333, A328333.P10370767128941257601.a]

end A002282

/-! ## A002282.P4873519819455265216

`4*(A093135(n)-1)`
-/

namespace A002282.P4873519819455265216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A093135 n - 1)

end

end A002282.P4873519819455265216

namespace A002282

/-- `4*(A093135(n)-1)` -/
def P4873519819455265216.Spec : Prop :=
  ∀ n, P4873519819455265216.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4873519819455265216.correct : P4873519819455265216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P4873519819455265216.a, A002282.P11594694327652366288.a] [A093135, A093135.P9929825520349986098.a]

end A002282

/-! ## A002282.P10903009823759786599

`4*A094626(2*n)`
-/

namespace A002282.P10903009823759786599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A094626 (2 * n)

end

end A002282.P10903009823759786599

namespace A002282

/-- `4*A094626(2*n)` -/
def P10903009823759786599.Spec : Prop :=
  ∀ n, P10903009823759786599.a n = A002282 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10903009823759786599.correct : P10903009823759786599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A002282] [A002282.P10903009823759786599.a, A002282.P11594694327652366288.a] [A094626, A094626.P9020000745882011372.a]

end A002282

/-!
# A002283: a(n) = 10^n - 1.

The programs for A002283, the canonical program `A002283.P2252111154706607536` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002283 has offset 0).

The definition of A002283 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10^n-1` (program `A002283.P2252111154706607536`, by `A002283.P2252111154706607536.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002283.P2252111154706607536

`10^n-1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002283

/-- `10^n-1` -/
def P2252111154706607536.Spec : Prop :=
  ∀ n, P2252111154706607536.a n = A002283 n

theorem P2252111154706607536.correct : P2252111154706607536.Spec := by
  intro n
  simp only [A002283]

end A002283

/-!
# A002286: Bisection of A002470.

The programs for A002286, there is no canonical definition to state claims against.
-/

/-! ## A002286.P17361386927057478811

`A002470(2*(n+1)-1)`
-/

namespace A002286.P17361386927057478811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002470 (2 * (n + 1) - 1)

end

end A002286.P17361386927057478811

/-!
# A002287: Bisection of A002470.

The programs for A002287, there is no canonical definition to state claims against.
-/

/-! ## A002287.P15971855256202372020

`A002470(2*n)`
-/

namespace A002287.P15971855256202372020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002470 (2 * n)

end

end A002287.P15971855256202372020

/-! ## A002287.P11058966560389829664

`and(-2, A002470(A004277(n)))`
-/

namespace A002287.P11058966560389829664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A002470 (A004277 n).toNat)

end

end A002287.P11058966560389829664

/-! ## A002287.P7519354329396627372

`A002470(A004277(n))-A000007(n)`
-/

namespace A002287.P7519354329396627372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002470 (A004277 n).toNat - A000007 n

end

end A002287.P7519354329396627372

/-! ## A002287.P4791378674592324641

`A002470(A004277(n))%A000152(n)`
-/

namespace A002287.P4791378674592324641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002470 (A004277 n).toNat) (A000152 n)

end

end A002287.P4791378674592324641

/-! ## A002287.P16282654134974704766

`A002470(A004277(n))-A209229(∑[n+1])`
-/

namespace A002287.P16282654134974704766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002470 (A004277 n).toNat - A209229 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A002287.P16282654134974704766

/-! ## A002287.P15383298708679068792

`A002470(A004277(n))-A036987(A001157(n+1))`
-/

namespace A002287.P15383298708679068792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002470 (A004277 n).toNat - A036987 (A001157 (n + 1)).toNat

end

end A002287.P15383298708679068792

/-!
# A002289: Weight distribution of [ 23,12,7 ] binary perfect Golay code.

The programs for A002289, there is no canonical definition to state claims against.
-/

/-! ## A002289.P1484403211491352484

`abs(A158078(A004907(n+1)))`
-/

namespace A002289.P1484403211491352484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A158078 (A004907 (n + 1)).toNat|

end

end A002289.P1484403211491352484

/-! ## A002289.P6033296891550770430

`abs(A158078(n)%A091716(n+1))`
-/

namespace A002289.P6033296891550770430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.tmod (A158078 n) (A091716 (n + 1))|

end

end A002289.P6033296891550770430

/-! ## A002289.P5112814997343673847

`A000038(A000081(n))-A158078(n)`
-/

namespace A002289.P5112814997343673847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A000081 n).toNat - A158078 n

end

end A002289.P5112814997343673847

/-! ## A002289.P11259029753495137554

`A000038(A033487(n))-A158078(n)`
-/

namespace A002289.P11259029753495137554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 (A033487 n).toNat - A158078 n

end

end A002289.P11259029753495137554

/-!
# A002290: Absolute value of Glaisher's alpha(n).

The programs for A002290, there is no canonical definition to state claims against.
-/

/-! ## A002290.P7769699242548549135

`abs(A225543(n))`
-/

namespace A002290.P7769699242548549135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225543 n|

end

end A002290.P7769699242548549135

/-! ## A002290.P13613957945647721000

`gcd(A000038(n), A225543(n))`
-/

namespace A002290.P13613957945647721000
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A225543 n)

end

end A002290.P13613957945647721000

/-! ## A002290.P5430354145043526584

`lcm(A000034(n), A225543(n))`
-/

namespace A002290.P5430354145043526584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A225543 n)

end

end A002290.P5430354145043526584

/-! ## A002290.P16507059013197076769

`abs(A000735(n)+16*A225872(n))`
-/

namespace A002290.P16507059013197076769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000735 n + 16 * A225872 n|

end

end A002290.P16507059013197076769

/-! ## A002290.P4442137717401653455

`sqrt(A225543(n)^(A010017(n)%3))`
-/

namespace A002290.P4442137717401653455
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A225543 n : ℚ) ^ (Int.tmod (A010017 n) 3 : ℤ) : ℝ)

end

end A002290.P4442137717401653455

/-! ## A002290.P11432668787537991923

`abs((A225923(n)+A000735(n))/2)`
-/

namespace A002290.P11432668787537991923
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A225923 n + A000735 n : ℚ) / 2|

end

end A002290.P11432668787537991923

/-! ## A002290.P9498622078659649863

`abs(A225923(n)-16*A225872(n))`
-/

namespace A002290.P9498622078659649863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225923 n - 16 * A225872 n|

end

end A002290.P9498622078659649863

/-! ## A002290.P1521154669278957751

`∑{d}[A225543(n), A000010(#)]`
-/

namespace A002290.P1521154669278957751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A002290.P1521154669278957751

/-!
# A002291: Absolute value of Glaisher's beta'(2n+1).

The programs for A002291, there is no canonical definition to state claims against.
-/

/-! ## A002291.P12962772247607893428

`abs(A225872(n))`
-/

namespace A002291.P12962772247607893428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225872 n|

end

end A002291.P12962772247607893428

/-! ## A002291.P5990053358643779830

`lcm(A010121(n), A225872(n))`
-/

namespace A002291.P5990053358643779830
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010121 n) (A225872 n)

end

end A002291.P5990053358643779830

/-! ## A002291.P7455258637607633132

`lcm(-A225872(n), A020985(n))`
-/

namespace A002291.P7455258637607633132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (-A225872 n) (A020985 n)

end

end A002291.P7455258637607633132

/-! ## A002291.P2264643686180285438

`∑{d}[A225872(n), A000010(#)]`
-/

namespace A002291.P2264643686180285438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A002291.P2264643686180285438

/-! ## A002291.P3728245753922715887

`gcd(A225872(n), A322032(n))`
-/

namespace A002291.P3728245753922715887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A225872 n) (A322032 n)

end

end A002291.P3728245753922715887

/-!
# A002292: Related to representation as sums of squares.

The programs for A002292, there is no canonical definition to state claims against.
-/

/-! ## A002292.P11709532448408283411

`abs(A225923(n))`
-/

namespace A002292.P11709532448408283411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225923 n|

end

end A002292.P11709532448408283411

/-! ## A002292.P1169416138105234191

`abs(A225912(Δ[n²]))`
-/

namespace A002292.P1169416138105234191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A225912 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A002292.P1169416138105234191

/-! ## A002292.P14770767411005322430

`root(A225912(2*n+1)², 2)`
-/

namespace A002292.P14770767411005322430
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A225912 (2 * n + 1) ^ 2 : ℝ) ^ (1 / (2 : ℝ))

end

end A002292.P14770767411005322430

/-! ## A002292.P10720398027894990445

`round(sqrt(A225912(1+n+n)²+1))`
-/

namespace A002292.P10720398027894990445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A225912 (1 + n + n) ^ 2 + 1 : ℝ))

end

end A002292.P10720398027894990445

/-! ## A002292.P17104406614081766005

`lcm(A020985(n), A225912(2*n+1))`
-/

namespace A002292.P17104406614081766005
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A225912 (2 * n + 1))

end

end A002292.P17104406614081766005

/-! ## A002292.P11637108287997661963

`gcd(A000038(n), A225923(n))`
-/

namespace A002292.P11637108287997661963
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A225923 n)

end

end A002292.P11637108287997661963

/-! ## A002292.P15916962122379768222

`lcm(A000034(n), A225923(n))`
-/

namespace A002292.P15916962122379768222
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000034 n) (A225923 n)

end

end A002292.P15916962122379768222

/-! ## A002292.P13415445072161214862

`sqrt(A225923(n)^A036453(n+1))`
-/

namespace A002292.P13415445072161214862
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A225923 n : ℚ) ^ (A036453 (n + 1) : ℤ) : ℝ)

end

end A002292.P13415445072161214862

/-!
# A002293: Number of dissections of a polygon: binomial(4*n, n)/(3*n + 1).

The programs for A002293, the canonical program `A002293.P16807140435425026858` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002293 has offset 0).

The definition of A002293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002293.P16807140435425026858

`A005810(n)/(3*n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A002293

/-- `A005810(n)/(3*n+1)` -/
def P16807140435425026858.Spec : Prop :=
  ∀ n, P16807140435425026858.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P4802931709947844753

`C(4*n, n)/(3*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002293.P4802931709947844753
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (4 * n) n : ℚ) / (3 * n + 1 : ℚ)

end

end A002293.P4802931709947844753

namespace A002293

/-- `C(4*n, n)/(3*n+1)` -/
def P4802931709947844753.Spec : Prop :=
  ∀ n, P4802931709947844753.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P15954919707612237853

`A369082(2*n)`
-/

namespace A002293.P15954919707612237853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369082 (2 * n)

end

end A002293.P15954919707612237853

namespace A002293

/-- `A369082(2*n)` -/
def P15954919707612237853.Spec : Prop :=
  ∀ n, P15954919707612237853.a n = A002293 n

end A002293

/-! ## A002293.P5464318101823904817

`A124753(3*n)`
-/

namespace A002293.P5464318101823904817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124753 (3 * n)

end

end A002293.P5464318101823904817

namespace A002293

/-- `A124753(3*n)` -/
def P5464318101823904817.Spec : Prop :=
  ∀ n, P5464318101823904817.a n = A002293 n

end A002293

/-! ## A002293.P15899608711913575681

`abs(A109962(∑[n]))`
-/

namespace A002293.P15899608711913575681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A109962 (∑ j ∈ Finset.range (n + 1), f1 j)|

end

end A002293.P15899608711913575681

namespace A002293

/-- `abs(A109962(∑[n]))` -/
def P15899608711913575681.Spec : Prop :=
  ∀ n, P15899608711913575681.a n = A002293 n

end A002293

/-! ## A002293.P14148257922282629785

`A069270(∑[n]+n)`
-/

namespace A002293.P14148257922282629785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069270 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A002293.P14148257922282629785

namespace A002293

/-- `A069270(∑[n]+n)` -/
def P14148257922282629785.Spec : Prop :=
  ∀ n, P14148257922282629785.a n = A002293 n

end A002293

/-! ## A002293.P5306734837434900697

`∑{#}[n, C(n, #)*A346664(#)]`
-/

namespace A002293.P5306734837434900697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A346664 k

end

end A002293.P5306734837434900697

namespace A002293

/-- `∑{#}[n, C(n, #)*A346664(#)]` -/
def P5306734837434900697.Spec : Prop :=
  ∀ n, P5306734837434900697.a n = A002293 n

end A002293

/-! ## A002293.P7054194006768252583

`A188108(A133263(n))`
-/

namespace A002293.P7054194006768252583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188108 (A133263 n).toNat

end

end A002293.P7054194006768252583

namespace A002293

/-- `A188108(A133263(n))` -/
def P7054194006768252583.Spec : Prop :=
  ∀ n, P7054194006768252583.a n = A002293 n

end A002293

/-! ## A002293.P5624789518153503009

`∑[A334682(n)]+1-A334682(n)`
-/

namespace A002293.P5624789518153503009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334682 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A334682 n)

end

end A002293.P5624789518153503009

namespace A002293

/-- `∑[A334682(n)]+1-A334682(n)` -/
def P5624789518153503009.Spec : Prop :=
  ∀ n, P5624789518153503009.a n = A002293 n

end A002293

/-! ## A002293.P5463969857703522389

`A126596(n)/Δ[n²]`
-/

namespace A002293.P5463969857703522389
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126596 n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A002293.P5463969857703522389

namespace A002293

/-- `A126596(n)/Δ[n²]` -/
def P5463969857703522389.Spec : Prop :=
  ∀ n, P5463969857703522389.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P18372753511533994337

`A208983(2*n)/Δ[n²]`
-/

namespace A002293.P18372753511533994337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A208983 (2 * n) : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A002293.P18372753511533994337

namespace A002293

/-- `A208983(2*n)/Δ[n²]` -/
def P18372753511533994337.Spec : Prop :=
  ∀ n, P18372753511533994337.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P11578129545641055837

`A052203(n)/A016813(n)`
-/

namespace A002293.P11578129545641055837
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052203 n : ℚ) / (A016813 n : ℚ)

end

end A002293.P11578129545641055837

namespace A002293

/-- `A052203(n)/A016813(n)` -/
def P11578129545641055837.Spec : Prop :=
  ∀ n, P11578129545641055837.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P18060070132199633222

`A052204(n)/A016861(n)`
-/

namespace A002293.P18060070132199633222
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052204 n : ℚ) / (A016861 n : ℚ)

end

end A002293.P18060070132199633222

namespace A002293

/-- `A052204(n)/A016861(n)` -/
def P18060070132199633222.Spec : Prop :=
  ∀ n, P18060070132199633222.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P1585872445789706425

`gcd(A005810(n), A052203(n))`
-/

namespace A002293.P1585872445789706425
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005810 n) (A052203 n)

end

end A002293.P1585872445789706425

namespace A002293

/-- `gcd(A005810(n), A052203(n))` -/
def P1585872445789706425.Spec : Prop :=
  ∀ n, (P1585872445789706425.a n : ℤ) = A002293 n

end A002293

/-! ## A002293.P18197760756985943666

`A052203(n)/(A016777(n)+n)`
-/

namespace A002293.P18197760756985943666
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052203 n : ℚ) / (A016777 n + (n : ℤ) : ℚ)

end

end A002293.P18197760756985943666

namespace A002293

/-- `A052203(n)/(A016777(n)+n)` -/
def P18197760756985943666.Spec : Prop :=
  ∀ n, P18197760756985943666.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P7564780273595961451

`A283799(2*n)/A114752(2*n+1)`
-/

namespace A002293.P7564780273595961451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A283799 (2 * n) : ℚ) / (A114752 (2 * n + 1) : ℚ)

end

end A002293.P7564780273595961451

namespace A002293

/-- `A283799(2*n)/A114752(2*n+1)` -/
def P7564780273595961451.Spec : Prop :=
  ∀ n, P7564780273595961451.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P14215696986612708921

`A000108(n)/A051944(n)*A052203(n)`
-/

namespace A002293.P14215696986612708921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 n : ℚ) / (A051944 n : ℚ) * (A052203 n : ℚ)

end

end A002293.P14215696986612708921

namespace A002293

/-- `A000108(n)/A051944(n)*A052203(n)` -/
def P14215696986612708921.Spec : Prop :=
  ∀ n, P14215696986612708921.a n = (A002293 n : ℚ)

end A002293

/-! ## A002293.P6062404070342746480

`A243663(∑[abs(1-n)])`
-/

namespace A002293.P6062404070342746480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243663 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A002293.P6062404070342746480

namespace A002293

/-- `A243663(∑[abs(1-n)])` -/
def P6062404070342746480.Spec : Prop :=
  ∀ n, P6062404070342746480.a n = A002293 n

end A002293

/-! ## A002293.P11010756464930967556

`gcd(n²*A052203(n), A052204(n))`
-/

namespace A002293.P11010756464930967556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n ^ 2 : ℤ) * A052203 n) (A052204 n)

end

end A002293.P11010756464930967556

namespace A002293

/-- `gcd(n²*A052203(n), A052204(n))` -/
def P11010756464930967556.Spec : Prop :=
  ∀ n, (P11010756464930967556.a n : ℤ) = A002293 n

end A002293

/-!
# A002294: a(n) = binomial(5*n, n)/(4*n + 1).

The programs for A002294, the canonical program `A002294.P10767384392339282689` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002294 has offset 0).

The definition of A002294 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002294.P10767384392339282689

`A001449(n)/(4*n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A002294

/-- `A001449(n)/(4*n+1)` -/
def P10767384392339282689.Spec : Prop :=
  ∀ n, P10767384392339282689.a n = (A002294 n : ℚ)

end A002294

/-! ## A002294.P2786616240779527594

`C(5*n, n)/(4*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002294.P2786616240779527594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (5 * n) n : ℚ) / (4 * n + 1 : ℚ)

end

end A002294.P2786616240779527594

namespace A002294

/-- `C(5*n, n)/(4*n+1)` -/
def P2786616240779527594.Spec : Prop :=
  ∀ n, P2786616240779527594.a n = (A002294 n : ℚ)

end A002294

/-! ## A002294.P6919137653879955238

`A143546(2*n)`
-/

namespace A002294.P6919137653879955238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143546 (2 * n)

end

end A002294.P6919137653879955238

namespace A002294

/-- `A143546(2*n)` -/
def P6919137653879955238.Spec : Prop :=
  ∀ n, P6919137653879955238.a n = A002294 n

end A002294

/-! ## A002294.P4493477439920318373

`A118968(4*n)`
-/

namespace A002294.P4493477439920318373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118968 (4 * n)

end

end A002294.P4493477439920318373

namespace A002294

/-- `A118968(4*n)` -/
def P4493477439920318373.Spec : Prop :=
  ∀ n, P4493477439920318373.a n = A002294 n

end A002294

/-! ## A002294.P13110943683806382649

`(2*n+1)/3*A197272(n)`
-/

namespace A002294.P13110943683806382649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / 3 * (A197272 n : ℚ)

end

end A002294.P13110943683806382649

namespace A002294

/-- `(2*n+1)/3*A197272(n)` -/
def P13110943683806382649.Spec : Prop :=
  ∀ n, P13110943683806382649.a n = (A002294 n : ℚ)

end A002294

/-! ## A002294.P10237557855915484241

`(2*n+1)/A016861(n)*A118969(n)`
-/

namespace A002294.P10237557855915484241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℚ) / (A016861 n : ℚ) * (A118969 n : ℚ)

end

end A002294.P10237557855915484241

namespace A002294

/-- `(2*n+1)/A016861(n)*A118969(n)` -/
def P10237557855915484241.Spec : Prop :=
  ∀ n, P10237557855915484241.a n = (A002294 n : ℚ)

end A002294

/-! ## A002294.P9956419555025723704

`A079589(n)/A016861(n)`
-/

namespace A002294.P9956419555025723704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079589 n : ℚ) / (A016861 n : ℚ)

end

end A002294.P9956419555025723704

namespace A002294

/-- `A079589(n)/A016861(n)` -/
def P9956419555025723704.Spec : Prop :=
  ∀ n, P9956419555025723704.a n = (A002294 n : ℚ)

end A002294

/-! ## A002294.P4186171963424361506

`gcd(A001449(n), A079589(n))`
-/

namespace A002294.P4186171963424361506
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001449 n) (A079589 n)

end

end A002294.P4186171963424361506

namespace A002294

/-- `gcd(A001449(n), A079589(n))` -/
def P4186171963424361506.Spec : Prop :=
  ∀ n, (P4186171963424361506.a n : ℤ) = A002294 n

end A002294

/-! ## A002294.P16332588008560893047

`A062993(A167614(n+2))`
-/

namespace A002294.P16332588008560893047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062993 (A167614 (n + 2)).toNat

end

end A002294.P16332588008560893047

namespace A002294

/-- `A062993(A167614(n+2))` -/
def P16332588008560893047.Spec : Prop :=
  ∀ n, P16332588008560893047.a n = A002294 n

end A002294

/-! ## A002294.P5366123750076629882

`A062985(n*(2*n+3))`
-/

namespace A002294.P5366123750076629882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062985 (n * (2 * n + 3))

end

end A002294.P5366123750076629882

namespace A002294

/-- `A062985(n*(2*n+3))` -/
def P5366123750076629882.Spec : Prop :=
  ∀ n, P5366123750076629882.a n = A002294 n

end A002294

/-!
# A002295: Number of dissections of a polygon: binomial(6n,n)/(5n+1).

The programs for A002295, the canonical program `A002295.P8182728148189316481` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002295 has offset 0).

The definition of A002295 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002295.P8182728148189316481

`A004355(n)/(5*n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A002295

/-- `A004355(n)/(5*n+1)` -/
def P8182728148189316481.Spec : Prop :=
  ∀ n, P8182728148189316481.a n = (A002295 n : ℚ)

end A002295

/-! ## A002295.P15161682053948709969

`C(6*n, n)/(5*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002295.P15161682053948709969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (6 * n) n : ℚ) / (5 * n + 1 : ℚ)

end

end A002295.P15161682053948709969

namespace A002295

/-- `C(6*n, n)/(5*n+1)` -/
def P15161682053948709969.Spec : Prop :=
  ∀ n, P15161682053948709969.a n = (A002295 n : ℚ)

end A002295

/-! ## A002295.P7164357970266072499

`A386379(5*n)`
-/

namespace A002295.P7164357970266072499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386379 (5 * n)

end

end A002295.P7164357970266072499

namespace A002295

/-- `A386379(5*n)` -/
def P7164357970266072499.Spec : Prop :=
  ∀ n, P7164357970266072499.a n = A002295 n

end A002295

/-! ## A002295.P9752593395519431584

`A051053(6*n+1)/(6*n+1)`
-/

namespace A002295.P9752593395519431584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051053 (6 * n + 1) : ℚ) / (6 * n + 1 : ℚ)

end

end A002295.P9752593395519431584

namespace A002295

/-- `A051053(6*n+1)/(6*n+1)` -/
def P9752593395519431584.Spec : Prop :=
  ∀ n, P9752593395519431584.a n = (A002295 n : ℚ)

end A002295

/-! ## A002295.P16217960160935664787

`A079590(n)/A016921(n)`
-/

namespace A002295.P16217960160935664787
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079590 n : ℚ) / (A016921 n : ℚ)

end

end A002295.P16217960160935664787

namespace A002295

/-- `A079590(n)/A016921(n)` -/
def P16217960160935664787.Spec : Prop :=
  ∀ n, P16217960160935664787.a n = (A002295 n : ℚ)

end A002295

/-! ## A002295.P16145945147479294100

`gcd(A004355(n), A079590(n))`
-/

namespace A002295.P16145945147479294100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A004355 n) (A079590 n)

end

end A002295.P16145945147479294100

namespace A002295

/-- `gcd(A004355(n), A079590(n))` -/
def P16145945147479294100.Spec : Prop :=
  ∀ n, (P16145945147479294100.a n : ℤ) = A002295 n

end A002295

/-! ## A002295.P3392354808534060380

`ceil(A079590(n)/A271114(n))`
-/

namespace A002295.P3392354808534060380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A079590 n : ℚ) / (A271114 n : ℚ)⌉

end

end A002295.P3392354808534060380

namespace A002295

/-- `ceil(A079590(n)/A271114(n))` -/
def P3392354808534060380.Spec : Prop :=
  ∀ n, P3392354808534060380.a n = A002295 n

end A002295

/-! ## A002295.P16017864379788839150

`A079590(n)/(A008588(n)+1)`
-/

namespace A002295.P16017864379788839150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079590 n : ℚ) / (A008588 n + 1 : ℚ)

end

end A002295.P16017864379788839150

namespace A002295

/-- `A079590(n)/(A008588(n)+1)` -/
def P16017864379788839150.Spec : Prop :=
  ∀ n, P16017864379788839150.a n = (A002295 n : ℚ)

end A002295

/-! ## A002295.P14387040936427309851

`A079590(n)/A016777(2*n)`
-/

namespace A002295.P14387040936427309851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079590 n : ℚ) / (A016777 (2 * n) : ℚ)

end

end A002295.P14387040936427309851

namespace A002295

/-- `A079590(n)/A016777(2*n)` -/
def P14387040936427309851.Spec : Prop :=
  ∀ n, P14387040936427309851.a n = (A002295 n : ℚ)

end A002295

/-! ## A002295.P320769803687782101

`A079590(n)/(A016861(n)+n)`
-/

namespace A002295.P320769803687782101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A079590 n : ℚ) / (A016861 n + (n : ℤ) : ℚ)

end

end A002295.P320769803687782101

namespace A002295

/-- `A079590(n)/(A016861(n)+n)` -/
def P320769803687782101.Spec : Prop :=
  ∀ n, P320769803687782101.a n = (A002295 n : ℚ)

end A002295

/-!
# A002296: Number of dissections of a polygon: binomial(7n,n)/(6n+1).

The programs for A002296, the canonical program `A002296.P8908511660882274286` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002296 has offset 0).

The definition of A002296 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A002296.P8908511660882274286

`A004368(n)/(6*n+1)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A002296

/-- `A004368(n)/(6*n+1)` -/
def P8908511660882274286.Spec : Prop :=
  ∀ n, P8908511660882274286.a n = (A002296 n : ℚ)

end A002296

/-! ## A002296.P17490581053041685481

`C(7*n, n)/(6*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A002296.P17490581053041685481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (7 * n) n : ℚ) / (6 * n + 1 : ℚ)

end

end A002296.P17490581053041685481

namespace A002296

/-- `C(7*n, n)/(6*n+1)` -/
def P17490581053041685481.Spec : Prop :=
  ∀ n, P17490581053041685481.a n = (A002296 n : ℚ)

end A002296

/-! ## A002296.P3357150006615027435

`A143547(2*n)`
-/

namespace A002296.P3357150006615027435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143547 (2 * n)

end

end A002296.P3357150006615027435

namespace A002296

/-- `A143547(2*n)` -/
def P3357150006615027435.Spec : Prop :=
  ∀ n, P3357150006615027435.a n = A002296 n

end A002296

/-! ## A002296.P7207168157688821281

`A386380(6*n)`
-/

namespace A002296.P7207168157688821281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386380 (6 * n)

end

end A002296.P7207168157688821281

namespace A002296

/-- `A386380(6*n)` -/
def P7207168157688821281.Spec : Prop :=
  ∀ n, P7207168157688821281.a n = A002296 n

end A002296

/-! ## A002296.P6277043352194739212

`A062993(eq[5, A002262(n)])`
-/

namespace A002296.P6277043352194739212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062993 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A002296.P6277043352194739212

namespace A002296

/-- `A062993(eq[5, A002262(n)])` -/
def P6277043352194739212.Spec : Prop :=
  ∀ n, P6277043352194739212.a n = A002296 n

end A002296

/-! ## A002296.P16007810368037329484

`A070914(eq[64, A130321(n)])`
-/

namespace A002296.P16007810368037329484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  64

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130321 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070914 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A002296.P16007810368037329484

namespace A002296

/-- `A070914(eq[64, A130321(n)])` -/
def P16007810368037329484.Spec : Prop :=
  ∀ n, P16007810368037329484.a n = A002296 n

end A002296

/-!
# A002297: Numerator of (2/Pi) * Integral_{x>=0} (sin x / x)^n dx.

The programs for A002297, there is no canonical definition to state claims against.
-/

/-! ## A002297.P3891340494725909722

`A049330(n+1)+char[3]`
-/

namespace A002297.P3891340494725909722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049330 (n + 1) + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A002297.P3891340494725909722

/-! ## A002297.P3863384395140920628

`A063524(xor(2, n))+A049330(n+1)`
-/

namespace A002297.P3863384395140920628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (Nat.xor 2 n) + A049330 (n + 1)

end

end A002297.P3863384395140920628

/-! ## A002297.P929311161419280644

`A063524(A004524(n))+A049330(n+1)`
-/

namespace A002297.P929311161419280644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (A004524 n).toNat + A049330 (n + 1)

end

end A002297.P929311161419280644

/-! ## A002297.P14673804821211570506

`A049330(1+n)*A051340(A127944(n))`
-/

namespace A002297.P14673804821211570506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049330 (1 + n) * A051340 (A127944 n).toNat

end

end A002297.P14673804821211570506

/-! ## A002297.P274356033592254315

`A049330(n+1)*A089723(A133263(n))`
-/

namespace A002297.P274356033592254315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049330 (n + 1) * A089723 (A133263 n).toNat

end

end A002297.P274356033592254315

/-! ## A002297.P9060228208588905276

`A122840(A001358(n+1))+A049330(n+1)`
-/

namespace A002297.P9060228208588905276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122840 (A001358 (n + 1)).toNat + A049330 (n + 1)

end

end A002297.P9060228208588905276

/-! ## A002297.P6703777462623446734

`A160383(A049238(n+2))+A049330(n+1)`
-/

namespace A002297.P6703777462623446734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160383 (A049238 (n + 2)).toNat + A049330 (n + 1)

end

end A002297.P6703777462623446734

/-!
# A002298: Denominator of (2/Pi)*Integral_{0..inf} (sin x / x)^n dx.

The programs for A002298, there is no canonical definition to state claims against.
-/

/-! ## A002298.P10925661901585618887

`lcm(2, A049331(1+n))/2`
-/

namespace A002298.P10925661901585618887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A049331 (1 + n)) : ℚ) / 2

end

end A002298.P10925661901585618887

/-! ## A002298.P15504840098979772452

`A049331(1+n)/A049342(A273766(n))`
-/

namespace A002298.P15504840098979772452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049331 (1 + n) : ℚ) / (A049342 (A273766 n).toNat : ℚ)

end

end A002298.P15504840098979772452

/-! ## A002298.P18003575378925729846

`A006519(A119619(n+1))*A119619(n+1)`
-/

namespace A002298.P18003575378925729846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A119619 (n + 1)).toNat * A119619 (n + 1)

end

end A002298.P18003575378925729846

/-! ## A002298.P4564502172037787286

`A049331(n+1)/A000034(A143330(n))`
-/

namespace A002298.P4564502172037787286
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049331 (n + 1) : ℚ) / (A000034 (A143330 n).toNat : ℚ)

end

end A002298.P4564502172037787286

/-!
# A002299: Binomial coefficients C(2*n+5,5).

The programs for A002299, the canonical program `A002299.P11477607172706309717` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A002299 has offset 0).

The definition of A002299 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2*n+5, 5)` (program `A002299.P11477607172706309717`, by `A002299.P11477607172706309717.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A002299.P11477607172706309717

`C(2*n+5, 5)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A002299

/-- `C(2*n+5, 5)` -/
def P11477607172706309717.Spec : Prop :=
  ∀ n, (P11477607172706309717.a n : ℤ) = A002299 n

theorem P11477607172706309717.correct : P11477607172706309717.Spec := by
  intro n
  simp only [A002299]

end A002299

/-! ## A002299.P13272679448204390493

`ogf((1+15x+15x^2+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A002299.P13272679448204390493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 15, 15, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A002299.P13272679448204390493

namespace A002299

/-- `ogf((1+15x+15x^2+x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P13272679448204390493.Spec : Prop :=
  ∀ n, P13272679448204390493.a n = A002299 n

/-- Found by the tactic `generating_function`. -/
theorem P13272679448204390493.correct : P13272679448204390493.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A002299, Nat.add_sub_cancel, A002299.P13272679448204390493.a, A002299.P11477607172706309717.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A002299

/-! ## A002299.P9392701354391089439

`(n+2)*(2*n+5)/(n*(2*n-1))*a(n-1)` with `a(0)=1`
-/

namespace A002299.P9392701354391089439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  ((n + 2) * (2 * n + 5) : ℚ) / ((n : ℤ) * ((2 * n : ℤ) - 1) : ℚ) * a (n - 1)

end

end A002299.P9392701354391089439

namespace A002299

/-- `(n+2)*(2*n+5)/(n*(2*n-1))*a(n-1)` -/
def P9392701354391089439.Spec : Prop :=
  ∀ n, P9392701354391089439.a n = (A002299 n : ℚ)

end A002299

/-! ## A002299.P17601877282880012627

`n*(8*n^4+60*n^3+170*n²+225*n+137)/30+1`
-/

namespace A002299.P17601877282880012627
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (8 * n ^ 4 + 60 * n ^ 3 + 170 * n ^ 2 + 225 * n + 137) : ℚ) / 30 + 1

end

end A002299.P17601877282880012627

namespace A002299

/-- `n*(8*n^4+60*n^3+170*n²+225*n+137)/30+1` -/
def P17601877282880012627.Spec : Prop :=
  ∀ n, P17601877282880012627.a n = (A002299 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17601877282880012627.correct : P17601877282880012627.Spec := by
  intro n
  simp only [A002299, Nat.add_sub_cancel, A002299.P17601877282880012627.a, A002299.P11477607172706309717.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A002299

/-! ## A002299.P17600932814696084912

`A053126(n+4)*(2*n+1)/5`
-/

namespace A002299.P17600932814696084912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053126 (n + 4) * (2 * n + 1 : ℤ) : ℚ) / 5

end

end A002299.P17600932814696084912

namespace A002299

/-- `A053126(n+4)*(2*n+1)/5` -/
def P17600932814696084912.Spec : Prop :=
  ∀ n, P17600932814696084912.a n = (A002299 n : ℚ)

end A002299

/-! ## A002299.P16050502060262399824

`A000389(2*n+5)`
-/

namespace A002299.P16050502060262399824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000389 (2 * n + 5)

end

end A002299.P16050502060262399824

namespace A002299

/-- `A000389(2*n+5)` -/
def P16050502060262399824.Spec : Prop :=
  ∀ n, P16050502060262399824.a n = A002299 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16050502060262399824.correct : P16050502060262399824.Spec := by
  sequence_tactic Tactics.offset_window_closers [A002299] [A002299.P16050502060262399824.a, A002299.P11477607172706309717.a] []

end A002299

/-! ## A002299.P5579434969641574440

`∑[∑[A063496(n+1)]]`
-/

namespace A002299.P5579434969641574440
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063496 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002299.P5579434969641574440

namespace A002299

/-- `∑[∑[A063496(n+1)]]` -/
def P5579434969641574440.Spec : Prop :=
  ∀ n, P5579434969641574440.a n = A002299 n

end A002299

/-! ## A002299.P13191831001374130666

`record[C(A000265(n+5), 5)]`
-/

namespace A002299.P13191831001374130666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000265 (n + 5)).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002299.P13191831001374130666

namespace A002299

/-- `record[C(A000265(n+5), 5)]` -/
def P13191831001374130666.Spec : Prop :=
  ∀ n, (P13191831001374130666.a n : ℤ) = A002299 n

end A002299

/-! ## A002299.P5561559375672856176

`A000217(n+1)/A000292(n+1)*A053135(n)`
-/

namespace A002299.P5561559375672856176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000217 (n + 1) : ℚ) / (A000292 (n + 1) : ℚ) * (A053135 n : ℚ)

end

end A002299.P5561559375672856176

namespace A002299

/-- `A000217(n+1)/A000292(n+1)*A053135(n)` -/
def P5561559375672856176.Spec : Prop :=
  ∀ n, P5561559375672856176.a n = (A002299 n : ℚ)

end A002299

/-! ## A002299.P1179823558425155365

`A000384(n+1)/A131423(n+1)*A053135(n)`
-/

namespace A002299.P1179823558425155365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000384 (n + 1) : ℚ) / (A131423 (n + 1) : ℚ) * (A053135 n : ℚ)

end

end A002299.P1179823558425155365

namespace A002299

/-- `A000384(n+1)/A131423(n+1)*A053135(n)` -/
def P1179823558425155365.Spec : Prop :=
  ∀ n, P1179823558425155365.a n = (A002299 n : ℚ)

end A002299

/-! ## A002299.P1467434872239089830

`∑[A187756(n+1)]`
-/

namespace A002299.P1467434872239089830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187756 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002299.P1467434872239089830

namespace A002299

/-- `∑[A187756(n+1)]` -/
def P1467434872239089830.Spec : Prop :=
  ∀ n, P1467434872239089830.a n = A002299 n

end A002299

/-! ## A002299.P6379783655589596207

`∑[(n+1)*A000447(n+1)]`
-/

namespace A002299.P6379783655589596207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000447 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002299.P6379783655589596207

namespace A002299

/-- `∑[(n+1)*A000447(n+1)]` -/
def P6379783655589596207.Spec : Prop :=
  ∀ n, P6379783655589596207.a n = A002299 n

end A002299

/-! ## A002299.P10271706360874649553

`record[C(A065037(n+4), 5)]`
-/

namespace A002299.P10271706360874649553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A065037 (n + 4)).toNat 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A002299.P10271706360874649553

namespace A002299

/-- `record[C(A065037(n+4), 5)]` -/
def P10271706360874649553.Spec : Prop :=
  ∀ n, (P10271706360874649553.a n : ℤ) = A002299 n

end A002299

/-! ## A002299.P7665770261110725995

`A277935(2*(n+1))/2`
-/

namespace A002299.P7665770261110725995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277935 (2 * (n + 1)) : ℚ) / 2

end

end A002299.P7665770261110725995

namespace A002299

/-- `A277935(2*(n+1))/2` -/
def P7665770261110725995.Spec : Prop :=
  ∀ n, P7665770261110725995.a n = (A002299 n : ℚ)

end A002299

/-! ## A002299.P9874665927416575240

`A006857(2*n)/A000330(n+1)`
-/

namespace A002299.P9874665927416575240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006857 (2 * n) : ℚ) / (A000330 (n + 1) : ℚ)

end

end A002299.P9874665927416575240

namespace A002299

/-- `A006857(2*n)/A000330(n+1)` -/
def P9874665927416575240.Spec : Prop :=
  ∀ n, P9874665927416575240.a n = (A002299 n : ℚ)

end A002299

/-! ## A002299.P16174372606183779183

`A120408(2*n+1)/A090449(2*n+5)`
-/

namespace A002299.P16174372606183779183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120408 (2 * n + 1) : ℚ) / (A090449 (2 * n + 5) : ℚ)

end

end A002299.P16174372606183779183

namespace A002299

/-- `A120408(2*n+1)/A090449(2*n+5)` -/
def P16174372606183779183.Spec : Prop :=
  ∀ n, P16174372606183779183.a n = (A002299 n : ℚ)

end A002299

/-! ## A002299.P14468670941099509659

`A189980(4*n)`
-/

namespace A002299.P14468670941099509659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189980 (4 * n + 10)

end

end A002299.P14468670941099509659

namespace A002299

/-- `A189980(4*n)` -/
def P14468670941099509659.Spec : Prop :=
  ∀ n, P14468670941099509659.a n = A002299 n

end A002299

/-! ## A002299.P197775567456224643

`A114095(A131877(n))`
-/

namespace A002299.P197775567456224643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114095 (A131877 n).toNat

end

end A002299.P197775567456224643

namespace A002299

/-- `A114095(A131877(n))` -/
def P197775567456224643.Spec : Prop :=
  ∀ n, P197775567456224643.a n = A002299 n

end A002299

/-! ## A002299.P2707186284608307692

`∑[(n+1)*∑[∩[2*n+1, n²]]]`
-/

namespace A002299.P2707186284608307692
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = x) ∧ ∃ j, f4 j = x) n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A002299.P2707186284608307692

namespace A002299

/-- `∑[(n+1)*∑[∩[2*n+1, n²]]]` -/
def P2707186284608307692.Spec : Prop :=
  ∀ n, (P2707186284608307692.a n : ℤ) = A002299 n

end A002299

/-! ## A002299.P5372766956658258626

`A082139(2*n)/A011782(2*n)`
-/

namespace A002299.P5372766956658258626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A082139 (2 * n) : ℚ) / (A011782 (2 * n) : ℚ)

end

end A002299.P5372766956658258626

namespace A002299

/-- `A082139(2*n)/A011782(2*n)` -/
def P5372766956658258626.Spec : Prop :=
  ∀ n, P5372766956658258626.a n = (A002299 n : ℚ)

end A002299

