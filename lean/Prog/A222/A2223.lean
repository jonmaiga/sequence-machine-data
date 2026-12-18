import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C004
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B003.C000
import Seq.B003.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C001
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A222300: Length of the closed curve through Gaussian primes described in A222298.

The programs for A222300, there is no canonical definition to state claims against.
-/

/-! ## A222300.P12718605863857235059

`A222596(A222629(n+3)+A041090(n))`
-/

namespace A222300.P12718605863857235059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222596 (A222629 (n + 3) + A041090 n).toNat

end

end A222300.P12718605863857235059

/-!
# A222301: Number of points in n-th shell of mcc lattice.

The programs for A222301, there is no canonical definition to state claims against.
-/

/-! ## A222301.P9582345311092507162

`A299150(A010686(n)+A000032(2*n+1))`
-/

namespace A222301.P9582345311092507162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299150 (A010686 n + A000032 (2 * n + 1)).toNat

end

end A222301.P9582345311092507162

/-!
# A222302: Value of s corresponding to norm of n-th shell of points in mcc lattice.

The programs for A222302, there is no canonical definition to state claims against.
-/

/-! ## A222302.P17081418229872524888

`(A223472(n+1)%A143825(n+1))²`
-/

namespace A222302.P17081418229872524888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A223472 (n + 1)) (A143825 (n + 1)) ^ 2

end

end A222302.P17081418229872524888

/-! ## A222302.P3440047865019331399

`and(A004760(n+1), A246544(A345254(n+1)))`
-/

namespace A222302.P3440047865019331399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A004760 (n + 1)) (A246544 (A345254 (n + 1)).toNat)

end

end A222302.P3440047865019331399

/-! ## A222302.P8178483854537720469

`(A033676(n+1)*A057078(A257200(n+1)))²`
-/

namespace A222302.P8178483854537720469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A033676 (n + 1) * A057078 (A257200 (n + 1)).toNat) ^ 2

end

end A222302.P8178483854537720469

/-!
# A222304: Numbers k such that 2k is in A045980.

The programs for A222304, there is no canonical definition to state claims against.
-/

/-! ## A222304.P5218208949117011449

`∪[A135783(n+1), A000578(n)]`
-/

namespace A222304.P5218208949117011449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A222304.P5218208949117011449

/-! ## A222304.P4597480909637260341

`record[A273943(A045980(1+n))]`
-/

namespace A222304.P4597480909637260341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A045980 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P4597480909637260341

/-! ## A222304.P4339560325274960193

`record[A273943(∪[A020894(n+1), n*n²])]`
-/

namespace A222304.P4339560325274960193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020894 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P4339560325274960193

/-! ## A222304.P15681853910767646471

`∪[A135783(n+1), A273943(A033431(n))]`
-/

namespace A222304.P15681853910767646471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135783 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A033431 n).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A222304.P15681853910767646471

/-! ## A222304.P8326521590809966849

`record[A025480(A045980(n+1))]`
-/

namespace A222304.P8326521590809966849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A045980 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P8326521590809966849

/-! ## A222304.P13881960550408190403

`record[A279119(A045980(n+1)+2)]`
-/

namespace A222304.P13881960550408190403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279119 (A045980 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P13881960550408190403

/-! ## A222304.P10924310403495909857

`record[A078898(A045980(floor(n/4)+1))]`
-/

namespace A222304.P10924310403495909857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A045980 (⌊(n : ℚ) / 4⌋ + 1).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P10924310403495909857

/-! ## A222304.P5104963305263888214

`record[A025480(∪[A020894(n+1), n*n²])]`
-/

namespace A222304.P5104963305263888214
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020894 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P5104963305263888214

/-! ## A222304.P12188498032887698105

`record[A142150(∪[A020894(n+1), n*n²])]`
-/

namespace A222304.P12188498032887698105
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020894 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P12188498032887698105

/-! ## A222304.P5269841845784184503

`record[A038608(A045980(n+1))/A040000(n)]`
-/

namespace A222304.P5269841845784184503
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038608 (A045980 (n + 1)).toNat : ℚ) / (A040000 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P5269841845784184503

/-! ## A222304.P13734704222420684025

`record[A078898(A045980(n+1))%A000124(n)]`
-/

namespace A222304.P13734704222420684025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A078898 (A045980 (n + 1)).toNat) (A000124 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P13734704222420684025

/-! ## A222304.P2060564706360478467

`record[A078898(A045980(n+1)%A001844(n))]`
-/

namespace A222304.P2060564706360478467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (Int.tmod (A045980 (n + 1)) (A001844 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P2060564706360478467

/-! ## A222304.P11487823208037687241

`record[A038608(A045980(n+1))/A036453(n+1)]`
-/

namespace A222304.P11487823208037687241
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038608 (A045980 (n + 1)).toNat : ℚ) / (A036453 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222304.P11487823208037687241

/-!
# A222306: Numbers k such that 4k is in A045980.

The programs for A222306, there is no canonical definition to state claims against.
-/

/-! ## A222306.P1203809011573581471

`∩[2*n, A222304(n+1)]/2`
-/

namespace A222306.P1203809011573581471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222304 (n + 1)

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n : ℚ) / 2

end

end A222306.P1203809011573581471

/-! ## A222306.P14045694259417036171

`record[A025480(A222304(1+n))]`
-/

namespace A222306.P14045694259417036171
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A222304 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222306.P14045694259417036171

/-! ## A222306.P11590294368347365946

`record[A142150(A222304(n+1))]`
-/

namespace A222306.P11590294368347365946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (A222304 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222306.P11590294368347365946

/-! ## A222306.P8816713012876361019

`record[A279119(A222304(1+n)+2)]`
-/

namespace A222306.P8816713012876361019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279119 (A222304 (1 + n) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222306.P8816713012876361019

/-! ## A222306.P9985753690623169088

`A006370(record[A153733(A222304(n+1))])`
-/

namespace A222306.P9985753690623169088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153733 (A222304 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A222306.P9985753690623169088

/-!
# A222308: Let P be a one-move "rider" with move set M={(1,2)}; a(n) is the number of non-attacking positions of two indistinguishable pieces P on an n X n board.

The programs for A222308, the canonical program `A222308.P18109755165998658208` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222308 has offset 1).

The definition of A222308 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A222308.P18109755165998658208

`ogf((6x+16x^2+18x^3+7x^4+x^5)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222308

/-- `ogf((6x+16x^2+18x^3+7x^4+x^5)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))` -/
def P18109755165998658208.Spec : Prop :=
  ∀ n, P18109755165998658208.a n = A222308 (n + 1)

theorem P18109755165998658208.correct : P18109755165998658208.Spec := by
  intro n
  simp only [A222308, Nat.add_sub_cancel]

end A222308

/-! ## A222308.P16496117087107178101

`(n+1)^4/2-5*(n+1)^3/24-11*(n+1)/48+(-1)^(n+1)*(n+1)/16`
-/

namespace A222308.P16496117087107178101
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 4 : ℚ) / 2 - (5 * (n + 1) ^ 3 : ℚ) / 24 - (11 * (n + 1) : ℚ) / 48 + ((-1) ^ (n + 1) * (n + 1 : ℤ) : ℚ) / 16

end

end A222308.P16496117087107178101

namespace A222308

/-- `(n+1)^4/2-5*(n+1)^3/24-11*(n+1)/48+(-1)^(n+1)*(n+1)/16` -/
def P16496117087107178101.Spec : Prop :=
  ∀ n, P16496117087107178101.a n = (A222308 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16496117087107178101.correct : P16496117087107178101.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A222308, Nat.add_sub_cancel, A222308.P16496117087107178101.a, A222308.P18109755165998658208.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A222308

/-! ## A222308.P9372387281242253620

`∑[A048395(n)+A001318(n)]`
-/

namespace A222308.P9372387281242253620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048395 n + A001318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222308.P9372387281242253620

namespace A222308

/-- `∑[A048395(n)+A001318(n)]` -/
def P9372387281242253620.Spec : Prop :=
  ∀ n, P9372387281242253620.a n = A222308 (n + 1)

end A222308

/-! ## A222308.P646121954843550252

`∑[A048395(n)+∑[A026741(n)]]`
-/

namespace A222308.P646121954843550252
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048395 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222308.P646121954843550252

namespace A222308

/-- `∑[A048395(n)+∑[A026741(n)]]` -/
def P646121954843550252.Spec : Prop :=
  ∀ n, P646121954843550252.a n = A222308 (n + 1)

end A222308

/-! ## A222308.P7564093429103571644

`∑[A048395(n)+Δ[A034828(n)]]`
-/

namespace A222308.P7564093429103571644
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034828 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048395 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222308.P7564093429103571644

namespace A222308

/-- `∑[A048395(n)+Δ[A034828(n)]]` -/
def P7564093429103571644.Spec : Prop :=
  ∀ n, P7564093429103571644.a n = A222308 (n + 1)

end A222308

/-! ## A222308.P12164677683329169091

`∑[A001318(n)+Δ[A212523(n)]]`
-/

namespace A222308.P12164677683329169091
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212523 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222308.P12164677683329169091

namespace A222308

/-- `∑[A001318(n)+Δ[A212523(n)]]` -/
def P12164677683329169091.Spec : Prop :=
  ∀ n, P12164677683329169091.a n = A222308 (n + 1)

end A222308

/-!
# A222309: Let P be a one-move "rider" with move set M={(1,2)}; a(n) is the number of non-attacking positions of three indistinguishable pieces P on an n X n board.

The programs for A222309, the canonical program `A222309.P2289815914555085542` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222309 has offset 1).

The definition of A222309 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A222309.P2289815914555085542

`ogf((4x+58x^2+262x^3+507x^4+591x^5+354x^6+126x^7+17x^8+x^9)/(1-3x-x^2+11x^3-6x^4-14x^5+14x^6+6x^7-11x^8+x^9+3x^10-x^11))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222309

/-- `ogf((4x+58x^2+262x^3+507x^4+591x^5+354x^6+126x^7+17x^8+x^9)/(1-3x-x^2+11x^3-6x^4-14x^5+14x^6+6x^7-11x^8+x^9+3x^10-x^11))` -/
def P2289815914555085542.Spec : Prop :=
  ∀ n, P2289815914555085542.a n = A222309 (n + 1)

theorem P2289815914555085542.correct : P2289815914555085542.Spec := by
  intro n
  simp only [A222309, Nat.add_sub_cancel]

end A222309

/-!
# A222311: Leading diagonal of triangle in A222310.

The programs for A222311, there is no canonical definition to state claims against.
-/

/-! ## A222311.P5547245918224128148

`A222310(∑[n]+1)`
-/

namespace A222311.P5547245918224128148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222310 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222311.P5547245918224128148

/-! ## A222311.P13755318424011019170

`A358170(A014545(n+1))`
-/

namespace A222311.P13755318424011019170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358170 (A014545 (n + 1)).toNat

end

end A222311.P13755318424011019170

/-! ## A222311.P5907046226777014866

`A344678(A294364(n+1))`
-/

namespace A222311.P5907046226777014866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344678 (A294364 (n + 1)).toNat

end

end A222311.P5907046226777014866

/-!
# A222312: a(n) = n + A001222(n) - 1.

The programs for A222312, the canonical program `A222312.P5225546657519994950` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222312 has offset 1).

The definition of A222312 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+A001222(n+1)` (program `A222312.P5225546657519994950`, by `A222312.P5225546657519994950.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A222312.P5225546657519994950

`n+A001222(n+1)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A222312

/-- `n+A001222(n+1)` -/
def P5225546657519994950.Spec : Prop :=
  ∀ n, P5225546657519994950.a n = A222312 (n + 1)

theorem P5225546657519994950.correct : P5225546657519994950.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel]

end A222312

/-! ## A222312.P10939435809052083799

`n+1+A001222(n+1)-1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A222312.P10939435809052083799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + A001222 (n + 1) - 1

end

end A222312.P10939435809052083799

namespace A222312

/-- `n+1+A001222(n+1)-1` -/
def P10939435809052083799.Spec : Prop :=
  ∀ n, P10939435809052083799.a n = A222312 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P10939435809052083799.correct : P10939435809052083799.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel, A222312.P10939435809052083799.a, A222312.P5225546657519994950.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A222312

/-! ## A222312.P5093826205638738527

`∑{e}[1+n, #]+n`
-/

namespace A222312.P5093826205638738527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p + n

end

end A222312.P5093826205638738527

namespace A222312

/-- `∑{e}[1+n, #]+n` -/
def P5093826205638738527.Spec : Prop :=
  ∀ n, (P5093826205638738527.a n : ℤ) = A222312 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5093826205638738527.correct : P5093826205638738527.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel, A222312.P5093826205638738527.f1, A222312.P5093826205638738527.a, A222312.P5225546657519994950.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A222312

/-! ## A222312.P2437266870646602858

`log(∏{e}[1+n, exp(#)])+n`
-/

namespace A222312.P2437266870646602858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log (∏ p ∈ Nat.primeFactors (f1 n), Real.exp (Nat.factorization (f1 n) p : ℝ)) + (n : ℝ)

end

end A222312.P2437266870646602858

namespace A222312

/-- `log(∏{e}[1+n, exp(#)])+n` -/
def P2437266870646602858.Spec : Prop :=
  ∀ n, P2437266870646602858.a n = (A222312 (n + 1) : ℝ)

end A222312

/-! ## A222312.P11291066066716147296

`log2(∏{e}[1+n, 2^#])+n`
-/

namespace A222312.P11291066066716147296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p : ℕ) : ℝ) + (n : ℝ)

end

end A222312.P11291066066716147296

namespace A222312

/-- `log2(∏{e}[1+n, 2^#])+n` -/
def P11291066066716147296.Spec : Prop :=
  ∀ n, P11291066066716147296.a n = (A222312 (n + 1) : ℝ)

end A222312

/-! ## A222312.P6855821700782959381

`val(∏{e}[n+1, 2^#], 2)+n`
-/

namespace A222312.P6855821700782959381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors (f1 n), 2 ^ Nat.factorization (f1 n) p) 2 + n

end

end A222312.P6855821700782959381

namespace A222312

/-- `val(∏{e}[n+1, 2^#], 2)+n` -/
def P6855821700782959381.Spec : Prop :=
  ∀ n, (P6855821700782959381.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P8065017183733145601

`∑{p}[n+1, val(n+1, #)]+n`
-/

namespace A222312.P8065017183733145601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (n + 1) p + n

end

end A222312.P8065017183733145601

namespace A222312

/-- `∑{p}[n+1, val(n+1, #)]+n` -/
def P8065017183733145601.Spec : Prop :=
  ∀ n, (P8065017183733145601.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P2995097042038702054

`Δ[A022559(n)]+n`
-/

namespace A222312.P2995097042038702054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A222312.P2995097042038702054

namespace A222312

/-- `Δ[A022559(n)]+n` -/
def P2995097042038702054.Spec : Prop :=
  ∀ n, P2995097042038702054.a n = A222312 (n + 1)

end A222312

/-! ## A222312.P2531548315639123259

`A064800(n+1)-1`
-/

namespace A222312.P2531548315639123259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064800 (n + 1) - 1

end

end A222312.P2531548315639123259

namespace A222312

/-- `A064800(n+1)-1` -/
def P2531548315639123259.Spec : Prop :=
  ∀ n, P2531548315639123259.a n = A222312 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2531548315639123259.correct : P2531548315639123259.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel, A222312.P2531548315639123259.a, A222312.P5225546657519994950.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A064800, A064800.P9178262813478475092.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A222312

/-! ## A222312.P10116375953590690683

`log2(A061142(n+1))+n`
-/

namespace A222312.P10116375953590690683
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A061142 (n + 1) : ℝ) + (n : ℝ)

end

end A222312.P10116375953590690683

namespace A222312

/-- `log2(A061142(n+1))+n` -/
def P10116375953590690683.Spec : Prop :=
  ∀ n, P10116375953590690683.a n = (A222312 (n + 1) : ℝ)

end A222312

/-! ## A222312.P6038178496721110353

`A073093(n+1)-1+n`
-/

namespace A222312.P6038178496721110353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073093 (n + 1) - 1 + (n : ℤ)

end

end A222312.P6038178496721110353

namespace A222312

/-- `A073093(n+1)-1+n` -/
def P6038178496721110353.Spec : Prop :=
  ∀ n, P6038178496721110353.a n = A222312 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6038178496721110353.correct : P6038178496721110353.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel, A222312.P6038178496721110353.a, A222312.P5225546657519994950.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A073093, A073093.P258081957281391684.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A222312

/-! ## A222312.P9430852485179969659

`2*n-A075795(n+1)`
-/

namespace A222312.P9430852485179969659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A075795 (n + 1)

end

end A222312.P9430852485179969659

namespace A222312

/-- `2*n-A075795(n+1)` -/
def P9430852485179969659.Spec : Prop :=
  ∀ n, P9430852485179969659.a n = A222312 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9430852485179969659.correct : P9430852485179969659.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel, A222312.P9430852485179969659.a, A222312.P5225546657519994950.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A075795, A075795.P380277726918487259.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A222312

/-! ## A222312.P8419973496270381369

`A255201(n+1)/2+n`
-/

namespace A222312.P8419973496270381369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255201 (n + 1) : ℚ) / 2 + (n : ℚ)

end

end A222312.P8419973496270381369

namespace A222312

/-- `A255201(n+1)/2+n` -/
def P8419973496270381369.Spec : Prop :=
  ∀ n, P8419973496270381369.a n = (A222312 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8419973496270381369.correct : P8419973496270381369.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel, A222312.P8419973496270381369.a, A222312.P5225546657519994950.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A255201, A255201.P10260826747868353202.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A222312

/-! ## A222312.P3772823923888476734

`val(A124508(n+1), 2)+n`
-/

namespace A222312.P3772823923888476734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A124508 (n + 1)).toNat 2 + n

end

end A222312.P3772823923888476734

namespace A222312

/-- `val(A124508(n+1), 2)+n` -/
def P3772823923888476734.Spec : Prop :=
  ∀ n, (P3772823923888476734.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P5501516164767476829

`val(A165827(n+1), 2)+n`
-/

namespace A222312.P5501516164767476829
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A165827 (n + 1)).toNat 2 + n

end

end A222312.P5501516164767476829

namespace A222312

/-- `val(A165827(n+1), 2)+n` -/
def P5501516164767476829.Spec : Prop :=
  ∀ n, (P5501516164767476829.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P11430810093089583128

`val(A165831(n+1), 2)+n`
-/

namespace A222312.P11430810093089583128
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A165831 (n + 1)).toNat 2 + n

end

end A222312.P11430810093089583128

namespace A222312

/-- `val(A165831(n+1), 2)+n` -/
def P11430810093089583128.Spec : Prop :=
  ∀ n, (P11430810093089583128.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P1273013211124620350

`val(A165835(n+1), 2)+n`
-/

namespace A222312.P1273013211124620350
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A165835 (n + 1)).toNat 2 + n

end

end A222312.P1273013211124620350

namespace A222312

/-- `val(A165835(n+1), 2)+n` -/
def P1273013211124620350.Spec : Prop :=
  ∀ n, (P1273013211124620350.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P7912713028096857235

`val(A165839(n+1), 2)+n`
-/

namespace A222312.P7912713028096857235
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A165839 (n + 1)).toNat 2 + n

end

end A222312.P7912713028096857235

namespace A222312

/-- `val(A165839(n+1), 2)+n` -/
def P7912713028096857235.Spec : Prop :=
  ∀ n, (P7912713028096857235.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P3531393619365748640

`val(A165843(n+1), 2)+n`
-/

namespace A222312.P3531393619365748640
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A165843 (n + 1)).toNat 2 + n

end

end A222312.P3531393619365748640

namespace A222312

/-- `val(A165843(n+1), 2)+n` -/
def P3531393619365748640.Spec : Prop :=
  ∀ n, (P3531393619365748640.a n : ℤ) = A222312 (n + 1)

end A222312

/-! ## A222312.P2676661612713834436

`Δ[n²]-A069345(n+1)`
-/

namespace A222312.P2676661612713834436
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A069345 (n + 1)

end

end A222312.P2676661612713834436

namespace A222312

/-- `Δ[n²]-A069345(n+1)` -/
def P2676661612713834436.Spec : Prop :=
  ∀ n, P2676661612713834436.a n = A222312 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2676661612713834436.correct : P2676661612713834436.Spec := by
  intro n
  simp only [A222312, Nat.add_sub_cancel, A222312.P2676661612713834436.f1, A222312.P2676661612713834436.a, A222312.P5225546657519994950.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A069345, A069345.P4010349656515474516.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A222312

/-!
# A222313: A222311 sorted and duplicates removed (conjectured).

The programs for A222313, there is no canonical definition to state claims against.
-/

/-! ## A222313.P13435615161732954821

`A238424(n)+A135660(A321540(n))`
-/

namespace A222313.P13435615161732954821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238424 n + A135660 (A321540 n).toNat

end

end A222313.P13435615161732954821

/-!
# A222314: Number of characters when n-th row of Pascal's triangle is written in base 10 (including the n spaces).

The programs for A222314, there is no canonical definition to state claims against.
-/

/-! ## A222314.P14532523383755588505

`A369152(n)+n`
-/

namespace A222314.P14532523383755588505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369152 n + (n : ℤ)

end

end A222314.P14532523383755588505

/-! ## A222314.P14938549351961141832

`lt[2, A095276(A117384(2*(n+2)))]`
-/

namespace A222314.P14938549351961141832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095276 (A117384 (2 * (n + 2))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A222314.P14938549351961141832

/-! ## A222314.P16536047351969310912

`A181834(A000045(n))+A010784(2*(n+1))`
-/

namespace A222314.P16536047351969310912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181834 (A000045 n).toNat + A010784 (2 * (n + 1))

end

end A222314.P16536047351969310912

/-! ## A222314.P9514157352234444783

`eq[A243348(A325277(2*(n+1))), A244226(n+2)]`
-/

namespace A222314.P9514157352234444783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243348 (A325277 (2 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244226 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A222314.P9514157352234444783

/-!
# A222315: Second-from-right diagonal of A063851.

The programs for A222315, there is no canonical definition to state claims against.
-/

/-! ## A222315.P4996040337504735859

`A063851(∑[n+2]+2)`
-/

namespace A222315.P4996040337504735859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063851 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A222315.P4996040337504735859

/-!
# A222318: Number of 4-dimensional simplicial convex polytopes with n nodes.

The programs for A222318, there is no canonical definition to state claims against.
-/

/-! ## A222318.P14818558984433725268

`ceil(∏[sqrt(A273046(2*n+3))])`
-/

namespace A222318.P14818558984433725268
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A273046 (2 * n + 3) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∏ j ∈ Finset.range (n + 1), f1 j⌉

end

end A222318.P14818558984433725268

/-!
# A222319: Number of classes created in S_n by the {132, 231}{213, 312}-equivalence.

The programs for A222319, there is no canonical definition to state claims against.
-/

/-! ## A222319.P152026332767567655

`A058032(A149040(n+1))`
-/

namespace A222319.P152026332767567655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058032 (A149040 (n + 1)).toNat

end

end A222319.P152026332767567655

/-! ## A222319.P8285046040748830689

`A383506(A147396(n+1))+A000085(n+1)`
-/

namespace A222319.P8285046040748830689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383506 (A147396 (n + 1)).toNat + A000085 (n + 1)

end

end A222319.P8285046040748830689

/-! ## A222319.P18334709242051956755

`A023190(A057766(n+1))`
-/

namespace A222319.P18334709242051956755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023190 (A057766 (n + 1)).toNat

end

end A222319.P18334709242051956755

/-!
# A222320: Number of open Skolem sequences of order n.

The programs for A222320, there is no canonical definition to state claims against.
-/

/-! ## A222320.P13658716361831958915

`A108071(n+2)-A321728(A000055(n))`
-/

namespace A222320.P13658716361831958915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108071 (n + 2) - A321728 (A000055 n).toNat

end

end A222320.P13658716361831958915

/-! ## A222320.P13230689420939151501

`A000006(A110149(n))`
-/

namespace A222320.P13230689420939151501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000006 (A110149 n).toNat

end

end A222320.P13230689420939151501

/-!
# A222321: Number of n X n 0..1 arrays with exactly floor(n X n/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222321, there is no canonical definition to state claims against.
-/

/-! ## A222321.P6105357135194741233

`A222328(∑[4*n]+1)`
-/

namespace A222321.P6105357135194741233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222321.P6105357135194741233

/-!
# A222322: Number of nX2 0..1 arrays with exactly floor(nX2/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222322, there is no canonical definition to state claims against.
-/

/-! ## A222322.P16020613227059810667

`A222328(∑[n+1]+2)`
-/

namespace A222322.P16020613227059810667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A222322.P16020613227059810667

/-!
# A222323: Number of nX3 0..1 arrays with exactly floor(nX3/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222323, there is no canonical definition to state claims against.
-/

/-! ## A222323.P9367635389348849486

`A222328(∑[n+2]+4)`
-/

namespace A222323.P9367635389348849486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222323.P9367635389348849486

/-!
# A222324: Number of nX4 0..1 arrays with exactly floor(nX4/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222324, there is no canonical definition to state claims against.
-/

/-! ## A222324.P17164462526758827574

`A222328(∑[n+3]+7)`
-/

namespace A222324.P17164462526758827574
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A222324.P17164462526758827574

/-!
# A222325: Number of nX5 0..1 arrays with exactly floor(nX5/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222325, there is no canonical definition to state claims against.
-/

/-! ## A222325.P8365040500071041778

`A222328(∑[n+4]+11)`
-/

namespace A222325.P8365040500071041778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A222325.P8365040500071041778

/-!
# A222326: Number of nX6 0..1 arrays with exactly floor(nX6/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222326, there is no canonical definition to state claims against.
-/

/-! ## A222326.P16110299158894612328

`A222328(A056115(n)+21)`
-/

namespace A222326.P16110299158894612328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (A056115 n + 21).toNat

end

end A222326.P16110299158894612328

/-! ## A222326.P17226412322255392619

`A222328(A374007(n+1))`
-/

namespace A222326.P17226412322255392619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (A374007 (n + 1)).toNat

end

end A222326.P17226412322255392619

/-!
# A222327: Number of nX7 0..1 arrays with exactly floor(nX7/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222327, there is no canonical definition to state claims against.
-/

/-! ## A222327.P1272321268725595197

`A222328(A056119(n)+28)`
-/

namespace A222327.P1272321268725595197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (A056119 n + 28).toNat

end

end A222327.P1272321268725595197

/-! ## A222327.P1289469028882763736

`A222328(A374008(n+1))`
-/

namespace A222327.P1289469028882763736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222328 (A374008 (n + 1)).toNat

end

end A222327.P1289469028882763736

/-!
# A222328: T(n,k)=Number of nXk 0..1 arrays with exactly floor(nXk/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222328, there is no canonical definition to state claims against.
-/

/-! ## A222328.P2022588061345136257

`A000120(A071239(A222402(n+1)))`
-/

namespace A222328.P2022588061345136257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A071239 (A222402 (n + 1)).toNat).toNat

end

end A222328.P2022588061345136257

/-! ## A222328.P6547669924144608809

`A063647(A164231(A222522(n+1)))`
-/

namespace A222328.P6547669924144608809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063647 (A164231 (A222522 (n + 1)).toNat).toNat

end

end A222328.P6547669924144608809

/-! ## A222328.P3482883302737745544

`A001222(A276086(A222522(n+1)²))`
-/

namespace A222328.P3482883302737745544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A276086 (A222522 (n + 1) ^ 2).toNat).toNat

end

end A222328.P3482883302737745544

/-! ## A222328.P10617105868941847474

`A222360(n+1)-A000035(A001045(n))`
-/

namespace A222328.P10617105868941847474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (n + 1) - A000035 (A001045 n).toNat

end

end A222328.P10617105868941847474

/-!
# A222329: Number of binary arrays indicating the locations of trailing edge maxima of a random length-n 0..3 array extended with zeros and convolved with 1,1.

The programs for A222329, the canonical program `A222329.P17540358593720861092` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222329 has offset 1).

The definition of A222329 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 488 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A222329.P3618387300029548709

`ogf((2+x+x^2+x^3+x^4+x^5+x^6)/(1-x-x^3-x^5-x^7))`
-/

namespace A222329.P3618387300029548709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1, 1] [1, -1, 0, -1, 0, -1, 0, -1] n

end

end A222329.P3618387300029548709

namespace A222329

/-- `ogf((2+x+x^2+x^3+x^4+x^5+x^6)/(1-x-x^3-x^5-x^7))` -/
def P3618387300029548709.Spec : Prop :=
  ∀ n, P3618387300029548709.a n = A222329 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3618387300029548709.correct : P3618387300029548709.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A222329, Nat.add_sub_cancel, A222329.P3618387300029548709.a, A222329.P17540358593720861092.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A222329

/-! ## A222329.P17540358593720861092

`a(n-1)+a(n-3)+a(n-5)+a(n-7)` with `a(0)=2, a(1)=3, a(2)=4, a(3)=7, a(4)=11, a(5)=18, a(6)=29`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222329

/-- `a(n-1)+a(n-3)+a(n-5)+a(n-7)` -/
def P17540358593720861092.Spec : Prop :=
  ∀ n, (P17540358593720861092.a n : ℤ) = A222329 (n + 1)

theorem P17540358593720861092.correct : P17540358593720861092.Spec := by
  intro n
  simp only [A222329, Nat.add_sub_cancel]

end A222329

/-! ## A222329.P7584142028045037706

`A117760(2+n)+A117760(n)`
-/

namespace A222329.P7584142028045037706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117760 (2 + n) + A117760 n

end

end A222329.P7584142028045037706

namespace A222329

/-- `A117760(2+n)+A117760(n)` -/
def P7584142028045037706.Spec : Prop :=
  ∀ n, P7584142028045037706.a n = A222329 (n + 1)

end A222329

/-! ## A222329.P12586419329800740020

`A222334(∑[n+3]+1)`
-/

namespace A222329.P12586419329800740020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222329.P12586419329800740020

namespace A222329

/-- `A222334(∑[n+3]+1)` -/
def P12586419329800740020.Spec : Prop :=
  ∀ n, P12586419329800740020.a n = A222329 (n + 1)

end A222329

/-! ## A222329.P14931010513205441922

`record[A222334(A060577(n+1)-n)]`
-/

namespace A222329.P14931010513205441922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (A060577 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222329.P14931010513205441922

namespace A222329

/-- `record[A222334(A060577(n+1)-n)]` -/
def P14931010513205441922.Spec : Prop :=
  ∀ n, P14931010513205441922.a n = A222329 (n + 1)

end A222329

/-!
# A222330: Number of binary arrays indicating the locations of trailing edge maxima of a random length-n 0..4 array extended with zeros and convolved with 1,1.

The programs for A222330, the canonical program `A222330.P8424002690590136284` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222330 has offset 1).

The definition of A222330 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 482 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A222330.P7610693949058702257

`ogf((2+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8)/(1-x-x^3-x^5-x^7-x^9))`
-/

namespace A222330.P7610693949058702257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1, 1, 1, 1] [1, -1, 0, -1, 0, -1, 0, -1, 0, -1] n

end

end A222330.P7610693949058702257

namespace A222330

/-- `ogf((2+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8)/(1-x-x^3-x^5-x^7-x^9))` -/
def P7610693949058702257.Spec : Prop :=
  ∀ n, P7610693949058702257.a n = A222330 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7610693949058702257.correct : P7610693949058702257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A222330, Nat.add_sub_cancel, A222330.P7610693949058702257.a, A222330.P8424002690590136284.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A222330

/-! ## A222330.P8424002690590136284

`a(n-1)+a(n-3)+a(n-5)+a(n-7)+a(n-9)` with `a(0)=2, a(1)=3, a(2)=4, a(3)=7, a(4)=11, a(5)=18, a(6)=29, a(7)=47, a(8)=76`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222330

/-- `a(n-1)+a(n-3)+a(n-5)+a(n-7)+a(n-9)` -/
def P8424002690590136284.Spec : Prop :=
  ∀ n, (P8424002690590136284.a n : ℤ) = A222330 (n + 1)

theorem P8424002690590136284.correct : P8424002690590136284.Spec := by
  intro n
  simp only [A222330, Nat.add_sub_cancel]

end A222330

/-! ## A222330.P17722083631765927228

`record[A222334(A027379(n))]`
-/

namespace A222330.P17722083631765927228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (A027379 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222330.P17722083631765927228

namespace A222330

/-- `record[A222334(A027379(n))]` -/
def P17722083631765927228.Spec : Prop :=
  ∀ n, P17722083631765927228.a n = A222330 (n + 1)

end A222330

/-! ## A222330.P3840490867707554337

`A222334(A027379(n+2))`
-/

namespace A222330.P3840490867707554337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (A027379 (n + 2)).toNat

end

end A222330.P3840490867707554337

namespace A222330

/-- `A222334(A027379(n+2))` -/
def P3840490867707554337.Spec : Prop :=
  ∀ n, P3840490867707554337.a n = A222330 (n + 1)

end A222330

/-! ## A222330.P5459755370077132679

`record[A222334(A060577(n)+1)]`
-/

namespace A222330.P5459755370077132679
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (A060577 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222330.P5459755370077132679

namespace A222330

/-- `record[A222334(A060577(n)+1)]` -/
def P5459755370077132679.Spec : Prop :=
  ∀ n, P5459755370077132679.a n = A222330 (n + 1)

end A222330

/-! ## A222330.P7291321437125089974

`record[A222334(record[A060577(n)-n])]`
-/

namespace A222330.P7291321437125089974
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060577 n - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222330.P7291321437125089974

namespace A222330

/-- `record[A222334(record[A060577(n)-n])]` -/
def P7291321437125089974.Spec : Prop :=
  ∀ n, P7291321437125089974.a n = A222330 (n + 1)

end A222330

/-!
# A222331: Number of binary arrays indicating the locations of trailing edge maxima of a random length-n 0..5 array extended with zeros and convolved with 1,1.

The programs for A222331, the canonical program `A222331.P11870779665623855327` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222331 has offset 1).

The definition of A222331 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 479 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A222331.P11870779665623855327

`ogf((2+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10)/(1-x-x^3-x^5-x^7-x^9-x^11))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222331

/-- `ogf((2+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10)/(1-x-x^3-x^5-x^7-x^9-x^11))` -/
def P11870779665623855327.Spec : Prop :=
  ∀ n, P11870779665623855327.a n = A222331 (n + 1)

theorem P11870779665623855327.correct : P11870779665623855327.Spec := by
  intro n
  simp only [A222331, Nat.add_sub_cancel]

end A222331

/-! ## A222331.P15400982723490283769

`A000044(n+2)+A000044(n)`
-/

namespace A222331.P15400982723490283769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000044 (n + 2) + A000044 n

end

end A222331.P15400982723490283769

namespace A222331

/-- `A000044(n+2)+A000044(n)` -/
def P15400982723490283769.Spec : Prop :=
  ∀ n, P15400982723490283769.a n = A222331 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15400982723490283769.correct : P15400982723490283769.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A222331, Nat.add_sub_cancel, A222331.P15400982723490283769.a, A222331.P11870779665623855327.a, A000044, A000044.P14914691507207466415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1] [1] [1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1] [1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1] [1] [1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1] [1] [1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A222331

/-! ## A222331.P15626557764700424467

`A222334(A046691(3+n))`
-/

namespace A222331.P15626557764700424467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (A046691 (3 + n)).toNat

end

end A222331.P15626557764700424467

namespace A222331

/-- `A222334(A046691(3+n))` -/
def P15626557764700424467.Spec : Prop :=
  ∀ n, P15626557764700424467.a n = A222331 (n + 1)

end A222331

/-!
# A222332: Number of binary arrays indicating the locations of trailing edge maxima of a random length-n 0..6 array extended with zeros and convolved with 1,1.

The programs for A222332, the canonical program `A222332.P4700771501140705287` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222332 has offset 1).

The definition of A222332 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 479 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A222332.P4700771501140705287

`ogf((2+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11+x^12)/(1-x-x^3-x^5-x^7-x^9-x^11-x^13))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222332

/-- `ogf((2+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11+x^12)/(1-x-x^3-x^5-x^7-x^9-x^11-x^13))` -/
def P4700771501140705287.Spec : Prop :=
  ∀ n, P4700771501140705287.a n = A222332 (n + 1)

theorem P4700771501140705287.correct : P4700771501140705287.Spec := by
  intro n
  simp only [A222332, Nat.add_sub_cancel]

end A222332

/-! ## A222332.P11635961217337389961

`A222334(A052905(n+3))`
-/

namespace A222332.P11635961217337389961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (A052905 (n + 3)).toNat

end

end A222332.P11635961217337389961

namespace A222332

/-- `A222334(A052905(n+3))` -/
def P11635961217337389961.Spec : Prop :=
  ∀ n, P11635961217337389961.a n = A222332 (n + 1)

end A222332

/-!
# A222333: Number of binary arrays indicating the locations of trailing edge maxima of a random length-n 0..7 array extended with zeros and convolved with 1,1.

The programs for A222333, there is no canonical definition to state claims against.
-/

/-! ## A222333.P4279777466426778618

`A222334(A055999(n+4))`
-/

namespace A222333.P4279777466426778618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222334 (A055999 (n + 4)).toNat

end

end A222333.P4279777466426778618

/-!
# A222334: T(n,k)=Number of binary arrays indicating the locations of trailing edge maxima of a random length-n 0..k array extended with zeros and convolved with 1,1.

The programs for A222334, there is no canonical definition to state claims against.
-/

/-! ## A222334.P5314392896996037370

`A330780(A187152(n+1)%A080021(n+2))`
-/

namespace A222334.P5314392896996037370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330780 (Int.tmod (A187152 (n + 1)) (A080021 (n + 2))).toNat

end

end A222334.P5314392896996037370

/-! ## A222334.P10925915651860364731

`or(A010060(A002414(n+5)), A222027(n+1))`
-/

namespace A222334.P10925915651860364731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010060 (A002414 (n + 5)).toNat) (A222027 (n + 1))

end

end A222334.P10925915651860364731

/-! ## A222334.P4298049617897638232

`A222027(n+1)+A010060(A022089(n))`
-/

namespace A222334.P4298049617897638232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222027 (n + 1) + A010060 (A022089 n).toNat

end

end A222334.P4298049617897638232

/-! ## A222334.P15965178070348278424

`A222027(n+1)+A055641(A000045(n+2))`
-/

namespace A222334.P15965178070348278424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222027 (n + 1) + A055641 (A000045 (n + 2)).toNat

end

end A222334.P15965178070348278424

/-!
# A222335: Number of nX2 0..6 arrays with no entry increasing mod 7 by 6 rightwards or downwards, starting with upper left zero.

The programs for A222335, there is no canonical definition to state claims against.
-/

/-! ## A222335.P10432921049354508311

`31*a(n-1)` with `a(0)=6`
-/

namespace A222335.P10432921049354508311
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6] fun n a =>
  31 * a (n - 1)

end

end A222335.P10432921049354508311

/-! ## A222335.P5465571321684131106

`6*31^n`
-/

namespace A222335.P5465571321684131106
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * 31 ^ n

end

end A222335.P5465571321684131106

/-!
# A222336: Number of n X 3 0..6 arrays with no entry increasing mod 7 by 6 rightwards or downwards, starting with upper left zero.

The programs for A222336, there is no canonical definition to state claims against.
-/

/-! ## A222336.P9672849332964149014

`ogf((36-174x)/(1-165x+774x^2))`
-/

namespace A222336.P9672849332964149014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [36, -174] [1, -165, 774] n

end

end A222336.P9672849332964149014

/-! ## A222336.P14659454518367899781

`A222340(∑[n+2]+4)`
-/

namespace A222336.P14659454518367899781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222340 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222336.P14659454518367899781

/-!
# A222337: Number of n X 4 0..6 arrays with no entry increasing mod 7 by 6 rightwards or downwards, starting with upper left zero.

The programs for A222337, there is no canonical definition to state claims against.
-/

/-! ## A222337.P5495546922453107201

`A222340(A052905(n)+9)`
-/

namespace A222337.P5495546922453107201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222340 (A052905 n + 9).toNat

end

end A222337.P5495546922453107201

/-!
# A222338: Number of nX5 0..6 arrays with no entry increasing mod 7 by 6 rightwards or downwards, starting with upper left zero.

The programs for A222338, there is no canonical definition to state claims against.
-/

/-! ## A222338.P7575408111141837706

`A222340(A052905(n+2)+1)`
-/

namespace A222338.P7575408111141837706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222340 (A052905 (n + 2) + 1).toNat

end

end A222338.P7575408111141837706

/-!
# A222340: T(n,k) = number of n X k 0..6 arrays with no entry increasing mod 7 by 6 rightwards or downwards, starting with upper left zero.

The programs for A222340, there is no canonical definition to state claims against.
-/

/-! ## A222340.P5923914684396612801

`A303788(A222462(n+1))`
-/

namespace A222340.P5923914684396612801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303788 (A222462 (n + 1)).toNat

end

end A222340.P5923914684396612801

/-! ## A222340.P6583868361124615349

`∑{d}[A118171(n), A165826(#)]`
-/

namespace A222340.P6583868361124615349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118171 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A165826 d

end

end A222340.P6583868361124615349

/-! ## A222340.P4475318522943943767

`∏{e}[A148406(2*n), A005891(#)]`
-/

namespace A222340.P4475318522943943767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148406 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A005891 (Nat.factorization (f1 n).natAbs p)

end

end A222340.P4475318522943943767

/-!
# A222341: Number of (n+4) X 1 arrays of occupancy after each element moves up to +-4 places including 0.

The programs for A222341, the canonical program `A222341.P17914692911394490643` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222341 has offset 1).

The definition of A222341 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 173 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A222341.P17914692911394490643

`A216710(4+n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A222341

/-- `A216710(4+n)` -/
def P17914692911394490643.Spec : Prop :=
  ∀ n, P17914692911394490643.a n = A222341 (n + 1)

theorem P17914692911394490643.correct : P17914692911394490643.Spec := by
  intro n
  simp only [A222341, Nat.add_sub_cancel]

end A222341

/-! ## A222341.P15873117089539354203

`A336675(2*n+9)`
-/

namespace A222341.P15873117089539354203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336675 (2 * n + 9)

end

end A222341.P15873117089539354203

namespace A222341

/-- `A336675(2*n+9)` -/
def P15873117089539354203.Spec : Prop :=
  ∀ n, P15873117089539354203.a n = A222341 (n + 1)

end A222341

/-! ## A222341.P9128109970793344823

`record[A216710(A178915(A008619(n)))]`
-/

namespace A222341.P9128109970793344823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216710 (A178915 (A008619 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222341.P9128109970793344823

namespace A222341

/-- `record[A216710(A178915(A008619(n)))]` -/
def P9128109970793344823.Spec : Prop :=
  ∀ n, P9128109970793344823.a n = A222341 (n + 1)

end A222341

/-! ## A222341.P1760042509290879788

`record[A216710(A178915(A028920(n)))]`
-/

namespace A222341.P1760042509290879788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216710 (A178915 (A028920 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222341.P1760042509290879788

namespace A222341

/-- `record[A216710(A178915(A028920(n)))]` -/
def P1760042509290879788.Spec : Prop :=
  ∀ n, P1760042509290879788.a n = A222341 (n + 1)

end A222341

/-! ## A222341.P15073544196825746930

`record[A216710(A324733(A020742(n)))]`
-/

namespace A222341.P15073544196825746930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216710 (A324733 (A020742 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222341.P15073544196825746930

namespace A222341

/-- `record[A216710(A324733(A020742(n)))]` -/
def P15073544196825746930.Spec : Prop :=
  ∀ n, P15073544196825746930.a n = A222341 (n + 1)

end A222341

/-!
# A222342: Number of (n+5) X 1 arrays of occupancy after each element moves up to +-5 places including 0.

The programs for A222342, there is no canonical definition to state claims against.
-/

/-! ## A222342.P16242626540484517649

`A222345(Δ[A264443(n)])`
-/

namespace A222342.P16242626540484517649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (f1 (n + 1) - f1 n).toNat

end

end A222342.P16242626540484517649

/-!
# A222343: Number of (n+6)X1 arrays of occupancy after each element moves up to +-6 places including 0.

The programs for A222343, there is no canonical definition to state claims against.
-/

/-! ## A222343.P8161671285381753063

`A222345(A052905(n+3))`
-/

namespace A222343.P8161671285381753063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (A052905 (n + 3)).toNat

end

end A222343.P8161671285381753063

/-!
# A222344: Number of (n+7)X1 arrays of occupancy after each element moves up to +-7 places including 0.

The programs for A222344, there is no canonical definition to state claims against.
-/

/-! ## A222344.P3165052595700076328

`A222345(A055999(n+4))`
-/

namespace A222344.P3165052595700076328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (A055999 (n + 4)).toNat

end

end A222344.P3165052595700076328

/-!
# A222346: Number of (n+2) X 1 arrays of occupancy after each element moves up to +-n places including 0.

The programs for A222346, there is no canonical definition to state claims against.
-/

/-! ## A222346.P17159112674172148676

`C(2*n+5, n+2)-2`
-/

namespace A222346.P17159112674172148676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 5) (n + 2) : ℤ) - 2

end

end A222346.P17159112674172148676

/-! ## A222346.P17809568561449221630

`abs(2-C(Δ[(n+2)²], n+2))`
-/

namespace A222346.P17809568561449221630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat (n + 2) : ℤ)|

end

end A222346.P17809568561449221630

/-! ## A222346.P8179716387967299200

`∑[abs(Δ[C(2*n+3, n+1)])]+1`
-/

namespace A222346.P8179716387967299200
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 3) (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A222346.P8179716387967299200

/-! ## A222346.P10537890742992917834

`record[(4-2/n)*a(n-1)]-2` with `a(0)=10, a(1)=1`
-/

namespace A222346.P10537890742992917834
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [10, 1] fun n f1 =>
  (4 - 2 / (n : ℚ)) * f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 2

end

end A222346.P10537890742992917834

/-! ## A222346.P17125687025654240183

`record[a(n-1)/(floor(n/2)/n-1)]-2` with `a(0)=10, a(1)=1`
-/

namespace A222346.P17125687025654240183
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [10, 1] fun n f1 =>
  f1 (n - 1) / ((⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ) - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 2

end

end A222346.P17125687025654240183

/-!
# A222347: Number of (n+3) X 1 arrays of occupancy after each element moves up to +-n places including 0.

The programs for A222347, there is no canonical definition to state claims against.
-/

/-! ## A222347.P4761000909592405760

`A222345(∑[n+2]+4)`
-/

namespace A222347.P4761000909592405760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222347.P4761000909592405760

/-! ## A222347.P5789723573483484769

`∑[A024482(n+4)-4]`
-/

namespace A222347.P5789723573483484769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024482 (n + 4) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222347.P5789723573483484769

/-! ## A222347.P8424309291698878270

`∑[A097613(n+4)-4]`
-/

namespace A222347.P8424309291698878270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097613 (n + 4) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222347.P8424309291698878270

/-! ## A222347.P13412173648699660476

`∑[Δ[A222346(n+1)]-4]`
-/

namespace A222347.P13412173648699660476
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222346 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222347.P13412173648699660476

/-! ## A222347.P9899021044726196496

`∑[Δ[A001700(n+2)]-4]`
-/

namespace A222347.P9899021044726196496
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222347.P9899021044726196496

/-!
# A222348: Number of (n+4)X1 arrays of occupancy after each element moves up to +-n places including 0.

The programs for A222348, there is no canonical definition to state claims against.
-/

/-! ## A222348.P7401764637064803522

`A222345(∑[n+3]+7)`
-/

namespace A222348.P7401764637064803522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A222348.P7401764637064803522

/-!
# A222349: Number of (n+5)X1 arrays of occupancy after each element moves up to +-n places including 0.

The programs for A222349, there is no canonical definition to state claims against.
-/

/-! ## A222349.P3079618906348304846

`A222345(A167499(n+3))`
-/

namespace A222349.P3079618906348304846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (A167499 (n + 3)).toNat

end

end A222349.P3079618906348304846

/-!
# A222350: Number of (n+6)X1 arrays of occupancy after each element moves up to +-n places including 0.

The programs for A222350, there is no canonical definition to state claims against.
-/

/-! ## A222350.P12651356856444823172

`A222345(A166136(n+4))`
-/

namespace A222350.P12651356856444823172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (A166136 (n + 4)).toNat

end

end A222350.P12651356856444823172

/-!
# A222351: Number of (n+7)X1 arrays of occupancy after each element moves up to +-n places including 0.

The programs for A222351, there is no canonical definition to state claims against.
-/

/-! ## A222351.P4053146319380789071

`A222345(A167487(n+5))`
-/

namespace A222351.P4053146319380789071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222345 (A167487 (n + 5)).toNat

end

end A222351.P4053146319380789071

/-!
# A222352: Number of n X n 0..1 arrays with no more than floor(n X n/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222352, there is no canonical definition to state claims against.
-/

/-! ## A222352.P4767556035736628319

`A222360(∑[4*n]+1)`
-/

namespace A222352.P4767556035736628319
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222352.P4767556035736628319

/-!
# A222353: Number of nX1 0..1 arrays with no more than floor(nX1/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222353, there is no canonical definition to state claims against.
-/

/-! ## A222353.P1115579711887739463

`A223012(∑[n]+1)`
-/

namespace A222353.P1115579711887739463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223012 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222353.P1115579711887739463

/-! ## A222353.P8448856672754591962

`A222360(∑[n]+1)`
-/

namespace A222353.P8448856672754591962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222353.P8448856672754591962

/-! ## A222353.P4807432958625279619

`A222635(∑[n]+1)`
-/

namespace A222353.P4807432958625279619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222635 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222353.P4807432958625279619

/-! ## A222353.P16660898638206904728

`A222703(∑[n]+1)`
-/

namespace A222353.P16660898638206904728
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222703 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222353.P16660898638206904728

/-! ## A222353.P9905842478886235798

`A222541(∑[n]+1)`
-/

namespace A222353.P9905842478886235798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222541 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222353.P9905842478886235798

/-!
# A222354: Number of nX2 0..1 arrays with no more than floor(nX2/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222354, there is no canonical definition to state claims against.
-/

/-! ## A222354.P18083366037038272008

`A222360(∑[n+1]+2)`
-/

namespace A222354.P18083366037038272008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A222354.P18083366037038272008

/-!
# A222355: Number of nX3 0..1 arrays with no more than floor(nX3/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222355, there is no canonical definition to state claims against.
-/

/-! ## A222355.P7874710233657360769

`A222360(∑[n+2]+4)`
-/

namespace A222355.P7874710233657360769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222355.P7874710233657360769

/-!
# A222356: Number of nX4 0..1 arrays with no more than floor(nX4/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222356, there is no canonical definition to state claims against.
-/

/-! ## A222356.P15622589346669132427

`A222360(∑[n+3]+7)`
-/

namespace A222356.P15622589346669132427
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A222356.P15622589346669132427

/-!
# A222357: Number of nX5 0..1 arrays with no more than floor(nX5/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222357, there is no canonical definition to state claims against.
-/

/-! ## A222357.P3804749316893223715

`A222360(A167499(n+3))`
-/

namespace A222357.P3804749316893223715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (A167499 (n + 3)).toNat

end

end A222357.P3804749316893223715

/-! ## A222357.P4123430536051648063

`A222360(A374005(n+1))`
-/

namespace A222357.P4123430536051648063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (A374005 (n + 1)).toNat

end

end A222357.P4123430536051648063

/-!
# A222358: Number of nX6 0..1 arrays with no more than floor(nX6/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222358, there is no canonical definition to state claims against.
-/

/-! ## A222358.P7962276640340384630

`A222360(A166136(n+4))`
-/

namespace A222358.P7962276640340384630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (A166136 (n + 4)).toNat

end

end A222358.P7962276640340384630

/-! ## A222358.P2588680689057392488

`A222360(A374007(n+1))`
-/

namespace A222358.P2588680689057392488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (A374007 (n + 1)).toNat

end

end A222358.P2588680689057392488

/-!
# A222359: Number of nX7 0..1 arrays with no more than floor(nX7/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222359, there is no canonical definition to state claims against.
-/

/-! ## A222359.P2740850227167215259

`A222360(A167487(n+5))`
-/

namespace A222359.P2740850227167215259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (A167487 (n + 5)).toNat

end

end A222359.P2740850227167215259

/-! ## A222359.P4420327139138890982

`A222360(A374008(n+1))`
-/

namespace A222359.P4420327139138890982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222360 (A374008 (n + 1)).toNat

end

end A222359.P4420327139138890982

/-!
# A222360: T(n,k)=Number of nXk 0..1 arrays with no more than floor(nXk/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..1 order.

The programs for A222360, there is no canonical definition to state claims against.
-/

/-! ## A222360.P13085834109164080114

`A070939(2*C(A222371(n+1), 3))`
-/

namespace A222360.P13085834109164080114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (2 * Nat.choose (A222371 (n + 1)).toNat 3)

end

end A222360.P13085834109164080114

/-! ## A222360.P4695799055348992265

`and(A050217(A201105(n+1)), A222371(n+1))`
-/

namespace A222360.P4695799055348992265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A050217 (A201105 (n + 1)).toNat) (A222371 (n + 1))

end

end A222360.P4695799055348992265

/-! ## A222360.P17112348771945405481

`and(A050217(A201105(n+1)), A222479(n+1))`
-/

namespace A222360.P17112348771945405481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A050217 (A201105 (n + 1)).toNat) (A222479 (n + 1))

end

end A222360.P17112348771945405481

/-! ## A222360.P4266046152019737114

`and(A222371(n+1), A262360(A222649(n+1)))`
-/

namespace A222360.P4266046152019737114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A222371 (n + 1)) (A262360 (A222649 (n + 1)).toNat)

end

end A222360.P4266046152019737114

/-! ## A222360.P11154629623302721726

`and(A222479(n+1), A262360(A222649(n+1)))`
-/

namespace A222360.P11154629623302721726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A222479 (n + 1)) (A262360 (A222649 (n + 1)).toNat)

end

end A222360.P11154629623302721726

/-!
# A222361: Fibonacci-Legendre quotients: (Fibonacci(p) - L(p/5)) / p, where p = prime(n) and L(p/5) is the Legendre symbol.

The programs for A222361, the canonical program `A222361.P14025879569621944276` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222361 has offset 1).

The definition of A222361 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A222361.P14025879569621944276

`round(A000045(A000040(n+1))/A000040(n+1))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A222361

/-- `round(A000045(A000040(n+1))/A000040(n+1))` -/
def P14025879569621944276.Spec : Prop :=
  ∀ n, P14025879569621944276.a n = A222361 (n + 1)

theorem P14025879569621944276.correct : P14025879569621944276.Spec := by
  intro n
  simp only [A222361, Nat.add_sub_cancel]

end A222361

/-! ## A222361.P9775358205497047521

`round(A000045(A161847(n+1))/A161847(n+1))`
-/

namespace A222361.P9775358205497047521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000045 (A161847 (n + 1)).toNat : ℚ) / (A161847 (n + 1) : ℚ))

end

end A222361.P9775358205497047521

namespace A222361

/-- `round(A000045(A161847(n+1))/A161847(n+1))` -/
def P9775358205497047521.Spec : Prop :=
  ∀ n, P9775358205497047521.a n = A222361 (n + 1)

end A222361

/-! ## A222361.P17672316952725188394

`round(A000045(A216886(n+1))/A216886(n+1))`
-/

namespace A222361.P17672316952725188394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000045 (A216886 (n + 1)).toNat : ℚ) / (A216886 (n + 1) : ℚ))

end

end A222361.P17672316952725188394

namespace A222361

/-- `round(A000045(A216886(n+1))/A216886(n+1))` -/
def P17672316952725188394.Spec : Prop :=
  ∀ n, P17672316952725188394.a n = A222361 (n + 1)

end A222361

/-! ## A222361.P16037450042203167063

`round(A000045(A008578(n+2))/A008578(n+2))`
-/

namespace A222361.P16037450042203167063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000045 (A008578 (n + 2)).toNat : ℚ) / (A008578 (n + 2) : ℚ))

end

end A222361.P16037450042203167063

namespace A222361

/-- `round(A000045(A008578(n+2))/A008578(n+2))` -/
def P16037450042203167063.Spec : Prop :=
  ∀ n, P16037450042203167063.a n = A222361 (n + 1)

end A222361

/-! ## A222361.P331998957504977234

`round(A000045(A238853(n+1))/A238853(n+1))`
-/

namespace A222361.P331998957504977234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000045 (A238853 (n + 1)).toNat : ℚ) / (A238853 (n + 1) : ℚ))

end

end A222361.P331998957504977234

namespace A222361

/-- `round(A000045(A238853(n+1))/A238853(n+1))` -/
def P331998957504977234.Spec : Prop :=
  ∀ n, P331998957504977234.a n = A222361 (n + 1)

end A222361

/-!
# A222363: Number of n X n 0..2 arrays with no more than floor(n X n/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222363, there is no canonical definition to state claims against.
-/

/-! ## A222363.P12140207393232595440

`A222371(∑[4*n]+1)`
-/

namespace A222363.P12140207393232595440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222363.P12140207393232595440

/-!
# A222364: Number of nX1 0..2 arrays with no more than floor(nX1/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222364, there is no canonical definition to state claims against.
-/

/-! ## A222364.P12067222898469050101

`A222986(∑[n]+1)`
-/

namespace A222364.P12067222898469050101
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222986 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222364.P12067222898469050101

/-! ## A222364.P13007794697633649740

`A222371(∑[n]+1)`
-/

namespace A222364.P13007794697633649740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222364.P13007794697633649740

/-! ## A222364.P7382806531920599328

`A222649(1+∑[n])`
-/

namespace A222364.P7382806531920599328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222649 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A222364.P7382806531920599328

/-! ## A222364.P5211836587707556116

`A222573(∑[n]+1)`
-/

namespace A222364.P5211836587707556116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222573 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222364.P5211836587707556116

/-! ## A222364.P1037886268767910912

`A222587(∑[n]+1)`
-/

namespace A222364.P1037886268767910912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222587 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222364.P1037886268767910912

/-!
# A222365: Number of nX2 0..2 arrays with no more than floor(nX2/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222365, there is no canonical definition to state claims against.
-/

/-! ## A222365.P10879470107753343326

`A222371(∑[1+n]+2)`
-/

namespace A222365.P10879470107753343326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A222365.P10879470107753343326

/-! ## A222365.P7543042062718386209

`A027431(A149029(n))`
-/

namespace A222365.P7543042062718386209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027431 (A149029 n).toNat

end

end A222365.P7543042062718386209

/-!
# A222366: Number of nX3 0..2 arrays with no more than floor(nX3/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222366, there is no canonical definition to state claims against.
-/

/-! ## A222366.P9968466621885215253

`A222371(∑[n+2]+4)`
-/

namespace A222366.P9968466621885215253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222366.P9968466621885215253

/-!
# A222367: Number of nX4 0..2 arrays with no more than floor(nX4/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222367, there is no canonical definition to state claims against.
-/

/-! ## A222367.P8732475148887521997

`A222371(A374004(n+1))`
-/

namespace A222367.P8732475148887521997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (A374004 (n + 1)).toNat

end

end A222367.P8732475148887521997

/-! ## A222367.P10106981856774798264

`A222371(A141214(n+1))`
-/

namespace A222367.P10106981856774798264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (A141214 (n + 1)).toNat

end

end A222367.P10106981856774798264

/-!
# A222368: Number of nX5 0..2 arrays with no more than floor(nX5/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222368, there is no canonical definition to state claims against.
-/

/-! ## A222368.P9887090385628480023

`A222371(∑[n+4]+11)`
-/

namespace A222368.P9887090385628480023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A222368.P9887090385628480023

/-!
# A222369: Number of nX6 0..2 arrays with no more than floor(nX6/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222369, there is no canonical definition to state claims against.
-/

/-! ## A222369.P17075795854311877291

`A222371(A374007(n+1))`
-/

namespace A222369.P17075795854311877291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (A374007 (n + 1)).toNat

end

end A222369.P17075795854311877291

/-!
# A222370: Number of nX7 0..2 arrays with no more than floor(nX7/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222370, there is no canonical definition to state claims against.
-/

/-! ## A222370.P14533326405835380401

`A222371(A374008(n+1))`
-/

namespace A222370.P14533326405835380401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222371 (A374008 (n + 1)).toNat

end

end A222370.P14533326405835380401

/-!
# A222371: T(n,k)=Number of nXk 0..2 arrays with no more than floor(nXk/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222371, there is no canonical definition to state claims against.
-/

/-! ## A222371.P17243770392971228327

`A158366(A222479(n+1))`
-/

namespace A222371.P17243770392971228327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158366 (A222479 (n + 1)).toNat

end

end A222371.P17243770392971228327

/-!
# A222372: Number of nX1 0..3 arrays with no more than floor(nX1/2) elements unequal to at least one horizontal or vertical neighbor, with new values introduced in row major 0..3 order.

The programs for A222372, there is no canonical definition to state claims against.
-/

/-! ## A222372.P17260245148932744397

`A222479(∑[n]+1)`
-/

namespace A222372.P17260245148932744397
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222479 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222372.P17260245148932744397

/-! ## A222372.P5291021098115669382

`A222616(∑[n]+1)`
-/

namespace A222372.P5291021098115669382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222616 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222372.P5291021098115669382

/-! ## A222372.P4083199919544335893

`A222906(∑[n]+1)`
-/

namespace A222372.P4083199919544335893
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222906 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222372.P4083199919544335893

/-! ## A222372.P9674149612592578187

`A222378(∑[n]+1)`
-/

namespace A222372.P9674149612592578187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222378 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222372.P9674149612592578187

/-! ## A222372.P690203400670069878

`A222679(∑[n]+1)`
-/

namespace A222372.P690203400670069878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222679 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222372.P690203400670069878

/-!
# A222373: Number of nX2 0..3 arrays with no more than floor(nX2/2) elements unequal to at least one horizontal or vertical neighbor, with new values introduced in row major 0..3 order.

The programs for A222373, there is no canonical definition to state claims against.
-/

/-! ## A222373.P16868642945460008710

`A222378(∑[n+1]+2)`
-/

namespace A222373.P16868642945460008710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222378 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A222373.P16868642945460008710

/-! ## A222373.P7900097193422594050

`A222679(∑[n+2])`
-/

namespace A222373.P7900097193422594050
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222679 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A222373.P7900097193422594050

/-!
# A222374: Number of nX3 0..3 arrays with no more than floor(nX3/2) elements unequal to at least one horizontal or vertical neighbor, with new values introduced in row major 0..3 order.

The programs for A222374, there is no canonical definition to state claims against.
-/

/-! ## A222374.P8577119216274116448

`A222378(∑[n+2]+4)`
-/

namespace A222374.P8577119216274116448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222378 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222374.P8577119216274116448

/-! ## A222374.P1954073320324335397

`record[A222378(n+4)/A035324(n+1)]`
-/

namespace A222374.P1954073320324335397
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222378 (n + 4) : ℚ) / (A035324 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222374.P1954073320324335397

/-!
# A222375: Number of nX4 0..3 arrays with no more than floor(nX4/2) elements unequal to at least one horizontal or vertical neighbor, with new values introduced in row major 0..3 order.

The programs for A222375, there is no canonical definition to state claims against.
-/

/-! ## A222375.P1401009059308739298

`A222378(∑[n+3]+7)`
-/

namespace A222375.P1401009059308739298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222378 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A222375.P1401009059308739298

/-!
# A222376: Number of nX5 0..3 arrays with no more than floor(nX5/2) elements unequal to at least one horizontal or vertical neighbor, with new values introduced in row major 0..3 order.

The programs for A222376, there is no canonical definition to state claims against.
-/

/-! ## A222376.P14909691778756402262

`A222378(∑[n+4]+11)`
-/

namespace A222376.P14909691778756402262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222378 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A222376.P14909691778756402262

/-!
# A222377: Number of nX6 0..3 arrays with no more than floor(nX6/2) elements unequal to at least one horizontal or vertical neighbor, with new values introduced in row major 0..3 order.

The programs for A222377, there is no canonical definition to state claims against.
-/

/-! ## A222377.P10235743540358362974

`A222378(A374007(n+1))`
-/

namespace A222377.P10235743540358362974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222378 (A374007 (n + 1)).toNat

end

end A222377.P10235743540358362974

/-!
# A222378: T(n,k)=Number of nXk 0..3 arrays with no more than floor(nXk/2) elements unequal to at least one horizontal or vertical neighbor, with new values introduced in row major 0..3 order.

The programs for A222378, there is no canonical definition to state claims against.
-/

/-! ## A222378.P13024871684746923492

`A089867(A222587(n+1))`
-/

namespace A222378.P13024871684746923492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089867 (A222587 (n + 1)).toNat

end

end A222378.P13024871684746923492

/-! ## A222378.P2783022574327314018

`A089869(root(A222587(n+1), 2)²)`
-/

namespace A222378.P2783022574327314018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089869 (SequenceMachineLib.roundAway (((A222587 (n + 1) : ℝ) ^ (1 / (2 : ℝ))) ^ 2)).toNat

end

end A222378.P2783022574327314018

/-! ## A222378.P3297148778208277448

`A089868(A222587(n+1)-char[16])`
-/

namespace A222378.P3297148778208277448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089868 (A222587 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A222378.P3297148778208277448

/-!
# A222379: Number of distinct functions f representable as x -> x^x^...^x with n x's and parentheses inserted in all possible ways giving result f(0)=0, with conventions that 0^0=1^0=1^1=1, 0^1=0.

The programs for A222379, there is no canonical definition to state claims against.
-/

/-! ## A222379.P14710127899081355950

`A222380(n)-A211192(n)`
-/

namespace A222379.P14710127899081355950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222380 n - A211192 n

end

end A222379.P14710127899081355950

/-! ## A222379.P2518238610572795945

`A222380(n)+A057428(n)*A211192(n)`
-/

namespace A222379.P2518238610572795945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222380 n + A057428 n * A211192 n

end

end A222379.P2518238610572795945

/-! ## A222379.P2792888426461196737

`A000081(n)-A222380(n)`
-/

namespace A222379.P2792888426461196737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 n - A222380 n

end

end A222379.P2792888426461196737

/-! ## A222379.P432721524645172726

`(A000081(n)-A211192(n))/2`
-/

namespace A222379.P432721524645172726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000081 n - A211192 n : ℚ) / 2

end

end A222379.P432721524645172726

/-! ## A222379.P6103276647006340088

`∑[A174145(abs(1-n))]-A222380(n)`
-/

namespace A222379.P6103276647006340088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174145 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A222380 n

end

end A222379.P6103276647006340088

/-! ## A222379.P4868401830481172737

`A000081(n)+A057428(n)*A222380(n)`
-/

namespace A222379.P4868401830481172737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 n + A057428 n * A222380 n

end

end A222379.P4868401830481172737

/-! ## A222379.P4858658937745336141

`∑[A174145(n)]-(A222380(n)+A174145(n))`
-/

namespace A222379.P4858658937745336141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174145 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A222380 n + A174145 n)

end

end A222379.P4858658937745336141

/-! ## A222379.P13036371472997768490

`A213674(n)-(A222380(n)+A213683(n))`
-/

namespace A222379.P13036371472997768490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213674 n - (A222380 n + A213683 n)

end

end A222379.P13036371472997768490

/-! ## A222379.P8208596839187799959

`A318753(A001105(n))-A222380(n)`
-/

namespace A222379.P8208596839187799959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318753 (A001105 n).toNat - A222380 n

end

end A222379.P8208596839187799959

/-! ## A222379.P6624920628584585279

`A318753(A046092(n))-A222380(n)`
-/

namespace A222379.P6624920628584585279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318753 (A046092 n).toNat - A222380 n

end

end A222379.P6624920628584585279

/-!
# A222380: Number of distinct functions f representable as x -> x^x^...^x with n x's and parentheses inserted in all possible ways giving result f(0)=1, with conventions that 0^0=1^0=1^1=1, 0^1=0.

The programs for A222380, there is no canonical definition to state claims against.
-/

/-! ## A222380.P6854725131029120067

`A222379(n)+A211192(n)`
-/

namespace A222380.P6854725131029120067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222379 n + A211192 n

end

end A222380.P6854725131029120067

/-! ## A222380.P17464517646568740399

`A211192(n)-A057428(n)*A222379(n)`
-/

namespace A222380.P17464517646568740399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211192 n - A057428 n * A222379 n

end

end A222380.P17464517646568740399

/-! ## A222380.P4232261941103725141

`A000081(n)-A222379(n)`
-/

namespace A222380.P4232261941103725141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 n - A222379 n

end

end A222380.P4232261941103725141

/-! ## A222380.P12743000738503063245

`(A211192(n)+A000081(n))/2`
-/

namespace A222380.P12743000738503063245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A211192 n + A000081 n : ℚ) / 2

end

end A222380.P12743000738503063245

/-! ## A222380.P3467410359747816143

`∑[A174145(abs(1-n))]-A222379(n)`
-/

namespace A222380.P3467410359747816143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174145 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A222379 n

end

end A222380.P3467410359747816143

/-! ## A222380.P17209075530071688785

`A000081(n)+A057428(n)*A222379(n)`
-/

namespace A222380.P17209075530071688785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000081 n + A057428 n * A222379 n

end

end A222380.P17209075530071688785

/-! ## A222380.P2987623589609448833

`∑[A174145(n)]-(A222379(n)+A174145(n))`
-/

namespace A222380.P2987623589609448833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174145 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A222379 n + A174145 n)

end

end A222380.P2987623589609448833

/-! ## A222380.P12659678847677311254

`A213674(n)-(A222379(n)+A213683(n))`
-/

namespace A222380.P12659678847677311254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213674 n - (A222379 n + A213683 n)

end

end A222380.P12659678847677311254

/-! ## A222380.P15241465064991485648

`A106234(A133263(n))-A222379(A028310(n))`
-/

namespace A222380.P15241465064991485648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106234 (A133263 n).toNat - A222379 (A028310 n).toNat

end

end A222380.P15241465064991485648

/-! ## A222380.P1522511274717115854

`A318753(A001105(n))-A222379(n)`
-/

namespace A222380.P1522511274717115854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318753 (A001105 n).toNat - A222379 n

end

end A222380.P1522511274717115854

/-! ## A222380.P3456628332446960753

`A318753(A046092(n))-A222379(n)`
-/

namespace A222380.P3456628332446960753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318753 (A046092 n).toNat - A222379 n

end

end A222380.P3456628332446960753

/-!
# A222381: Sum of neighbor maps: number of n X 2 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 n X 2 array.

The programs for A222381, the canonical program `A222381.P2727369468188215602` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222381 has offset 1).

The definition of A222381 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A222381.P2568065579701266196

`ogf((2+8x-40x^3+32x^4+64x^6)/(1-4x-8x^3+32x^4+16x^6-64x^7))`
-/

namespace A222381.P2568065579701266196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 8, 0, -40, 32, 0, 64] [1, -4, 0, -8, 32, 0, 16, -64] n

end

end A222381.P2568065579701266196

namespace A222381

/-- `ogf((2+8x-40x^3+32x^4+64x^6)/(1-4x-8x^3+32x^4+16x^6-64x^7))` -/
def P2568065579701266196.Spec : Prop :=
  ∀ n, P2568065579701266196.a n = A222381 (n + 1)

end A222381

/-! ## A222381.P2727369468188215602

`A220172(2*(1+n))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A222381

/-- `A220172(2*(1+n))` -/
def P2727369468188215602.Spec : Prop :=
  ∀ n, P2727369468188215602.a n = A222381 (n + 1)

theorem P2727369468188215602.correct : P2727369468188215602.Spec := by
  intro n
  simp only [A222381, Nat.add_sub_cancel]

end A222381

/-! ## A222381.P2087927632304948853

`record[A220172(n+1)/gcd(2, n)^n]`
-/

namespace A222381.P2087927632304948853
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220172 (n + 1) : ℚ) / (Nat.gcd 2 n ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222381.P2087927632304948853

namespace A222381

/-- `record[A220172(n+1)/gcd(2, n)^n]` -/
def P2087927632304948853.Spec : Prop :=
  ∀ n, P2087927632304948853.a n = (A222381 (n + 1) : ℚ)

end A222381

/-! ## A222381.P2530273075090305464

`record[A220172(1+n-(-1)^(n+1))]`
-/

namespace A222381.P2530273075090305464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220172 (1 + ((n : ℤ) - (-1) ^ (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222381.P2530273075090305464

namespace A222381

/-- `record[A220172(1+n-(-1)^(n+1))]` -/
def P2530273075090305464.Spec : Prop :=
  ∀ n, P2530273075090305464.a n = A222381 (n + 1)

end A222381

/-! ## A222381.P14769548987393717543

`record[A220172(n+1)/A176289(n)]`
-/

namespace A222381.P14769548987393717543
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220172 (n + 1) : ℚ) / (A176289 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222381.P14769548987393717543

namespace A222381

/-- `record[A220172(n+1)/A176289(n)]` -/
def P14769548987393717543.Spec : Prop :=
  ∀ n, P14769548987393717543.a n = (A222381 (n + 1) : ℚ)

end A222381

/-! ## A222381.P15772457345078006269

`record[A220172(n+2)/A033999(n)]`
-/

namespace A222381.P15772457345078006269
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A220172 (n + 2) : ℚ) / (A033999 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222381.P15772457345078006269

namespace A222381

/-- `record[A220172(n+2)/A033999(n)]` -/
def P15772457345078006269.Spec : Prop :=
  ∀ n, P15772457345078006269.a n = (A222381 (n + 1) : ℚ)

end A222381

/-!
# A222382: Sum of neighbor maps: number of n X 3 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 n X 3 array.

The programs for A222382, the canonical program `A222382.P18149104342996100947` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222382 has offset 1).

The definition of A222382 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 110 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A222382.P12405658933402719466

`ogf((8-16x+64x^2+128x^4)/(1-8x-8x^2+64x^3+16x^4-128x^5))`
-/

namespace A222382.P12405658933402719466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -16, 64, 0, 128] [1, -8, -8, 64, 16, -128] n

end

end A222382.P12405658933402719466

namespace A222382

/-- `ogf((8-16x+64x^2+128x^4)/(1-8x-8x^2+64x^3+16x^4-128x^5))` -/
def P12405658933402719466.Spec : Prop :=
  ∀ n, P12405658933402719466.a n = A222382 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12405658933402719466.correct : P12405658933402719466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A222382] [A222382.P12405658933402719466.a, A222382.P18149104342996100947.a] [A000079, A000079.P10855139691139572931.a, A142150, A142150.P17187063318547882225.a]

end A222382

/-! ## A222382.P18149104342996100947

`(A000079(n)²-A142150(n+1))*A000079(n+3)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A222382

/-- `(A000079(n)²-A142150(n+1))*A000079(n+3)` -/
def P18149104342996100947.Spec : Prop :=
  ∀ n, P18149104342996100947.a n = A222382 (n + 1)

theorem P18149104342996100947.correct : P18149104342996100947.Spec := by
  intro n
  simp only [A222382, Nat.add_sub_cancel]

end A222382

/-! ## A222382.P5086781370255575983

`(A000079(2*n)-A142150(n+1))*A000079(n+3)`
-/

namespace A222382.P5086781370255575983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n) - A142150 (n + 1)) * A000079 (n + 3)

end

end A222382.P5086781370255575983

namespace A222382

/-- `(A000079(2*n)-A142150(n+1))*A000079(n+3)` -/
def P5086781370255575983.Spec : Prop :=
  ∀ n, P5086781370255575983.a n = A222382 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5086781370255575983.correct : P5086781370255575983.Spec := by
  intro n
  simp only [A222382, Nat.add_sub_cancel, A222382.P5086781370255575983.a, A222382.P18149104342996100947.a, A000079, A000079.P10855139691139572931.a, A142150, A142150.P17187063318547882225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A222382

/-! ## A222382.P2706801962395239366

`A222386(∑[n+3]+1)`
-/

namespace A222382.P2706801962395239366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222382.P2706801962395239366

namespace A222382

/-- `A222386(∑[n+3]+1)` -/
def P2706801962395239366.Spec : Prop :=
  ∀ n, P2706801962395239366.a n = A222382 (n + 1)

end A222382

/-! ## A222382.P10629182632631910605

`record[A222386(A198464(n+1))]`
-/

namespace A222382.P10629182632631910605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (A198464 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222382.P10629182632631910605

namespace A222382

/-- `record[A222386(A198464(n+1))]` -/
def P10629182632631910605.Spec : Prop :=
  ∀ n, P10629182632631910605.a n = A222382 (n + 1)

end A222382

/-!
# A222383: Sum of neighbor maps: number of nX4 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 nX4 array.

The programs for A222383, there is no canonical definition to state claims against.
-/

/-! ## A222383.P7305279282071552577

`A222386(A141214(n+1))`
-/

namespace A222383.P7305279282071552577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (A141214 (n + 1)).toNat

end

end A222383.P7305279282071552577

/-!
# A222384: Sum of neighbor maps: number of nX5 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 nX5 array.

The programs for A222384, there is no canonical definition to state claims against.
-/

/-! ## A222384.P2288781365000071790

`A222386(∑[n+5]+6)`
-/

namespace A222384.P2288781365000071790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A222384.P2288781365000071790

/-!
# A222385: Sum of neighbor maps: number of nX6 binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 nX6 array.

The programs for A222385, there is no canonical definition to state claims against.
-/

/-! ## A222385.P11222738286513845512

`A222386(A052905(n+3))`
-/

namespace A222385.P11222738286513845512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (A052905 (n + 3)).toNat

end

end A222385.P11222738286513845512

/-!
# A222386: T(n,k)=Sum of neighbor maps: number of nXk binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 nXk array.

The programs for A222386, there is no canonical definition to state claims against.
-/

/-! ## A222386.P16788523779532694913

`A222935(n+1)-A256974(A221072(n+1))`
-/

namespace A222386.P16788523779532694913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222935 (n + 1) - A256974 (A221072 (n + 1)).toNat

end

end A222386.P16788523779532694913

/-! ## A222386.P13902074467339794374

`A222935(n+1)-A304589(A034523(3*n+4))`
-/

namespace A222386.P13902074467339794374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222935 (n + 1) - A304589 (A034523 (3 * n + 4)).toNat

end

end A222386.P13902074467339794374

/-! ## A222386.P4519294108207467

`A222935(A381225(n))`
-/

namespace A222386.P4519294108207467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222935 (A381225 n).toNat

end

end A222386.P4519294108207467

/-!
# A222387: Sum of neighbor maps: number of 2Xn binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 2Xn array.

The programs for A222387, there is no canonical definition to state claims against.
-/

/-! ## A222387.P6133639013290457046

`A222386(∑[n+1]+2)`
-/

namespace A222387.P6133639013290457046
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A222387.P6133639013290457046

/-! ## A222387.P13684872391638696289

`record[root(A222386(n+3), A214676(n+2))]`
-/

namespace A222387.P13684872391638696289
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A222386 (n + 3) : ℝ) ^ (1 / (A214676 (n + 2) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222387.P13684872391638696289

/-!
# A222388: Sum of neighbor maps: number of 3Xn binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 3Xn array.

The programs for A222388, there is no canonical definition to state claims against.
-/

/-! ## A222388.P11854521733079392552

`A222386(∑[n+2]+4)`
-/

namespace A222388.P11854521733079392552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222388.P11854521733079392552

/-! ## A222388.P15852922793411659274

`record[A222386(n+4)/A286781(n)]`
-/

namespace A222388.P15852922793411659274
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222386 (n + 4) : ℚ) / (A286781 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222388.P15852922793411659274

/-! ## A222388.P720059015123030099

`record[A010054(n+1)*A222386(n+4)]`
-/

namespace A222388.P720059015123030099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (n + 1) * A222386 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222388.P720059015123030099

/-! ## A222388.P3041539063072293158

`record[A222386(n+4)/A039816(n+1)]`
-/

namespace A222388.P3041539063072293158
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A222386 (n + 4) : ℚ) / (A039816 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A222388.P3041539063072293158

/-!
# A222389: Sum of neighbor maps: number of 4Xn binary arrays indicating the locations of corresponding elements equal to the sum mod 3 of their horizontal and antidiagonal neighbors in a random 0..2 4Xn array.

The programs for A222389, there is no canonical definition to state claims against.
-/

/-! ## A222389.P8184815030112901961

`A222386(A141214(n)+7)`
-/

namespace A222389.P8184815030112901961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222386 (A141214 n + 7).toNat

end

end A222389.P8184815030112901961

/-!
# A222390: Nonnegative integers m such that 10*m*(m+1)+1 is a square.

The programs for A222390, the canonical program `A222390.P8927852132431872865` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222390 has offset 1).

The definition of A222390 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A222390.P15541639848643707458

`ogf((3x+12x^2+3x^3)/(1-x-38x^2+38x^3+x^4-x^5))`
-/

namespace A222390.P15541639848643707458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 12, 3] [1, -1, -38, 38, 1, -1] n

end

end A222390.P15541639848643707458

namespace A222390

/-- `ogf((3x+12x^2+3x^3)/(1-x-38x^2+38x^3+x^4-x^5))` -/
def P15541639848643707458.Spec : Prop :=
  ∀ n, P15541639848643707458.a n = A222390 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15541639848643707458.correct : P15541639848643707458.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A222390, Nat.add_sub_cancel, A222390.P15541639848643707458.a, A222390.P8927852132431872865.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A222390

/-! ## A222390.P8927852132431872865

`a(n-1)+38*a(n-2)-38*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=15, a(3)=132, a(4)=588`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222390

/-- `a(n-1)+38*a(n-2)-38*a(n-3)-a(n-4)+a(n-5)` -/
def P8927852132431872865.Spec : Prop :=
  ∀ n, P8927852132431872865.a n = A222390 (n + 1)

theorem P8927852132431872865.correct : P8927852132431872865.Spec := by
  intro n
  simp only [A222390, Nat.add_sub_cancel]

end A222390

/-! ## A222390.P12011596734978641169

`floor(A221875(1+n)/2)`
-/

namespace A222390.P12011596734978641169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A221875 (1 + n) : ℚ) / 2⌋

end

end A222390.P12011596734978641169

namespace A222390

/-- `floor(A221875(1+n)/2)` -/
def P12011596734978641169.Spec : Prop :=
  ∀ n, P12011596734978641169.a n = A222390 (n + 1)

end A222390

/-! ## A222390.P10252566547156200760

`(A221875(n+1)-1)/2`
-/

namespace A222390.P10252566547156200760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A221875 (n + 1) - 1 : ℚ) / 2

end

end A222390.P10252566547156200760

namespace A222390

/-- `(A221875(n+1)-1)/2` -/
def P10252566547156200760.Spec : Prop :=
  ∀ n, P10252566547156200760.a n = (A222390 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10252566547156200760.correct : P10252566547156200760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A222390] [A222390.P10252566547156200760.a, A222390.P8927852132431872865.a] [A221875, A221875.P11270363694108899096.a]

end A222390

/-! ## A222390.P3347631884949281827

`(A295334(A047233(n+1))-1)/2`
-/

namespace A222390.P3347631884949281827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295334 (A047233 (n + 1)).toNat - 1 : ℚ) / 2

end

end A222390.P3347631884949281827

namespace A222390

/-- `(A295334(A047233(n+1))-1)/2` -/
def P3347631884949281827.Spec : Prop :=
  ∀ n, P3347631884949281827.a n = (A222390 (n + 1) : ℚ)

end A222390

/-! ## A222390.P8952186888787600385

`A005668(n+1)-A254332(n+1)`
-/

namespace A222390.P8952186888787600385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005668 (n + 1) - A254332 (n + 1)

end

end A222390.P8952186888787600385

namespace A222390

/-- `A005668(n+1)-A254332(n+1)` -/
def P8952186888787600385.Spec : Prop :=
  ∀ n, P8952186888787600385.a n = A222390 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8952186888787600385.correct : P8952186888787600385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A222390] [A222390.P8952186888787600385.a, A222390.P8927852132431872865.a] [A005668, A005668.P16454621697673047627.a, A254332, A254332.P8855001665865996786.a]

end A222390

/-! ## A222390.P16344799978545757525

`∑[A295334(A008486(n))]-A254332(n+1)`
-/

namespace A222390.P16344799978545757525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295334 (A008486 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A254332 (n + 1)

end

end A222390.P16344799978545757525

namespace A222390

/-- `∑[A295334(A008486(n))]-A254332(n+1)` -/
def P16344799978545757525.Spec : Prop :=
  ∀ n, P16344799978545757525.a n = A222390 (n + 1)

end A222390

/-! ## A222390.P13850417521182239756

`∑[A295334(A008585(n))]-A254332(n+1)`
-/

namespace A222390.P13850417521182239756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295334 (A008585 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A254332 (n + 1)

end

end A222390.P13850417521182239756

namespace A222390

/-- `∑[A295334(A008585(n))]-A254332(n+1)` -/
def P13850417521182239756.Spec : Prop :=
  ∀ n, P13850417521182239756.a n = A222390 (n + 1)

end A222390

/-! ## A222390.P245772043563593268

`∑[gcd(A084070(n), A132593(n))]`
-/

namespace A222390.P245772043563593268
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A084070 n) (A132593 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222390.P245772043563593268

namespace A222390

/-- `∑[gcd(A084070(n), A132593(n))]` -/
def P245772043563593268.Spec : Prop :=
  ∀ n, (P245772043563593268.a n : ℤ) = A222390 (n + 1)

end A222390

/-!
# A222393: Nonnegative integers m such that 18*m*(m+1)+1 is a square.

The programs for A222393, the canonical program `A222393.P9334340232448556840` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A222393 has offset 1).

The definition of A222393 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A222393.P17222726958988031059

`ogf((4x+8x^2+4x^3)/(1-x-34x^2+34x^3+x^4-x^5))`
-/

namespace A222393.P17222726958988031059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 8, 4] [1, -1, -34, 34, 1, -1] n

end

end A222393.P17222726958988031059

namespace A222393

/-- `ogf((4x+8x^2+4x^3)/(1-x-34x^2+34x^3+x^4-x^5))` -/
def P17222726958988031059.Spec : Prop :=
  ∀ n, P17222726958988031059.a n = A222393 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17222726958988031059.correct : P17222726958988031059.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A222393, Nat.add_sub_cancel, A222393.P17222726958988031059.a, A222393.P9334340232448556840.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A222393

/-! ## A222393.P9334340232448556840

`a(n-1)+34*a(n-2)-34*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=4, a(2)=12, a(3)=152, a(4)=424`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A222393

/-- `a(n-1)+34*a(n-2)-34*a(n-3)-a(n-4)+a(n-5)` -/
def P9334340232448556840.Spec : Prop :=
  ∀ n, P9334340232448556840.a n = A222393 (n + 1)

theorem P9334340232448556840.correct : P9334340232448556840.Spec := by
  intro n
  simp only [A222393, Nat.add_sub_cancel]

end A222393

/-! ## A222393.P13103601823499094942

`floor(A124124(A338062(1+n))/3)`
-/

namespace A222393.P13103601823499094942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A124124 (A338062 (1 + n)).toNat : ℚ) / 3⌋

end

end A222393.P13103601823499094942

namespace A222393

/-- `floor(A124124(A338062(1+n))/3)` -/
def P13103601823499094942.Spec : Prop :=
  ∀ n, P13103601823499094942.a n = A222393 (n + 1)

end A222393

/-! ## A222393.P9359924090446030639

`round(A124124(A338062(n+1))/3)`
-/

namespace A222393.P9359924090446030639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A124124 (A338062 (n + 1)).toNat : ℚ) / 3)

end

end A222393.P9359924090446030639

namespace A222393

/-- `round(A124124(A338062(n+1))/3)` -/
def P9359924090446030639.Spec : Prop :=
  ∀ n, P9359924090446030639.a n = A222393 (n + 1)

end A222393

/-! ## A222393.P5681097563787385534

`∑[A005319(n)/A153284(n+1)]`
-/

namespace A222393.P5681097563787385534
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005319 n : ℚ) / (A153284 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222393.P5681097563787385534

namespace A222393

/-- `∑[A005319(n)/A153284(n+1)]` -/
def P5681097563787385534.Spec : Prop :=
  ∀ n, P5681097563787385534.a n = (A222393 (n + 1) : ℚ)

end A222393

/-! ## A222393.P2105014504473755842

`∑[(A054490(n)-A002315(n))/gcd(3, n%2)]`
-/

namespace A222393.P2105014504473755842
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054490 n - A002315 n : ℚ) / (Nat.gcd 3 (n % 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222393.P2105014504473755842

namespace A222393

/-- `∑[(A054490(n)-A002315(n))/gcd(3, n%2)]` -/
def P2105014504473755842.Spec : Prop :=
  ∀ n, P2105014504473755842.a n = (A222393 (n + 1) : ℚ)

end A222393

/-! ## A222393.P5777721621944380190

`∑[A163271(2*n+1)/A073575(3*n+2)]`
-/

namespace A222393.P5777721621944380190
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163271 (2 * n + 1) : ℚ) / (A073575 (3 * n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A222393.P5777721621944380190

namespace A222393

/-- `∑[A163271(2*n+1)/A073575(3*n+2)]` -/
def P5777721621944380190.Spec : Prop :=
  ∀ n, P5777721621944380190.a n = (A222393 (n + 1) : ℚ)

end A222393

/-!
# A222394: Number of n X n 0..2 arrays with exactly floor(n X n/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222394, there is no canonical definition to state claims against.
-/

/-! ## A222394.P12448694636457349576

`A222402(∑[4*n]+1)`
-/

namespace A222394.P12448694636457349576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222402 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222394.P12448694636457349576

/-!
# A222395: Number of nX1 0..2 arrays with exactly floor(nX1/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222395, there is no canonical definition to state claims against.
-/

/-! ## A222395.P6959771938615750616

`A222690(∑[n]+1)`
-/

namespace A222395.P6959771938615750616
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222690 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222395.P6959771938615750616

/-! ## A222395.P17141105994137378102

`A222402(∑[n]+1)`
-/

namespace A222395.P17141105994137378102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222402 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222395.P17141105994137378102

/-! ## A222395.P1168060372496986265

`A222673(∑[n]+1)`
-/

namespace A222395.P1168060372496986265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222673 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222395.P1168060372496986265

/-! ## A222395.P7029389611088231481

`A222430(∑[n]+1)`
-/

namespace A222395.P7029389611088231481
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222430 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222395.P7029389611088231481

/-! ## A222395.P12947895896634111610

`A222488(∑[n]+1)`
-/

namespace A222395.P12947895896634111610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222488 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A222395.P12947895896634111610

/-!
# A222396: Number of nX2 0..2 arrays with exactly floor(nX2/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222396, there is no canonical definition to state claims against.
-/

/-! ## A222396.P10843550877617300675

`A222402(A133263(n*∏{p}[n+1, C(#%n, #)]+1))`
-/

namespace A222396.P10843550877617300675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222402 (A133263 (n * (∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (p % n) p) + 1)).toNat

end

end A222396.P10843550877617300675

/-! ## A222396.P7826062470823756814

`A222402(2+∑[1+n])`
-/

namespace A222396.P7826062470823756814
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222402 (2 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A222396.P7826062470823756814

/-!
# A222397: Number of nX3 0..2 arrays with exactly floor(nX3/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222397, there is no canonical definition to state claims against.
-/

/-! ## A222397.P3176997816639026275

`A222402(∑[n+2]+4)`
-/

namespace A222397.P3176997816639026275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222402 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A222397.P3176997816639026275

/-!
# A222398: Number of nX4 0..2 arrays with exactly floor(nX4/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222398, there is no canonical definition to state claims against.
-/

/-! ## A222398.P17003589004835930802

`A222402(eq[3, col(n)]+1)`
-/

namespace A222398.P17003589004835930802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222402 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A222398.P17003589004835930802

/-!
# A222399: Number of nX5 0..2 arrays with exactly floor(nX5/2) elements unequal to at least one king-move neighbor, with new values introduced in row major 0..2 order.

The programs for A222399, there is no canonical definition to state claims against.
-/

/-! ## A222399.P2067770758016228550

`A222402(eq[4, col(n)]+1)`
-/

namespace A222399.P2067770758016228550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222402 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A222399.P2067770758016228550

