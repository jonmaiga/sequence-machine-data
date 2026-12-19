import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C007
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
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
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C002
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
import Seq.Opaque.C023
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A125900: Triangle of the numerators of the almost-harmonic numbers: n-th term in m-th row is numerator of (sum{k=1 to m} 1/k) - 1/n, 1<=n<=m.

The programs for A125900, there is no canonical definition to state claims against.
-/

/-! ## A125900.P13849409616773080419

`A116416(A130328(n)-1)`
-/

namespace A125900.P13849409616773080419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116416 (A130328 n - 1).toNat

end

end A125900.P13849409616773080419

/-! ## A125900.P561475021947608511

`A214949(A081541(n+1))`
-/

namespace A125900.P561475021947608511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214949 (A081541 (n + 1)).toNat

end

end A125900.P561475021947608511

/-! ## A125900.P3003789236954969915

`A318573(A258566(n+1))`
-/

namespace A125900.P3003789236954969915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318573 (A258566 (n + 1)).toNat

end

end A125900.P3003789236954969915

/-! ## A125900.P10625525574661454055

`A381958(A240673(n+1))`
-/

namespace A125900.P10625525574661454055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381958 (A240673 (n + 1)).toNat

end

end A125900.P10625525574661454055

/-!
# A125901: Triangle of the denominators of the almost-harmonic numbers: n-th term in m-th row is denominator of (sum{k=1 to m} 1/k) - 1/n, 1<=n<=m.

The programs for A125901, there is no canonical definition to state claims against.
-/

/-! ## A125901.P10748940209602144256

`A116417(A130328(n)-1)`
-/

namespace A125901.P10748940209602144256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116417 (A130328 n - 1).toNat

end

end A125901.P10748940209602144256

/-! ## A125901.P14519268802891955950

`A094307(n+1)/A094307(A184955(n)+1)`
-/

namespace A125901.P14519268802891955950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094307 (n + 1) : ℚ) / (A094307 (A184955 n + 1).toNat : ℚ)

end

end A125901.P14519268802891955950

/-!
# A125902: a(n) = sum of the first n primes which are coprime to n.

The programs for A125902, the canonical program `A125902.P8541639866914393244` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125902 has offset 1).

The definition of A125902 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A125902.P8541639866914393244

`A007504(A229109(1+n))-A008472(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A125902

/-- `A007504(A229109(1+n))-A008472(n+1)` -/
def P8541639866914393244.Spec : Prop :=
  ∀ n, P8541639866914393244.a n = A125902 (n + 1)

theorem P8541639866914393244.correct : P8541639866914393244.Spec := by
  intro n
  simp only [A125902, Nat.add_sub_cancel]

end A125902

/-! ## A125902.P5671670759757282694

`A007504(A001221(n+1)+n+1)-A008472(n+1)`
-/

namespace A125902.P5671670759757282694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 (A001221 (n + 1) + (n + 1 : ℤ)).toNat - A008472 (n + 1)

end

end A125902.P5671670759757282694

namespace A125902

/-- `A007504(A001221(n+1)+n+1)-A008472(n+1)` -/
def P5671670759757282694.Spec : Prop :=
  ∀ n, P5671670759757282694.a n = A125902 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5671670759757282694.correct : P5671670759757282694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125902] [A125902.P5671670759757282694.a, A125902.P8541639866914393244.a] [A001221, A001221.P14816172234621668833.f1, A001221.P14816172234621668833.a, A007504, A007504.P14310834286015847203.a, A008472, A008472.P6567490011312877583.f1, A008472.P6567490011312877583.a, A229109, A229109.P7396241872602068631.a, A014284, A014284.P18183547548072881472.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a]

end A125902

/-!
# A125903: a(n) = product of the first n primes which are coprime to n.

The programs for A125903, there is no canonical definition to state claims against.
-/

/-! ## A125903.P6664487848202890694

`A002110(∑{p}[n+1, gcd(n, #)]+n+1)/∏{p}[n+1, #]`
-/

namespace A125903.P6664487848202890694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p + (n + 1)) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

end

end A125903.P6664487848202890694

/-! ## A125903.P2103972654514530456

`A002110(∑{p}[n+1, gcd(n, #)]+n+1)/A007947(n+1)`
-/

namespace A125903.P2103972654514530456
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (∑ p ∈ Nat.primeFactors (f1 n), Nat.gcd n p + (n + 1)) : ℚ) / (A007947 (n + 1) : ℚ)

end

end A125903.P2103972654514530456

/-! ## A125903.P6215958590840808029

`A002110(A229109(n+1))/A007947(n+1)`
-/

namespace A125903.P6215958590840808029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A229109 (n + 1)).toNat : ℚ) / (A007947 (n + 1) : ℚ)

end

end A125903.P6215958590840808029

/-! ## A125903.P17657498563066278879

`A002110(A083399(n+1)+n)/A007947(n+1)`
-/

namespace A125903.P17657498563066278879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A083399 (n + 1) + (n : ℤ)).toNat : ℚ) / (A007947 (n + 1) : ℚ)

end

end A125903.P17657498563066278879

/-! ## A125903.P2120024687299432242

`A002110(n+1+A001221(n+1))/A007947(n+1)`
-/

namespace A125903.P2120024687299432242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 ((n + 1 : ℤ) + A001221 (n + 1)).toNat : ℚ) / (A007947 (n + 1) : ℚ)

end

end A125903.P2120024687299432242

/-!
# A125904: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks at least one of the digits 1,2,3,4 and at least one of the digits 5,6,7,8,9.

The programs for A125904, there is no canonical definition to state claims against.
-/

/-! ## A125904.P7202032174577645421

`A000533(n+1)-A078898(A309799(n+1))`
-/

namespace A125904.P7202032174577645421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000533 (n + 1) - A078898 (A309799 (n + 1)).toNat

end

end A125904.P7202032174577645421

/-!
# A125905: a(0) = 1, a(1) = -4, a(n) = -4*a(n-1) - a(n-2) for n > 1.

The programs for A125905, the canonical program `A125905.P9792326582043427263` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125905 has offset 0).

The definition of A125905 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-4*a(n-1)-a(n-2)` (program `A125905.P9792326582043427263`, by `A125905.P9792326582043427263.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A125905.P13246906834831590290

`ogf(1/(1+4x+x^2))`
-/

namespace A125905.P13246906834831590290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 4, 1] n

end

end A125905.P13246906834831590290

namespace A125905

/-- `ogf(1/(1+4x+x^2))` -/
def P13246906834831590290.Spec : Prop :=
  ∀ n, P13246906834831590290.a n = A125905 n

/-- Found by the tactic `generating_function`. -/
theorem P13246906834831590290.correct : P13246906834831590290.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A125905, Nat.add_sub_cancel, A125905.P13246906834831590290.a, A125905.P9792326582043427263.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A125905

/-! ## A125905.P9792326582043427263

`-4*a(n-1)-a(n-2)` with `a(0)=1, a(1)=-4`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A125905

/-- `-4*a(n-1)-a(n-2)` -/
def P9792326582043427263.Spec : Prop :=
  ∀ n, P9792326582043427263.a n = A125905 n

theorem P9792326582043427263.correct : P9792326582043427263.Spec := by
  intro n
  simp only [A125905]

end A125905

/-! ## A125905.P8484690575050045173

`(-1)^n*A001353(n+1)`
-/

namespace A125905.P8484690575050045173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A001353 (n + 1)

end

end A125905.P8484690575050045173

namespace A125905

/-- `(-1)^n*A001353(n+1)` -/
def P8484690575050045173.Spec : Prop :=
  ∀ n, P8484690575050045173.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8484690575050045173.correct : P8484690575050045173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P8484690575050045173.a, A125905.P9792326582043427263.a] [A001353, A001353.P13512861713370832559.a]

end A125905

/-! ## A125905.P17131805276678587899

`(-1)^(n+1)*A106707(n+1)`
-/

namespace A125905.P17131805276678587899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 1) * A106707 (n + 1)

end

end A125905.P17131805276678587899

namespace A125905

/-- `(-1)^(n+1)*A106707(n+1)` -/
def P17131805276678587899.Spec : Prop :=
  ∀ n, P17131805276678587899.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17131805276678587899.correct : P17131805276678587899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P17131805276678587899.a, A125905.P9792326582043427263.a] [A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A125905

/-! ## A125905.P18413678426639058591

`round(a(n-1)/(sqrt(3)-2))` with `a(0)=1`
-/

namespace A125905.P18413678426639058591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))

end

end A125905.P18413678426639058591

namespace A125905

/-- `round(a(n-1)/(sqrt(3)-2))` -/
def P18413678426639058591.Spec : Prop :=
  ∀ n, P18413678426639058591.a n = A125905 n

end A125905

/-! ## A125905.P7299583333901909745

`-round((sqrt(3)+2)*a(n-1))` with `a(0)=1`
-/

namespace A125905.P7299583333901909745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ))

end

end A125905.P7299583333901909745

namespace A125905

/-- `-round((sqrt(3)+2)*a(n-1))` -/
def P7299583333901909745.Spec : Prop :=
  ∀ n, P7299583333901909745.a n = A125905 n

end A125905

/-! ## A125905.P2806223734628454695

`∑[(-1)^n*∑[ceil((sqrt(3)+2)^n)]]`
-/

namespace A125905.P2806223734628454695
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.sqrt (3 : ℝ) + 2) ^ n⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A125905.P2806223734628454695

namespace A125905

/-- `∑[(-1)^n*∑[ceil((sqrt(3)+2)^n)]]` -/
def P2806223734628454695.Spec : Prop :=
  ∀ n, P2806223734628454695.a n = A125905 n

end A125905

/-! ## A125905.P2247720689051218783

`(-1)^n*Δ[A101265(n+1)]`
-/

namespace A125905.P2247720689051218783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * (f1 (n + 1) - f1 n)

end

end A125905.P2247720689051218783

namespace A125905

/-- `(-1)^n*Δ[A101265(n+1)]` -/
def P2247720689051218783.Spec : Prop :=
  ∀ n, P2247720689051218783.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2247720689051218783.correct : P2247720689051218783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P2247720689051218783.f1, A125905.P2247720689051218783.a, A125905.P9792326582043427263.a] [A101265, A101265.P10630159839354914086.a]

end A125905

/-! ## A125905.P4021445045161857452

`A110294(n)/A000034(n)`
-/

namespace A125905.P4021445045161857452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110294 n : ℚ) / (A000034 n : ℚ)

end

end A125905.P4021445045161857452

namespace A125905

/-- `A110294(n)/A000034(n)` -/
def P4021445045161857452.Spec : Prop :=
  ∀ n, P4021445045161857452.a n = (A125905 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4021445045161857452.correct : P4021445045161857452.Spec := by
  sequence_tactic Tactics.window7_closers_references [A125905] [A125905.P4021445045161857452.a, A125905.P9792326582043427263.a] [A000034, A000034.P10773112074177680709.a, A110294, A110294.P11122591786776270417.a]

end A125905

/-! ## A125905.P5348512684082829872

`A001353(n+1)*A033999(n)`
-/

namespace A125905.P5348512684082829872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 (n + 1) * A033999 n

end

end A125905.P5348512684082829872

namespace A125905

/-- `A001353(n+1)*A033999(n)` -/
def P5348512684082829872.Spec : Prop :=
  ∀ n, P5348512684082829872.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5348512684082829872.correct : P5348512684082829872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P5348512684082829872.a, A125905.P9792326582043427263.a] [A001353, A001353.P13512861713370832559.a, A033999, A033999.P17703899380244199787.a]

end A125905

/-! ## A125905.P9536132205594190124

`A110294(n)/A176895(2*n)`
-/

namespace A125905.P9536132205594190124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110294 n : ℚ) / (A176895 (2 * n) : ℚ)

end

end A125905.P9536132205594190124

namespace A125905

/-- `A110294(n)/A176895(2*n)` -/
def P9536132205594190124.Spec : Prop :=
  ∀ n, P9536132205594190124.a n = (A125905 n : ℚ)

end A125905

/-! ## A125905.P16296188217698895257

`Δ[A061278(n)]*A056594(2*n)`
-/

namespace A125905.P16296188217698895257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A056594 (2 * n)

end

end A125905.P16296188217698895257

namespace A125905

/-- `Δ[A061278(n)]*A056594(2*n)` -/
def P16296188217698895257.Spec : Prop :=
  ∀ n, P16296188217698895257.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16296188217698895257.correct : P16296188217698895257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P16296188217698895257.f1, A125905.P16296188217698895257.a, A125905.P9792326582043427263.a] [A056594, A056594.P16236062631889685808.a, A061278, A061278.P11758963265108169364.a]

end A125905

/-! ## A125905.P4341147183797194422

`A001353(n+1)/A033999(n+2)`
-/

namespace A125905.P4341147183797194422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001353 (n + 1) : ℚ) / (A033999 (n + 2) : ℚ)

end

end A125905.P4341147183797194422

namespace A125905

/-- `A001353(n+1)/A033999(n+2)` -/
def P4341147183797194422.Spec : Prop :=
  ∀ n, P4341147183797194422.a n = (A125905 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4341147183797194422.correct : P4341147183797194422.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A125905] [A125905.P4341147183797194422.a, A125905.P9792326582043427263.a] [A001353, A001353.P13512861713370832559.a, A033999, A033999.P17703899380244199787.a]

end A125905

/-! ## A125905.P1098996686365065563

`A001353(n+1)*A056594(2*n)`
-/

namespace A125905.P1098996686365065563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 (n + 1) * A056594 (2 * n)

end

end A125905.P1098996686365065563

namespace A125905

/-- `A001353(n+1)*A056594(2*n)` -/
def P1098996686365065563.Spec : Prop :=
  ∀ n, P1098996686365065563.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1098996686365065563.correct : P1098996686365065563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P1098996686365065563.a, A125905.P9792326582043427263.a] [A001353, A001353.P13512861713370832559.a, A056594, A056594.P16236062631889685808.a]

end A125905

/-! ## A125905.P7612314101317150274

`A001353(n+1)*A057077(2*n)`
-/

namespace A125905.P7612314101317150274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 (n + 1) * A057077 (2 * n)

end

end A125905.P7612314101317150274

namespace A125905

/-- `A001353(n+1)*A057077(2*n)` -/
def P7612314101317150274.Spec : Prop :=
  ∀ n, P7612314101317150274.a n = A125905 n

end A125905

/-! ## A125905.P5614024249993865490

`A033999(n)*A108412(2*n+1)`
-/

namespace A125905.P5614024249993865490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A108412 (2 * n + 1)

end

end A125905.P5614024249993865490

namespace A125905

/-- `A033999(n)*A108412(2*n+1)` -/
def P5614024249993865490.Spec : Prop :=
  ∀ n, P5614024249993865490.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5614024249993865490.correct : P5614024249993865490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P5614024249993865490.a, A125905.P9792326582043427263.a] [A033999, A033999.P17703899380244199787.a, A108412, A108412.P3507575666877578854.a]

end A125905

/-! ## A125905.P6611850352052451225

`A056594(2*n)*A259592(2*n)`
-/

namespace A125905.P6611850352052451225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (2 * n) * A259592 (2 * n)

end

end A125905.P6611850352052451225

namespace A125905

/-- `A056594(2*n)*A259592(2*n)` -/
def P6611850352052451225.Spec : Prop :=
  ∀ n, P6611850352052451225.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6611850352052451225.correct : P6611850352052451225.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P6611850352052451225.a, A125905.P9792326582043427263.a] [A056594, A056594.P16236062631889685808.a, A259592, A259592.P966930489864251433.a]

end A125905

/-! ## A125905.P6621592529308701337

`A001353(n+1)*A034947(2*n+1)`
-/

namespace A125905.P6621592529308701337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001353 (n + 1) * A034947 (2 * n + 1)

end

end A125905.P6621592529308701337

namespace A125905

/-- `A001353(n+1)*A034947(2*n+1)` -/
def P6621592529308701337.Spec : Prop :=
  ∀ n, P6621592529308701337.a n = A125905 n

end A125905

/-! ## A125905.P3616015243210118263

`(2-A010684(n))*A108412(2*n+1)`
-/

namespace A125905.P3616015243210118263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A010684 n) * A108412 (2 * n + 1)

end

end A125905.P3616015243210118263

namespace A125905

/-- `(2-A010684(n))*A108412(2*n+1)` -/
def P3616015243210118263.Spec : Prop :=
  ∀ n, P3616015243210118263.a n = A125905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3616015243210118263.correct : P3616015243210118263.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125905] [A125905.P3616015243210118263.a, A125905.P9792326582043427263.a] [A010684, A010684.P11440423886746696901.a, A108412, A108412.P3507575666877578854.a]

end A125905

/-! ## A125905.P15147508136969136740

`A162959(2*(n+1))/(2*A056594(2*n))`
-/

namespace A125905.P15147508136969136740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162959 (2 * (n + 1)) : ℚ) / (2 * A056594 (2 * n) : ℚ)

end

end A125905.P15147508136969136740

namespace A125905

/-- `A162959(2*(n+1))/(2*A056594(2*n))` -/
def P15147508136969136740.Spec : Prop :=
  ∀ n, P15147508136969136740.a n = (A125905 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P15147508136969136740.correct : P15147508136969136740.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A125905] [A125905.P15147508136969136740.a, A125905.P9792326582043427263.a] [A056594, A056594.P16236062631889685808.a, A162959, A162959.P11587294834534836958.a]

end A125905

/-!
# A125906: Riordan array (1/(1 + 5*x + x^2), x/(1 + 5*x + x^2))^(-1); inverse of Riordan array A123967.

The programs for A125906, the canonical program `A125906.P12647423150828054135` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125906 has offset 0).

The definition of A125906 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 7382 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A125906.P12647423150828054135

`T(n-1,k-1)+5*T(n-1,k)+T(n-1,k+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A125906

/-- `T(n-1,k-1)+5*T(n-1,k)+T(n-1,k+1)` -/
def P12647423150828054135.Spec : Prop :=
  ∀ n, (P12647423150828054135.a n : ℤ) = A125906 n

theorem P12647423150828054135.correct : P12647423150828054135.Spec := by
  intro n
  simp only [A125906]

end A125906

/-! ## A125906.P17555098785261701239

`gcd(A081187(A324666(n)), A324660(n))`
-/

namespace A125906.P17555098785261701239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A081187 (A324666 n).toNat) (A324660 n)

end

end A125906.P17555098785261701239

namespace A125906

/-- `gcd(A081187(A324666(n)), A324660(n))` -/
def P17555098785261701239.Spec : Prop :=
  ∀ n, (P17555098785261701239.a n : ℤ) = A125906 n

end A125906

/-!
# A125908: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks the digits 1 and 2 and at least one of digits 3,4,5,6,7,8,9.

The programs for A125908, there is no canonical definition to state claims against.
-/

/-! ## A125908.P15843089499976813481

`A125948(n+1)+A126640(n+1)-A125945(n+1)`
-/

namespace A125908.P15843089499976813481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125948 (n + 1) + (A126640 (n + 1) - A125945 (n + 1))

end

end A125908.P15843089499976813481

/-! ## A125908.P15367661728882164113

`A158198(eq[7, A002262(n)])`
-/

namespace A125908.P15367661728882164113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158198 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A125908.P15367661728882164113

/-!
# A125909: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks the digit 1, at least one of the digits 2,3 and at least one of digits 4,5,6,7,8,9.

The programs for A125909, there is no canonical definition to state claims against.
-/

/-! ## A125909.P4388741169501347661

`(A126640(n+1)+A125946(n+1))/2`
-/

namespace A125909.P4388741169501347661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A126640 (n + 1) + A125946 (n + 1) : ℚ) / 2

end

end A125909.P4388741169501347661

/-! ## A125909.P9173277417429605675

`A125908(n+1)+A125945(n+1)-A125910(n+1)`
-/

namespace A125909.P9173277417429605675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125908 (n + 1) + (A125945 (n + 1) - A125910 (n + 1))

end

end A125909.P9173277417429605675

/-! ## A125909.P9400692107160179048

`A125910(n+1)+A125946(n+1)-A125948(n+1)`
-/

namespace A125909.P9400692107160179048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125910 (n + 1) + (A125946 (n + 1) - A125948 (n + 1))

end

end A125909.P9400692107160179048

/-! ## A125909.P10267538003711844635

`A125945(n+1)+A125947(n+1)-A125946(n+1)`
-/

namespace A125909.P10267538003711844635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125945 (n + 1) + (A125947 (n + 1) - A125946 (n + 1))

end

end A125909.P10267538003711844635

/-!
# A125910: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks the digit 1, at least one of digits 2,3,4 and at least one of digits 5,6,7,8,9.

The programs for A125910, there is no canonical definition to state claims against.
-/

/-! ## A125910.P11324712768197020209

`A125908(n+1)+A125945(n+1)-A125909(n+1)`
-/

namespace A125910.P11324712768197020209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125908 (n + 1) + (A125945 (n + 1) - A125909 (n + 1))

end

end A125910.P11324712768197020209

/-! ## A125910.P7632895342445358912

`A125908(n+1)+A125946(n+1)-A125947(n+1)`
-/

namespace A125910.P7632895342445358912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125908 (n + 1) + (A125946 (n + 1) - A125947 (n + 1))

end

end A125910.P7632895342445358912

/-! ## A125910.P10830848382120600225

`A125909(n+1)+A125948(n+1)-A125946(n+1)`
-/

namespace A125910.P10830848382120600225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125909 (n + 1) + (A125948 (n + 1) - A125946 (n + 1))

end

end A125910.P10830848382120600225

/-! ## A125910.P871445259688649813

`A125948(n+1)+A126640(n+1)-A125909(n+1)`
-/

namespace A125910.P871445259688649813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125948 (n + 1) + (A126640 (n + 1) - A125909 (n + 1))

end

end A125910.P871445259688649813

/-!
# A125911: Product of the even divisors of n.

The programs for A125911, the canonical program `A125911.P3841651622429786425` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125911 has offset 1).

The definition of A125911 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A136655, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A125911.P3841651622429786425

`A007955(n+1)/A136655(n+1)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A125911

/-- `A007955(n+1)/A136655(n+1)` -/
def P3841651622429786425.Spec : Prop :=
  ∀ n, P3841651622429786425.a n = (A125911 (n + 1) : ℚ)

end A125911

/-! ## A125911.P402021372036177764

`∏{d}[1+n, gcd(#, #%2)]`
-/

namespace A125911.P402021372036177764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), Nat.gcd d (d % 2)

end

end A125911.P402021372036177764

namespace A125911

/-- `∏{d}[1+n, gcd(#, #%2)]` -/
def P402021372036177764.Spec : Prop :=
  ∀ n, (P402021372036177764.a n : ℤ) = A125911 (n + 1)

end A125911

/-! ## A125911.P17125813515448669610

`∏{d}[∑[n]%(n+1), 2*#]`
-/

namespace A125911.P17125813515448669610
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), 2 * d

end

end A125911.P17125813515448669610

namespace A125911

/-- `∏{d}[∑[n]%(n+1), 2*#]` -/
def P17125813515448669610.Spec : Prop :=
  ∀ n, (P17125813515448669610.a n : ℤ) = A125911 (n + 1)

end A125911

/-! ## A125911.P10906034914843135301

`∏{d}[A142150(n+1), 2*#]`
-/

namespace A125911.P10906034914843135301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, 2 * d

end

end A125911.P10906034914843135301

namespace A125911

/-- `∏{d}[A142150(n+1), 2*#]` -/
def P10906034914843135301.Spec : Prop :=
  ∀ n, (P10906034914843135301.a n : ℤ) = A125911 (n + 1)

end A125911

/-! ## A125911.P17833916998065139742

`∏{d}[∑[A001057(n)], (n+1)/#]`
-/

namespace A125911.P17833916998065139742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001057 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, (n + 1 : ℚ) / (d : ℚ)

end

end A125911.P17833916998065139742

namespace A125911

/-- `∏{d}[∑[A001057(n)], (n+1)/#]` -/
def P17833916998065139742.Spec : Prop :=
  ∀ n, P17833916998065139742.a n = (A125911 (n + 1) : ℚ)

end A125911

/-! ## A125911.P405465534223601894

`∏{d}[A032742(n+1), ((n+1)/#)^and(1, n)]`
-/

namespace A125911.P405465534223601894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, ((n + 1 : ℚ) / (d : ℚ)) ^ Nat.land 1 n

end

end A125911.P405465534223601894

namespace A125911

/-- `∏{d}[A032742(n+1), ((n+1)/#)^and(1, n)]` -/
def P405465534223601894.Spec : Prop :=
  ∀ n, P405465534223601894.a n = (A125911 (n + 1) : ℚ)

end A125911

/-! ## A125911.P14003895959824830561

`A007955(n+1)/A007955(A000265(n+1))`
-/

namespace A125911.P14003895959824830561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A007955 (A000265 (n + 1)).toNat : ℚ)

end

end A125911.P14003895959824830561

namespace A125911

/-- `A007955(n+1)/A007955(A000265(n+1))` -/
def P14003895959824830561.Spec : Prop :=
  ∀ n, P14003895959824830561.a n = (A125911 (n + 1) : ℚ)

end A125911

/-! ## A125911.P7434191533628902623

`A007955(n+1)/(A140210(n+1)*A140211(n+1))`
-/

namespace A125911.P7434191533628902623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A140210 (n + 1) * A140211 (n + 1) : ℚ)

end

end A125911.P7434191533628902623

namespace A125911

/-- `A007955(n+1)/(A140210(n+1)*A140211(n+1))` -/
def P7434191533628902623.Spec : Prop :=
  ∀ n, P7434191533628902623.a n = (A125911 (n + 1) : ℚ)

end A125911

/-! ## A125911.P5066775814537116555

`A007955(n+1)/A385349(2*(n+1))`
-/

namespace A125911.P5066775814537116555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A385349 (2 * (n + 1)) : ℚ)

end

end A125911.P5066775814537116555

namespace A125911

/-- `A007955(n+1)/A385349(2*(n+1))` -/
def P5066775814537116555.Spec : Prop :=
  ∀ n, P5066775814537116555.a n = (A125911 (n + 1) : ℚ)

end A125911

/-! ## A125911.P1875268091224808263

`∏{d}[n+1, A220604(#²)]`
-/

namespace A125911.P1875268091224808263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A220604 (d ^ 2)

end

end A125911.P1875268091224808263

namespace A125911

/-- `∏{d}[n+1, A220604(#²)]` -/
def P1875268091224808263.Spec : Prop :=
  ∀ n, P1875268091224808263.a n = A125911 (n + 1)

end A125911

/-!
# A125912: Sprague-Grundy values for octal game .141.

The programs for A125912, there is no canonical definition to state claims against.
-/

/-! ## A125912.P4708384786055076257

`A269247(Δ[A212098(n+1)])`
-/

namespace A125912.P4708384786055076257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212098 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269247 (f1 (n + 1) - f1 n).toNat

end

end A125912.P4708384786055076257

/-!
# A125913: Sprague-Grundy values for octal game .144.

The programs for A125913, there is no canonical definition to state claims against.
-/

/-! ## A125913.P7907697228031245086

`A125915(∑[char[A047207(1+n)]])`
-/

namespace A125913.P7907697228031245086
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047207 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125915 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A125913.P7907697228031245086

/-!
# A125914: Sprague-Grundy values for octal game .145.

The programs for A125914, there is no canonical definition to state claims against.
-/

/-! ## A125914.P3019869394448600390

`A125927(5*(n+1))`
-/

namespace A125914.P3019869394448600390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125927 (5 * (n + 1))

end

end A125914.P3019869394448600390

/-!
# A125915: Sprague-Grundy values for octal game .147.

The programs for A125915, there is no canonical definition to state claims against.
-/

/-! ## A125915.P13524595227596012208

`A125913(A304802(n))`
-/

namespace A125915.P13524595227596012208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125913 (A304802 n).toNat

end

end A125915.P13524595227596012208

/-!
# A125916: Sprague-Grundy values for octal game .15 (Guiles).

The programs for A125916, the canonical program `A125916.P3260097059009520356` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125916 has offset 0).

The definition of A125916 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A125916.P3260097059009520356

`ogf((x+x^2+x^4+x^5+2x^6+2x^7+x^8+2x^9+2x^10)/(1-x^10))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A125916

/-- `ogf((x+x^2+x^4+x^5+2x^6+2x^7+x^8+2x^9+2x^10)/(1-x^10))` -/
def P3260097059009520356.Spec : Prop :=
  ∀ n, P3260097059009520356.a n = A125916 n

theorem P3260097059009520356.correct : P3260097059009520356.Spec := by
  intro n
  simp only [A125916]

end A125916

/-!
# A125918: Sprague-Grundy values for octal game .154.

The programs for A125918, there is no canonical definition to state claims against.
-/

/-! ## A125918.P12728619349302967797

`A125912(3*(1+n))-char[2]`
-/

namespace A125918.P12728619349302967797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125912 (3 * (1 + n)) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A125918.P12728619349302967797

/-!
# A125919: Sprague-Grundy values for octal game .171.

The programs for A125919, there is no canonical definition to state claims against.
-/

/-! ## A125919.P13071042345592144830

`A020882(A260275(n+1))%A260254(n+2)`
-/

namespace A125919.P13071042345592144830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020882 (A260275 (n + 1)).toNat) (A260254 (n + 2))

end

end A125919.P13071042345592144830

/-!
# A125921: Sprague-Grundy values for octal game .314.

The programs for A125921, there is no canonical definition to state claims against.
-/

/-! ## A125921.P200388283715553547

`A356006(A355996(n+1)+A303667(2*n))`
-/

namespace A125921.P200388283715553547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356006 (A355996 (n + 1) + A303667 (2 * n)).toNat

end

end A125921.P200388283715553547

/-!
# A125922: Sprague-Grundy values for octal game .316.

The programs for A125922, there is no canonical definition to state claims against.
-/

/-! ## A125922.P5157875877368318333

`(A159257(n+2)%(n+1)+n+1)%4`
-/

namespace A125922.P5157875877368318333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.tmod (A159257 (n + 2)) (n + 1 : ℤ) + (n + 1 : ℤ)) 4

end

end A125922.P5157875877368318333

/-!
# A125924: Sprague-Grundy values for octal game .34.

The programs for A125924, there is no canonical definition to state claims against.
-/

/-! ## A125924.P15512270997589828655

`A020639(A000217(A247643(n)))%A133265(n)`
-/

namespace A125924.P15512270997589828655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A020639 (A000217 (A247643 n).toNat).toNat) (A133265 n)

end

end A125924.P15512270997589828655

/-!
# A125925: Sprague-Grundy values for octal game .351.

The programs for A125925, the canonical program `A125925.P1434085814595493482` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125925 has offset 1).

The definition of A125925 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A125925.P1434085814595493482

`a(n-8)` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2, a(4)=0, a(5)=1, a(6)=0, a(7)=2`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A125925

/-- `a(n-8)` -/
def P1434085814595493482.Spec : Prop :=
  ∀ n, (P1434085814595493482.a n : ℤ) = A125925 (n + 1)

theorem P1434085814595493482.correct : P1434085814595493482.Spec := by
  intro n
  simp only [A125925, Nat.add_sub_cancel]

end A125925

/-!
# A125927: Sprague-Grundy values for octal game .53.

The programs for A125927, there is no canonical definition to state claims against.
-/

/-! ## A125927.P9754650655127548254

`A004222(A072843(n))%A033810(n+1)`
-/

namespace A125927.P9754650655127548254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A004222 (A072843 n).toNat) (A033810 (n + 1))

end

end A125927.P9754650655127548254

/-!
# A125933: Sprague-Grundy values for octal game .7307.

The programs for A125933, there is no canonical definition to state claims against.
-/

/-! ## A125933.P6703784560857405135

`A000005(30*2^n+1)^(n²%3)`
-/

namespace A125933.P6703784560857405135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (30 * 2 ^ n + 1) ^ (n ^ 2 % 3)

end

end A125933.P6703784560857405135

/-!
# A125940: Sprague-Grundy values for octal game 4.324.

The programs for A125940, there is no canonical definition to state claims against.
-/

/-! ## A125940.P17693123025081906221

`A125943(record[A000005(A141539(n))])`
-/

namespace A125940.P17693123025081906221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A141539 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125943 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A125940.P17693123025081906221

/-! ## A125940.P14226530130560427910

`A125943(n+1)/A043284(A288260(n))`
-/

namespace A125940.P14226530130560427910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125943 (n + 1) : ℚ) / (A043284 (A288260 n).toNat : ℚ)

end

end A125940.P14226530130560427910

/-! ## A125940.P15744147389335305173

`A125943(n+1)^A004718(A022180(n))`
-/

namespace A125940.P15744147389335305173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125943 (n + 1) : ℚ) ^ (A004718 (A022180 n).toNat : ℤ)

end

end A125940.P15744147389335305173

/-! ## A125940.P703943106811733875

`gcd(A102683(A001006(n)), A125943(n+1))`
-/

namespace A125940.P703943106811733875
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A102683 (A001006 n).toNat) (A125943 (n + 1))

end

end A125940.P703943106811733875

/-! ## A125940.P8593091380609926590

`A071504(n+1)-A130130(A185284(3*(n+1)))`
-/

namespace A125940.P8593091380609926590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071504 (n + 1) - A130130 (A185284 (3 * (n + 1))).toNat

end

end A125940.P8593091380609926590

/-!
# A125941: Sprague-Grundy values for octal game 4.327.

The programs for A125941, there is no canonical definition to state claims against.
-/

/-! ## A125941.P17861030937412685282

`A001222(A246864(3*n+5)+A002805(n+1))`
-/

namespace A125941.P17861030937412685282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A246864 (3 * n + 5) + A002805 (n + 1)).toNat

end

end A125941.P17861030937412685282

/-!
# A125943: Sprague-Grundy values for octal game 4.364.

The programs for A125943, there is no canonical definition to state claims against.
-/

/-! ## A125943.P5178843590405780177

`A185284(A158611(n+1))+A071504(n+1)`
-/

namespace A125943.P5178843590405780177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A158611 (n + 1)).toNat + A071504 (n + 1)

end

end A125943.P5178843590405780177

/-!
# A125945: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks at least one of digits 1,2, at least one of digits 3,4 and at least one of digits 5,6,7,8,9.

The programs for A125945, there is no canonical definition to state claims against.
-/

/-! ## A125945.P7545232361329031274

`A125909(n+1)+A125910(n+1)-A125908(n+1)`
-/

namespace A125945.P7545232361329031274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125909 (n + 1) + (A125910 (n + 1) - A125908 (n + 1))

end

end A125945.P7545232361329031274

/-! ## A125945.P10109725508662159587

`A125909(n+1)+A125946(n+1)-A125947(n+1)`
-/

namespace A125945.P10109725508662159587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125909 (n + 1) + (A125946 (n + 1) - A125947 (n + 1))

end

end A125945.P10109725508662159587

/-! ## A125945.P10658129187662203608

`A125948(n+1)+A126640(n+1)-A125908(n+1)`
-/

namespace A125945.P10658129187662203608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125948 (n + 1) + (A126640 (n + 1) - A125908 (n + 1))

end

end A125945.P10658129187662203608

/-!
# A125946: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks at least one of digits 1,2, at least one of digits 3,4,5 and at least one of digits 6,7,8,9.

The programs for A125946, there is no canonical definition to state claims against.
-/

/-! ## A125946.P12731280696211708037

`2*A125909(n+1)-A126640(n+1)`
-/

namespace A125946.P12731280696211708037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A125909 (n + 1) - A126640 (n + 1)

end

end A125946.P12731280696211708037

/-! ## A125946.P15553407550261702742

`A125910(n+1)+A125947(n+1)-A125908(n+1)`
-/

namespace A125946.P15553407550261702742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125910 (n + 1) + (A125947 (n + 1) - A125908 (n + 1))

end

end A125946.P15553407550261702742

/-! ## A125946.P1448935371579747013

`A125909(n+1)+A125948(n+1)-A125910(n+1)`
-/

namespace A125946.P1448935371579747013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125909 (n + 1) + (A125948 (n + 1) - A125910 (n + 1))

end

end A125946.P1448935371579747013

/-! ## A125946.P13117561362145718518

`A125945(n+1)+A125947(n+1)-A125909(n+1)`
-/

namespace A125946.P13117561362145718518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125945 (n + 1) + (A125947 (n + 1) - A125909 (n + 1))

end

end A125946.P13117561362145718518

/-!
# A125947: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks the digit 1, at least one of digits 2,3,4,5 and at least one of digits 6,7,8,9.

The programs for A125947, there is no canonical definition to state claims against.
-/

/-! ## A125947.P1596150953193525342

`A125908(n+1)+A125946(n+1)-A125910(n+1)`
-/

namespace A125947.P1596150953193525342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125908 (n + 1) + (A125946 (n + 1) - A125910 (n + 1))

end

end A125947.P1596150953193525342

/-! ## A125947.P108961810956070096

`A125909(n+1)+A125946(n+1)-A125945(n+1)`
-/

namespace A125947.P108961810956070096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125909 (n + 1) + (A125946 (n + 1) - A125945 (n + 1))

end

end A125947.P108961810956070096

/-!
# A125948: a(n) is the number of nonnegative integers k less than 10^n such that the decimal representation of k lacks at least one of digits 1,2,3, at least one of digits 4,5,6 and at least one of digits 7,8,9.

The programs for A125948, there is no canonical definition to state claims against.
-/

/-! ## A125948.P4121433244279031989

`A125910(n+1)+A125946(n+1)-A125909(n+1)`
-/

namespace A125948.P4121433244279031989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125910 (n + 1) + (A125946 (n + 1) - A125909 (n + 1))

end

end A125948.P4121433244279031989

/-! ## A125948.P13020970978400352202

`A125908(n+1)+A125945(n+1)-A126640(n+1)`
-/

namespace A125948.P13020970978400352202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125908 (n + 1) + (A125945 (n + 1) - A126640 (n + 1))

end

end A125948.P13020970978400352202

/-!
# A125950: a(0)=a(1)=...=a(9)=1; a(n) = - a(n-1) + a(n-3) + a(n-4) + a(n-5) + a(n-6) + a(n-7) - a(n-9) - a(n-10).

The programs for A125950, the canonical program `A125950.P8957928464073334139` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125950 has offset 0).

The definition of A125950 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A125950.P8957928464073334139

`ogf((1+2x+2x^2+x^3-x^5-2x^6-3x^7-3x^8-2x^9)/(1+x-x^3-x^4-x^5-x^6-x^7+x^9+x^10))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A125950

/-- `ogf((1+2x+2x^2+x^3-x^5-2x^6-3x^7-3x^8-2x^9)/(1+x-x^3-x^4-x^5-x^6-x^7+x^9+x^10))` -/
def P8957928464073334139.Spec : Prop :=
  ∀ n, P8957928464073334139.a n = A125950 n

theorem P8957928464073334139.correct : P8957928464073334139.Spec := by
  intro n
  simp only [A125950]

end A125950

/-! ## A125950.P3944590557067167406

`A137735(floor(A351511(n)/A003993(n+2)))`
-/

namespace A125950.P3944590557067167406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137735 ⌊(A351511 n : ℚ) / (A003993 (n + 2) : ℚ)⌋.toNat

end

end A125950.P3944590557067167406

namespace A125950

/-- `A137735(floor(A351511(n)/A003993(n+2)))` -/
def P3944590557067167406.Spec : Prop :=
  ∀ n, P3944590557067167406.a n = A125950 n

end A125950

/-! ## A125950.P2697349433683118341

`A255270(4*(A332651(n)+1))`
-/

namespace A125950.P2697349433683118341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 (4 * (A332651 n + 1)).toNat

end

end A125950.P2697349433683118341

namespace A125950

/-- `A255270(4*(A332651(n)+1))` -/
def P2697349433683118341.Spec : Prop :=
  ∀ n, P2697349433683118341.a n = A125950 n

end A125950

/-!
# A125951: Exponents f(n), n = 1, 2, ..., in the infinite product 1 - z - z^2 - z^3 = Product_{n>=1} (1-z^n)^f(n).

The programs for A125951, there is no canonical definition to state claims against.
-/

/-! ## A125951.P963628040912688867

`A349904(n+1)+A006206(n+1)`
-/

namespace A125951.P963628040912688867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349904 (n + 1) + A006206 (n + 1)

end

end A125951.P963628040912688867

/-! ## A125951.P13604846425530353833

`A349802(∑[n+1]+2)+A006206(n+1)`
-/

namespace A125951.P13604846425530353833
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349802 (∑ j ∈ Finset.range (n + 1), f1 j + 2) + A006206 (n + 1)

end

end A125951.P13604846425530353833

/-! ## A125951.P12203836709898651866

`A349904(n+1)+A348422(∑[n]+1)+char[1]`
-/

namespace A125951.P12203836709898651866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349904 (n + 1) + (A348422 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ))

end

end A125951.P12203836709898651866

/-! ## A125951.P1634867285853065337

`∑{d}[n+1, A008683(#)*A093305((n+1)/#)]`
-/

namespace A125951.P1634867285853065337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A093305 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A125951.P1634867285853065337

/-! ## A125951.P14779403205991326073

`A349904(n+1)+char[1]+A031367(n+1)/(n+1)`
-/

namespace A125951.P14779403205991326073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A349904 (n + 1) : ℚ) + (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) + (A031367 (n + 1) : ℚ) / (n + 1 : ℚ))

end

end A125951.P14779403205991326073

/-!
# A125954: Least number k > 0 such that ((2n+1)^k - 2^k)/(2n-1) is prime.

The programs for A125954, there is no canonical definition to state claims against.
-/

/-! ## A125954.P17890051700393297947

`A007097(A034693(2*(n+2))^A005361(n+1))`
-/

namespace A125954.P17890051700393297947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007097 (SequenceMachineLib.roundAway ((A034693 (2 * (n + 2)) : ℚ) ^ (A005361 (n + 1) : ℤ))).toNat

end

end A125954.P17890051700393297947

/-! ## A125954.P3988454627928409252

`A204895(A204901(n+1)^A141419(n+1))`
-/

namespace A125954.P3988454627928409252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204895 (SequenceMachineLib.roundAway ((A204901 (n + 1) : ℚ) ^ (A141419 (n + 1) : ℤ))).toNat

end

end A125954.P3988454627928409252

/-! ## A125954.P7623021467488526688

`p?[A300360(p?[A317624(n)])]`
-/

namespace A125954.P7623021467488526688
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317624 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300360 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A125954.P7623021467488526688

/-!
# A125956: Numbers k such that (2^k + 9^k)/11 is prime.

The programs for A125956, there is no canonical definition to state claims against.
-/

/-! ## A125956.P15315952329262893065

`p?[A224880(∑[A087845(n+1)])]`
-/

namespace A125956.P15315952329262893065
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087845 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224880 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A125956.P15315952329262893065

/-!
# A125957: Numbers n such that (2^n + 11^n)/13 is prime.

The programs for A125957, there is no canonical definition to state claims against.
-/

/-! ## A125957.P12082057852919949514

`p?[A182210(∑[A000291(n)])]`
-/

namespace A125957.P12082057852919949514
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000291 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182210 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A125957.P12082057852919949514

/-! ## A125957.P3589958535191758546

`p?[∑[A135895(A127586(n))]]`
-/

namespace A125957.P3589958535191758546
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135895 (A127586 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A125957.P3589958535191758546

/-!
# A125959: Infinite array of nine columns, read by rows: A(j,k) = digital root of j*k for j >= 1, 1 <= k <= 9.

The programs for A125959, the canonical program `A125959.P4849886120965517372` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125959 has offset 1).

The definition of A125959 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A125959.P4849886120965517372

`dr((1+floor(n/9))*(1+n))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A125959

/-- `dr((1+floor(n/9))*(1+n))` -/
def P4849886120965517372.Spec : Prop :=
  ∀ n, (P4849886120965517372.a n : ℤ) = A125959 (n + 1)

theorem P4849886120965517372.correct : P4849886120965517372.Spec := by
  intro n
  simp only [A125959, Nat.add_sub_cancel]

end A125959

/-!
# A125960: Sum of [n mod Sum_of_digits(n)] and [Sum_of_digits(n) mod n].

The programs for A125960, there is no canonical definition to state claims against.
-/

/-! ## A125960.P16829151236135004235

`A049765(∑{digits}[n+1, #]+∑[n])`
-/

namespace A125960.P16829151236135004235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049765 (((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum + ∑ j ∈ Finset.range (n + 1), f2 j)

end

end A125960.P16829151236135004235

/-! ## A125960.P16900777442558754735

`A070635(n+1)+∑{digits}[n+1, #]%(n+1)`
-/

namespace A125960.P16900777442558754735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (n + 1) + ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum % (n + 1) : ℕ) : ℤ)

end

end A125960.P16900777442558754735

/-! ## A125960.P6842370642297520980

`A070635(1+n)+A053392(n+1)`
-/

namespace A125960.P6842370642297520980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (1 + n) + A053392 (n + 1)

end

end A125960.P6842370642297520980

/-! ## A125960.P6309839261816732569

`A093882(n+1)+A070635(n+1)`
-/

namespace A125960.P6309839261816732569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093882 (n + 1) + A070635 (n + 1)

end

end A125960.P6309839261816732569

/-! ## A125960.P16779402122722394836

`A138953(n+1)+A070635(n+1)`
-/

namespace A125960.P16779402122722394836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138953 (n + 1) + A070635 (n + 1)

end

end A125960.P16779402122722394836

/-! ## A125960.P5996021033277982882

`A307629(n+1)+A070635(n+1)`
-/

namespace A125960.P5996021033277982882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307629 (n + 1) + A070635 (n + 1)

end

end A125960.P5996021033277982882

/-! ## A125960.P7868244919647005332

`A053392(n+1)+(n+1)%A007953(n+1)`
-/

namespace A125960.P7868244919647005332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053392 (n + 1) + Int.tmod (n + 1 : ℤ) (A007953 (n + 1))

end

end A125960.P7868244919647005332

/-! ## A125960.P14229224349186477616

`A070635(n+1)+A088133(n+1)%A199343(n)`
-/

namespace A125960.P14229224349186477616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (n + 1) + Int.tmod (A088133 (n + 1)) (A199343 n)

end

end A125960.P14229224349186477616

/-! ## A125960.P2622533810108907317

`A070635(n+1)+A007953(n+1)%A005349(n+1)`
-/

namespace A125960.P2622533810108907317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (n + 1) + Int.tmod (A007953 (n + 1)) (A005349 (n + 1))

end

end A125960.P2622533810108907317

/-!
# A125962: Numbers whose base-9 representation is 555555555......5.

The programs for A125962, the canonical program `A125962.P17734588464359974742` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A125962 has offset 0).

The definition of A125962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A125962.P5077075647778546508

`ogf(5x/(1-10x+9x^2))`
-/

namespace A125962.P5077075647778546508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -10, 9] n

end

end A125962.P5077075647778546508

namespace A125962

/-- `ogf(5x/(1-10x+9x^2))` -/
def P5077075647778546508.Spec : Prop :=
  ∀ n, P5077075647778546508.a n = A125962 n

/-- Found by the tactic `generating_function`. -/
theorem P5077075647778546508.correct : P5077075647778546508.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A125962, Nat.add_sub_cancel, A125962.P5077075647778546508.a, A125962.P17734588464359974742.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A125962

/-! ## A125962.P17734588464359974742

`9*a(n-1)+5` with `a(0)=0`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A125962

/-- `9*a(n-1)+5` -/
def P17734588464359974742.Spec : Prop :=
  ∀ n, (P17734588464359974742.a n : ℤ) = A125962 n

theorem P17734588464359974742.correct : P17734588464359974742.Spec := by
  intro n
  simp only [A125962]

end A125962

/-! ## A125962.P16774336177853023743

`5*A002452(n)`
-/

namespace A125962.P16774336177853023743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A002452 n

end

end A125962.P16774336177853023743

namespace A125962

/-- `5*A002452(n)` -/
def P16774336177853023743.Spec : Prop :=
  ∀ n, P16774336177853023743.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16774336177853023743.correct : P16774336177853023743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P16774336177853023743.a, A125962.P17734588464359974742.a] [A002452, A002452.P5938841596421156250.a]

end A125962

/-! ## A125962.P10403024427625683465

`(9^n-1)*5/8`
-/

namespace A125962.P10403024427625683465
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((9 ^ n : ℤ) - 1) * 5 : ℚ) / 8

end

end A125962.P10403024427625683465

namespace A125962

/-- `(9^n-1)*5/8` -/
def P10403024427625683465.Spec : Prop :=
  ∀ n, P10403024427625683465.a n = (A125962 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P10403024427625683465.correct : P10403024427625683465.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A125962, Nat.add_sub_cancel, A125962.P10403024427625683465.a, A125962.P17734588464359974742.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A125962, Nat.add_sub_cancel, A125962.P10403024427625683465.a, A125962.P17734588464359974742.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A125962

/-! ## A125962.P732283862073529509

`lcm(9, a(n-1))+5` with `a(0)=0`
-/

namespace A125962.P732283862073529509
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  Nat.lcm 9 (a (n - 1)) + 5

end

end A125962.P732283862073529509

namespace A125962

/-- `lcm(9, a(n-1))+5` -/
def P732283862073529509.Spec : Prop :=
  ∀ n, (P732283862073529509.a n : ℤ) = A125962 n

end A125962

/-! ## A125962.P12296754034892166989

`∑[9*a(n-1)]` with `a(0)=0, a(1)=5`
-/

namespace A125962.P12296754034892166989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  9 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A125962.P12296754034892166989

namespace A125962

/-- `∑[9*a(n-1)]` -/
def P12296754034892166989.Spec : Prop :=
  ∀ n, (P12296754034892166989.a n : ℤ) = A125962 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12296754034892166989.correct : P12296754034892166989.Spec := by
  sequence_tactic Tactics.keepers_merged [A125962] [A125962.P12296754034892166989.f1, A125962.P12296754034892166989.a, A125962.P17734588464359974742.a] []

end A125962

/-! ## A125962.P15439085835624751712

`a(n-1)/(1/3)²+5` with `a(0)=0`
-/

namespace A125962.P15439085835624751712
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) / ((1 : ℚ) / 3) ^ 2 + 5

end

end A125962.P15439085835624751712

namespace A125962

/-- `a(n-1)/(1/3)²+5` -/
def P15439085835624751712.Spec : Prop :=
  ∀ n, P15439085835624751712.a n = (A125962 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15439085835624751712.correct : P15439085835624751712.Spec := by
  sequence_tactic Tactics.offset_window_closers [A125962] [A125962.P15439085835624751712.a, A125962.P17734588464359974742.a] []

end A125962

/-! ## A125962.P2624352413017076781

`∑[a(n-1)/(1/3)²]` with `a(0)=0, a(1)=5`
-/

namespace A125962.P2624352413017076781
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 5] fun n f1 =>
  f1 (n - 1) / ((1 : ℚ) / 3) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A125962.P2624352413017076781

namespace A125962

/-- `∑[a(n-1)/(1/3)²]` -/
def P2624352413017076781.Spec : Prop :=
  ∀ n, P2624352413017076781.a n = (A125962 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2624352413017076781.correct : P2624352413017076781.Spec := by
  sequence_tactic Tactics.offset_window_closers [A125962] [A125962.P2624352413017076781.f1, A125962.P2624352413017076781.a, A125962.P17734588464359974742.a] []

end A125962

/-! ## A125962.P5360396919446344487

`5-3*(a(n-1)-4*a(n-1))` with `a(0)=0`
-/

namespace A125962.P5360396919446344487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  5 - 3 * (a (n - 1) - 4 * a (n - 1))

end

end A125962.P5360396919446344487

namespace A125962

/-- `5-3*(a(n-1)-4*a(n-1))` -/
def P5360396919446344487.Spec : Prop :=
  ∀ n, P5360396919446344487.a n = A125962 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5360396919446344487.correct : P5360396919446344487.Spec := by
  sequence_tactic Tactics.keepers_merged [A125962] [A125962.P5360396919446344487.a, A125962.P17734588464359974742.a] []

end A125962

/-! ## A125962.P7839146553439715940

`∑[A067403(n)]-1`
-/

namespace A125962.P7839146553439715940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067403 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A125962.P7839146553439715940

namespace A125962

/-- `∑[A067403(n)]-1` -/
def P7839146553439715940.Spec : Prop :=
  ∀ n, P7839146553439715940.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7839146553439715940.correct : P7839146553439715940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P7839146553439715940.f1, A125962.P7839146553439715940.a, A125962.P17734588464359974742.a] [A067403, A067403.P12132422777078760067.a]

end A125962

/-! ## A125962.P9803759497947083091

`5*(A047854(n)-1)`
-/

namespace A125962.P9803759497947083091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A047854 n - 1)

end

end A125962.P9803759497947083091

namespace A125962

/-- `5*(A047854(n)-1)` -/
def P9803759497947083091.Spec : Prop :=
  ∀ n, P9803759497947083091.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9803759497947083091.correct : P9803759497947083091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P9803759497947083091.a, A125962.P17734588464359974742.a] [A047854, A047854.P17418981397149933771.a]

end A125962

/-! ## A125962.P6305628695809832687

`5*A099583(2*n)`
-/

namespace A125962.P6305628695809832687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A099583 (2 * n)

end

end A125962.P6305628695809832687

namespace A125962

/-- `5*A099583(2*n)` -/
def P6305628695809832687.Spec : Prop :=
  ∀ n, P6305628695809832687.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6305628695809832687.correct : P6305628695809832687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P6305628695809832687.a, A125962.P17734588464359974742.a] [A099583, A099583.P10109972069598820990.a]

end A125962

/-! ## A125962.P8140787000815558301

`5*A152298(2*n)`
-/

namespace A125962.P8140787000815558301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A152298 (2 * n)

end

end A125962.P8140787000815558301

namespace A125962

/-- `5*A152298(2*n)` -/
def P8140787000815558301.Spec : Prop :=
  ∀ n, P8140787000815558301.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8140787000815558301.correct : P8140787000815558301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P8140787000815558301.a, A125962.P17734588464359974742.a] [A152298, A152298.P10352576904058738727.a]

end A125962

/-! ## A125962.P4356047498486250649

`5/4*A191681(n)`
-/

namespace A125962.P4356047498486250649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 4 * (A191681 n : ℚ)

end

end A125962.P4356047498486250649

namespace A125962

/-- `5/4*A191681(n)` -/
def P4356047498486250649.Spec : Prop :=
  ∀ n, P4356047498486250649.a n = (A125962 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4356047498486250649.correct : P4356047498486250649.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P4356047498486250649.a, A125962.P17734588464359974742.a] [A191681, A191681.P8699073646742784318.a]

end A125962

/-! ## A125962.P856583005502188008

`A153773(Δ[n²])-1`
-/

namespace A125962.P856583005502188008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153773 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A125962.P856583005502188008

namespace A125962

/-- `A153773(Δ[n²])-1` -/
def P856583005502188008.Spec : Prop :=
  ∀ n, P856583005502188008.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P856583005502188008.correct : P856583005502188008.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P856583005502188008.f1, A125962.P856583005502188008.a, A125962.P17734588464359974742.a] [A153773, A153773.P12085444522958709200.a]

end A125962

/-! ## A125962.P15381920841467367238

`5/2*A125857(n+1)`
-/

namespace A125962.P15381920841467367238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 : ℚ) / 2 * (A125857 (n + 1) : ℚ)

end

end A125962.P15381920841467367238

namespace A125962

/-- `5/2*A125857(n+1)` -/
def P15381920841467367238.Spec : Prop :=
  ∀ n, P15381920841467367238.a n = (A125962 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15381920841467367238.correct : P15381920841467367238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P15381920841467367238.a, A125962.P17734588464359974742.a] [A125857, A125857.P5662200129780675894.a]

end A125962

/-! ## A125962.P9842176045037038593

`A104522(2*n)-(n+1)`
-/

namespace A125962.P9842176045037038593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104522 (2 * n) - (n + 1 : ℤ)

end

end A125962.P9842176045037038593

namespace A125962

/-- `A104522(2*n)-(n+1)` -/
def P9842176045037038593.Spec : Prop :=
  ∀ n, P9842176045037038593.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9842176045037038593.correct : P9842176045037038593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P9842176045037038593.a, A125962.P17734588464359974742.a] [A104522, A104522.P15795213936629642006.a]

end A125962

/-! ## A125962.P13597251191152712334

`A191681(n)+A002452(n)`
-/

namespace A125962.P13597251191152712334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191681 n + A002452 n

end

end A125962.P13597251191152712334

namespace A125962

/-- `A191681(n)+A002452(n)` -/
def P13597251191152712334.Spec : Prop :=
  ∀ n, P13597251191152712334.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13597251191152712334.correct : P13597251191152712334.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P13597251191152712334.a, A125962.P17734588464359974742.a] [A002452, A002452.P5938841596421156250.a, A191681, A191681.P8699073646742784318.a]

end A125962

/-! ## A125962.P11383706380665134603

`A006342(2*n)+A015518(2*n)-1`
-/

namespace A125962.P11383706380665134603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006342 (2 * n) + (A015518 (2 * n) - 1)

end

end A125962.P11383706380665134603

namespace A125962

/-- `A006342(2*n)+A015518(2*n)-1` -/
def P11383706380665134603.Spec : Prop :=
  ∀ n, P11383706380665134603.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11383706380665134603.correct : P11383706380665134603.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P11383706380665134603.a, A125962.P17734588464359974742.a] [A006342, A006342.P16070883464243912782.a, A015518, A015518.P6264788535366608161.a]

end A125962

/-! ## A125962.P13852977054208013569

`A125857(n+1)+A125857(n+1)+A002452(n)`
-/

namespace A125962.P13852977054208013569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125857 (n + 1) + A125857 (n + 1) + A002452 n

end

end A125962.P13852977054208013569

namespace A125962

/-- `A125857(n+1)+A125857(n+1)+A002452(n)` -/
def P13852977054208013569.Spec : Prop :=
  ∀ n, P13852977054208013569.a n = A125962 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13852977054208013569.correct : P13852977054208013569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A125962] [A125962.P13852977054208013569.a, A125962.P17734588464359974742.a] [A002452, A002452.P5938841596421156250.a, A125857, A125857.P5662200129780675894.a]

end A125962

/-!
# A125964: Numbers k such that k^3 + k^2 + k - 1 is prime.

The programs for A125964, there is no canonical definition to state claims against.
-/

/-! ## A125964.P4404220074211146582

`floor(root(A156018(n+1), 3))`
-/

namespace A125964.P4404220074211146582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A156018 (n + 1) : ℝ) ^ (1 / (3 : ℝ))⌋

end

end A125964.P4404220074211146582

/-! ## A125964.P5102645402893248716

`round(root(A156018(1+n), 3))`
-/

namespace A125964.P5102645402893248716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A156018 (1 + n) : ℝ) ^ (1 / (3 : ℝ)))

end

end A125964.P5102645402893248716

/-! ## A125964.P1402832800502251659

`ceil(root(A156018(n+1), 3)-A000034(n)/2)`
-/

namespace A125964.P1402832800502251659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A156018 (n + 1) : ℝ) ^ (1 / (3 : ℝ)) - ((A000034 n : ℚ) / 2 : ℝ)⌉

end

end A125964.P1402832800502251659

/-! ## A125964.P14207612935274766267

`lt[A073490((n+2)*(n+1)²+n), 1]+1`
-/

namespace A125964.P14207612935274766267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 ((n + 2) * (n + 1) ^ 2 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A125964.P14207612935274766267

/-!
# A125965: Numbers k for which k^8+k^7-1 is prime.

The programs for A125965, there is no canonical definition to state claims against.
-/

/-! ## A125965.P13934240914208309662

`A293442(A316796(2*n+3)+A105588(n))+n`
-/

namespace A125965.P13934240914208309662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293442 (A316796 (2 * n + 3) + A105588 n).toNat + (n : ℤ)

end

end A125965.P13934240914208309662

/-!
# A125972: Numbers k for which k^15+k^14-1 is prime.

The programs for A125972, there is no canonical definition to state claims against.
-/

/-! ## A125972.P650776277719946153

`A318978(A260793(n+1))+A000120(n)`
-/

namespace A125972.P650776277719946153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318978 (A260793 (n + 1)).toNat + A000120 n

end

end A125972.P650776277719946153

/-!
# A125975: Integers i, for which A125974(A125974(i)) = i.

The programs for A125975, there is no canonical definition to state claims against.
-/

/-! ## A125975.P15275067998998128305

`eq[A007318(A064658(n+2)), A064661(n+4)]`
-/

namespace A125975.P15275067998998128305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A064658 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064661 (n + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A125975.P15275067998998128305

/-!
# A125976: Signature-permutation of Kreweras' 1970 involution on Dyck paths.

The programs for A125976, there is no canonical definition to state claims against.
-/

/-! ## A125976.P16608457465194138832

`A057163(A125977(n))`
-/

namespace A125976.P16608457465194138832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125977 n).toNat

end

end A125976.P16608457465194138832

/-! ## A125976.P8538718886533695245

`A069772(A126313(n))`
-/

namespace A125976.P8538718886533695245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A126313 n).toNat

end

end A125976.P8538718886533695245

/-! ## A125976.P71017948735599690

`A069771(A126315(n))`
-/

namespace A125976.P71017948735599690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A126315 n).toNat

end

end A125976.P71017948735599690

/-! ## A125976.P3741927341713466990

`A057505(A125977(A057164(n)))`
-/

namespace A125976.P3741927341713466990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057505 (A125977 (A057164 n).toNat).toNat

end

end A125976.P3741927341713466990

/-! ## A125976.P2050868633436629374

`A057164(A125979(n))`
-/

namespace A125976.P2050868633436629374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A125979 n).toNat

end

end A125976.P2050868633436629374

/-! ## A125976.P14491592882319863611

`A126314(A069772(n))`
-/

namespace A125976.P14491592882319863611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126314 (A069772 n).toNat

end

end A125976.P14491592882319863611

/-! ## A125976.P12159143592308528969

`A125979(A057164(n))`
-/

namespace A125976.P12159143592308528969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125979 (A057164 n).toNat

end

end A125976.P12159143592308528969

/-! ## A125976.P14097908599981168020

`A126316(A069771(n))`
-/

namespace A125976.P14097908599981168020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126316 (A069771 n).toNat

end

end A125976.P14097908599981168020

/-! ## A125976.P4146949858517481242

`A126290(A126313(A126313(A069888(A069888(n)))))`
-/

namespace A125976.P4146949858517481242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126290 (A126313 (A126313 (A069888 (A069888 n).toNat).toNat).toNat).toNat

end

end A125976.P4146949858517481242

/-! ## A125976.P5251424391568447514

`A125980(A125977(A125977(A125977(A125978(n)))))`
-/

namespace A125976.P5251424391568447514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125980 (A125977 (A125977 (A125977 (A125978 n).toNat).toNat).toNat).toNat

end

end A125976.P5251424391568447514

/-!
# A125977: Signature-permutation of a Catalan automorphism: composition of A057163 and A125976.

The programs for A125977, there is no canonical definition to state claims against.
-/

/-! ## A125977.P14276463016053427050

`A057163(A125976(n))`
-/

namespace A125977.P14276463016053427050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125976 n).toNat

end

end A125977.P14276463016053427050

/-! ## A125977.P16788471902786414821

`A057506(A125976(A057164(n)))`
-/

namespace A125977.P16788471902786414821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A125976 (A057164 n).toNat).toNat

end

end A125977.P16788471902786414821

/-! ## A125977.P16520368521922398387

`A057506(A125979(n))`
-/

namespace A125977.P16520368521922398387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A125979 n).toNat

end

end A125977.P16520368521922398387

/-! ## A125977.P4404600849092020724

`fo[A125978(n)]`
-/

namespace A125977.P4404600849092020724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125978 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125977.P4404600849092020724

/-! ## A125977.P16260845477436687009

`A071661(A125978(A071661(A125978(A071661(n)))))`
-/

namespace A125977.P16260845477436687009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071661 (A125978 (A071661 (A125978 (A071661 n).toNat).toNat).toNat).toNat

end

end A125977.P16260845477436687009

/-! ## A125977.P4358274116614996207

`A071666(A125978(A071666(A125978(A071666(n)))))`
-/

namespace A125977.P4358274116614996207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071666 (A125978 (A071666 (A125978 (A071666 n).toNat).toNat).toNat).toNat

end

end A125977.P4358274116614996207

/-! ## A125977.P10797837597483523204

`A125980(A057163(n))`
-/

namespace A125977.P10797837597483523204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125980 (A057163 n).toNat

end

end A125977.P10797837597483523204

/-! ## A125977.P4552571434565372334

`A069787(A125980(A057164(A126320(n))))`
-/

namespace A125977.P4552571434565372334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069787 (A125980 (A057164 (A126320 n).toNat).toNat).toNat

end

end A125977.P4552571434565372334

/-!
# A125978: Signature-permutation of a Catalan automorphism: composition of A125976 and A057163.

The programs for A125978, there is no canonical definition to state claims against.
-/

/-! ## A125978.P14005731875318860502

`fo[A125977(n)]`
-/

namespace A125978.P14005731875318860502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125977 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125978.P14005731875318860502

/-! ## A125978.P10046442460087880466

`A125976(A057163(n))`
-/

namespace A125978.P10046442460087880466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125976 (A057163 n).toNat

end

end A125978.P10046442460087880466

/-! ## A125978.P9137556242610514417

`A057505(A125977(A057505(n)))`
-/

namespace A125978.P9137556242610514417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057505 (A125977 (A057505 n).toNat).toNat

end

end A125978.P9137556242610514417

/-! ## A125978.P5169634973173958116

`A071669(A125977(A071662(A071662(n))))`
-/

namespace A125978.P5169634973173958116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071669 (A125977 (A071662 (A071662 n).toNat).toNat).toNat

end

end A125978.P5169634973173958116

/-! ## A125978.P12419280588594518374

`A069772(A126313(A125977(A125976(n))))`
-/

namespace A125978.P12419280588594518374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A126313 (A125977 (A125976 n).toNat).toNat).toNat

end

end A125978.P12419280588594518374

/-! ## A125978.P2569439084990119064

`A057163(A125977(A057163(n)*A057427(n)))`
-/

namespace A125978.P2569439084990119064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125977 (A057163 n * A057427 n).toNat).toNat

end

end A125978.P2569439084990119064

/-! ## A125978.P9170997419031751820

`A071662(A071662(A125977(A071665(A071661(n)))))`
-/

namespace A125978.P9170997419031751820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071662 (A071662 (A125977 (A071665 (A071661 n).toNat).toNat).toNat).toNat

end

end A125978.P9170997419031751820

/-! ## A125978.P145918130469721160

`A071665(A125977(A071665(A125977(A071665(n)))))`
-/

namespace A125978.P145918130469721160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071665 (A125977 (A071665 (A125977 (A071665 n).toNat).toNat).toNat).toNat

end

end A125978.P145918130469721160

/-! ## A125978.P6345885869956561891

`A057163(A125980(n))`
-/

namespace A125978.P6345885869956561891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125980 n).toNat

end

end A125978.P6345885869956561891

/-! ## A125978.P13748932810770805152

`A125979(A057505(n))`
-/

namespace A125978.P13748932810770805152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125979 (A057505 n).toNat

end

end A125978.P13748932810770805152

/-!
# A125979: Signature-permutation of a Catalan automorphism: composition of A125976 and A057164.

The programs for A125979, there is no canonical definition to state claims against.
-/

/-! ## A125979.P13471519348824102827

`A125976(A057164(n))`
-/

namespace A125979.P13471519348824102827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125976 (A057164 n).toNat

end

end A125979.P13471519348824102827

/-! ## A125979.P394570765523846835

`A057505(A125977(n))`
-/

namespace A125979.P394570765523846835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057505 (A125977 n).toNat

end

end A125979.P394570765523846835

/-! ## A125979.P286184592370143699

`A069771(A126313(n))`
-/

namespace A125979.P286184592370143699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069771 (A126313 n).toNat

end

end A125979.P286184592370143699

/-! ## A125979.P1749460665547241959

`A069772(A126315(n))`
-/

namespace A125979.P1749460665547241959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069772 (A126315 n).toNat

end

end A125979.P1749460665547241959

/-! ## A125979.P18107428789169012531

`A126316(A069772(n))`
-/

namespace A125979.P18107428789169012531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126316 (A069772 n).toNat

end

end A125979.P18107428789169012531

/-! ## A125979.P5715081279679084181

`A057163(A125977(A057163(A057506(n))))`
-/

namespace A125979.P5715081279679084181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125977 (A057163 (A057506 n).toNat).toNat).toNat

end

end A125979.P5715081279679084181

/-! ## A125979.P6839088470651761932

`A126314(A069771(n))`
-/

namespace A125979.P6839088470651761932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126314 (A069771 n).toNat

end

end A125979.P6839088470651761932

/-! ## A125979.P13710815888993001189

`A126313(A125976(A126290(A125976(A126316(n)))))`
-/

namespace A125979.P13710815888993001189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126313 (A125976 (A126290 (A125976 (A126316 n).toNat).toNat).toNat).toNat

end

end A125979.P13710815888993001189

/-! ## A125979.P5705218745445664877

`A125978(A057506(n))`
-/

namespace A125979.P5705218745445664877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125978 (A057506 n).toNat

end

end A125979.P5705218745445664877

/-! ## A125979.P10797803696551114699

`A126315(A126314(A125976(n)))`
-/

namespace A125979.P10797803696551114699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126315 (A126314 (A125976 n).toNat).toNat

end

end A125979.P10797803696551114699

/-!
# A125980: Signature-permutation of a Catalan automorphism: A057163-conjugate of A125976.

The programs for A125980, there is no canonical definition to state claims against.
-/

/-! ## A125980.P451652278292681482

`A125977(A057163(n))`
-/

namespace A125980.P451652278292681482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125977 (A057163 n).toNat

end

end A125980.P451652278292681482

/-! ## A125980.P9954147888994415769

`A057163(A125978(n))`
-/

namespace A125980.P9954147888994415769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125978 n).toNat

end

end A125980.P9954147888994415769

/-! ## A125980.P4277403424278699810

`A057164(A057505(A125978(2*n-n)))`
-/

namespace A125980.P4277403424278699810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A057505 (A125978 (2 * n - n)).toNat).toNat

end

end A125980.P4277403424278699810

/-! ## A125980.P10404555897416085667

`A057506(A125976(A057505(2*n-n)))`
-/

namespace A125980.P10404555897416085667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A125976 (A057505 (2 * n - n)).toNat).toNat

end

end A125980.P10404555897416085667

/-!
# A125981: Signature-permutation of Deutsch's 2000 bijection on ordered trees.

The programs for A125981, there is no canonical definition to state claims against.
-/

/-! ## A125981.P5633790110865494724

`fo[A125982(n)]`
-/

namespace A125981.P5633790110865494724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125982 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125981.P5633790110865494724

/-! ## A125981.P4541244526657450114

`A085170(A057505(n))`
-/

namespace A125981.P4541244526657450114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085170 (A057505 n).toNat

end

end A125981.P4541244526657450114

/-! ## A125981.P15252794278093939376

`A057164(A086426(n))`
-/

namespace A125981.P15252794278093939376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A086426 n).toNat

end

end A125981.P15252794278093939376

/-! ## A125981.P17294711023449524795

`A074683(A085171(n))`
-/

namespace A125981.P17294711023449524795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074683 (A085171 n).toNat

end

end A125981.P17294711023449524795

/-! ## A125981.P15613322450892772209

`A086426(A086431(n))`
-/

namespace A125981.P15613322450892772209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086426 (A086431 n).toNat

end

end A125981.P15613322450892772209

/-! ## A125981.P6181682184316498610

`A130922(A057164(n))`
-/

namespace A125981.P6181682184316498610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130922 (A057164 n).toNat

end

end A125981.P6181682184316498610

/-! ## A125981.P16193299445730428657

`A086425(A074683(A074683(A086425(A074683(n)))))`
-/

namespace A125981.P16193299445730428657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086425 (A074683 (A074683 (A086425 (A074683 n).toNat).toNat).toNat).toNat

end

end A125981.P16193299445730428657

/-! ## A125981.P14974097003491662299

`A074684(A086426(A086426(A086426(A086425(n)))))`
-/

namespace A125981.P14974097003491662299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074684 (A086426 (A086426 (A086426 (A086425 n).toNat).toNat).toNat).toNat

end

end A125981.P14974097003491662299

/-! ## A125981.P3593527110486298509

`A082332(A125983(n))`
-/

namespace A125981.P3593527110486298509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082332 (A125983 n).toNat

end

end A125981.P3593527110486298509

/-! ## A125981.P17338089700361049410

`A057163(A125983(A057163(n)))`
-/

namespace A125981.P17338089700361049410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125983 (A057163 n).toNat).toNat

end

end A125981.P17338089700361049410

/-!
# A125982: Signature-permutation of the inverse of Deutsch's 2000 bijection on ordered trees.

The programs for A125982, there is no canonical definition to state claims against.
-/

/-! ## A125982.P12345269885794013247

`fo[A125981(n)]`
-/

namespace A125982.P12345269885794013247
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125981 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125982.P12345269885794013247

/-! ## A125982.P17862125221348666912

`A057506(A085169(n))`
-/

namespace A125982.P17862125221348666912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A085169 n).toNat

end

end A125982.P17862125221348666912

/-! ## A125982.P12592171899623176981

`A086425(A057164(n))`
-/

namespace A125982.P12592171899623176981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086425 (A057164 n).toNat

end

end A125982.P12592171899623176981

/-! ## A125982.P9144622154687720938

`A085172(A074684(n))`
-/

namespace A125982.P9144622154687720938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085172 (A074684 n).toNat

end

end A125982.P9144622154687720938

/-! ## A125982.P9134341582527146255

`A086431(A086425(n))`
-/

namespace A125982.P9134341582527146255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086431 (A086425 n).toNat

end

end A125982.P9134341582527146255

/-! ## A125982.P4667055002620057280

`A057164(A130921(n))`
-/

namespace A125982.P4667055002620057280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057164 (A130921 n).toNat

end

end A125982.P4667055002620057280

/-! ## A125982.P13801271354062189285

`A074684(A086426(A074684(A074684(A086426(n)))))`
-/

namespace A125982.P13801271354062189285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074684 (A086426 (A074684 (A074684 (A086426 n).toNat).toNat).toNat).toNat

end

end A125982.P13801271354062189285

/-! ## A125982.P3476996661953286015

`A127292(A127289(A074684(A127292(A127289(n)))))`
-/

namespace A125982.P3476996661953286015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127292 (A127289 (A074684 (A127292 (A127289 n).toNat).toNat).toNat).toNat

end

end A125982.P3476996661953286015

/-! ## A125982.P5216727235532062

`A074683(A130921(A130921(A130921(A130922(n)))))`
-/

namespace A125982.P5216727235532062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074683 (A130921 (A130921 (A130921 (A130922 n).toNat).toNat).toNat).toNat

end

end A125982.P5216727235532062

/-! ## A125982.P6632494607045814107

`A125984(A082331(n))`
-/

namespace A125982.P6632494607045814107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125984 (A082331 n).toNat

end

end A125982.P6632494607045814107

/-!
# A125983: Signature-permutation of a Catalan automorphism: A057163-conjugate of A125981.

The programs for A125983, there is no canonical definition to state claims against.
-/

/-! ## A125983.P13123693883615054147

`A082331(A125981(n))`
-/

namespace A125983.P13123693883615054147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082331 (A125981 n).toNat

end

end A125983.P13123693883615054147

/-! ## A125983.P16675723142568291500

`A057163(A125981(A057163(n)))`
-/

namespace A125983.P16675723142568291500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125981 (A057163 n).toNat).toNat

end

end A125983.P16675723142568291500

/-! ## A125983.P15350630419590152441

`A086431(A086427(A057501(A086426(n))))`
-/

namespace A125983.P15350630419590152441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086431 (A086427 (A057501 (A086426 n).toNat).toNat).toNat

end

end A125983.P15350630419590152441

/-! ## A125983.P11995077156038176527

`A086428(A086431(A086426(A086429(A086428(n)))))`
-/

namespace A125983.P11995077156038176527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086428 (A086431 (A086426 (A086429 (A086428 n).toNat).toNat).toNat).toNat

end

end A125983.P11995077156038176527

/-! ## A125983.P11609410361819071094

`fo[A125984(n)]`
-/

namespace A125983.P11609410361819071094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125984 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125983.P11609410361819071094

/-!
# A125984: Signature-permutation of a Catalan automorphism: A057163-conjugate of A125982.

The programs for A125984, there is no canonical definition to state claims against.
-/

/-! ## A125984.P12175341732915705515

`A125982(A082332(n))`
-/

namespace A125984.P12175341732915705515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125982 (A082332 n).toNat

end

end A125984.P12175341732915705515

/-! ## A125984.P11859105388756607101

`A057163(A125982(A057163(n)))`
-/

namespace A125984.P11859105388756607101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (A125982 (A057163 n).toNat).toNat

end

end A125984.P11859105388756607101

/-! ## A125984.P10585115046210218687

`A086428(A086425(A086431(A086427(n))))`
-/

namespace A125984.P10585115046210218687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086428 (A086425 (A086431 (A086427 n).toNat).toNat).toNat

end

end A125984.P10585115046210218687

/-! ## A125984.P17707902395932890530

`fo[A125983(n)]`
-/

namespace A125984.P17707902395932890530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125983 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125984.P17707902395932890530

/-!
# A125985: Signature-permutation of Vaillé's 1997 bijection on 'bridges' (Dyck paths).

The programs for A125985, there is no canonical definition to state claims against.
-/

/-! ## A125985.P15149896966578029796

`fo[A125986(n)]`
-/

namespace A125985.P15149896966578029796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125986 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125985.P15149896966578029796

/-! ## A125985.P4402395831803979977

`A125986(A125987(n))`
-/

namespace A125985.P4402395831803979977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125986 (A125987 n).toNat

end

end A125985.P4402395831803979977

/-! ## A125985.P2312110115592021826

`A072088(A057505(n))`
-/

namespace A125985.P2312110115592021826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (A057505 n).toNat

end

end A125985.P2312110115592021826

/-! ## A125985.P3698482088420418816

`A072089(A057505(n)%A151897(2*(n+1)))`
-/

namespace A125985.P3698482088420418816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072089 (Int.tmod (A057505 n) (A151897 (2 * (n + 1)))).toNat

end

end A125985.P3698482088420418816

/-!
# A125986: Signature-permutation of the inverse of Vaillé's 1997 bijection on Dyck paths.

The programs for A125986, there is no canonical definition to state claims against.
-/

/-! ## A125986.P16685640243329093473

`fo[A125985(n)]`
-/

namespace A125986.P16685640243329093473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125985 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125986.P16685640243329093473

/-! ## A125986.P13836854416493706456

`A057506(A072089(n))`
-/

namespace A125986.P13836854416493706456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A072089 n).toNat

end

end A125986.P13836854416493706456

/-! ## A125986.P15841709163241030370

`A057163(A057164(A072089(n))%A057548(n))`
-/

namespace A125986.P15841709163241030370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057163 (Int.tmod (A057164 (A072089 n).toNat) (A057548 n)).toNat

end

end A125986.P15841709163241030370

/-! ## A125986.P4931689120948004667

`A125985(A125988(n))`
-/

namespace A125986.P4931689120948004667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125985 (A125988 n).toNat

end

end A125986.P4931689120948004667

/-!
# A125987: Signature-permutation of the square of Vaillé's 1997 bijection on Dyck paths.

The programs for A125987, there is no canonical definition to state claims against.
-/

/-! ## A125987.P15537861925856481764

`A125985(A125985(n))`
-/

namespace A125987.P15537861925856481764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125985 (A125985 n).toNat

end

end A125987.P15537861925856481764

/-! ## A125987.P1485479440483232206

`fo[A125986(A125986(n))]`
-/

namespace A125987.P1485479440483232206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125986 (A125986 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125987.P1485479440483232206

/-! ## A125987.P13014463134227012941

`fo[A125988(n)]`
-/

namespace A125987.P13014463134227012941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125988 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125987.P13014463134227012941

/-! ## A125987.P4165313650425236119

`A072088(A071661(n)%A080292(n))`
-/

namespace A125987.P4165313650425236119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072088 (Int.tmod (A071661 n) (A080292 n)).toNat

end

end A125987.P4165313650425236119

/-!
# A125988: Signature-permutation of the square of A125986.

The programs for A125988, there is no canonical definition to state claims against.
-/

/-! ## A125988.P10818497752955069350

`A125986(A125986(n))`
-/

namespace A125988.P10818497752955069350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125986 (A125986 n).toNat

end

end A125988.P10818497752955069350

/-! ## A125988.P2068202807232673355

`fo[A125985(A125985(n))]`
-/

namespace A125988.P2068202807232673355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125985 (A125985 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125988.P2068202807232673355

/-! ## A125988.P3708952209737359547

`fo[A125987(n)]`
-/

namespace A125988.P3708952209737359547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125987 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A125988.P3708952209737359547

/-! ## A125988.P13124407439135936096

`A073199(n)+A025469(A008862(n))`
-/

namespace A125988.P13124407439135936096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073199 n + A025469 (A008862 n).toNat

end

end A125988.P13124407439135936096

/-! ## A125988.P13577418755527025665

`A254379(A005043(n))+A073199(n)`
-/

namespace A125988.P13577418755527025665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254379 (A005043 n).toNat + A073199 n

end

end A125988.P13577418755527025665

/-!
# A125989: Sum of heights of 10's in binary expansion of n.

The programs for A125989, there is no canonical definition to state claims against.
-/

/-! ## A125989.P4058027276823964474

`A023416(n)-a(A035327(n))` with `a(0)=0`
-/

namespace A125989.P4058027276823964474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A023416 n - a (A035327 n).toNat

end

end A125989.P4058027276823964474

/-! ## A125989.P15154951443460757562

`A080791(n)-a(A035327(n))` with `a(0)=0`
-/

namespace A125989.P15154951443460757562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A080791 n - a (A035327 n).toNat

end

end A125989.P15154951443460757562

/-! ## A125989.P852107225522226067

`A286552(n)-A003557(A022169(n))`
-/

namespace A125989.P852107225522226067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286552 n - A003557 (A022169 n).toNat

end

end A125989.P852107225522226067

/-! ## A125989.P16601799878070758828

`A286552(n)-A124778(A046741(n))`
-/

namespace A125989.P16601799878070758828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286552 n - A124778 (A046741 n).toNat

end

end A125989.P16601799878070758828

/-! ## A125989.P12262060518860644505

`A286552(n)-A167230(A022166(n))`
-/

namespace A125989.P12262060518860644505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286552 n - A167230 (A022166 n).toNat

end

end A125989.P12262060518860644505

/-!
# A125991: A106486-encodings of combinatorial games with zero value.

The programs for A125991, there is no canonical definition to state claims against.
-/

/-! ## A125991.P1630768271237809343

`A079599(eq[n, and(9, n)+n])`
-/

namespace A125991.P1630768271237809343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 9 n + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079599 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A125991.P1630768271237809343

/-! ## A125991.P8910548048136824357

`filter[A079599(n), A320006(#)]`
-/

namespace A125991.P8910548048136824357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079599 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A320006 (f1 j).toNat = 1) n)

end

end A125991.P8910548048136824357

/-! ## A125991.P10445372591355577580

`filter[A126001(n+1), A236677(#)]`
-/

namespace A125991.P10445372591355577580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126001 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A236677 (f1 j).toNat = 1) n)

end

end A125991.P10445372591355577580

/-! ## A125991.P9976291487640337332

`∩[A079599(n), A126001(n+1)]`
-/

namespace A125991.P9976291487640337332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079599 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126001 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A125991.P9976291487640337332

/-! ## A125991.P1024384628763159403

`A126000(∑[n]+1)`
-/

namespace A125991.P1024384628763159403
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126000 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A125991.P1024384628763159403

/-!
# A125992: A106486-encodings of combinatorial games with value 1.

The programs for A125992, there is no canonical definition to state claims against.
-/

/-! ## A125992.P9446602145481140983

`A125997(n+1)-8`
-/

namespace A125992.P9446602145481140983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125997 (n + 1) - 8

end

end A125992.P9446602145481140983

/-! ## A125992.P12883438139407681711

`xor(8, A125997(A000027(n+1)))`
-/

namespace A125992.P12883438139407681711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 8 (A125997 (A000027 (n + 1)).toNat)

end

end A125992.P12883438139407681711

/-! ## A125992.P6236928450844969230

`and(A098808(n), A125997(n+1))`
-/

namespace A125992.P6236928450844969230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A098808 n) (A125997 (n + 1))

end

end A125992.P6236928450844969230

/-! ## A125992.P3337944037036559604

`A004449(A125997(n+1))`
-/

namespace A125992.P3337944037036559604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004449 (A125997 (n + 1)).toNat

end

end A125992.P3337944037036559604

/-! ## A125992.P15860509381393526372

`A126000(∑[n+1]+2)`
-/

namespace A125992.P15860509381393526372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126000 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A125992.P15860509381393526372

/-!
# A125993: A106486-encodings of combinatorial games with value -1.

The programs for A125993, there is no canonical definition to state claims against.
-/

/-! ## A125993.P12385546642686858927

`A062880(record[or(5, n)-4])`
-/

namespace A125993.P12385546642686858927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 5 n : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062880 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A125993.P12385546642686858927

/-! ## A125993.P10188057486167147219

`A145849(or(1, n)+n)+1`
-/

namespace A125993.P10188057486167147219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145849 (Nat.lor 1 n + n) + 1

end

end A125993.P10188057486167147219

/-! ## A125993.P11693450847198505347

`A126000(A167614(n+1))`
-/

namespace A125993.P11693450847198505347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126000 (A167614 (n + 1)).toNat

end

end A125993.P11693450847198505347

/-!
# A125994: A106486-encodings of combinatorial games equivalent to game {0|0}.

The programs for A125994, there is no canonical definition to state claims against.
-/

/-! ## A125994.P15400070881648810335

`A125991(A126007(n)+1)+3`
-/

namespace A125994.P15400070881648810335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125991 (A126007 n + 1).toNat + 3

end

end A125994.P15400070881648810335

/-! ## A125994.P2066681114667669512

`A126000(∑[n+3]+7)`
-/

namespace A125994.P2066681114667669512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126000 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A125994.P2066681114667669512

/-!
# A125995: A106486-encodings of combinatorial games with value 2.

The programs for A125995, there is no canonical definition to state claims against.
-/

/-! ## A125995.P7311099365115903120

`record[A063694(A125998(n+1))]`
-/

namespace A125995.P7311099365115903120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063694 (A125998 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A125995.P7311099365115903120

/-! ## A125995.P15400603510578082460

`record[A071992(A125998(n+1)-8)]`
-/

namespace A125995.P15400603510578082460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071992 (A125998 (n + 1) - 8).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A125995.P15400603510578082460

/-!
# A125996: A106486-encodings of combinatorial games equivalent to game {1|0}.

The programs for A125996, there is no canonical definition to state claims against.
-/

/-! ## A125996.P17127247257014048867

`eq[95, or(89, n)]`
-/

namespace A125996.P17127247257014048867
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  95

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 89 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A125996.P17127247257014048867

/-! ## A125996.P15590141853046663250

`record[95-xor(89, n)]`
-/

namespace A125996.P15590141853046663250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  95 - (Nat.xor 89 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A125996.P15590141853046663250

/-! ## A125996.P541730147372713625

`eq[6, and(38, A118759(n))]`
-/

namespace A125996.P541730147372713625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 38 (A118759 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A125996.P541730147372713625

/-! ## A125996.P4728958903255053062

`eq[and(89, n), A004447(n)]`
-/

namespace A125996.P4728958903255053062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 89 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004447 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A125996.P4728958903255053062

/-! ## A125996.P17164215787079274902

`eq[6, A126012(n)]`
-/

namespace A125996.P17164215787079274902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126012 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A125996.P17164215787079274902

/-!
# A125997: A106486-encodings of combinatorial games equivalent to game {0|1}.

The programs for A125997, there is no canonical definition to state claims against.
-/

/-! ## A125997.P16770880618998375278

`A125992(n+1)+8`
-/

namespace A125997.P16770880618998375278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125992 (n + 1) + 8

end

end A125997.P16770880618998375278

/-! ## A125997.P4613686792729877168

`or(8, A125992(ϕ²-(ϕ-n)))`
-/

namespace A125997.P4613686792729877168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 8 (A125992 (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - (Real.goldenRatio - (n : ℝ)))).toNat)

end

end A125997.P4613686792729877168

/-! ## A125997.P11240257714094707276

`A004449(A125992(n+1))`
-/

namespace A125997.P11240257714094707276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004449 (A125992 (n + 1)).toNat

end

end A125997.P11240257714094707276

/-! ## A125997.P15515443592962188264

`A125998(Δ[n²])-3`
-/

namespace A125997.P15515443592962188264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125998 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 3

end

end A125997.P15515443592962188264

/-! ## A125997.P15080621022101672786

`record[xor(5, A125998(n+1))]`
-/

namespace A125997.P15080621022101672786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 5 (A125998 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A125997.P15080621022101672786

/-!
# A125998: A106486-encodings of combinatorial games equivalent to game {1|1}.

The programs for A125998, there is no canonical definition to state claims against.
-/

/-! ## A125998.P6045737836003452451

`record[xor(10, A125996(n+1))]`
-/

namespace A125998.P6045737836003452451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 10 (A125996 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A125998.P6045737836003452451

/-! ## A125998.P11365156814116196016

`A125996(or(1, n)+n)+6`
-/

namespace A125998.P11365156814116196016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125996 (Nat.lor 1 n + n) + 6

end

end A125998.P11365156814116196016

/-! ## A125998.P542474680689589726

`record[A004449(A125996(n+1)-2)]`
-/

namespace A125998.P542474680689589726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004449 (A125996 (n + 1) - 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A125998.P542474680689589726

/-! ## A125998.P4975288453123704895

`A037462(eq[95, or(89, n)])+2`
-/

namespace A125998.P4975288453123704895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  95

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 89 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037462 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n) + 2

end

end A125998.P4975288453123704895

/-! ## A125998.P15246490354094955626

`A004447(A037462(eq[95, or(89, n)]))`
-/

namespace A125998.P15246490354094955626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  95

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 89 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004447 (A037462 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)).toNat

end

end A125998.P15246490354094955626

/-!
# A125999: Square array A(g,h) = 1 if combinatorial game g has value greater than or equal to that of game h, otherwise 0, listed antidiagonally in order A(0,0), A(1,0), A(0,1), A(2,0), A(1,1), A(0,2), ...

The programs for A125999, there is no canonical definition to state claims against.
-/

/-! ## A125999.P11534964547965706934

`A323621(A349079(n+1))%2`
-/

namespace A125999.P11534964547965706934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323621 (A349079 (n + 1)).toNat) 2

end

end A125999.P11534964547965706934

/-! ## A125999.P1149623243430050890

`A276799(A009766(n+2)*A278497(2*n+3))`
-/

namespace A125999.P1149623243430050890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276799 (A009766 (n + 2) * A278497 (2 * n + 3)).toNat

end

end A125999.P1149623243430050890

/-! ## A125999.P2099359823879282277

`A247227(∑[∑[dr(n+1)%2-n%2]])%2`
-/

namespace A125999.P2099359823879282277
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digitalRoot (n + 1 : ℤ) % 2 : ℕ) : ℤ) - ((n % 2 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247227 (∑ j ∈ Finset.range (n + 1), f1 j).toNat) 2

end

end A125999.P2099359823879282277

/-! ## A125999.P17284676317680250368

`A189028(A159938(n+3))`
-/

namespace A125999.P17284676317680250368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189028 (A159938 (n + 3)).toNat

end

end A125999.P17284676317680250368

/-! ## A125999.P13336623822739483077

`A280457(A378270(n+1)%A321862(2*n+3))`
-/

namespace A125999.P13336623822739483077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280457 (Int.tmod (A378270 (n + 1)) (A321862 (2 * n + 3))).toNat

end

end A125999.P13336623822739483077

