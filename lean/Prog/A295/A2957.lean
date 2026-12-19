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
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B003.C000
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A295700: Numbers that have exactly ten representations as a sum of six positive squares.

The programs for A295700, there is no canonical definition to state claims against.
-/

/-! ## A295700.P11557279375333353722

`eq[10, A025430(n)]`
-/

namespace A295700.P11557279375333353722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025430 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295700.P11557279375333353722

/-! ## A295700.P2896429327749978242

`eq[10, A000177(n)-A000174(n)]`
-/

namespace A295700.P2896429327749978242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000177 n - A000174 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295700.P2896429327749978242

/-! ## A295700.P1464319615677864457

`eq[10, A243148(A184218(n+1)+7)]`
-/

namespace A295700.P1464319615677864457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (A184218 (n + 1) + 7).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295700.P1464319615677864457

/-! ## A295700.P7276713555359149927

`lt[A256277(abs(4-A025430(n)²)+1), 1]`
-/

namespace A295700.P7276713555359149927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256277 (|4 - A025430 n ^ 2| + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A295700.P7276713555359149927

/-! ## A295700.P8152964888257773841

`lt[A212793(n+1), A290081(A025430(n))]`
-/

namespace A295700.P8152964888257773841
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290081 (A025430 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A295700.P8152964888257773841

/-!
# A295704: Number of equivalence classes of 132-avoiding permutations of [n], where two permutations are equivalent if they have the same set of pure descents.

The programs for A295704, there is no canonical definition to state claims against.
-/

/-! ## A295704.P18096680884032875112

`A096182(A318910(n))`
-/

namespace A295704.P18096680884032875112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096182 (A318910 n).toNat

end

end A295704.P18096680884032875112

/-! ## A295704.P7371427386131312859

`Δ[A038567(n*A030266(n))]`
-/

namespace A295704.P7371427386131312859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038567 ((n : ℤ) * A030266 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295704.P7371427386131312859

/-! ## A295704.P9534179150214517188

`round(sqrt(1+A024899(A001764(n))))`
-/

namespace A295704.P9534179150214517188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (1 + A024899 (A001764 n).toNat : ℝ))

end

end A295704.P9534179150214517188

/-!
# A295705: The first of a pair of alternate primes the difference between which is twice a prime.

The programs for A295705, the canonical program `A295705.P1140010899799709872` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295705 has offset 1).

The definition of A295705 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3154 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295705.P13166880832641386591

`record[A065091(n+1)/A001222(A052288(n+1))]`
-/

namespace A295705.P13166880832641386591
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065091 (n + 1) : ℚ) / (A001222 (A052288 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295705.P13166880832641386591

namespace A295705

/-- `record[A065091(n+1)/A001222(A052288(n+1))]` -/
def P13166880832641386591.Spec : Prop :=
  ∀ n, P13166880832641386591.a n = (A295705 (n + 1) : ℚ)

end A295705

/-! ## A295705.P1140010899799709872

`p?[A000040(n+2)*A001222(A052288(n+1))]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A295705

/-- `p?[A000040(n+2)*A001222(A052288(n+1))]` -/
def P1140010899799709872.Spec : Prop :=
  ∀ n, P1140010899799709872.a n = A295705 (n + 1)

theorem P1140010899799709872.correct : P1140010899799709872.Spec := by
  intro n
  simp only [A295705, Nat.add_sub_cancel]

end A295705

/-! ## A295705.P5716824914332434453

`eq[A001222(A105161(n)), A053204(n)]`
-/

namespace A295705.P5716824914332434453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A105161 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053204 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295705.P5716824914332434453

namespace A295705

/-- `eq[A001222(A105161(n)), A053204(n)]` -/
def P5716824914332434453.Spec : Prop :=
  ∀ n, (P5716824914332434453.a n : ℤ) = A295705 (n + 1)

end A295705

/-! ## A295705.P1368863295024415274

`p?[A117358(A001748(n+1)*A031131(n+1))]`
-/

namespace A295705.P1368863295024415274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117358 (A001748 (n + 1) * A031131 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A295705.P1368863295024415274

namespace A295705

/-- `p?[A117358(A001748(n+1)*A031131(n+1))]` -/
def P1368863295024415274.Spec : Prop :=
  ∀ n, P1368863295024415274.a n = A295705 (n + 1)

end A295705

/-! ## A295705.P6722498179141903742

`record[A014673(A052288(n+1)*A065091(n+1))]`
-/

namespace A295705.P6722498179141903742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A052288 (n + 1) * A065091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295705.P6722498179141903742

namespace A295705

/-- `record[A014673(A052288(n+1)*A065091(n+1))]` -/
def P6722498179141903742.Spec : Prop :=
  ∀ n, P6722498179141903742.a n = A295705 (n + 1)

end A295705

/-! ## A295705.P17305207056133706854

`p?[A032742(A052288(n+1)*A065091(n+1))]`
-/

namespace A295705.P17305207056133706854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A052288 (n + 1) * A065091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A295705.P17305207056133706854

namespace A295705

/-- `p?[A032742(A052288(n+1)*A065091(n+1))]` -/
def P17305207056133706854.Spec : Prop :=
  ∀ n, P17305207056133706854.a n = A295705 (n + 1)

end A295705

/-! ## A295705.P17007443714026150442

`p?[A117818(A052288(n+1)*A065091(n+1))]`
-/

namespace A295705.P17007443714026150442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117818 (A052288 (n + 1) * A065091 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A295705.P17007443714026150442

namespace A295705

/-- `p?[A117818(A052288(n+1)*A065091(n+1))]` -/
def P17007443714026150442.Spec : Prop :=
  ∀ n, P17007443714026150442.a n = A295705 (n + 1)

end A295705

/-! ## A295705.P16957954731634733077

`eq[A001222(A105161(n)), A152061(n)]`
-/

namespace A295705.P16957954731634733077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A105161 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152061 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A295705.P16957954731634733077

namespace A295705

/-- `eq[A001222(A105161(n)), A152061(n)]` -/
def P16957954731634733077.Spec : Prop :=
  ∀ n, (P16957954731634733077.a n : ℤ) = A295705 (n + 1)

end A295705

/-!
# A295710: Number of n X n 0..1 arrays with each 1 horizontally or vertically adjacent to 0, 1, 2 or 4 1's.

The programs for A295710, there is no canonical definition to state claims against.
-/

/-! ## A295710.P10283727400838453695

`A295716(∑[4*n]+1)`
-/

namespace A295710.P10283727400838453695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295716 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A295710.P10283727400838453695

/-! ## A295710.P7387872549022169799

`record[A003982(n)*A295716(n+1)]`
-/

namespace A295710.P7387872549022169799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A295716 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295710.P7387872549022169799

/-! ## A295710.P13362913139317360743

`record[gcd(A003987(n), A295716(n+1))]`
-/

namespace A295710.P13362913139317360743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A295716 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295710.P13362913139317360743

/-!
# A295711: Number of nX3 0..1 arrays with each 1 horizontally or vertically adjacent to 0, 1, 2 or 4 1s.

The programs for A295711, there is no canonical definition to state claims against.
-/

/-! ## A295711.P7704573545610140000

`A295716(∑[n+2]+4)`
-/

namespace A295711.P7704573545610140000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295716 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A295711.P7704573545610140000

/-!
# A295712: Number of nX4 0..1 arrays with each 1 horizontally or vertically adjacent to 0, 1, 2 or 4 1s.

The programs for A295712, there is no canonical definition to state claims against.
-/

/-! ## A295712.P17244420996662298343

`A295716(A374004(n+1))`
-/

namespace A295712.P17244420996662298343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295716 (A374004 (n + 1)).toNat

end

end A295712.P17244420996662298343

/-! ## A295712.P9429001180438149048

`A295716(A141214(n+1))`
-/

namespace A295712.P9429001180438149048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295716 (A141214 (n + 1)).toNat

end

end A295712.P9429001180438149048

/-!
# A295713: Number of nX5 0..1 arrays with each 1 horizontally or vertically adjacent to 0, 1, 2 or 4 1s.

The programs for A295713, there is no canonical definition to state claims against.
-/

/-! ## A295713.P15446193800218358451

`A295716(A374005(n+1))`
-/

namespace A295713.P15446193800218358451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295716 (A374005 (n + 1)).toNat

end

end A295713.P15446193800218358451

/-!
# A295714: Number of nX6 0..1 arrays with each 1 horizontally or vertically adjacent to 0, 1, 2 or 4 1s.

The programs for A295714, there is no canonical definition to state claims against.
-/

/-! ## A295714.P15254813643095277416

`A295716(A374007(n+1))`
-/

namespace A295714.P15254813643095277416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295716 (A374007 (n + 1)).toNat

end

end A295714.P15254813643095277416

/-!
# A295715: Number of nX7 0..1 arrays with each 1 horizontally or vertically adjacent to 0, 1, 2 or 4 1s.

The programs for A295715, there is no canonical definition to state claims against.
-/

/-! ## A295715.P7404228441903156871

`A295716(A374008(n+1))`
-/

namespace A295715.P7404228441903156871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295716 (A374008 (n + 1)).toNat

end

end A295715.P7404228441903156871

/-!
# A295716: T(n,k)=Number of nXk 0..1 arrays with each 1 horizontally or vertically adjacent to 0, 1, 2 or 4 1s.

The programs for A295716, there is no canonical definition to state claims against.
-/

/-! ## A295716.P14086356782980810139

`A367868(A217153(n+1))+A283130(n+1)`
-/

namespace A295716.P14086356782980810139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367868 (A217153 (n + 1)).toNat + A283130 (n + 1)

end

end A295716.P14086356782980810139

/-!
# A295717: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = 3, a(2) = 5, a(3) = 7.

The programs for A295717, the canonical program `A295717.P13414992717580965932` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295717 has offset 0).

The definition of A295717 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295717.P13414992717580965932`, by `A295717.P13414992717580965932.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295717.P11748782768534877793

`ogf((1+2x-x^2-5x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295717.P11748782768534877793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1, -5] [1, -1, -3, 2, 2] n

end

end A295717.P11748782768534877793

namespace A295717

/-- `ogf((1+2x-x^2-5x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P11748782768534877793.Spec : Prop :=
  ∀ n, P11748782768534877793.a n = A295717 n

/-- Found by the tactic `generating_function`. -/
theorem P11748782768534877793.correct : P11748782768534877793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295717, Nat.add_sub_cancel, A295717.P11748782768534877793.a, A295717.P13414992717580965932.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295717

/-! ## A295717.P13414992717580965932

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=7`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295717

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P13414992717580965932.Spec : Prop :=
  ∀ n, P13414992717580965932.a n = A295717 n

theorem P13414992717580965932.correct : P13414992717580965932.Spec := by
  intro n
  simp only [A295717]

end A295717

/-! ## A295717.P15066635771033186271

`A295723(n)+A295619(n)`
-/

namespace A295717.P15066635771033186271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n + A295619 n

end

end A295717.P15066635771033186271

namespace A295717

/-- `A295723(n)+A295619(n)` -/
def P15066635771033186271.Spec : Prop :=
  ∀ n, P15066635771033186271.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15066635771033186271.correct : P15066635771033186271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P15066635771033186271.a, A295717.P13414992717580965932.a] [A295619, A295619.P12942670421641341551.a, A295723, A295723.P13283734477630448909.a]

end A295717

/-! ## A295717.P11200157846783309697

`A295724(n)+A295718(n)`
-/

namespace A295717.P11200157846783309697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + A295718 n

end

end A295717.P11200157846783309697

namespace A295717

/-- `A295724(n)+A295718(n)` -/
def P11200157846783309697.Spec : Prop :=
  ∀ n, P11200157846783309697.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11200157846783309697.correct : P11200157846783309697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P11200157846783309697.a, A295717.P13414992717580965932.a] [A295718, A295718.P8205418940995138743.a, A295724, A295724.P6874627718881574676.a]

end A295717

/-! ## A295717.P11499260268566046521

`A295729(n)+A164090(n+1)`
-/

namespace A295717.P11499260268566046521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A164090 (n + 1)

end

end A295717.P11499260268566046521

namespace A295717

/-- `A295729(n)+A164090(n+1)` -/
def P11499260268566046521.Spec : Prop :=
  ∀ n, P11499260268566046521.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11499260268566046521.correct : P11499260268566046521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P11499260268566046521.a, A295717.P13414992717580965932.a] [A164090, A164090.P6257059095248151761.a, A295729, A295729.P6866657277444082549.a]

end A295717

/-! ## A295717.P16532935515299844004

`A295856(n)+A164073(n+1)`
-/

namespace A295717.P16532935515299844004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295856 n + A164073 (n + 1)

end

end A295717.P16532935515299844004

namespace A295717

/-- `A295856(n)+A164073(n+1)` -/
def P16532935515299844004.Spec : Prop :=
  ∀ n, P16532935515299844004.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16532935515299844004.correct : P16532935515299844004.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P16532935515299844004.a, A295717.P13414992717580965932.a] [A164073, A164073.P6166109323877883918.a, A295856, A295856.P16363189496221070720.a]

end A295717

/-! ## A295717.P9463534387698089451

`A001060(n)-A097896(n+1)`
-/

namespace A295717.P9463534387698089451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001060 n - A097896 (n + 1)

end

end A295717.P9463534387698089451

namespace A295717

/-- `A001060(n)-A097896(n+1)` -/
def P9463534387698089451.Spec : Prop :=
  ∀ n, P9463534387698089451.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9463534387698089451.correct : P9463534387698089451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P9463534387698089451.a, A295717.P13414992717580965932.a] [A001060, A001060.P18002487221857472297.a, A097896, A097896.P18212603294401441639.a]

end A295717

/-! ## A295717.P7304520722587427066

`A000032(n)+A295727(n)+A000045(n)`
-/

namespace A295717.P7304520722587427066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A295727 n + A000045 n)

end

end A295717.P7304520722587427066

namespace A295717

/-- `A000032(n)+A295727(n)+A000045(n)` -/
def P7304520722587427066.Spec : Prop :=
  ∀ n, P7304520722587427066.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7304520722587427066.correct : P7304520722587427066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P7304520722587427066.a, A295717.P13414992717580965932.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a]

end A295717

/-! ## A295717.P5730674235328146851

`A000032(n)+A295860(n)+A016116(n)`
-/

namespace A295717.P5730674235328146851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (A295860 n + A016116 n)

end

end A295717.P5730674235328146851

namespace A295717

/-- `A000032(n)+A295860(n)+A016116(n)` -/
def P5730674235328146851.Spec : Prop :=
  ∀ n, P5730674235328146851.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5730674235328146851.correct : P5730674235328146851.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P5730674235328146851.a, A295717.P13414992717580965932.a] [A000032, A000032.P8352177345629330861.a, A016116, A016116.P661627231399665482.a, A295860, A295860.P3988941888924118526.a]

end A295717

/-! ## A295717.P8342736654989656552

`A005672(n+1)+A295718(n)+A005672(n)`
-/

namespace A295717.P8342736654989656552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295718 n + A005672 n)

end

end A295717.P8342736654989656552

namespace A295717

/-- `A005672(n+1)+A295718(n)+A005672(n)` -/
def P8342736654989656552.Spec : Prop :=
  ∀ n, P8342736654989656552.a n = A295717 n

end A295717

/-! ## A295717.P57523785851639021

`A000045(n+1)+A295727(n)+A000045(n+1)`
-/

namespace A295717.P57523785851639021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295727 n + A000045 (n + 1))

end

end A295717.P57523785851639021

namespace A295717

/-- `A000045(n+1)+A295727(n)+A000045(n+1)` -/
def P57523785851639021.Spec : Prop :=
  ∀ n, P57523785851639021.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P57523785851639021.correct : P57523785851639021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P57523785851639021.a, A295717.P13414992717580965932.a] [A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a]

end A295717

/-! ## A295717.P4712887221200350176

`A027557(n)-A295733(n)`
-/

namespace A295717.P4712887221200350176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027557 n - A295733 n

end

end A295717.P4712887221200350176

namespace A295717

/-- `A027557(n)-A295733(n)` -/
def P4712887221200350176.Spec : Prop :=
  ∀ n, P4712887221200350176.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4712887221200350176.correct : P4712887221200350176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P4712887221200350176.a, A295717.P13414992717580965932.a] [A027557, A027557.P14274752979935920469.a, A295733, A295733.P3338413264248857186.a]

end A295717

/-! ## A295717.P2276003081668319276

`A295719(n)-A295730(n+1)`
-/

namespace A295717.P2276003081668319276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295719 n - A295730 (n + 1)

end

end A295717.P2276003081668319276

namespace A295717

/-- `A295719(n)-A295730(n+1)` -/
def P2276003081668319276.Spec : Prop :=
  ∀ n, P2276003081668319276.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2276003081668319276.correct : P2276003081668319276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P2276003081668319276.a, A295717.P13414992717580965932.a] [A295719, A295719.P13434384281620773853.a, A295730, A295730.P16489745520247904694.a]

end A295717

/-! ## A295717.P2025651069620446807

`A295719(n)-(A295735(n)+A000045(n))`
-/

namespace A295717.P2025651069620446807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295719 n - (A295735 n + A000045 n)

end

end A295717.P2025651069620446807

namespace A295717

/-- `A295719(n)-(A295735(n)+A000045(n))` -/
def P2025651069620446807.Spec : Prop :=
  ∀ n, P2025651069620446807.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2025651069620446807.correct : P2025651069620446807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P2025651069620446807.a, A295717.P13414992717580965932.a] [A000045, A000045.P11838749114346432762.a, A295719, A295719.P13434384281620773853.a, A295735, A295735.P14099339525112978363.a]

end A295717

/-! ## A295717.P7076310415214919833

`A295719(n)+A295723(n)-∑[A295723(n)]`
-/

namespace A295717.P7076310415214919833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295719 n + (A295723 n - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A295717.P7076310415214919833

namespace A295717

/-- `A295719(n)+A295723(n)-∑[A295723(n)]` -/
def P7076310415214919833.Spec : Prop :=
  ∀ n, P7076310415214919833.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7076310415214919833.correct : P7076310415214919833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P7076310415214919833.f1, A295717.P7076310415214919833.a, A295717.P13414992717580965932.a] [A295719, A295719.P13434384281620773853.a, A295723, A295723.P13283734477630448909.a]

end A295717

/-! ## A295717.P10029872745228860025

`A295735(n+1)+A295718(n)-A295730(n)`
-/

namespace A295717.P10029872745228860025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + (A295718 n - A295730 n)

end

end A295717.P10029872745228860025

namespace A295717

/-- `A295735(n+1)+A295718(n)-A295730(n)` -/
def P10029872745228860025.Spec : Prop :=
  ∀ n, P10029872745228860025.a n = A295717 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10029872745228860025.correct : P10029872745228860025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295717] [A295717.P10029872745228860025.a, A295717.P13414992717580965932.a] [A295718, A295718.P8205418940995138743.a, A295730, A295730.P16489745520247904694.a, A295735, A295735.P14099339525112978363.a]

end A295717

/-!
# A295718: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = 3, a(2) = 4, a(3) = 5.

The programs for A295718, the canonical program `A295718.P8205418940995138743` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295718 has offset 0).

The definition of A295718 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295718.P8205418940995138743`, by `A295718.P8205418940995138743.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295718.P18188312707743120021

`ogf((1+2x-2x^2-6x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295718.P18188312707743120021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2, -6] [1, -1, -3, 2, 2] n

end

end A295718.P18188312707743120021

namespace A295718

/-- `ogf((1+2x-2x^2-6x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P18188312707743120021.Spec : Prop :=
  ∀ n, P18188312707743120021.a n = A295718 n

/-- Found by the tactic `generating_function`. -/
theorem P18188312707743120021.correct : P18188312707743120021.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295718, Nat.add_sub_cancel, A295718.P18188312707743120021.a, A295718.P8205418940995138743.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295718

/-! ## A295718.P8205418940995138743

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=5`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295718

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P8205418940995138743.Spec : Prop :=
  ∀ n, P8205418940995138743.a n = A295718 n

theorem P8205418940995138743.correct : P8205418940995138743.Spec := by
  intro n
  simp only [A295718]

end A295718

/-! ## A295718.P15911738706135266981

`A016116(2+n)-A152163(n)`
-/

namespace A295718.P15911738706135266981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 + n) - A152163 n

end

end A295718.P15911738706135266981

namespace A295718

/-- `A016116(2+n)-A152163(n)` -/
def P15911738706135266981.Spec : Prop :=
  ∀ n, P15911738706135266981.a n = A295718 n

end A295718

/-! ## A295718.P5137737118416781831

`2*A016116(n)-A152163(n)`
-/

namespace A295718.P5137737118416781831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016116 n - A152163 n

end

end A295718.P5137737118416781831

namespace A295718

/-- `2*A016116(n)-A152163(n)` -/
def P5137737118416781831.Spec : Prop :=
  ∀ n, P5137737118416781831.a n = A295718 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5137737118416781831.correct : P5137737118416781831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295718] [A295718.P5137737118416781831.a, A295718.P8205418940995138743.a] [A016116, A016116.P661627231399665482.a, A152163, A152163.P15912959983015136417.a]

end A295718

/-! ## A295718.P16501888823917757942

`A295619(n)+A295619(n)-A000045(n+1)`
-/

namespace A295718.P16501888823917757942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295619 n + (A295619 n - A000045 (n + 1))

end

end A295718.P16501888823917757942

namespace A295718

/-- `A295619(n)+A295619(n)-A000045(n+1)` -/
def P16501888823917757942.Spec : Prop :=
  ∀ n, P16501888823917757942.a n = A295718 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16501888823917757942.correct : P16501888823917757942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295718] [A295718.P16501888823917757942.a, A295718.P8205418940995138743.a] [A000045, A000045.P11838749114346432762.a, A295619, A295619.P12942670421641341551.a]

end A295718

/-! ## A295718.P16146726860548394405

`A295619(n+2)-A000032(n)`
-/

namespace A295718.P16146726860548394405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295619 (n + 2) - A000032 n

end

end A295718.P16146726860548394405

namespace A295718

/-- `A295619(n+2)-A000032(n)` -/
def P16146726860548394405.Spec : Prop :=
  ∀ n, P16146726860548394405.a n = A295718 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16146726860548394405.correct : P16146726860548394405.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295718] [A295718.P16146726860548394405.a, A295718.P8205418940995138743.a] [A000032, A000032.P8352177345629330861.a, A295619, A295619.P12942670421641341551.a]

end A295718

/-! ## A295718.P17327141474577988673

`A000045(n+1)+A295727(n+1)-A295737(n)`
-/

namespace A295718.P17327141474577988673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295727 (n + 1) - A295737 n)

end

end A295718.P17327141474577988673

namespace A295718

/-- `A000045(n+1)+A295727(n+1)-A295737(n)` -/
def P17327141474577988673.Spec : Prop :=
  ∀ n, P17327141474577988673.a n = A295718 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17327141474577988673.correct : P17327141474577988673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295718] [A295718.P17327141474577988673.a, A295718.P8205418940995138743.a] [A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a, A295737, A295737.P8369836296426354131.a]

end A295718

/-! ## A295718.P16502024213456702379

`A295717(n)-A295724(n)`
-/

namespace A295718.P16502024213456702379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295717 n - A295724 n

end

end A295718.P16502024213456702379

namespace A295718

/-- `A295717(n)-A295724(n)` -/
def P16502024213456702379.Spec : Prop :=
  ∀ n, P16502024213456702379.a n = A295718 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16502024213456702379.correct : P16502024213456702379.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295718] [A295718.P16502024213456702379.a, A295718.P8205418940995138743.a] [A295717, A295717.P13414992717580965932.a, A295724, A295724.P6874627718881574676.a]

end A295718

/-! ## A295718.P9253073250824939327

`A295717(n)-(A005672(n+1)+A005672(n))`
-/

namespace A295718.P9253073250824939327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295717 n - (A005672 (n + 1) + A005672 n)

end

end A295718.P9253073250824939327

namespace A295718

/-- `A295717(n)-(A005672(n+1)+A005672(n))` -/
def P9253073250824939327.Spec : Prop :=
  ∀ n, P9253073250824939327.a n = A295718 n

end A295718

/-! ## A295718.P4668858481012046936

`A295723(n)+A000045(n+1)-A295735(n)`
-/

namespace A295718.P4668858481012046936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n + A000045 (n + 1) - A295735 n

end

end A295718.P4668858481012046936

namespace A295718

/-- `A295723(n)+A000045(n+1)-A295735(n)` -/
def P4668858481012046936.Spec : Prop :=
  ∀ n, P4668858481012046936.a n = A295718 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4668858481012046936.correct : P4668858481012046936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295718] [A295718.P4668858481012046936.a, A295718.P8205418940995138743.a] [A000045, A000045.P11838749114346432762.a, A295723, A295723.P13283734477630448909.a, A295735, A295735.P14099339525112978363.a]

end A295718

/-!
# A295719: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = 3, a(2) = 6, a(3) = 10.

The programs for A295719, the canonical program `A295719.P13434384281620773853` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295719 has offset 0).

The definition of A295719 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295719.P13434384281620773853`, by `A295719.P13434384281620773853.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295719.P16542171658847571180

`ogf((1+2x-3x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295719.P16542171658847571180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, -3] [1, -1, -3, 2, 2] n

end

end A295719.P16542171658847571180

namespace A295719

/-- `ogf((1+2x-3x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P16542171658847571180.Spec : Prop :=
  ∀ n, P16542171658847571180.a n = A295719 n

/-- Found by the tactic `generating_function`. -/
theorem P16542171658847571180.correct : P16542171658847571180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295719, Nat.add_sub_cancel, A295719.P16542171658847571180.a, A295719.P13434384281620773853.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295719

/-! ## A295719.P13434384281620773853

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=3, a(2)=6, a(3)=10`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295719

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P13434384281620773853.Spec : Prop :=
  ∀ n, P13434384281620773853.a n = A295719 n

theorem P13434384281620773853.correct : P13434384281620773853.Spec := by
  intro n
  simp only [A295719]

end A295719

/-! ## A295719.P3954332034528612629

`2*(A006355(n)+a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A295719.P3954332034528612629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * (A006355 n + a (n - 2))

end

end A295719.P3954332034528612629

namespace A295719

/-- `2*(A006355(n)+a(n-2))` -/
def P3954332034528612629.Spec : Prop :=
  ∀ n, P3954332034528612629.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3954332034528612629.correct : P3954332034528612629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P3954332034528612629.a, A295719.P13434384281620773853.a] [A006355, A006355.P1385237304681338080.a]

end A295719

/-! ## A295719.P8095271592313595586

`A295726(n)+A000285(n)`
-/

namespace A295719.P8095271592313595586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295726 n + A000285 n

end

end A295719.P8095271592313595586

namespace A295719

/-- `A295726(n)+A000285(n)` -/
def P8095271592313595586.Spec : Prop :=
  ∀ n, P8095271592313595586.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8095271592313595586.correct : P8095271592313595586.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P8095271592313595586.a, A295719.P13434384281620773853.a] [A000285, A000285.P4375140302630972773.a, A295726, A295726.P14168090925821926102.a]

end A295719

/-! ## A295719.P8966580171663327618

`A295857(n)+A000032(n+1)`
-/

namespace A295719.P8966580171663327618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n + A000032 (n + 1)

end

end A295719.P8966580171663327618

namespace A295719

/-- `A295857(n)+A000032(n+1)` -/
def P8966580171663327618.Spec : Prop :=
  ∀ n, P8966580171663327618.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8966580171663327618.correct : P8966580171663327618.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P8966580171663327618.a, A295719.P13434384281620773853.a] [A000032, A000032.P8352177345629330861.a, A295857, A295857.P1054551064563261168.a]

end A295719

/-! ## A295719.P10154802324938474680

`A295857(n)+A000204(n+1)`
-/

namespace A295719.P10154802324938474680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n + A000204 (n + 1)

end

end A295719.P10154802324938474680

namespace A295719

/-- `A295857(n)+A000204(n+1)` -/
def P10154802324938474680.Spec : Prop :=
  ∀ n, P10154802324938474680.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10154802324938474680.correct : P10154802324938474680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P10154802324938474680.a, A295719.P13434384281620773853.a] [A000204, A000204.P16665566879852712575.a, A295857, A295857.P1054551064563261168.a]

end A295719

/-! ## A295719.P9239066915215872921

`A295730(n+1)+A295717(n)`
-/

namespace A295719.P9239066915215872921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + A295717 n

end

end A295719.P9239066915215872921

namespace A295719

/-- `A295730(n+1)+A295717(n)` -/
def P9239066915215872921.Spec : Prop :=
  ∀ n, P9239066915215872921.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9239066915215872921.correct : P9239066915215872921.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P9239066915215872921.a, A295719.P13434384281620773853.a] [A295717, A295717.P13414992717580965932.a, A295730, A295730.P16489745520247904694.a]

end A295719

/-! ## A295719.P6621304646324774570

`A391682(n+1)+A295723(n)`
-/

namespace A295719.P6621304646324774570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391682 (n + 1) + A295723 n

end

end A295719.P6621304646324774570

namespace A295719

/-- `A391682(n+1)+A295723(n)` -/
def P6621304646324774570.Spec : Prop :=
  ∀ n, P6621304646324774570.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6621304646324774570.correct : P6621304646324774570.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P6621304646324774570.a, A295719.P13434384281620773853.a] [A295723, A295723.P13283734477630448909.a, A391682, A391682.P17425857161429332564.a]

end A295719

/-! ## A295719.P4859519127347974064

`A295735(n)+A295717(n)+A000045(n)`
-/

namespace A295719.P4859519127347974064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295717 n + A000045 n

end

end A295719.P4859519127347974064

namespace A295719

/-- `A295735(n)+A295717(n)+A000045(n)` -/
def P4859519127347974064.Spec : Prop :=
  ∀ n, P4859519127347974064.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4859519127347974064.correct : P4859519127347974064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P4859519127347974064.a, A295719.P13434384281620773853.a] [A000045, A000045.P11838749114346432762.a, A295717, A295717.P13414992717580965932.a, A295735, A295735.P14099339525112978363.a]

end A295719

/-! ## A295719.P9193002611699975099

`A295732(n)+A295718(n)+A079284(n)`
-/

namespace A295719.P9193002611699975099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 n + A295718 n + A079284 n

end

end A295719.P9193002611699975099

namespace A295719

/-- `A295732(n)+A295718(n)+A079284(n)` -/
def P9193002611699975099.Spec : Prop :=
  ∀ n, P9193002611699975099.a n = A295719 n

end A295719

/-! ## A295719.P10617062947165171330

`A000032(n+1)+A295726(n)+A000045(n)`
-/

namespace A295719.P10617062947165171330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + (A295726 n + A000045 n)

end

end A295719.P10617062947165171330

namespace A295719

/-- `A000032(n+1)+A295726(n)+A000045(n)` -/
def P10617062947165171330.Spec : Prop :=
  ∀ n, P10617062947165171330.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10617062947165171330.correct : P10617062947165171330.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P10617062947165171330.a, A295719.P13434384281620773853.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295726, A295726.P14168090925821926102.a]

end A295719

/-! ## A295719.P8177885996079381753

`A295730(n+1)+A295724(n)+A295718(n)`
-/

namespace A295719.P8177885996079381753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295724 n + A295718 n)

end

end A295719.P8177885996079381753

namespace A295719

/-- `A295730(n+1)+A295724(n)+A295718(n)` -/
def P8177885996079381753.Spec : Prop :=
  ∀ n, P8177885996079381753.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8177885996079381753.correct : P8177885996079381753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P8177885996079381753.a, A295719.P13434384281620773853.a] [A295718, A295718.P8205418940995138743.a, A295724, A295724.P6874627718881574676.a, A295730, A295730.P16489745520247904694.a]

end A295719

/-! ## A295719.P7367145896419635731

`A295728(n+1)+A295728(n)+A295718(n)`
-/

namespace A295719.P7367145896419635731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) + (A295728 n + A295718 n)

end

end A295719.P7367145896419635731

namespace A295719

/-- `A295728(n+1)+A295728(n)+A295718(n)` -/
def P7367145896419635731.Spec : Prop :=
  ∀ n, P7367145896419635731.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7367145896419635731.correct : P7367145896419635731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P7367145896419635731.a, A295719.P13434384281620773853.a] [A295718, A295718.P8205418940995138743.a, A295728, A295728.P2238248468902708364.a]

end A295719

/-! ## A295719.P624659462569990240

`A295718(n+1)+A295733(n+1)+A295730(n)`
-/

namespace A295719.P624659462569990240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295718 (n + 1) + (A295733 (n + 1) + A295730 n)

end

end A295719.P624659462569990240

namespace A295719

/-- `A295718(n+1)+A295733(n+1)+A295730(n)` -/
def P624659462569990240.Spec : Prop :=
  ∀ n, P624659462569990240.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P624659462569990240.correct : P624659462569990240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P624659462569990240.a, A295719.P13434384281620773853.a] [A295718, A295718.P8205418940995138743.a, A295730, A295730.P16489745520247904694.a, A295733, A295733.P3338413264248857186.a]

end A295719

/-! ## A295719.P4550383085546465306

`A027557(n+1)+A000045(n)-A079289(n+1)`
-/

namespace A295719.P4550383085546465306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027557 (n + 1) + (A000045 n - A079289 (n + 1))

end

end A295719.P4550383085546465306

namespace A295719

/-- `A027557(n+1)+A000045(n)-A079289(n+1)` -/
def P4550383085546465306.Spec : Prop :=
  ∀ n, P4550383085546465306.a n = A295719 n

end A295719

/-! ## A295719.P4549258713945949066

`A295732(n+1)+A079284(n+1)-A295732(n)`
-/

namespace A295719.P4549258713945949066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) + A079284 (n + 1) - A295732 n

end

end A295719.P4549258713945949066

namespace A295719

/-- `A295732(n+1)+A079284(n+1)-A295732(n)` -/
def P4549258713945949066.Spec : Prop :=
  ∀ n, P4549258713945949066.a n = A295719 n

end A295719

/-! ## A295719.P9362332166722523217

`A295720(n)-A295730(n+2)`
-/

namespace A295719.P9362332166722523217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295720 n - A295730 (n + 2)

end

end A295719.P9362332166722523217

namespace A295719

/-- `A295720(n)-A295730(n+2)` -/
def P9362332166722523217.Spec : Prop :=
  ∀ n, P9362332166722523217.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9362332166722523217.correct : P9362332166722523217.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P9362332166722523217.a, A295719.P13434384281620773853.a] [A295720, A295720.P4074664113970877538.a, A295730, A295730.P16489745520247904694.a]

end A295719

/-! ## A295719.P18061612079442300359

`A295720(n)-(A295735(n+1)+A000045(n+1))`
-/

namespace A295719.P18061612079442300359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295720 n - (A295735 (n + 1) + A000045 (n + 1))

end

end A295719.P18061612079442300359

namespace A295719

/-- `A295720(n)-(A295735(n+1)+A000045(n+1))` -/
def P18061612079442300359.Spec : Prop :=
  ∀ n, P18061612079442300359.a n = A295719 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18061612079442300359.correct : P18061612079442300359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295719] [A295719.P18061612079442300359.a, A295719.P13434384281620773853.a] [A000045, A000045.P11838749114346432762.a, A295720, A295720.P4074664113970877538.a, A295735, A295735.P14099339525112978363.a]

end A295719

/-!
# A295720: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = 4, a(2) = 9, a(3) = 16.

The programs for A295720, the canonical program `A295720.P4074664113970877538` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295720 has offset 0).

The definition of A295720 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295720.P4074664113970877538`, by `A295720.P4074664113970877538.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295720.P6860426241341099492

`ogf((1+3x+2x^2-3x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295720.P6860426241341099492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 2, -3] [1, -1, -3, 2, 2] n

end

end A295720.P6860426241341099492

namespace A295720

/-- `ogf((1+3x+2x^2-3x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P6860426241341099492.Spec : Prop :=
  ∀ n, P6860426241341099492.a n = A295720 n

/-- Found by the tactic `generating_function`. -/
theorem P6860426241341099492.correct : P6860426241341099492.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295720, Nat.add_sub_cancel, A295720.P6860426241341099492.a, A295720.P4074664113970877538.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295720

/-! ## A295720.P4074664113970877538

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=4, a(2)=9, a(3)=16`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295720

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P4074664113970877538.Spec : Prop :=
  ∀ n, P4074664113970877538.a n = A295720 n

theorem P4074664113970877538.correct : P4074664113970877538.Spec := by
  intro n
  simp only [A295720]

end A295720

/-! ## A295720.P5820464709515897576

`A295719(n)+∑[A295723(n)]`
-/

namespace A295720.P5820464709515897576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295719 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295720.P5820464709515897576

namespace A295720

/-- `A295719(n)+∑[A295723(n)]` -/
def P5820464709515897576.Spec : Prop :=
  ∀ n, P5820464709515897576.a n = A295720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5820464709515897576.correct : P5820464709515897576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295720] [A295720.P5820464709515897576.f1, A295720.P5820464709515897576.a, A295720.P4074664113970877538.a] [A295719, A295719.P13434384281620773853.a, A295723, A295723.P13283734477630448909.a]

end A295720

/-! ## A295720.P13705133342311644589

`A295850(n)+record[A295728(n)]`
-/

namespace A295720.P13705133342311644589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295720.P13705133342311644589

namespace A295720

/-- `A295850(n)+record[A295728(n)]` -/
def P13705133342311644589.Spec : Prop :=
  ∀ n, P13705133342311644589.a n = A295720 n

end A295720

/-! ## A295720.P3679596685619839397

`A295730(n+2)+A295719(n)`
-/

namespace A295720.P3679596685619839397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 2) + A295719 n

end

end A295720.P3679596685619839397

namespace A295720

/-- `A295730(n+2)+A295719(n)` -/
def P3679596685619839397.Spec : Prop :=
  ∀ n, P3679596685619839397.a n = A295720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3679596685619839397.correct : P3679596685619839397.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295720] [A295720.P3679596685619839397.a, A295720.P4074664113970877538.a] [A295719, A295719.P13434384281620773853.a, A295730, A295730.P16489745520247904694.a]

end A295720

/-! ## A295720.P11504129948689453295

`record[A295728(n)]+Δ[A295732(n)]`
-/

namespace A295720.P11504129948689453295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (f2 (n + 1) - f2 n)

end

end A295720.P11504129948689453295

namespace A295720

/-- `record[A295728(n)]+Δ[A295732(n)]` -/
def P11504129948689453295.Spec : Prop :=
  ∀ n, P11504129948689453295.a n = A295720 n

end A295720

/-! ## A295720.P744284074516431833

`A295735(n+1)+A295719(n)+A000045(n+1)`
-/

namespace A295720.P744284074516431833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + A295719 n + A000045 (n + 1)

end

end A295720.P744284074516431833

namespace A295720

/-- `A295735(n+1)+A295719(n)+A000045(n+1)` -/
def P744284074516431833.Spec : Prop :=
  ∀ n, P744284074516431833.a n = A295720 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P744284074516431833.correct : P744284074516431833.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295720] [A295720.P744284074516431833.a, A295720.P4074664113970877538.a] [A000045, A000045.P11838749114346432762.a, A295719, A295719.P13434384281620773853.a, A295735, A295735.P14099339525112978363.a]

end A295720

/-!
# A295721: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = 2, a(2) = 3, a(3) = 4.

The programs for A295721, the canonical program `A295721.P3379632860584706296` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295721 has offset 0).

The definition of A295721 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295721.P3379632860584706296`, by `A295721.P3379632860584706296.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295721.P2919494823505568437

`ogf((-1+3x+4x^2-7x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295721.P2919494823505568437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 3, 4, -7] [1, -1, -3, 2, 2] n

end

end A295721.P2919494823505568437

namespace A295721

/-- `ogf((-1+3x+4x^2-7x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P2919494823505568437.Spec : Prop :=
  ∀ n, P2919494823505568437.a n = A295721 n

/-- Found by the tactic `generating_function`. -/
theorem P2919494823505568437.correct : P2919494823505568437.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295721, Nat.add_sub_cancel, A295721.P2919494823505568437.a, A295721.P3379632860584706296.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295721

/-! ## A295721.P3379632860584706296

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=2, a(2)=3, a(3)=4`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295721

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P3379632860584706296.Spec : Prop :=
  ∀ n, P3379632860584706296.a n = A295721 n

theorem P3379632860584706296.correct : P3379632860584706296.Spec := by
  intro n
  simp only [A295721]

end A295721

/-! ## A295721.P5234266705854033538

`A295727(n)+A295723(n)`
-/

namespace A295721.P5234266705854033538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n + A295723 n

end

end A295721.P5234266705854033538

namespace A295721

/-- `A295727(n)+A295723(n)` -/
def P5234266705854033538.Spec : Prop :=
  ∀ n, P5234266705854033538.a n = A295721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5234266705854033538.correct : P5234266705854033538.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295721] [A295721.P5234266705854033538.a, A295721.P3379632860584706296.a] [A295723, A295723.P13283734477630448909.a, A295727, A295727.P3336808629913119030.a]

end A295721

/-! ## A295721.P7003839270499128578

`A022088(n)-A164073(n+1)`
-/

namespace A295721.P7003839270499128578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022088 n - A164073 (n + 1)

end

end A295721.P7003839270499128578

namespace A295721

/-- `A022088(n)-A164073(n+1)` -/
def P7003839270499128578.Spec : Prop :=
  ∀ n, P7003839270499128578.a n = A295721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7003839270499128578.correct : P7003839270499128578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295721] [A295721.P7003839270499128578.a, A295721.P3379632860584706296.a] [A022088, A022088.P13238787405379109622.a, A164073, A164073.P6166109323877883918.a, A000045, A000045.P11838749114346432762.a]

end A295721

/-! ## A295721.P8416021553312900499

`5*A000045(n)-A164073(n+1)`
-/

namespace A295721.P8416021553312900499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000045 n - A164073 (n + 1)

end

end A295721.P8416021553312900499

namespace A295721

/-- `5*A000045(n)-A164073(n+1)` -/
def P8416021553312900499.Spec : Prop :=
  ∀ n, P8416021553312900499.a n = A295721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8416021553312900499.correct : P8416021553312900499.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295721] [A295721.P8416021553312900499.a, A295721.P3379632860584706296.a] [A000045, A000045.P11838749114346432762.a, A164073, A164073.P6166109323877883918.a]

end A295721

/-! ## A295721.P14239319963896079345

`∑[A295727(n+1)]-Δ[A295727(n)]`
-/

namespace A295721.P14239319963896079345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (f2 (n + 1) - f2 n)

end

end A295721.P14239319963896079345

namespace A295721

/-- `∑[A295727(n+1)]-Δ[A295727(n)]` -/
def P14239319963896079345.Spec : Prop :=
  ∀ n, P14239319963896079345.a n = A295721 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14239319963896079345.correct : P14239319963896079345.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295721] [A295721.P14239319963896079345.f1, A295721.P14239319963896079345.f2, A295721.P14239319963896079345.a, A295721.P3379632860584706296.a] [A295727, A295727.P3336808629913119030.a]

end A295721

/-! ## A295721.P8783009560964163965

`A005672(n+1)+A295727(n)+A000045(n)`
-/

namespace A295721.P8783009560964163965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295727 n + A000045 n)

end

end A295721.P8783009560964163965

namespace A295721

/-- `A005672(n+1)+A295727(n)+A000045(n)` -/
def P8783009560964163965.Spec : Prop :=
  ∀ n, P8783009560964163965.a n = A295721 n

end A295721

/-! ## A295721.P8397295483163313047

`A000032(n+1)+A295850(n)-A000032(n)`
-/

namespace A295721.P8397295483163313047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + (A295850 n - A000032 n)

end

end A295721.P8397295483163313047

namespace A295721

/-- `A000032(n+1)+A295850(n)-A000032(n)` -/
def P8397295483163313047.Spec : Prop :=
  ∀ n, P8397295483163313047.a n = A295721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8397295483163313047.correct : P8397295483163313047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295721] [A295721.P8397295483163313047.a, A295721.P3379632860584706296.a] [A000032, A000032.P8352177345629330861.a, A295850, A295850.P6142610044031938681.a]

end A295721

/-! ## A295721.P2799549743049674537

`A295724(n+1)+A005672(n)-A295737(n)`
-/

namespace A295721.P2799549743049674537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) + (A005672 n - A295737 n)

end

end A295721.P2799549743049674537

namespace A295721

/-- `A295724(n+1)+A005672(n)-A295737(n)` -/
def P2799549743049674537.Spec : Prop :=
  ∀ n, P2799549743049674537.a n = A295721 n

end A295721

/-! ## A295721.P14921476819805368589

`A005672(n+1)+A295728(n+1)-A295733(n)`
-/

namespace A295721.P14921476819805368589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295728 (n + 1) - A295733 n)

end

end A295721.P14921476819805368589

namespace A295721

/-- `A005672(n+1)+A295728(n+1)-A295733(n)` -/
def P14921476819805368589.Spec : Prop :=
  ∀ n, P14921476819805368589.a n = A295721 n

end A295721

/-! ## A295721.P7090364388422744090

`2*Δ[A295735(n)]-A028892(n)`
-/

namespace A295721.P7090364388422744090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n) - A028892 n

end

end A295721.P7090364388422744090

namespace A295721

/-- `2*Δ[A295735(n)]-A028892(n)` -/
def P7090364388422744090.Spec : Prop :=
  ∀ n, P7090364388422744090.a n = A295721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7090364388422744090.correct : P7090364388422744090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295721] [A295721.P7090364388422744090.f1, A295721.P7090364388422744090.a, A295721.P3379632860584706296.a] [A028892, A028892.P5173531447932648388.a, A295735, A295735.P14099339525112978363.a]

end A295721

/-! ## A295721.P14976285497510863630

`A295735(n+1)+A000045(n)-A295733(n)`
-/

namespace A295721.P14976285497510863630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + A000045 n - A295733 n

end

end A295721.P14976285497510863630

namespace A295721

/-- `A295735(n+1)+A000045(n)-A295733(n)` -/
def P14976285497510863630.Spec : Prop :=
  ∀ n, P14976285497510863630.a n = A295721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14976285497510863630.correct : P14976285497510863630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295721] [A295721.P14976285497510863630.a, A295721.P3379632860584706296.a] [A000045, A000045.P11838749114346432762.a, A295733, A295733.P3338413264248857186.a, A295735, A295735.P14099339525112978363.a]

end A295721

/-! ## A295721.P15376855499631590652

`Δ[A295730(n+1)+Δ[A295730(n)]]`
-/

namespace A295721.P15376855499631590652
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295721.P15376855499631590652

namespace A295721

/-- `Δ[A295730(n+1)+Δ[A295730(n)]]` -/
def P15376855499631590652.Spec : Prop :=
  ∀ n, P15376855499631590652.a n = A295721 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15376855499631590652.correct : P15376855499631590652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295721] [A295721.P15376855499631590652.f2, A295721.P15376855499631590652.f1, A295721.P15376855499631590652.a, A295721.P3379632860584706296.a] [A295730, A295730.P16489745520247904694.a]

end A295721

/-!
# A295722: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = -1, a(2) = 2, a(3) = 3.

The programs for A295722, the canonical program `A295722.P4852131437209648384` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295722 has offset 0).

The definition of A295722 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295722.P4852131437209648384`, by `A295722.P4852131437209648384.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295722.P7684066066396075215

`ogf((-1+6x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295722.P7684066066396075215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 0, 6, 2] [1, -1, -3, 2, 2] n

end

end A295722.P7684066066396075215

namespace A295722

/-- `ogf((-1+6x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P7684066066396075215.Spec : Prop :=
  ∀ n, P7684066066396075215.a n = A295722 n

/-- Found by the tactic `generating_function`. -/
theorem P7684066066396075215.correct : P7684066066396075215.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295722, Nat.add_sub_cancel, A295722.P7684066066396075215.a, A295722.P4852131437209648384.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295722

/-! ## A295722.P4852131437209648384

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=-1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295722

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P4852131437209648384.Spec : Prop :=
  ∀ n, P4852131437209648384.a n = A295722 n

theorem P4852131437209648384.correct : P4852131437209648384.Spec := by
  intro n
  simp only [A295722]

end A295722

/-! ## A295722.P899455725475524097

`∑[A295856(n)]-1`
-/

namespace A295722.P899455725475524097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295856 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A295722.P899455725475524097

namespace A295722

/-- `∑[A295856(n)]-1` -/
def P899455725475524097.Spec : Prop :=
  ∀ n, P899455725475524097.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P899455725475524097.correct : P899455725475524097.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P899455725475524097.f1, A295722.P899455725475524097.a, A295722.P4852131437209648384.a] [A295856, A295856.P16363189496221070720.a]

end A295722

/-! ## A295722.P13894910008371401227

`A298158(n)+A000045(n)`
-/

namespace A295722.P13894910008371401227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298158 n + A000045 n

end

end A295722.P13894910008371401227

namespace A295722

/-- `A298158(n)+A000045(n)` -/
def P13894910008371401227.Spec : Prop :=
  ∀ n, P13894910008371401227.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13894910008371401227.correct : P13894910008371401227.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P13894910008371401227.a, A295722.P4852131437209648384.a] [A000045, A000045.P11838749114346432762.a, A298158, A298158.P16092848154477162813.a]

end A295722

/-! ## A295722.P9322258406863225011

`∑[A295729(n)+A077957(n)]-1`
-/

namespace A295722.P9322258406863225011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A077957 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A295722.P9322258406863225011

namespace A295722

/-- `∑[A295729(n)+A077957(n)]-1` -/
def P9322258406863225011.Spec : Prop :=
  ∀ n, P9322258406863225011.a n = A295722 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P9322258406863225011.correct : P9322258406863225011.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295722] [A295722.P9322258406863225011.f1, A295722.P9322258406863225011.a, A295722.P4852131437209648384.a] [A077957, A077957.P5207507075211113912.a, A295729, A295729.P6866657277444082549.a]

end A295722

/-! ## A295722.P12031396410626496687

`∑[A000285(n)-A143095(n)]-1`
-/

namespace A295722.P12031396410626496687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - A143095 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A295722.P12031396410626496687

namespace A295722

/-- `∑[A000285(n)-A143095(n)]-1` -/
def P12031396410626496687.Spec : Prop :=
  ∀ n, P12031396410626496687.a n = A295722 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12031396410626496687.correct : P12031396410626496687.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295722] [A295722.P12031396410626496687.f1, A295722.P12031396410626496687.a, A295722.P4852131437209648384.a] [A000285, A000285.P4375140302630972773.a, A143095, A143095.P12742843081317708221.a]

end A295722

/-! ## A295722.P5697810152442288054

`A295732(n+1)+A005672(n+1)`
-/

namespace A295722.P5697810152442288054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) + A005672 (n + 1)

end

end A295722.P5697810152442288054

namespace A295722

/-- `A295732(n+1)+A005672(n+1)` -/
def P5697810152442288054.Spec : Prop :=
  ∀ n, P5697810152442288054.a n = A295722 n

end A295722

/-! ## A295722.P17729701677955037676

`A295731(n+1)+A295725(n+1)`
-/

namespace A295722.P17729701677955037676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 (n + 1) + A295725 (n + 1)

end

end A295722.P17729701677955037676

namespace A295722

/-- `A295731(n+1)+A295725(n+1)` -/
def P17729701677955037676.Spec : Prop :=
  ∀ n, P17729701677955037676.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17729701677955037676.correct : P17729701677955037676.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P17729701677955037676.a, A295722.P4852131437209648384.a] [A295725, A295725.P15870256712798276768.a, A295731, A295731.P5536216358514769439.a]

end A295722

/-! ## A295722.P12490977459267776961

`A295733(n+1)+A295730(n+1)`
-/

namespace A295722.P12490977459267776961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + A295730 (n + 1)

end

end A295722.P12490977459267776961

namespace A295722

/-- `A295733(n+1)+A295730(n+1)` -/
def P12490977459267776961.Spec : Prop :=
  ∀ n, P12490977459267776961.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12490977459267776961.correct : P12490977459267776961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P12490977459267776961.a, A295722.P4852131437209648384.a] [A295730, A295730.P16489745520247904694.a, A295733, A295733.P3338413264248857186.a]

end A295722

/-! ## A295722.P16793053324155149518

`A295857(n+2)-A000032(n+2)`
-/

namespace A295722.P16793053324155149518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 (n + 2) - A000032 (n + 2)

end

end A295722.P16793053324155149518

namespace A295722

/-- `A295857(n+2)-A000032(n+2)` -/
def P16793053324155149518.Spec : Prop :=
  ∀ n, P16793053324155149518.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16793053324155149518.correct : P16793053324155149518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P16793053324155149518.a, A295722.P4852131437209648384.a] [A000032, A000032.P8352177345629330861.a, A295857, A295857.P1054551064563261168.a]

end A295722

/-! ## A295722.P16832177831106606250

`A295858(n+2)-A000045(n+2)`
-/

namespace A295722.P16832177831106606250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295858 (n + 2) - A000045 (n + 2)

end

end A295722.P16832177831106606250

namespace A295722

/-- `A295858(n+2)-A000045(n+2)` -/
def P16832177831106606250.Spec : Prop :=
  ∀ n, P16832177831106606250.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16832177831106606250.correct : P16832177831106606250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P16832177831106606250.a, A295722.P4852131437209648384.a] [A000045, A000045.P11838749114346432762.a, A295858, A295858.P17207784706792691384.a]

end A295722

/-! ## A295722.P702286290235608326

`A295721(n+2)-A295718(n+2)`
-/

namespace A295722.P702286290235608326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295721 (n + 2) - A295718 (n + 2)

end

end A295722.P702286290235608326

namespace A295722

/-- `A295721(n+2)-A295718(n+2)` -/
def P702286290235608326.Spec : Prop :=
  ∀ n, P702286290235608326.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P702286290235608326.correct : P702286290235608326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P702286290235608326.a, A295722.P4852131437209648384.a] [A295718, A295718.P8205418940995138743.a, A295721, A295721.P3379632860584706296.a]

end A295722

/-! ## A295722.P9952302145956487110

`A295729(n)+A295726(n)+A005672(n)`
-/

namespace A295722.P9952302145956487110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A295726 n + A005672 n

end

end A295722.P9952302145956487110

namespace A295722

/-- `A295729(n)+A295726(n)+A005672(n)` -/
def P9952302145956487110.Spec : Prop :=
  ∀ n, P9952302145956487110.a n = A295722 n

end A295722

/-! ## A295722.P10779358281153850693

`A295728(n)+A295730(n)+A295729(n)`
-/

namespace A295722.P10779358281153850693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295730 n + A295729 n)

end

end A295722.P10779358281153850693

namespace A295722

/-- `A295728(n)+A295730(n)+A295729(n)` -/
def P10779358281153850693.Spec : Prop :=
  ∀ n, P10779358281153850693.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10779358281153850693.correct : P10779358281153850693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P10779358281153850693.a, A295722.P4852131437209648384.a] [A295728, A295728.P2238248468902708364.a, A295729, A295729.P6866657277444082549.a, A295730, A295730.P16489745520247904694.a]

end A295722

/-! ## A295722.P8094332290671162911

`A295735(n)+A295733(n+1)+A000045(n)`
-/

namespace A295722.P8094332290671162911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295733 (n + 1) + A000045 n

end

end A295722.P8094332290671162911

namespace A295722

/-- `A295735(n)+A295733(n+1)+A000045(n)` -/
def P8094332290671162911.Spec : Prop :=
  ∀ n, P8094332290671162911.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8094332290671162911.correct : P8094332290671162911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P8094332290671162911.a, A295722.P4852131437209648384.a] [A000045, A000045.P11838749114346432762.a, A295733, A295733.P3338413264248857186.a, A295735, A295735.P14099339525112978363.a]

end A295722

/-! ## A295722.P9200031468035477006

`A005672(n+1)+A295730(n)+A295726(n)`
-/

namespace A295722.P9200031468035477006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295730 n + A295726 n)

end

end A295722.P9200031468035477006

namespace A295722

/-- `A005672(n+1)+A295730(n)+A295726(n)` -/
def P9200031468035477006.Spec : Prop :=
  ∀ n, P9200031468035477006.a n = A295722 n

end A295722

/-! ## A295722.P18032287405416359005

`A295735(n)+A295729(n)+A005672(n+1)`
-/

namespace A295722.P18032287405416359005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295729 n + A005672 (n + 1)

end

end A295722.P18032287405416359005

namespace A295722

/-- `A295735(n)+A295729(n)+A005672(n+1)` -/
def P18032287405416359005.Spec : Prop :=
  ∀ n, P18032287405416359005.a n = A295722 n

end A295722

/-! ## A295722.P13659644944816470408

`A295857(n)+A295857(n)-A000045(n+1)`
-/

namespace A295722.P13659644944816470408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n + (A295857 n - A000045 (n + 1))

end

end A295722.P13659644944816470408

namespace A295722

/-- `A295857(n)+A295857(n)-A000045(n+1)` -/
def P13659644944816470408.Spec : Prop :=
  ∀ n, P13659644944816470408.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13659644944816470408.correct : P13659644944816470408.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P13659644944816470408.a, A295722.P4852131437209648384.a] [A000045, A000045.P11838749114346432762.a, A295857, A295857.P1054551064563261168.a]

end A295722

/-! ## A295722.P11513941439101364916

`A295735(n+1)+A295726(n)-A005672(n)`
-/

namespace A295722.P11513941439101364916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + A295726 n - A005672 n

end

end A295722.P11513941439101364916

namespace A295722

/-- `A295735(n+1)+A295726(n)-A005672(n)` -/
def P11513941439101364916.Spec : Prop :=
  ∀ n, P11513941439101364916.a n = A295722 n

end A295722

/-! ## A295722.P6954522350582557329

`A295735(n+1)+A295735(n)-A295725(n)`
-/

namespace A295722.P6954522350582557329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 (n + 1) + A295735 n - A295725 n

end

end A295722.P6954522350582557329

namespace A295722

/-- `A295735(n+1)+A295735(n)-A295725(n)` -/
def P6954522350582557329.Spec : Prop :=
  ∀ n, P6954522350582557329.a n = A295722 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6954522350582557329.correct : P6954522350582557329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295722] [A295722.P6954522350582557329.a, A295722.P4852131437209648384.a] [A295725, A295725.P15870256712798276768.a, A295735, A295735.P14099339525112978363.a]

end A295722

/-!
# A295723: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = 1, a(2) = 2, a(3) = 3.

The programs for A295723, the canonical program `A295723.P13283734477630448909` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295723 has offset 0).

The definition of A295723 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295723.P13283734477630448909`, by `A295723.P13283734477630448909.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295723.P7467902152890572103

`ogf((x+x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295723.P7467902152890572103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, -2] [1, -1, -3, 2, 2] n

end

end A295723.P7467902152890572103

namespace A295723

/-- `ogf((x+x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P7467902152890572103.Spec : Prop :=
  ∀ n, P7467902152890572103.a n = A295723 n

/-- Found by the tactic `generating_function`. -/
theorem P7467902152890572103.correct : P7467902152890572103.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295723, Nat.add_sub_cancel, A295723.P7467902152890572103.a, A295723.P13283734477630448909.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295723

/-! ## A295723.P13283734477630448909

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295723

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P13283734477630448909.Spec : Prop :=
  ∀ n, P13283734477630448909.a n = A295723 n

theorem P13283734477630448909.correct : P13283734477630448909.Spec := by
  intro n
  simp only [A295723]

end A295723

/-! ## A295723.P17665406167478463999

`∑[A295727(n)]+1`
-/

namespace A295723.P17665406167478463999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A295723.P17665406167478463999

namespace A295723

/-- `∑[A295727(n)]+1` -/
def P17665406167478463999.Spec : Prop :=
  ∀ n, P17665406167478463999.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17665406167478463999.correct : P17665406167478463999.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P17665406167478463999.f1, A295723.P17665406167478463999.a, A295723.P13283734477630448909.a] [A295727, A295727.P3336808629913119030.a]

end A295723

/-! ## A295723.P5740176655333818855

`A000032(n-2)+2*a(n-2)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A295723.P5740176655333818855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  A000032 (n - 2) + 2 * a (n - 2)

end

end A295723.P5740176655333818855

namespace A295723

/-- `A000032(n-2)+2*a(n-2)` -/
def P5740176655333818855.Spec : Prop :=
  ∀ n, P5740176655333818855.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5740176655333818855.correct : P5740176655333818855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P5740176655333818855.a, A295723.P13283734477630448909.a] [A000032, A000032.P8352177345629330861.a]

end A295723

/-! ## A295723.P7340049217892592777

`A192727(n)+A062114(n)`
-/

namespace A295723.P7340049217892592777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192727 n + A062114 n

end

end A295723.P7340049217892592777

namespace A295723

/-- `A192727(n)+A062114(n)` -/
def P7340049217892592777.Spec : Prop :=
  ∀ n, P7340049217892592777.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7340049217892592777.correct : P7340049217892592777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P7340049217892592777.a, A295723.P13283734477630448909.a] [A062114, A062114.P6297935527570528798.a, A192727, A192727.P7756666034998923082.a, A000045, A000045.P11838749114346432762.a]

end A295723

/-! ## A295723.P14984489732811269189

`A295730(n)+A016116(n)`
-/

namespace A295723.P14984489732811269189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n + A016116 n

end

end A295723.P14984489732811269189

namespace A295723

/-- `A295730(n)+A016116(n)` -/
def P14984489732811269189.Spec : Prop :=
  ∀ n, P14984489732811269189.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14984489732811269189.correct : P14984489732811269189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P14984489732811269189.a, A295723.P13283734477630448909.a] [A016116, A016116.P661627231399665482.a, A295730, A295730.P16489745520247904694.a]

end A295723

/-! ## A295723.P1427435435439639976

`A295860(n)+A118658(n)`
-/

namespace A295723.P1427435435439639976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 n + A118658 n

end

end A295723.P1427435435439639976

namespace A295723

/-- `A295860(n)+A118658(n)` -/
def P1427435435439639976.Spec : Prop :=
  ∀ n, P1427435435439639976.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1427435435439639976.correct : P1427435435439639976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P1427435435439639976.a, A295723.P13283734477630448909.a] [A118658, A118658.P8652943087803871292.a, A295860, A295860.P3988941888924118526.a]

end A295723

/-! ## A295723.P3343350734371465294

`A079284(n)-A212804(n)`
-/

namespace A295723.P3343350734371465294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 n - A212804 n

end

end A295723.P3343350734371465294

namespace A295723

/-- `A079284(n)-A212804(n)` -/
def P3343350734371465294.Spec : Prop :=
  ∀ n, P3343350734371465294.a n = A295723 n

end A295723

/-! ## A295723.P15130129770534280916

`A005672(n+1)+A000045(n)`
-/

namespace A295723.P15130129770534280916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + A000045 n

end

end A295723.P15130129770534280916

namespace A295723

/-- `A005672(n+1)+A000045(n)` -/
def P15130129770534280916.Spec : Prop :=
  ∀ n, P15130129770534280916.a n = A295723 n

end A295723

/-! ## A295723.P10129793923343901200

`A000204(n+1)-A060546(n)`
-/

namespace A295723.P10129793923343901200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - A060546 n

end

end A295723.P10129793923343901200

namespace A295723

/-- `A000204(n+1)-A060546(n)` -/
def P10129793923343901200.Spec : Prop :=
  ∀ n, P10129793923343901200.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10129793923343901200.correct : P10129793923343901200.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P10129793923343901200.a, A295723.P13283734477630448909.a] [A000204, A000204.P16665566879852712575.a, A060546, A060546.P1654444225821562750.a, A016116, A016116.P661627231399665482.a]

end A295723

/-! ## A295723.P6610297354219318057

`A174959(n)+A000071(n+2)`
-/

namespace A295723.P6610297354219318057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174959 n + A000071 (n + 2)

end

end A295723.P6610297354219318057

namespace A295723

/-- `A174959(n)+A000071(n+2)` -/
def P6610297354219318057.Spec : Prop :=
  ∀ n, P6610297354219318057.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6610297354219318057.correct : P6610297354219318057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P6610297354219318057.a, A295723.P13283734477630448909.a] [A000071, A000071.P17543778731970887199.a, A174959, A174959.P10307397227822754556.a, A000045, A000045.P11838749114346432762.a]

end A295723

/-! ## A295723.P5145829106895490551

`A005672(n+2)-A295725(n)`
-/

namespace A295723.P5145829106895490551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 2) - A295725 n

end

end A295723.P5145829106895490551

namespace A295723

/-- `A005672(n+2)-A295725(n)` -/
def P5145829106895490551.Spec : Prop :=
  ∀ n, P5145829106895490551.a n = A295723 n

end A295723

/-! ## A295723.P15440574702247059588

`A000032(n+1)-A016116(n+1)`
-/

namespace A295723.P15440574702247059588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - A016116 (n + 1)

end

end A295723.P15440574702247059588

namespace A295723

/-- `A000032(n+1)-A016116(n+1)` -/
def P15440574702247059588.Spec : Prop :=
  ∀ n, P15440574702247059588.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15440574702247059588.correct : P15440574702247059588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P15440574702247059588.a, A295723.P13283734477630448909.a] [A000032, A000032.P8352177345629330861.a, A016116, A016116.P661627231399665482.a]

end A295723

/-! ## A295723.P16160572630747250637

`A028892(n+1)+2*A000045(n)`
-/

namespace A295723.P16160572630747250637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + 2 * A000045 n

end

end A295723.P16160572630747250637

namespace A295723

/-- `A028892(n+1)+2*A000045(n)` -/
def P16160572630747250637.Spec : Prop :=
  ∀ n, P16160572630747250637.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16160572630747250637.correct : P16160572630747250637.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P16160572630747250637.a, A295723.P13283734477630448909.a] [A000045, A000045.P11838749114346432762.a, A028892, A028892.P5173531447932648388.a]

end A295723

/-! ## A295723.P11010168538787320817

`A000045(n)-(A005672(n)-A295724(n))`
-/

namespace A295723.P11010168538787320817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - (A005672 n - A295724 n)

end

end A295723.P11010168538787320817

namespace A295723

/-- `A000045(n)-(A005672(n)-A295724(n))` -/
def P11010168538787320817.Spec : Prop :=
  ∀ n, P11010168538787320817.a n = A295723 n

end A295723

/-! ## A295723.P2087058879163915810

`A000045(n)+A079284(n)-A000045(n+1)`
-/

namespace A295723.P2087058879163915810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A079284 n - A000045 (n + 1))

end

end A295723.P2087058879163915810

namespace A295723

/-- `A000045(n)+A079284(n)-A000045(n+1)` -/
def P2087058879163915810.Spec : Prop :=
  ∀ n, P2087058879163915810.a n = A295723 n

end A295723

/-! ## A295723.P15412994886671186084

`A295717(n)-A295619(n)`
-/

namespace A295723.P15412994886671186084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295717 n - A295619 n

end

end A295723.P15412994886671186084

namespace A295723

/-- `A295717(n)-A295619(n)` -/
def P15412994886671186084.Spec : Prop :=
  ∀ n, P15412994886671186084.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15412994886671186084.correct : P15412994886671186084.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P15412994886671186084.a, A295723.P13283734477630448909.a] [A295619, A295619.P12942670421641341551.a, A295717, A295717.P13414992717580965932.a]

end A295723

/-! ## A295723.P15072080990432233519

`A295721(n)-A295727(n)`
-/

namespace A295723.P15072080990432233519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295721 n - A295727 n

end

end A295723.P15072080990432233519

namespace A295723

/-- `A295721(n)-A295727(n)` -/
def P15072080990432233519.Spec : Prop :=
  ∀ n, P15072080990432233519.a n = A295723 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15072080990432233519.correct : P15072080990432233519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295723] [A295723.P15072080990432233519.a, A295723.P13283734477630448909.a] [A295721, A295721.P3379632860584706296.a, A295727, A295727.P3336808629913119030.a]

end A295723

/-! ## A295723.P3571494924112463306

`A079289(n+2)-A163733(n+3)`
-/

namespace A295723.P3571494924112463306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079289 (n + 2) - A163733 (n + 3)

end

end A295723.P3571494924112463306

namespace A295723

/-- `A079289(n+2)-A163733(n+3)` -/
def P3571494924112463306.Spec : Prop :=
  ∀ n, P3571494924112463306.a n = A295723 n

end A295723

/-! ## A295723.P13119691649849534872

`A295724(n+1)-2*A005672(n)`
-/

namespace A295723.P13119691649849534872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) - 2 * A005672 n

end

end A295723.P13119691649849534872

namespace A295723

/-- `A295724(n+1)-2*A005672(n)` -/
def P13119691649849534872.Spec : Prop :=
  ∀ n, P13119691649849534872.a n = A295723 n

end A295723

/-!
# A295724: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = 0, a(2) = 1, a(3) = 2.

The programs for A295724, the canonical program `A295724.P6874627718881574676` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295724 has offset 0).

The definition of A295724 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295724.P6874627718881574676`, by `A295724.P6874627718881574676.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295724.P12118552404916481393

`ogf((x^2+x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295724.P12118552404916481393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 1] [1, -1, -3, 2, 2] n

end

end A295724.P12118552404916481393

namespace A295724

/-- `ogf((x^2+x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P12118552404916481393.Spec : Prop :=
  ∀ n, P12118552404916481393.a n = A295724 n

/-- Found by the tactic `generating_function`. -/
theorem P12118552404916481393.correct : P12118552404916481393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295724, Nat.add_sub_cancel, A295724.P12118552404916481393.a, A295724.P6874627718881574676.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295724

/-! ## A295724.P6874627718881574676

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=2`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295724

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P6874627718881574676.Spec : Prop :=
  ∀ n, P6874627718881574676.a n = A295724 n

theorem P6874627718881574676.correct : P6874627718881574676.Spec := by
  intro n
  simp only [A295724]

end A295724

/-! ## A295724.P2880509659641098630

`2*a(n-2)+A000045(n)` with `a(0)=0, a(1)=0`
-/

namespace A295724.P2880509659641098630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  2 * a (n - 2) + A000045 n

end

end A295724.P2880509659641098630

namespace A295724

/-- `2*a(n-2)+A000045(n)` -/
def P2880509659641098630.Spec : Prop :=
  ∀ n, P2880509659641098630.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2880509659641098630.correct : P2880509659641098630.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P2880509659641098630.a, A295724.P6874627718881574676.a] [A000045, A000045.P11838749114346432762.a]

end A295724

/-! ## A295724.P7600062726579845314

`A212804(n+1)+2*a(n-2)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A295724.P7600062726579845314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  A212804 (n + 1) + 2 * a (n - 2)

end

end A295724.P7600062726579845314

namespace A295724

/-- `A212804(n+1)+2*a(n-2)` -/
def P7600062726579845314.Spec : Prop :=
  ∀ n, P7600062726579845314.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7600062726579845314.correct : P7600062726579845314.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P7600062726579845314.a, A295724.P6874627718881574676.a] [A212804, A212804.P11720252403142705008.a]

end A295724

/-! ## A295724.P5961388570420667886

`A158780(n)+2-(4/2-a(n-1)-a(n-2))` with `a(0)=0, a(1)=0`
-/

namespace A295724.P5961388570420667886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0] fun n a =>
  (A158780 n : ℚ) + (2 - ((4 : ℚ) / 2 - a (n - 1) - a (n - 2)))

end

end A295724.P5961388570420667886

namespace A295724

/-- `A158780(n)+2-(4/2-a(n-1)-a(n-2))` -/
def P5961388570420667886.Spec : Prop :=
  ∀ n, P5961388570420667886.a n = (A295724 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5961388570420667886.correct : P5961388570420667886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P5961388570420667886.a, A295724.P6874627718881574676.a] [A158780, A158780.P14805444417345533651.a]

end A295724

/-! ## A295724.P17059782773252513858

`A295730(n)+A212804(n)`
-/

namespace A295724.P17059782773252513858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n + A212804 n

end

end A295724.P17059782773252513858

namespace A295724

/-- `A295730(n)+A212804(n)` -/
def P17059782773252513858.Spec : Prop :=
  ∀ n, P17059782773252513858.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17059782773252513858.correct : P17059782773252513858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P17059782773252513858.a, A295724.P6874627718881574676.a] [A212804, A212804.P11720252403142705008.a, A295730, A295730.P16489745520247904694.a]

end A295724

/-! ## A295724.P725680028919084021

`A295850(n)+A295725(n)`
-/

namespace A295724.P725680028919084021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 n + A295725 n

end

end A295724.P725680028919084021

namespace A295724

/-- `A295850(n)+A295725(n)` -/
def P725680028919084021.Spec : Prop :=
  ∀ n, P725680028919084021.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P725680028919084021.correct : P725680028919084021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P725680028919084021.a, A295724.P6874627718881574676.a] [A295725, A295725.P15870256712798276768.a, A295850, A295850.P6142610044031938681.a]

end A295724

/-! ## A295724.P4622360843940865752

`A079284(n)-A016116(n)`
-/

namespace A295724.P4622360843940865752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 n - A016116 n

end

end A295724.P4622360843940865752

namespace A295724

/-- `A079284(n)-A016116(n)` -/
def P4622360843940865752.Spec : Prop :=
  ∀ n, P4622360843940865752.a n = A295724 n

end A295724

/-! ## A295724.P2152497917169310803

`A295728(n)-A152163(n)`
-/

namespace A295724.P2152497917169310803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n - A152163 n

end

end A295724.P2152497917169310803

namespace A295724

/-- `A295728(n)-A152163(n)` -/
def P2152497917169310803.Spec : Prop :=
  ∀ n, P2152497917169310803.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2152497917169310803.correct : P2152497917169310803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P2152497917169310803.a, A295724.P6874627718881574676.a] [A152163, A152163.P15912959983015136417.a, A295728, A295728.P2238248468902708364.a]

end A295724

/-! ## A295724.P9459680346746199780

`A005673(n)+A000071(n+1)`
-/

namespace A295724.P9459680346746199780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005673 n + A000071 (n + 1)

end

end A295724.P9459680346746199780

namespace A295724

/-- `A005673(n)+A000071(n+1)` -/
def P9459680346746199780.Spec : Prop :=
  ∀ n, P9459680346746199780.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9459680346746199780.correct : P9459680346746199780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P9459680346746199780.a, A295724.P6874627718881574676.a] [A000071, A000071.P17543778731970887199.a, A005673, A005673.P16604126683258611025.a, A000045, A000045.P11838749114346432762.a]

end A295724

/-! ## A295724.P13214488113314902423

`A005672(n+1)+A005672(n)`
-/

namespace A295724.P13214488113314902423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + A005672 n

end

end A295724.P13214488113314902423

namespace A295724

/-- `A005672(n+1)+A005672(n)` -/
def P13214488113314902423.Spec : Prop :=
  ∀ n, P13214488113314902423.a n = A295724 n

end A295724

/-! ## A295724.P14198643622226859302

`A001911(n)+1-A052955(n)`
-/

namespace A295724.P14198643622226859302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 n + (1 - A052955 n)

end

end A295724.P14198643622226859302

namespace A295724

/-- `A001911(n)+1-A052955(n)` -/
def P14198643622226859302.Spec : Prop :=
  ∀ n, P14198643622226859302.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14198643622226859302.correct : P14198643622226859302.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P14198643622226859302.a, A295724.P6874627718881574676.a] [A001911, A001911.P2299546665043418976.a, A052955, A052955.P5313474801376957548.a, A000045, A000045.P11838749114346432762.a]

end A295724

/-! ## A295724.P6889165136640439961

`A071679(n+1)-A063759(n)`
-/

namespace A295724.P6889165136640439961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071679 (n + 1) - A063759 n

end

end A295724.P6889165136640439961

namespace A295724

/-- `A071679(n+1)-A063759(n)` -/
def P6889165136640439961.Spec : Prop :=
  ∀ n, P6889165136640439961.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6889165136640439961.correct : P6889165136640439961.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P6889165136640439961.a, A295724.P6874627718881574676.a] [A063759, A063759.P13169766541335737416.a, A071679, A071679.P9681515211929280395.a]

end A295724

/-! ## A295724.P5799251949315950879

`A079289(n+1)-A060546(n)`
-/

namespace A295724.P5799251949315950879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079289 (n + 1) - A060546 n

end

end A295724.P5799251949315950879

namespace A295724

/-- `A079289(n+1)-A060546(n)` -/
def P5799251949315950879.Spec : Prop :=
  ∀ n, P5799251949315950879.a n = A295724 n

end A295724

/-! ## A295724.P13515526381056085757

`A020695(n)-A164090(n+1)`
-/

namespace A295724.P13515526381056085757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - A164090 (n + 1)

end

end A295724.P13515526381056085757

namespace A295724

/-- `A020695(n)-A164090(n+1)` -/
def P13515526381056085757.Spec : Prop :=
  ∀ n, P13515526381056085757.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13515526381056085757.correct : P13515526381056085757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P13515526381056085757.a, A295724.P6874627718881574676.a] [A020695, A020695.P5292720263086745780.a, A164090, A164090.P6257059095248151761.a]

end A295724

/-! ## A295724.P5815501558586208221

`A018910(n)-A209722(n+1)`
-/

namespace A295724.P5815501558586208221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018910 n - A209722 (n + 1)

end

end A295724.P5815501558586208221

namespace A295724

/-- `A018910(n)-A209722(n+1)` -/
def P5815501558586208221.Spec : Prop :=
  ∀ n, P5815501558586208221.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5815501558586208221.correct : P5815501558586208221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P5815501558586208221.a, A295724.P6874627718881574676.a] [A018910, A018910.P6801859677616987351.a, A209722, A209722.P13005166823701892613.a]

end A295724

/-! ## A295724.P84042302221572993

`A048577(n)-A209721(n+1)`
-/

namespace A295724.P84042302221572993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048577 n - A209721 (n + 1)

end

end A295724.P84042302221572993

namespace A295724

/-- `A048577(n)-A209721(n+1)` -/
def P84042302221572993.Spec : Prop :=
  ∀ n, P84042302221572993.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P84042302221572993.correct : P84042302221572993.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P84042302221572993.a, A295724.P6874627718881574676.a] [A048577, A048577.P13834030148595370685.a, A209721, A209721.P2895894640332789596.a]

end A295724

/-! ## A295724.P8952428646093323560

`A000071(n+3)-A052955(n)`
-/

namespace A295724.P8952428646093323560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3) - A052955 n

end

end A295724.P8952428646093323560

namespace A295724

/-- `A000071(n+3)-A052955(n)` -/
def P8952428646093323560.Spec : Prop :=
  ∀ n, P8952428646093323560.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8952428646093323560.correct : P8952428646093323560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P8952428646093323560.a, A295724.P6874627718881574676.a] [A000071, A000071.P17543778731970887199.a, A052955, A052955.P5313474801376957548.a, A000045, A000045.P11838749114346432762.a]

end A295724

/-! ## A295724.P5506994064997444552

`∑[∑[A212804(n)]]-A052955(n)`
-/

namespace A295724.P5506994064997444552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A052955 n

end

end A295724.P5506994064997444552

namespace A295724

/-- `∑[∑[A212804(n)]]-A052955(n)` -/
def P5506994064997444552.Spec : Prop :=
  ∀ n, P5506994064997444552.a n = A295724 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P5506994064997444552.correct : P5506994064997444552.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295724] [A295724.P5506994064997444552.f2, A295724.P5506994064997444552.f1, A295724.P5506994064997444552.a, A295724.P6874627718881574676.a] [A052955, A052955.P5313474801376957548.a, A212804, A212804.P11720252403142705008.a]

end A295724

/-! ## A295724.P849761059642367304

`∑[A000045(n+1)]-A052955(n)`
-/

namespace A295724.P849761059642367304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A052955 n

end

end A295724.P849761059642367304

namespace A295724

/-- `∑[A000045(n+1)]-A052955(n)` -/
def P849761059642367304.Spec : Prop :=
  ∀ n, P849761059642367304.a n = A295724 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P849761059642367304.correct : P849761059642367304.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295724] [A295724.P849761059642367304.f1, A295724.P849761059642367304.a, A295724.P6874627718881574676.a] [A000045, A000045.P11838749114346432762.a, A052955, A052955.P5313474801376957548.a]

end A295724

/-!
# A295725: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = 0, a(2) = -1, a(3) = 1.

The programs for A295725, the canonical program `A295725.P15870256712798276768` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295725 has offset 0).

The definition of A295725 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295725.P15870256712798276768`, by `A295725.P15870256712798276768.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295725.P420127338529822039

`ogf((-x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295725.P420127338529822039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, -1, 2] [1, -1, -3, 2, 2] n

end

end A295725.P420127338529822039

namespace A295725

/-- `ogf((-x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P420127338529822039.Spec : Prop :=
  ∀ n, P420127338529822039.a n = A295725 n

/-- Found by the tactic `generating_function`. -/
theorem P420127338529822039.correct : P420127338529822039.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295725, Nat.add_sub_cancel, A295725.P420127338529822039.a, A295725.P15870256712798276768.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295725

/-! ## A295725.P15870256712798276768

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=0, a(2)=-1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295725

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P15870256712798276768.Spec : Prop :=
  ∀ n, P15870256712798276768.a n = A295725 n

theorem P15870256712798276768.correct : P15870256712798276768.Spec := by
  intro n
  simp only [A295725]

end A295725

/-! ## A295725.P9197358621759360517

`∑[a(n-1)-(1-a(n-2))]-n-A052552(n)` with `a(0)=2, a(1)=0, a(2)=2`
-/

namespace A295725.P9197358621759360517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 0, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ) - A052552 n

end

end A295725.P9197358621759360517

namespace A295725

/-- `∑[a(n-1)-(1-a(n-2))]-n-A052552(n)` -/
def P9197358621759360517.Spec : Prop :=
  ∀ n, P9197358621759360517.a n = A295725 n

end A295725

/-! ## A295725.P2994831321887023527

`A212804(n)-A077957(n)`
-/

namespace A295725.P2994831321887023527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n - A077957 n

end

end A295725.P2994831321887023527

namespace A295725

/-- `A212804(n)-A077957(n)` -/
def P2994831321887023527.Spec : Prop :=
  ∀ n, P2994831321887023527.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2994831321887023527.correct : P2994831321887023527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P2994831321887023527.a, A295725.P15870256712798276768.a] [A077957, A077957.P5207507075211113912.a, A212804, A212804.P11720252403142705008.a]

end A295725

/-! ## A295725.P14646129512047447196

`A212804(n)-Δ[A016116(n+1)]`
-/

namespace A295725.P14646129512047447196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n - (f1 (n + 1) - f1 n)

end

end A295725.P14646129512047447196

namespace A295725

/-- `A212804(n)-Δ[A016116(n+1)]` -/
def P14646129512047447196.Spec : Prop :=
  ∀ n, P14646129512047447196.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14646129512047447196.correct : P14646129512047447196.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P14646129512047447196.f1, A295725.P14646129512047447196.a, A295725.P15870256712798276768.a] [A016116, A016116.P661627231399665482.a, A212804, A212804.P11720252403142705008.a]

end A295725

/-! ## A295725.P4684882318153070925

`Δ[A016116(n)]-(A016116(n)-A212804(n))`
-/

namespace A295725.P4684882318153070925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A016116 n - A212804 n)

end

end A295725.P4684882318153070925

namespace A295725

/-- `Δ[A016116(n)]-(A016116(n)-A212804(n))` -/
def P4684882318153070925.Spec : Prop :=
  ∀ n, P4684882318153070925.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4684882318153070925.correct : P4684882318153070925.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P4684882318153070925.f1, A295725.P4684882318153070925.a, A295725.P15870256712798276768.a] [A016116, A016116.P661627231399665482.a, A212804, A212804.P11720252403142705008.a]

end A295725

/-! ## A295725.P3166570134072577098

`A152166(n+1)+A152166(n)-A152163(n+1)`
-/

namespace A295725.P3166570134072577098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152166 (n + 1) + (A152166 n - A152163 (n + 1))

end

end A295725.P3166570134072577098

namespace A295725

/-- `A152166(n+1)+A152166(n)-A152163(n+1)` -/
def P3166570134072577098.Spec : Prop :=
  ∀ n, P3166570134072577098.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3166570134072577098.correct : P3166570134072577098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P3166570134072577098.a, A295725.P15870256712798276768.a] [A152163, A152163.P15912959983015136417.a, A152166, A152166.P11103362206813854241.a]

end A295725

/-! ## A295725.P5778030849168827620

`A135530(A109613(n))+A212804(n)-A135530(n)`
-/

namespace A295725.P5778030849168827620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135530 (A109613 n).toNat + (A212804 n - A135530 n)

end

end A295725.P5778030849168827620

namespace A295725

/-- `A135530(A109613(n))+A212804(n)-A135530(n)` -/
def P5778030849168827620.Spec : Prop :=
  ∀ n, P5778030849168827620.a n = A295725 n

end A295725

/-! ## A295725.P8977689536017205613

`A000045(n)-A016116(n)-a(n-1)` with `a(0)=0`
-/

namespace A295725.P8977689536017205613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A000045 n - A016116 n - a (n - 1)

end

end A295725.P8977689536017205613

namespace A295725

/-- `A000045(n)-A016116(n)-a(n-1)` -/
def P8977689536017205613.Spec : Prop :=
  ∀ n, P8977689536017205613.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8977689536017205613.correct : P8977689536017205613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P8977689536017205613.a, A295725.P15870256712798276768.a] [A000045, A000045.P11838749114346432762.a, A016116, A016116.P661627231399665482.a]

end A295725

/-! ## A295725.P6274569103798639448

`Δ[A174959(n)]`
-/

namespace A295725.P6274569103798639448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174959 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P6274569103798639448

namespace A295725

/-- `Δ[A174959(n)]` -/
def P6274569103798639448.Spec : Prop :=
  ∀ n, P6274569103798639448.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6274569103798639448.correct : P6274569103798639448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P6274569103798639448.f1, A295725.P6274569103798639448.a, A295725.P15870256712798276768.a] [A174959, A174959.P10307397227822754556.a]

end A295725

/-! ## A295725.P17789000027187911613

`Δ[A001611(n)-A060546(n)]`
-/

namespace A295725.P17789000027187911613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - A060546 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P17789000027187911613

namespace A295725

/-- `Δ[A001611(n)-A060546(n)]` -/
def P17789000027187911613.Spec : Prop :=
  ∀ n, P17789000027187911613.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17789000027187911613.correct : P17789000027187911613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P17789000027187911613.f1, A295725.P17789000027187911613.a, A295725.P15870256712798276768.a] [A001611, A001611.P16593652898942925329.a, A060546, A060546.P1654444225821562750.a, A000045, A000045.P11838749114346432762.a, A016116, A016116.P661627231399665482.a]

end A295725

/-! ## A295725.P11262817479485848829

`A174959(n+1)-A174959(n)`
-/

namespace A295725.P11262817479485848829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174959 (n + 1) - A174959 n

end

end A295725.P11262817479485848829

namespace A295725

/-- `A174959(n+1)-A174959(n)` -/
def P11262817479485848829.Spec : Prop :=
  ∀ n, P11262817479485848829.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11262817479485848829.correct : P11262817479485848829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P11262817479485848829.a, A295725.P15870256712798276768.a] [A174959, A174959.P10307397227822754556.a]

end A295725

/-! ## A295725.P13442444454296593790

`A097896(n+1)-A295619(n)`
-/

namespace A295725.P13442444454296593790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097896 (n + 1) - A295619 n

end

end A295725.P13442444454296593790

namespace A295725

/-- `A097896(n+1)-A295619(n)` -/
def P13442444454296593790.Spec : Prop :=
  ∀ n, P13442444454296593790.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13442444454296593790.correct : P13442444454296593790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P13442444454296593790.a, A295725.P15870256712798276768.a] [A097896, A097896.P18212603294401441639.a, A295619, A295619.P12942670421641341551.a]

end A295725

/-! ## A295725.P639669053033474292

`Δ[A001611(n)-∑[A131575(n)]]`
-/

namespace A295725.P639669053033474292
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P639669053033474292

namespace A295725

/-- `Δ[A001611(n)-∑[A131575(n)]]` -/
def P639669053033474292.Spec : Prop :=
  ∀ n, P639669053033474292.a n = A295725 n

end A295725

/-! ## A295725.P12987949347538669500

`Δ[A000045(n)-Δ[A027383(n)]]`
-/

namespace A295725.P12987949347538669500
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P12987949347538669500

namespace A295725

/-- `Δ[A000045(n)-Δ[A027383(n)]]` -/
def P12987949347538669500.Spec : Prop :=
  ∀ n, P12987949347538669500.a n = A295725 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P12987949347538669500.correct : P12987949347538669500.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295725] [A295725.P12987949347538669500.f2, A295725.P12987949347538669500.f1, A295725.P12987949347538669500.a, A295725.P15870256712798276768.a] [A000045, A000045.P11838749114346432762.a, A027383, A027383.P10469167402787846246.a]

end A295725

/-! ## A295725.P2512526445902748978

`Δ[A001611(n)-Δ[A027383(n)]]`
-/

namespace A295725.P2512526445902748978
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P2512526445902748978

namespace A295725

/-- `Δ[A001611(n)-Δ[A027383(n)]]` -/
def P2512526445902748978.Spec : Prop :=
  ∀ n, P2512526445902748978.a n = A295725 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2512526445902748978.correct : P2512526445902748978.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295725] [A295725.P2512526445902748978.f2, A295725.P2512526445902748978.f1, A295725.P2512526445902748978.a, A295725.P15870256712798276768.a] [A001611, A001611.P16593652898942925329.a, A027383, A027383.P10469167402787846246.a, A000045, A000045.P11838749114346432762.a]

end A295725

/-! ## A295725.P2660243385767504359

`Δ[A000045(n)-A016116(n+1)]`
-/

namespace A295725.P2660243385767504359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - A016116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P2660243385767504359

namespace A295725

/-- `Δ[A000045(n)-A016116(n+1)]` -/
def P2660243385767504359.Spec : Prop :=
  ∀ n, P2660243385767504359.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2660243385767504359.correct : P2660243385767504359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P2660243385767504359.f1, A295725.P2660243385767504359.a, A295725.P15870256712798276768.a] [A000045, A000045.P11838749114346432762.a, A016116, A016116.P661627231399665482.a]

end A295725

/-! ## A295725.P9779702304530196356

`Δ[A001611(n)-A016116(n+1)]`
-/

namespace A295725.P9779702304530196356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n - A016116 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P9779702304530196356

namespace A295725

/-- `Δ[A001611(n)-A016116(n+1)]` -/
def P9779702304530196356.Spec : Prop :=
  ∀ n, P9779702304530196356.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9779702304530196356.correct : P9779702304530196356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P9779702304530196356.f1, A295725.P9779702304530196356.a, A295725.P15870256712798276768.a] [A001611, A001611.P16593652898942925329.a, A016116, A016116.P661627231399665482.a, A000045, A000045.P11838749114346432762.a]

end A295725

/-! ## A295725.P15750609198641897385

`Δ[A001611(n)]-A131575(n+1)`
-/

namespace A295725.P15750609198641897385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A131575 (n + 1)

end

end A295725.P15750609198641897385

namespace A295725

/-- `Δ[A001611(n)]-A131575(n+1)` -/
def P15750609198641897385.Spec : Prop :=
  ∀ n, P15750609198641897385.a n = A295725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15750609198641897385.correct : P15750609198641897385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295725] [A295725.P15750609198641897385.f1, A295725.P15750609198641897385.a, A295725.P15870256712798276768.a] [A001611, A001611.P16593652898942925329.a, A131575, A131575.P55044588801403838.a, A000045, A000045.P11838749114346432762.a, A131572, A131572.P9577111679709135137.a]

end A295725

/-! ## A295725.P4227009779945296860

`Δ[A000045(n)-Δ[A163978(n+1)]]`
-/

namespace A295725.P4227009779945296860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163978 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295725.P4227009779945296860

namespace A295725

/-- `Δ[A000045(n)-Δ[A163978(n+1)]]` -/
def P4227009779945296860.Spec : Prop :=
  ∀ n, P4227009779945296860.a n = A295725 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4227009779945296860.correct : P4227009779945296860.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295725] [A295725.P4227009779945296860.f2, A295725.P4227009779945296860.f1, A295725.P4227009779945296860.a, A295725.P15870256712798276768.a] [A000045, A000045.P11838749114346432762.a, A163978, A163978.P8137718997564958741.a]

end A295725

/-!
# A295726: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = -1, a(2) = 1, a(3) = 1.

The programs for A295726, the canonical program `A295726.P14168090925821926102` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295726 has offset 0).

The definition of A295726 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295726.P14168090925821926102`, by `A295726.P14168090925821926102.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295726.P9448066875609145340

`ogf((-x+2x^2+3x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295726.P9448066875609145340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 2, 3] [1, -1, -3, 2, 2] n

end

end A295726.P9448066875609145340

namespace A295726

/-- `ogf((-x+2x^2+3x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P9448066875609145340.Spec : Prop :=
  ∀ n, P9448066875609145340.a n = A295726 n

/-- Found by the tactic `generating_function`. -/
theorem P9448066875609145340.correct : P9448066875609145340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295726, Nat.add_sub_cancel, A295726.P9448066875609145340.a, A295726.P14168090925821926102.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295726

/-! ## A295726.P14168090925821926102

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=-1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295726

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P14168090925821926102.Spec : Prop :=
  ∀ n, P14168090925821926102.a n = A295726 n

theorem P14168090925821926102.correct : P14168090925821926102.Spec := by
  intro n
  simp only [A295726]

end A295726

/-! ## A295726.P16206769477698791309

`A295732(n)+A077957(n)`
-/

namespace A295726.P16206769477698791309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 n + A077957 n

end

end A295726.P16206769477698791309

namespace A295726

/-- `A295732(n)+A077957(n)` -/
def P16206769477698791309.Spec : Prop :=
  ∀ n, P16206769477698791309.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16206769477698791309.correct : P16206769477698791309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P16206769477698791309.a, A295726.P14168090925821926102.a] [A077957, A077957.P5207507075211113912.a, A295732, A295732.P11054702197522957929.a]

end A295726

/-! ## A295726.P7600854821328427839

`A295857(n)-A000045(n)`
-/

namespace A295726.P7600854821328427839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n - A000045 n

end

end A295726.P7600854821328427839

namespace A295726

/-- `A295857(n)-A000045(n)` -/
def P7600854821328427839.Spec : Prop :=
  ∀ n, P7600854821328427839.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7600854821328427839.correct : P7600854821328427839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P7600854821328427839.a, A295726.P14168090925821926102.a] [A000045, A000045.P11838749114346432762.a, A295857, A295857.P1054551064563261168.a]

end A295726

/-! ## A295726.P16917468603829419369

`A295731(n)-A028892(n)`
-/

namespace A295726.P16917468603829419369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n - A028892 n

end

end A295726.P16917468603829419369

namespace A295726

/-- `A295731(n)-A028892(n)` -/
def P16917468603829419369.Spec : Prop :=
  ∀ n, P16917468603829419369.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16917468603829419369.correct : P16917468603829419369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P16917468603829419369.a, A295726.P14168090925821926102.a] [A028892, A028892.P5173531447932648388.a, A295731, A295731.P5536216358514769439.a]

end A295726

/-! ## A295726.P13140016638884823392

`A295734(n+1)+A295734(n)`
-/

namespace A295726.P13140016638884823392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295734 (n + 1) + A295734 n

end

end A295726.P13140016638884823392

namespace A295726

/-- `A295734(n+1)+A295734(n)` -/
def P13140016638884823392.Spec : Prop :=
  ∀ n, P13140016638884823392.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13140016638884823392.correct : P13140016638884823392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P13140016638884823392.a, A295726.P14168090925821926102.a] [A295734, A295734.P3626441159553712081.a]

end A295726

/-! ## A295726.P18427506711270824317

`A295730(n+1)-A077957(n+1)/2`
-/

namespace A295726.P18427506711270824317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295730 (n + 1) : ℚ) - (A077957 (n + 1) : ℚ) / 2

end

end A295726.P18427506711270824317

namespace A295726

/-- `A295730(n+1)-A077957(n+1)/2` -/
def P18427506711270824317.Spec : Prop :=
  ∀ n, P18427506711270824317.a n = (A295726 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18427506711270824317.correct : P18427506711270824317.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P18427506711270824317.a, A295726.P14168090925821926102.a] [A077957, A077957.P5207507075211113912.a, A295730, A295730.P16489745520247904694.a]

end A295726

/-! ## A295726.P895268775206846667

`A295728(n)+A295730(n)-A005672(n)`
-/

namespace A295726.P895268775206846667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295730 n - A005672 n)

end

end A295726.P895268775206846667

namespace A295726

/-- `A295728(n)+A295730(n)-A005672(n)` -/
def P895268775206846667.Spec : Prop :=
  ∀ n, P895268775206846667.a n = A295726 n

end A295726

/-! ## A295726.P4037308888398944508

`A295735(n)+A005672(n)-A295725(n)`
-/

namespace A295726.P4037308888398944508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A005672 n - A295725 n

end

end A295726.P4037308888398944508

namespace A295726

/-- `A295735(n)+A005672(n)-A295725(n)` -/
def P4037308888398944508.Spec : Prop :=
  ∀ n, P4037308888398944508.a n = A295726 n

end A295726

/-! ## A295726.P4982452824973283255

`A295735(n)+A295735(n)-A295733(n)`
-/

namespace A295726.P4982452824973283255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + (A295735 n - A295733 n)

end

end A295726.P4982452824973283255

namespace A295726

/-- `A295735(n)+A295735(n)-A295733(n)` -/
def P4982452824973283255.Spec : Prop :=
  ∀ n, P4982452824973283255.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4982452824973283255.correct : P4982452824973283255.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P4982452824973283255.a, A295726.P14168090925821926102.a] [A295733, A295733.P3338413264248857186.a, A295735, A295735.P14099339525112978363.a]

end A295726

/-! ## A295726.P2662692328660612960

`A295724(n)+A295724(n)-Δ[A295724(n)]`
-/

namespace A295726.P2662692328660612960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + (A295724 n - (f1 (n + 1) - f1 n))

end

end A295726.P2662692328660612960

namespace A295726

/-- `A295724(n)+A295724(n)-Δ[A295724(n)]` -/
def P2662692328660612960.Spec : Prop :=
  ∀ n, P2662692328660612960.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2662692328660612960.correct : P2662692328660612960.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P2662692328660612960.f1, A295726.P2662692328660612960.a, A295726.P14168090925821926102.a] [A295724, A295724.P6874627718881574676.a]

end A295726

/-! ## A295726.P14278363585959511138

`A005672(n+1)+A295724(n)-A000045(n)`
-/

namespace A295726.P14278363585959511138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295724 n - A000045 n)

end

end A295726.P14278363585959511138

namespace A295726

/-- `A005672(n+1)+A295724(n)-A000045(n)` -/
def P14278363585959511138.Spec : Prop :=
  ∀ n, P14278363585959511138.a n = A295726 n

end A295726

/-! ## A295726.P9639418131171862554

`A005672(n+1)+A295735(n)-A005672(n)`
-/

namespace A295726.P9639418131171862554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295735 n - A005672 n)

end

end A295726.P9639418131171862554

namespace A295726

/-- `A005672(n+1)+A295735(n)-A005672(n)` -/
def P9639418131171862554.Spec : Prop :=
  ∀ n, P9639418131171862554.a n = A295726 n

end A295726

/-! ## A295726.P4498599290428689075

`A295729(n)+A005672(n+1)-A295727(n)`
-/

namespace A295726.P4498599290428689075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A005672 (n + 1) - A295727 n

end

end A295726.P4498599290428689075

namespace A295726

/-- `A295729(n)+A005672(n+1)-A295727(n)` -/
def P4498599290428689075.Spec : Prop :=
  ∀ n, P4498599290428689075.a n = A295726 n

end A295726

/-! ## A295726.P9384216981682687934

`A295728(n)+A295729(n)-A005672(n+1)`
-/

namespace A295726.P9384216981682687934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295729 n - A005672 (n + 1))

end

end A295726.P9384216981682687934

namespace A295726

/-- `A295728(n)+A295729(n)-A005672(n+1)` -/
def P9384216981682687934.Spec : Prop :=
  ∀ n, P9384216981682687934.a n = A295726 n

end A295726

/-! ## A295726.P4133028450792239989

`A005672(n+1)+A295731(n)-A295730(n)`
-/

namespace A295726.P4133028450792239989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295731 n - A295730 n)

end

end A295726.P4133028450792239989

namespace A295726

/-- `A005672(n+1)+A295731(n)-A295730(n)` -/
def P4133028450792239989.Spec : Prop :=
  ∀ n, P4133028450792239989.a n = A295726 n

end A295726

/-! ## A295726.P9564224598639979309

`A295733(n+1)+A295737(n)-A295733(n)`
-/

namespace A295726.P9564224598639979309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + (A295737 n - A295733 n)

end

end A295726.P9564224598639979309

namespace A295726

/-- `A295733(n+1)+A295737(n)-A295733(n)` -/
def P9564224598639979309.Spec : Prop :=
  ∀ n, P9564224598639979309.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9564224598639979309.correct : P9564224598639979309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P9564224598639979309.a, A295726.P14168090925821926102.a] [A295733, A295733.P3338413264248857186.a, A295737, A295737.P8369836296426354131.a]

end A295726

/-! ## A295726.P3609436674290372401

`A000071(n+1)+A295857(n)-A000071(n+2)`
-/

namespace A295726.P3609436674290372401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (A295857 n - A000071 (n + 2))

end

end A295726.P3609436674290372401

namespace A295726

/-- `A000071(n+1)+A295857(n)-A000071(n+2)` -/
def P3609436674290372401.Spec : Prop :=
  ∀ n, P3609436674290372401.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3609436674290372401.correct : P3609436674290372401.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P3609436674290372401.a, A295726.P14168090925821926102.a] [A000071, A000071.P17543778731970887199.a, A295857, A295857.P1054551064563261168.a, A000045, A000045.P11838749114346432762.a]

end A295726

/-! ## A295726.P7959417207348792381

`A295719(n)-A000285(n)`
-/

namespace A295726.P7959417207348792381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295719 n - A000285 n

end

end A295726.P7959417207348792381

namespace A295726

/-- `A295719(n)-A000285(n)` -/
def P7959417207348792381.Spec : Prop :=
  ∀ n, P7959417207348792381.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7959417207348792381.correct : P7959417207348792381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P7959417207348792381.a, A295726.P14168090925821926102.a] [A000285, A000285.P4375140302630972773.a, A295719, A295719.P13434384281620773853.a]

end A295726

/-! ## A295726.P13427868197693006910

`A295732(n+1)-A295730(n)`
-/

namespace A295726.P13427868197693006910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) - A295730 n

end

end A295726.P13427868197693006910

namespace A295726

/-- `A295732(n+1)-A295730(n)` -/
def P13427868197693006910.Spec : Prop :=
  ∀ n, P13427868197693006910.a n = A295726 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13427868197693006910.correct : P13427868197693006910.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295726] [A295726.P13427868197693006910.a, A295726.P14168090925821926102.a] [A295730, A295730.P16489745520247904694.a, A295732, A295732.P11054702197522957929.a]

end A295726

/-!
# A295727: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = 1, a(2) = 1, a(3) = 1.

The programs for A295727, the canonical program `A295727.P3336808629913119030` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295727 has offset 0).

The definition of A295727 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295727.P3336808629913119030`, by `A295727.P3336808629913119030.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295727.P3156397564517922993

`ogf((-1+2x+3x^2-5x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295727.P3156397564517922993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 2, 3, -5] [1, -1, -3, 2, 2] n

end

end A295727.P3156397564517922993

namespace A295727

/-- `ogf((-1+2x+3x^2-5x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P3156397564517922993.Spec : Prop :=
  ∀ n, P3156397564517922993.a n = A295727 n

/-- Found by the tactic `generating_function`. -/
theorem P3156397564517922993.correct : P3156397564517922993.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295727, Nat.add_sub_cancel, A295727.P3156397564517922993.a, A295727.P3336808629913119030.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295727

/-! ## A295727.P3336808629913119030

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295727

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P3336808629913119030.Spec : Prop :=
  ∀ n, P3336808629913119030.a n = A295727 n

theorem P3336808629913119030.correct : P3336808629913119030.Spec := by
  intro n
  simp only [A295727]

end A295727

/-! ## A295727.P7865151836478146556

`A295860(n)-A028892(n)`
-/

namespace A295727.P7865151836478146556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 n - A028892 n

end

end A295727.P7865151836478146556

namespace A295727

/-- `A295860(n)-A028892(n)` -/
def P7865151836478146556.Spec : Prop :=
  ∀ n, P7865151836478146556.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7865151836478146556.correct : P7865151836478146556.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P7865151836478146556.a, A295727.P3336808629913119030.a] [A028892, A028892.P5173531447932648388.a, A295860, A295860.P3988941888924118526.a]

end A295727

/-! ## A295727.P10184922658767205976

`A016116(n)+A295860(n)-A000045(n)`
-/

namespace A295727.P10184922658767205976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n + (A295860 n - A000045 n)

end

end A295727.P10184922658767205976

namespace A295727

/-- `A016116(n)+A295860(n)-A000045(n)` -/
def P10184922658767205976.Spec : Prop :=
  ∀ n, P10184922658767205976.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10184922658767205976.correct : P10184922658767205976.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P10184922658767205976.a, A295727.P3336808629913119030.a] [A000045, A000045.P11838749114346432762.a, A016116, A016116.P661627231399665482.a, A295860, A295860.P3988941888924118526.a]

end A295727

/-! ## A295727.P12447824508961271642

`Δ[A295723(abs(1-n))]`
-/

namespace A295727.P12447824508961271642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295727.P12447824508961271642

namespace A295727

/-- `Δ[A295723(abs(1-n))]` -/
def P12447824508961271642.Spec : Prop :=
  ∀ n, P12447824508961271642.a n = A295727 n

end A295727

/-! ## A295727.P13556250679473312982

`Δ[A000211(n)-A016116(n)]`
-/

namespace A295727.P13556250679473312982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 n - A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295727.P13556250679473312982

namespace A295727

/-- `Δ[A000211(n)-A016116(n)]` -/
def P13556250679473312982.Spec : Prop :=
  ∀ n, P13556250679473312982.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13556250679473312982.correct : P13556250679473312982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P13556250679473312982.f1, A295727.P13556250679473312982.a, A295727.P3336808629913119030.a] [A000211, A000211.P1894842817277107205.a, A016116, A016116.P661627231399665482.a]

end A295727

/-! ## A295727.P10214391979832001339

`A022086(n)-A097896(n+1)`
-/

namespace A295727.P10214391979832001339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022086 n - A097896 (n + 1)

end

end A295727.P10214391979832001339

namespace A295727

/-- `A022086(n)-A097896(n+1)` -/
def P10214391979832001339.Spec : Prop :=
  ∀ n, P10214391979832001339.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10214391979832001339.correct : P10214391979832001339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P10214391979832001339.a, A295727.P3336808629913119030.a] [A022086, A022086.P12032342305681498850.a, A097896, A097896.P18212603294401441639.a, A187893, A187893.P11336405958645449488.a]

end A295727

/-! ## A295727.P9565258324422924966

`A000045(n)+A295733(n)-A295737(n)`
-/

namespace A295727.P9565258324422924966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A295733 n - A295737 n)

end

end A295727.P9565258324422924966

namespace A295727

/-- `A000045(n)+A295733(n)-A295737(n)` -/
def P9565258324422924966.Spec : Prop :=
  ∀ n, P9565258324422924966.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9565258324422924966.correct : P9565258324422924966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P9565258324422924966.a, A295727.P3336808629913119030.a] [A000045, A000045.P11838749114346432762.a, A295733, A295733.P3338413264248857186.a, A295737, A295737.P8369836296426354131.a]

end A295727

/-! ## A295727.P15467459130723372452

`A005672(n)+A295730(n)-A295733(n)`
-/

namespace A295727.P15467459130723372452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295730 n - A295733 n)

end

end A295727.P15467459130723372452

namespace A295727

/-- `A005672(n)+A295730(n)-A295733(n)` -/
def P15467459130723372452.Spec : Prop :=
  ∀ n, P15467459130723372452.a n = A295727 n

end A295727

/-! ## A295727.P7140973404216339556

`A005672(n+1)+A005672(n+1)-A295728(n)`
-/

namespace A295727.P7140973404216339556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A005672 (n + 1) - A295728 n)

end

end A295727.P7140973404216339556

namespace A295727

/-- `A005672(n+1)+A005672(n+1)-A295728(n)` -/
def P7140973404216339556.Spec : Prop :=
  ∀ n, P7140973404216339556.a n = A295727 n

end A295727

/-! ## A295727.P13090353723105978030

`A295721(n)-A295723(n)`
-/

namespace A295727.P13090353723105978030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295721 n - A295723 n

end

end A295727.P13090353723105978030

namespace A295727

/-- `A295721(n)-A295723(n)` -/
def P13090353723105978030.Spec : Prop :=
  ∀ n, P13090353723105978030.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13090353723105978030.correct : P13090353723105978030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P13090353723105978030.a, A295727.P3336808629913119030.a] [A295721, A295721.P3379632860584706296.a, A295723, A295723.P13283734477630448909.a]

end A295727

/-! ## A295727.P18234009112493065206

`2*A295730(n)-A295732(n)`
-/

namespace A295727.P18234009112493065206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295730 n - A295732 n

end

end A295727.P18234009112493065206

namespace A295727

/-- `2*A295730(n)-A295732(n)` -/
def P18234009112493065206.Spec : Prop :=
  ∀ n, P18234009112493065206.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18234009112493065206.correct : P18234009112493065206.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P18234009112493065206.a, A295727.P3336808629913119030.a] [A295730, A295730.P16489745520247904694.a, A295732, A295732.P11054702197522957929.a]

end A295727

/-! ## A295727.P9402321663649914445

`A295717(n)-(A000045(n)+A000032(n))`
-/

namespace A295727.P9402321663649914445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295717 n - (A000045 n + A000032 n)

end

end A295727.P9402321663649914445

namespace A295727

/-- `A295717(n)-(A000045(n)+A000032(n))` -/
def P9402321663649914445.Spec : Prop :=
  ∀ n, P9402321663649914445.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9402321663649914445.correct : P9402321663649914445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P9402321663649914445.a, A295727.P3336808629913119030.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295717, A295717.P13414992717580965932.a]

end A295727

/-! ## A295727.P3218102175951361086

`A295729(n)+A000045(n)-A295724(n)`
-/

namespace A295727.P3218102175951361086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A000045 n - A295724 n

end

end A295727.P3218102175951361086

namespace A295727

/-- `A295729(n)+A000045(n)-A295724(n)` -/
def P3218102175951361086.Spec : Prop :=
  ∀ n, P3218102175951361086.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3218102175951361086.correct : P3218102175951361086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P3218102175951361086.a, A295727.P3336808629913119030.a] [A000045, A000045.P11838749114346432762.a, A295724, A295724.P6874627718881574676.a, A295729, A295729.P6866657277444082549.a]

end A295727

/-! ## A295727.P4675015112423511305

`A295729(n)+A005672(n)-A295735(n)`
-/

namespace A295727.P4675015112423511305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A005672 n - A295735 n

end

end A295727.P4675015112423511305

namespace A295727

/-- `A295729(n)+A005672(n)-A295735(n)` -/
def P4675015112423511305.Spec : Prop :=
  ∀ n, P4675015112423511305.a n = A295727 n

end A295727

/-! ## A295727.P17622325399732404159

`A295721(n)-(A005672(n+1)+A000045(n))`
-/

namespace A295727.P17622325399732404159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295721 n - (A005672 (n + 1) + A000045 n)

end

end A295727.P17622325399732404159

namespace A295727

/-- `A295721(n)-(A005672(n+1)+A000045(n))` -/
def P17622325399732404159.Spec : Prop :=
  ∀ n, P17622325399732404159.a n = A295727 n

end A295727

/-! ## A295727.P12475315902203626904

`A295729(n)+A005672(n+1)-A295726(n)`
-/

namespace A295727.P12475315902203626904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A005672 (n + 1) - A295726 n

end

end A295727.P12475315902203626904

namespace A295727

/-- `A295729(n)+A005672(n+1)-A295726(n)` -/
def P12475315902203626904.Spec : Prop :=
  ∀ n, P12475315902203626904.a n = A295727 n

end A295727

/-! ## A295727.P919379119997311321

`A005672(n+1)+A295730(n)-A295735(n)`
-/

namespace A295727.P919379119997311321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295730 n - A295735 n)

end

end A295727.P919379119997311321

namespace A295727

/-- `A005672(n+1)+A295730(n)-A295735(n)` -/
def P919379119997311321.Spec : Prop :=
  ∀ n, P919379119997311321.a n = A295727 n

end A295727

/-! ## A295727.P1978137864461396897

`A295730(n+1)-(A295728(n)+A295725(n))`
-/

namespace A295727.P1978137864461396897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) - (A295728 n + A295725 n)

end

end A295727.P1978137864461396897

namespace A295727

/-- `A295730(n+1)-(A295728(n)+A295725(n))` -/
def P1978137864461396897.Spec : Prop :=
  ∀ n, P1978137864461396897.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1978137864461396897.correct : P1978137864461396897.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P1978137864461396897.a, A295727.P3336808629913119030.a] [A295725, A295725.P15870256712798276768.a, A295728, A295728.P2238248468902708364.a, A295730, A295730.P16489745520247904694.a]

end A295727

/-! ## A295727.P5609708219328411788

`A295723(n)+A295730(n)-A295730(n+1)`
-/

namespace A295727.P5609708219328411788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n + (A295730 n - A295730 (n + 1))

end

end A295727.P5609708219328411788

namespace A295727

/-- `A295723(n)+A295730(n)-A295730(n+1)` -/
def P5609708219328411788.Spec : Prop :=
  ∀ n, P5609708219328411788.a n = A295727 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5609708219328411788.correct : P5609708219328411788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295727] [A295727.P5609708219328411788.a, A295727.P3336808629913119030.a] [A295723, A295723.P13283734477630448909.a, A295730, A295730.P16489745520247904694.a]

end A295727

/-!
# A295728: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = -1, a(2) = 1, a(3) = 1.

The programs for A295728, the canonical program `A295728.P2238248468902708364` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295728 has offset 0).

The definition of A295728 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295728.P2238248468902708364`, by `A295728.P2238248468902708364.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295728.P13350994266849459736

`ogf((1-2x-x^2+5x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295728.P13350994266849459736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -1, 5] [1, -1, -3, 2, 2] n

end

end A295728.P13350994266849459736

namespace A295728

/-- `ogf((1-2x-x^2+5x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P13350994266849459736.Spec : Prop :=
  ∀ n, P13350994266849459736.a n = A295728 n

/-- Found by the tactic `generating_function`. -/
theorem P13350994266849459736.correct : P13350994266849459736.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295728, Nat.add_sub_cancel, A295728.P13350994266849459736.a, A295728.P2238248468902708364.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295728

/-! ## A295728.P2238248468902708364

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=-1, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295728

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P2238248468902708364.Spec : Prop :=
  ∀ n, P2238248468902708364.a n = A295728 n

theorem P2238248468902708364.correct : P2238248468902708364.Spec := by
  intro n
  simp only [A295728]

end A295728

/-! ## A295728.P702139975542121692

`A295733(n)+A077957(n)`
-/

namespace A295728.P702139975542121692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 n + A077957 n

end

end A295728.P702139975542121692

namespace A295728

/-- `A295733(n)+A077957(n)` -/
def P702139975542121692.Spec : Prop :=
  ∀ n, P702139975542121692.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P702139975542121692.correct : P702139975542121692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P702139975542121692.a, A295728.P2238248468902708364.a] [A077957, A077957.P5207507075211113912.a, A295733, A295733.P3338413264248857186.a]

end A295728

/-! ## A295728.P11836682919229437693

`A295724(n)+A152163(n)`
-/

namespace A295728.P11836682919229437693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + A152163 n

end

end A295728.P11836682919229437693

namespace A295728

/-- `A295724(n)+A152163(n)` -/
def P11836682919229437693.Spec : Prop :=
  ∀ n, P11836682919229437693.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11836682919229437693.correct : P11836682919229437693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P11836682919229437693.a, A295728.P2238248468902708364.a] [A152163, A152163.P15912959983015136417.a, A295724, A295724.P6874627718881574676.a]

end A295728

/-! ## A295728.P7164478435460084817

`A013655(n)-A164090(n+1)`
-/

namespace A295728.P7164478435460084817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 n - A164090 (n + 1)

end

end A295728.P7164478435460084817

namespace A295728

/-- `A013655(n)-A164090(n+1)` -/
def P7164478435460084817.Spec : Prop :=
  ∀ n, P7164478435460084817.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7164478435460084817.correct : P7164478435460084817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P7164478435460084817.a, A295728.P2238248468902708364.a] [A013655, A013655.P8111097168935384148.a, A164090, A164090.P6257059095248151761.a]

end A295728

/-! ## A295728.P4345552461245511894

`A295724(n)-Δ[Δ[A000045(n)]]`
-/

namespace A295728.P4345552461245511894
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n - (f1 (n + 1) - f1 n)

end

end A295728.P4345552461245511894

namespace A295728

/-- `A295724(n)-Δ[Δ[A000045(n)]]` -/
def P4345552461245511894.Spec : Prop :=
  ∀ n, P4345552461245511894.a n = A295728 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4345552461245511894.correct : P4345552461245511894.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295728] [A295728.P4345552461245511894.f2, A295728.P4345552461245511894.f1, A295728.P4345552461245511894.a, A295728.P2238248468902708364.a] [A000045, A000045.P11838749114346432762.a, A295724, A295724.P6874627718881574676.a]

end A295728

/-! ## A295728.P9788681236016225598

`A295860(n+1)-Δ[A016116(n)]`
-/

namespace A295728.P9788681236016225598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 (n + 1) - (f1 (n + 1) - f1 n)

end

end A295728.P9788681236016225598

namespace A295728

/-- `A295860(n+1)-Δ[A016116(n)]` -/
def P9788681236016225598.Spec : Prop :=
  ∀ n, P9788681236016225598.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9788681236016225598.correct : P9788681236016225598.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P9788681236016225598.f1, A295728.P9788681236016225598.a, A295728.P2238248468902708364.a] [A016116, A016116.P661627231399665482.a, A295860, A295860.P3988941888924118526.a]

end A295728

/-! ## A295728.P513279118976233446

`A028892(n+1)+A000032(n)-A016116(n)`
-/

namespace A295728.P513279118976233446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + (A000032 n - A016116 n)

end

end A295728.P513279118976233446

namespace A295728

/-- `A028892(n+1)+A000032(n)-A016116(n)` -/
def P513279118976233446.Spec : Prop :=
  ∀ n, P513279118976233446.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P513279118976233446.correct : P513279118976233446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P513279118976233446.a, A295728.P2238248468902708364.a] [A000032, A000032.P8352177345629330861.a, A016116, A016116.P661627231399665482.a, A028892, A028892.P5173531447932648388.a]

end A295728

/-! ## A295728.P5153674299210638514

`A000071(n+1)+A000032(n)-A052955(n)`
-/

namespace A295728.P5153674299210638514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (A000032 n - A052955 n)

end

end A295728.P5153674299210638514

namespace A295728

/-- `A000071(n+1)+A000032(n)-A052955(n)` -/
def P5153674299210638514.Spec : Prop :=
  ∀ n, P5153674299210638514.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5153674299210638514.correct : P5153674299210638514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P5153674299210638514.a, A295728.P2238248468902708364.a] [A000032, A000032.P8352177345629330861.a, A000071, A000071.P17543778731970887199.a, A052955, A052955.P5313474801376957548.a, A000045, A000045.P11838749114346432762.a]

end A295728

/-! ## A295728.P6470277190916711585

`A005672(n+1)+A005672(n+1)-A295727(n)`
-/

namespace A295728.P6470277190916711585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A005672 (n + 1) - A295727 n)

end

end A295728.P6470277190916711585

namespace A295728

/-- `A005672(n+1)+A005672(n+1)-A295727(n)` -/
def P6470277190916711585.Spec : Prop :=
  ∀ n, P6470277190916711585.a n = A295728 n

end A295728

/-! ## A295728.P9533128198294188332

`A295860(n+1)+A016116(n)-A016116(n+1)`
-/

namespace A295728.P9533128198294188332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 (n + 1) + (A016116 n - A016116 (n + 1))

end

end A295728.P9533128198294188332

namespace A295728

/-- `A295860(n+1)+A016116(n)-A016116(n+1)` -/
def P9533128198294188332.Spec : Prop :=
  ∀ n, P9533128198294188332.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9533128198294188332.correct : P9533128198294188332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P9533128198294188332.a, A295728.P2238248468902708364.a] [A016116, A016116.P661627231399665482.a, A295860, A295860.P3988941888924118526.a]

end A295728

/-! ## A295728.P4483078124518702163

`A000045(n+1)+A000032(n)-A029744(n+2)`
-/

namespace A295728.P4483078124518702163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A000032 n - A029744 (n + 2))

end

end A295728.P4483078124518702163

namespace A295728

/-- `A000045(n+1)+A000032(n)-A029744(n+2)` -/
def P4483078124518702163.Spec : Prop :=
  ∀ n, P4483078124518702163.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4483078124518702163.correct : P4483078124518702163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P4483078124518702163.a, A295728.P2238248468902708364.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A029744, A029744.P1115822501332250061.a]

end A295728

/-! ## A295728.P3897144887079206501

`A295735(n)-A028892(n)`
-/

namespace A295728.P3897144887079206501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n - A028892 n

end

end A295728.P3897144887079206501

namespace A295728

/-- `A295735(n)-A028892(n)` -/
def P3897144887079206501.Spec : Prop :=
  ∀ n, P3897144887079206501.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3897144887079206501.correct : P3897144887079206501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P3897144887079206501.a, A295728.P2238248468902708364.a] [A028892, A028892.P5173531447932648388.a, A295735, A295735.P14099339525112978363.a]

end A295728

/-! ## A295728.P227114956661013029

`A391682(n+1)-A022086(n)`
-/

namespace A295728.P227114956661013029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391682 (n + 1) - A022086 n

end

end A295728.P227114956661013029

namespace A295728

/-- `A391682(n+1)-A022086(n)` -/
def P227114956661013029.Spec : Prop :=
  ∀ n, P227114956661013029.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P227114956661013029.correct : P227114956661013029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P227114956661013029.a, A295728.P2238248468902708364.a] [A022086, A022086.P12032342305681498850.a, A391682, A391682.P17425857161429332564.a, A187893, A187893.P11336405958645449488.a]

end A295728

/-! ## A295728.P1713852981631740371

`A295732(n)-2*A028892(n)`
-/

namespace A295728.P1713852981631740371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 n - 2 * A028892 n

end

end A295728.P1713852981631740371

namespace A295728

/-- `A295732(n)-2*A028892(n)` -/
def P1713852981631740371.Spec : Prop :=
  ∀ n, P1713852981631740371.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1713852981631740371.correct : P1713852981631740371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P1713852981631740371.a, A295728.P2238248468902708364.a] [A028892, A028892.P5173531447932648388.a, A295732, A295732.P11054702197522957929.a]

end A295728

/-! ## A295728.P5439747265595189096

`A079284(n)+A079284(n)-A295717(n)`
-/

namespace A295728.P5439747265595189096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079284 n + (A079284 n - A295717 n)

end

end A295728.P5439747265595189096

namespace A295728

/-- `A079284(n)+A079284(n)-A295717(n)` -/
def P5439747265595189096.Spec : Prop :=
  ∀ n, P5439747265595189096.a n = A295728 n

end A295728

/-! ## A295728.P13276351986971142890

`A005672(n)+A295726(n)-A295730(n)`
-/

namespace A295728.P13276351986971142890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295726 n - A295730 n)

end

end A295728.P13276351986971142890

namespace A295728

/-- `A005672(n)+A295726(n)-A295730(n)` -/
def P13276351986971142890.Spec : Prop :=
  ∀ n, P13276351986971142890.a n = A295728 n

end A295728

/-! ## A295728.P5216319057264140967

`A295735(n)+A295735(n)-A295732(n)`
-/

namespace A295728.P5216319057264140967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + (A295735 n - A295732 n)

end

end A295728.P5216319057264140967

namespace A295728

/-- `A295735(n)+A295735(n)-A295732(n)` -/
def P5216319057264140967.Spec : Prop :=
  ∀ n, P5216319057264140967.a n = A295728 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5216319057264140967.correct : P5216319057264140967.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295728] [A295728.P5216319057264140967.a, A295728.P2238248468902708364.a] [A295732, A295732.P11054702197522957929.a, A295735, A295735.P14099339525112978363.a]

end A295728

/-! ## A295728.P1563080384711373851

`A005672(n+1)+A295735(n)-A295730(n)`
-/

namespace A295728.P1563080384711373851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295735 n - A295730 n)

end

end A295728.P1563080384711373851

namespace A295728

/-- `A005672(n+1)+A295735(n)-A295730(n)` -/
def P1563080384711373851.Spec : Prop :=
  ∀ n, P1563080384711373851.a n = A295728 n

end A295728

/-! ## A295728.P9009316238081208877

`2*A079284(n)-A295717(n)`
-/

namespace A295728.P9009316238081208877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A079284 n - A295717 n

end

end A295728.P9009316238081208877

namespace A295728

/-- `2*A079284(n)-A295717(n)` -/
def P9009316238081208877.Spec : Prop :=
  ∀ n, P9009316238081208877.a n = A295728 n

end A295728

/-!
# A295729: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = 0, a(2) = 1, a(3) = 1.

The programs for A295729, the canonical program `A295729.P6866657277444082549` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295729 has offset 0).

The definition of A295729 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295729.P6866657277444082549`, by `A295729.P6866657277444082549.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295729.P14658428076224252469

`ogf((-1+x+4x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295729.P14658428076224252469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 1, 4, -2] [1, -1, -3, 2, 2] n

end

end A295729.P14658428076224252469

namespace A295729

/-- `ogf((-1+x+4x^2-2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P14658428076224252469.Spec : Prop :=
  ∀ n, P14658428076224252469.a n = A295729 n

/-- Found by the tactic `generating_function`. -/
theorem P14658428076224252469.correct : P14658428076224252469.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295729, Nat.add_sub_cancel, A295729.P14658428076224252469.a, A295729.P6866657277444082549.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295729

/-! ## A295729.P6866657277444082549

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=0, a(2)=1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295729

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P6866657277444082549.Spec : Prop :=
  ∀ n, P6866657277444082549.a n = A295729 n

theorem P6866657277444082549.correct : P6866657277444082549.Spec := by
  intro n
  simp only [A295729]

end A295729

/-! ## A295729.P5852915631538374338

`A295850(n)+A028892(n)`
-/

namespace A295729.P5852915631538374338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 n + A028892 n

end

end A295729.P5852915631538374338

namespace A295729

/-- `A295850(n)+A028892(n)` -/
def P5852915631538374338.Spec : Prop :=
  ∀ n, P5852915631538374338.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5852915631538374338.correct : P5852915631538374338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P5852915631538374338.a, A295729.P6866657277444082549.a] [A028892, A028892.P5173531447932648388.a, A295850, A295850.P6142610044031938681.a]

end A295729

/-! ## A295729.P16116882841755148744

`A295858(n)-A028892(n)`
-/

namespace A295729.P16116882841755148744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295858 n - A028892 n

end

end A295729.P16116882841755148744

namespace A295729

/-- `A295858(n)-A028892(n)` -/
def P16116882841755148744.Spec : Prop :=
  ∀ n, P16116882841755148744.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16116882841755148744.correct : P16116882841755148744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P16116882841755148744.a, A295729.P6866657277444082549.a] [A028892, A028892.P5173531447932648388.a, A295858, A295858.P17207784706792691384.a]

end A295729

/-! ## A295729.P1938412567435814062

`A295856(n)-A077957(n)`
-/

namespace A295729.P1938412567435814062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295856 n - A077957 n

end

end A295729.P1938412567435814062

namespace A295729

/-- `A295856(n)-A077957(n)` -/
def P1938412567435814062.Spec : Prop :=
  ∀ n, P1938412567435814062.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1938412567435814062.correct : P1938412567435814062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P1938412567435814062.a, A295729.P6866657277444082549.a] [A077957, A077957.P5207507075211113912.a, A295856, A295856.P16363189496221070720.a]

end A295729

/-! ## A295729.P2721063003542502174

`A295717(n)-A164090(n+1)`
-/

namespace A295729.P2721063003542502174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295717 n - A164090 (n + 1)

end

end A295729.P2721063003542502174

namespace A295729

/-- `A295717(n)-A164090(n+1)` -/
def P2721063003542502174.Spec : Prop :=
  ∀ n, P2721063003542502174.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2721063003542502174.correct : P2721063003542502174.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P2721063003542502174.a, A295729.P6866657277444082549.a] [A164090, A164090.P6257059095248151761.a, A295717, A295717.P13414992717580965932.a]

end A295729

/-! ## A295729.P17076102118235221028

`A000285(n)-Δ[A090989(n+2)]`
-/

namespace A295729.P17076102118235221028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090989 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000285 n - (f1 (n + 1) - f1 n)

end

end A295729.P17076102118235221028

namespace A295729

/-- `A000285(n)-Δ[A090989(n+2)]` -/
def P17076102118235221028.Spec : Prop :=
  ∀ n, P17076102118235221028.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17076102118235221028.correct : P17076102118235221028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P17076102118235221028.f1, A295729.P17076102118235221028.a, A295729.P6866657277444082549.a] [A000285, A000285.P4375140302630972773.a, A090989, A090989.P6882462002057921049.a]

end A295729

/-! ## A295729.P6561983786513663547

`A295724(n+1)-A295727(n+1)`
-/

namespace A295729.P6561983786513663547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) - A295727 (n + 1)

end

end A295729.P6561983786513663547

namespace A295729

/-- `A295724(n+1)-A295727(n+1)` -/
def P6561983786513663547.Spec : Prop :=
  ∀ n, P6561983786513663547.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6561983786513663547.correct : P6561983786513663547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P6561983786513663547.a, A295729.P6866657277444082549.a] [A295724, A295724.P6874627718881574676.a, A295727, A295727.P3336808629913119030.a]

end A295729

/-! ## A295729.P5254972251069846888

`A295737(n+1)-A295725(n+1)`
-/

namespace A295729.P5254972251069846888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295737 (n + 1) - A295725 (n + 1)

end

end A295729.P5254972251069846888

namespace A295729

/-- `A295737(n+1)-A295725(n+1)` -/
def P5254972251069846888.Spec : Prop :=
  ∀ n, P5254972251069846888.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5254972251069846888.correct : P5254972251069846888.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P5254972251069846888.a, A295729.P6866657277444082549.a] [A295725, A295725.P15870256712798276768.a, A295737, A295737.P8369836296426354131.a]

end A295729

/-! ## A295729.P12734233970364103030

`A295860(n+2)-A000045(n+1)`
-/

namespace A295729.P12734233970364103030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 (n + 2) - A000045 (n + 1)

end

end A295729.P12734233970364103030

namespace A295729

/-- `A295860(n+2)-A000045(n+1)` -/
def P12734233970364103030.Spec : Prop :=
  ∀ n, P12734233970364103030.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12734233970364103030.correct : P12734233970364103030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P12734233970364103030.a, A295729.P6866657277444082549.a] [A000045, A000045.P11838749114346432762.a, A295860, A295860.P3988941888924118526.a]

end A295729

/-! ## A295729.P11629251179663319305

`A005672(n)+A295730(n)-A295725(n)`
-/

namespace A295729.P11629251179663319305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295730 n - A295725 n)

end

end A295729.P11629251179663319305

namespace A295729

/-- `A005672(n)+A295730(n)-A295725(n)` -/
def P11629251179663319305.Spec : Prop :=
  ∀ n, P11629251179663319305.a n = A295729 n

end A295729

/-! ## A295729.P8921735098594760020

`A295735(n)+A295727(n)-A005672(n)`
-/

namespace A295729.P8921735098594760020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295727 n - A005672 n

end

end A295729.P8921735098594760020

namespace A295729

/-- `A295735(n)+A295727(n)-A005672(n)` -/
def P8921735098594760020.Spec : Prop :=
  ∀ n, P8921735098594760020.a n = A295729 n

end A295729

/-! ## A295729.P14811449870019803414

`A005672(n+1)+A295730(n)-A005672(n)`
-/

namespace A295729.P14811449870019803414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295730 n - A005672 n)

end

end A295729.P14811449870019803414

namespace A295729

/-- `A005672(n+1)+A295730(n)-A005672(n)` -/
def P14811449870019803414.Spec : Prop :=
  ∀ n, P14811449870019803414.a n = A295729 n

end A295729

/-! ## A295729.P4901007808249469151

`A005672(n+1)+A295726(n)-A295728(n)`
-/

namespace A295729.P4901007808249469151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295726 n - A295728 n)

end

end A295729.P4901007808249469151

namespace A295729

/-- `A005672(n+1)+A295726(n)-A295728(n)` -/
def P4901007808249469151.Spec : Prop :=
  ∀ n, P4901007808249469151.a n = A295729 n

end A295729

/-! ## A295729.P12280705762952565413

`A005672(n+1)+A295723(n)-A000045(n+1)`
-/

namespace A295729.P12280705762952565413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295723 n - A000045 (n + 1))

end

end A295729.P12280705762952565413

namespace A295729

/-- `A005672(n+1)+A295723(n)-A000045(n+1)` -/
def P12280705762952565413.Spec : Prop :=
  ∀ n, P12280705762952565413.a n = A295729 n

end A295729

/-! ## A295729.P4159025029310952376

`A295733(n+1)+A000045(n)-A005672(n+1)`
-/

namespace A295729.P4159025029310952376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + (A000045 n - A005672 (n + 1))

end

end A295729.P4159025029310952376

namespace A295729

/-- `A295733(n+1)+A000045(n)-A005672(n+1)` -/
def P4159025029310952376.Spec : Prop :=
  ∀ n, P4159025029310952376.a n = A295729 n

end A295729

/-! ## A295729.P8826071893747895821

`A295730(n+1)+A000045(n)-A295727(n+1)`
-/

namespace A295729.P8826071893747895821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A000045 n - A295727 (n + 1))

end

end A295729.P8826071893747895821

namespace A295729

/-- `A295730(n+1)+A000045(n)-A295727(n+1)` -/
def P8826071893747895821.Spec : Prop :=
  ∀ n, P8826071893747895821.a n = A295729 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8826071893747895821.correct : P8826071893747895821.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295729] [A295729.P8826071893747895821.a, A295729.P6866657277444082549.a] [A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a, A295730, A295730.P16489745520247904694.a]

end A295729

/-! ## A295729.P3870977512130449760

`A000045(n+1)+A000032(n+1)-A295718(n+1)`
-/

namespace A295729.P3870977512130449760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A000032 (n + 1) - A295718 (n + 1))

end

end A295729.P3870977512130449760

namespace A295729

/-- `A000045(n+1)+A000032(n+1)-A295718(n+1)` -/
def P3870977512130449760.Spec : Prop :=
  ∀ n, P3870977512130449760.a n = A295729 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3870977512130449760.correct : P3870977512130449760.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295729] [A295729.P3870977512130449760.a, A295729.P6866657277444082549.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295718, A295718.P8205418940995138743.a]

end A295729

/-! ## A295729.P7072557990239300544

`A295725(n+1)+A295728(n+1)-A005672(n+1)`
-/

namespace A295729.P7072557990239300544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295725 (n + 1) + (A295728 (n + 1) - A005672 (n + 1))

end

end A295729.P7072557990239300544

namespace A295729

/-- `A295725(n+1)+A295728(n+1)-A005672(n+1)` -/
def P7072557990239300544.Spec : Prop :=
  ∀ n, P7072557990239300544.a n = A295729 n

end A295729

/-! ## A295729.P6632201735802886734

`A295732(n+1)-A295735(n)`
-/

namespace A295729.P6632201735802886734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 (n + 1) - A295735 n

end

end A295729.P6632201735802886734

namespace A295729

/-- `A295732(n+1)-A295735(n)` -/
def P6632201735802886734.Spec : Prop :=
  ∀ n, P6632201735802886734.a n = A295729 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6632201735802886734.correct : P6632201735802886734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295729] [A295729.P6632201735802886734.a, A295729.P6866657277444082549.a] [A295732, A295732.P11054702197522957929.a, A295735, A295735.P14099339525112978363.a]

end A295729

/-!
# A295730: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = 0, a(2) = 0, a(3) = 1.

The programs for A295730, the canonical program `A295730.P16489745520247904694` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295730 has offset 0).

The definition of A295730 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295730.P16489745520247904694`, by `A295730.P16489745520247904694.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295730.P9691933542924068874

`ogf((-1+x+3x^2-x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295730.P9691933542924068874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 1, 3, -1] [1, -1, -3, 2, 2] n

end

end A295730.P9691933542924068874

namespace A295730

/-- `ogf((-1+x+3x^2-x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P9691933542924068874.Spec : Prop :=
  ∀ n, P9691933542924068874.a n = A295730 n

/-- Found by the tactic `generating_function`. -/
theorem P9691933542924068874.correct : P9691933542924068874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295730, Nat.add_sub_cancel, A295730.P9691933542924068874.a, A295730.P16489745520247904694.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295730

/-! ## A295730.P16489745520247904694

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=0, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295730

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P16489745520247904694.Spec : Prop :=
  ∀ n, P16489745520247904694.a n = A295730 n

theorem P16489745520247904694.correct : P16489745520247904694.Spec := by
  intro n
  simp only [A295730]

end A295730

/-! ## A295730.P11658654846776299844

`A001610(n)-A052955(n)`
-/

namespace A295730.P11658654846776299844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n - A052955 n

end

end A295730.P11658654846776299844

namespace A295730

/-- `A001610(n)-A052955(n)` -/
def P11658654846776299844.Spec : Prop :=
  ∀ n, P11658654846776299844.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11658654846776299844.correct : P11658654846776299844.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P11658654846776299844.a, A295730.P16489745520247904694.a] [A001610, A001610.P768124038299274592.a, A052955, A052955.P5313474801376957548.a]

end A295730

/-! ## A295730.P6408703631467433835

`A295723(n)-A016116(n)`
-/

namespace A295730.P6408703631467433835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 n - A016116 n

end

end A295730.P6408703631467433835

namespace A295730

/-- `A295723(n)-A016116(n)` -/
def P6408703631467433835.Spec : Prop :=
  ∀ n, P6408703631467433835.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6408703631467433835.correct : P6408703631467433835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P6408703631467433835.a, A295730.P16489745520247904694.a] [A016116, A016116.P661627231399665482.a, A295723, A295723.P13283734477630448909.a]

end A295730

/-! ## A295730.P7107727682585895641

`A295850(n)-A077957(n)`
-/

namespace A295730.P7107727682585895641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 n - A077957 n

end

end A295730.P7107727682585895641

namespace A295730

/-- `A295850(n)-A077957(n)` -/
def P7107727682585895641.Spec : Prop :=
  ∀ n, P7107727682585895641.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7107727682585895641.correct : P7107727682585895641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P7107727682585895641.a, A295730.P16489745520247904694.a] [A077957, A077957.P5207507075211113912.a, A295850, A295850.P6142610044031938681.a]

end A295730

/-! ## A295730.P14886257616086609336

`A295724(n)-A212804(n)`
-/

namespace A295730.P14886257616086609336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n - A212804 n

end

end A295730.P14886257616086609336

namespace A295730

/-- `A295724(n)-A212804(n)` -/
def P14886257616086609336.Spec : Prop :=
  ∀ n, P14886257616086609336.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14886257616086609336.correct : P14886257616086609336.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P14886257616086609336.a, A295730.P16489745520247904694.a] [A212804, A212804.P11720252403142705008.a, A295724, A295724.P6874627718881574676.a]

end A295730

/-! ## A295730.P2416656159537841915

`A295724(n)-Δ[A000045(n)]`
-/

namespace A295730.P2416656159537841915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n - (f1 (n + 1) - f1 n)

end

end A295730.P2416656159537841915

namespace A295730

/-- `A295724(n)-Δ[A000045(n)]` -/
def P2416656159537841915.Spec : Prop :=
  ∀ n, P2416656159537841915.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2416656159537841915.correct : P2416656159537841915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P2416656159537841915.f1, A295730.P2416656159537841915.a, A295730.P16489745520247904694.a] [A000045, A000045.P11838749114346432762.a, A295724, A295724.P6874627718881574676.a]

end A295730

/-! ## A295730.P3302609906261791760

`A295724(n)+A152163(n+1)`
-/

namespace A295730.P3302609906261791760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + A152163 (n + 1)

end

end A295730.P3302609906261791760

namespace A295730

/-- `A295724(n)+A152163(n+1)` -/
def P3302609906261791760.Spec : Prop :=
  ∀ n, P3302609906261791760.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3302609906261791760.correct : P3302609906261791760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P3302609906261791760.a, A295730.P16489745520247904694.a] [A152163, A152163.P15912959983015136417.a, A295724, A295724.P6874627718881574676.a]

end A295730

/-! ## A295730.P17798855043589876967

`A001610(n)-∑[A158780(n+1)]`
-/

namespace A295730.P17798855043589876967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158780 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295730.P17798855043589876967

namespace A295730

/-- `A001610(n)-∑[A158780(n+1)]` -/
def P17798855043589876967.Spec : Prop :=
  ∀ n, P17798855043589876967.a n = A295730 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17798855043589876967.correct : P17798855043589876967.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295730] [A295730.P17798855043589876967.f1, A295730.P17798855043589876967.a, A295730.P16489745520247904694.a] [A001610, A001610.P768124038299274592.a, A158780, A158780.P14805444417345533651.a]

end A295730

/-! ## A295730.P10701137157831638564

`A000204(n+1)-A164090(n+1)`
-/

namespace A295730.P10701137157831638564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - A164090 (n + 1)

end

end A295730.P10701137157831638564

namespace A295730

/-- `A000204(n+1)-A164090(n+1)` -/
def P10701137157831638564.Spec : Prop :=
  ∀ n, P10701137157831638564.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10701137157831638564.correct : P10701137157831638564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P10701137157831638564.a, A295730.P16489745520247904694.a] [A000204, A000204.P16665566879852712575.a, A164090, A164090.P6257059095248151761.a]

end A295730

/-! ## A295730.P13379769324770303028

`A386707(n+1)-A209724(n+1)`
-/

namespace A295730.P13379769324770303028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386707 (n + 1) - A209724 (n + 1)

end

end A295730.P13379769324770303028

namespace A295730

/-- `A386707(n+1)-A209724(n+1)` -/
def P13379769324770303028.Spec : Prop :=
  ∀ n, P13379769324770303028.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13379769324770303028.correct : P13379769324770303028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P13379769324770303028.a, A295730.P16489745520247904694.a] [A209724, A209724.P8347883322755834197.a, A386707, A386707.P16068764112324631990.a, A000032, A000032.P8352177345629330861.a]

end A295730

/-! ## A295730.P8934870477374691736

`A000032(n+1)-A029744(n+2)`
-/

namespace A295730.P8934870477374691736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - A029744 (n + 2)

end

end A295730.P8934870477374691736

namespace A295730

/-- `A000032(n+1)-A029744(n+2)` -/
def P8934870477374691736.Spec : Prop :=
  ∀ n, P8934870477374691736.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8934870477374691736.correct : P8934870477374691736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P8934870477374691736.a, A295730.P16489745520247904694.a] [A000032, A000032.P8352177345629330861.a, A029744, A029744.P1115822501332250061.a]

end A295730

/-! ## A295730.P4155159130659137595

`A000204(n+1)-A029744(n+2)`
-/

namespace A295730.P4155159130659137595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - A029744 (n + 2)

end

end A295730.P4155159130659137595

namespace A295730

/-- `A000204(n+1)-A029744(n+2)` -/
def P4155159130659137595.Spec : Prop :=
  ∀ n, P4155159130659137595.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4155159130659137595.correct : P4155159130659137595.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P4155159130659137595.a, A295730.P16489745520247904694.a] [A000204, A000204.P16665566879852712575.a, A029744, A029744.P1115822501332250061.a]

end A295730

/-! ## A295730.P6694181995259493300

`A000045(n)+∑[A000045(n)]-A052955(n)`
-/

namespace A295730.P6694181995259493300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (∑ j ∈ Finset.range (n + 1), f1 j - A052955 n)

end

end A295730.P6694181995259493300

namespace A295730

/-- `A000045(n)+∑[A000045(n)]-A052955(n)` -/
def P6694181995259493300.Spec : Prop :=
  ∀ n, P6694181995259493300.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6694181995259493300.correct : P6694181995259493300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P6694181995259493300.f1, A295730.P6694181995259493300.a, A295730.P16489745520247904694.a] [A000045, A000045.P11838749114346432762.a, A052955, A052955.P5313474801376957548.a]

end A295730

/-! ## A295730.P13546023333392349436

`A028892(n+1)+A028892(n)+A000045(n)`
-/

namespace A295730.P13546023333392349436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 (n + 1) + (A028892 n + A000045 n)

end

end A295730.P13546023333392349436

namespace A295730

/-- `A028892(n+1)+A028892(n)+A000045(n)` -/
def P13546023333392349436.Spec : Prop :=
  ∀ n, P13546023333392349436.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13546023333392349436.correct : P13546023333392349436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P13546023333392349436.a, A295730.P16489745520247904694.a] [A000045, A000045.P11838749114346432762.a, A028892, A028892.P5173531447932648388.a]

end A295730

/-! ## A295730.P503925035862947707

`A000045(n)+A295724(n)-A000045(n+1)`
-/

namespace A295730.P503925035862947707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A295724 n - A000045 (n + 1))

end

end A295730.P503925035862947707

namespace A295730

/-- `A000045(n)+A295724(n)-A000045(n+1)` -/
def P503925035862947707.Spec : Prop :=
  ∀ n, P503925035862947707.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P503925035862947707.correct : P503925035862947707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P503925035862947707.a, A295730.P16489745520247904694.a] [A000045, A000045.P11838749114346432762.a, A295724, A295724.P6874627718881574676.a]

end A295730

/-! ## A295730.P555834192572770676

`A005672(n)+A295723(n)-A000045(n+1)`
-/

namespace A295730.P555834192572770676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295723 n - A000045 (n + 1))

end

end A295730.P555834192572770676

namespace A295730

/-- `A005672(n)+A295723(n)-A000045(n+1)` -/
def P555834192572770676.Spec : Prop :=
  ∀ n, P555834192572770676.a n = A295730 n

end A295730

/-! ## A295730.P3228015185659046371

`A000071(n+2)+A000045(n)-A052955(n)`
-/

namespace A295730.P3228015185659046371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2) + (A000045 n - A052955 n)

end

end A295730.P3228015185659046371

namespace A295730

/-- `A000071(n+2)+A000045(n)-A052955(n)` -/
def P3228015185659046371.Spec : Prop :=
  ∀ n, P3228015185659046371.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3228015185659046371.correct : P3228015185659046371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P3228015185659046371.a, A295730.P16489745520247904694.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A052955, A052955.P5313474801376957548.a]

end A295730

/-! ## A295730.P15180012616914044197

`A000071(n+2)+A174959(n)-A016116(n)`
-/

namespace A295730.P15180012616914044197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2) + (A174959 n - A016116 n)

end

end A295730.P15180012616914044197

namespace A295730

/-- `A000071(n+2)+A174959(n)-A016116(n)` -/
def P15180012616914044197.Spec : Prop :=
  ∀ n, P15180012616914044197.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15180012616914044197.correct : P15180012616914044197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P15180012616914044197.a, A295730.P16489745520247904694.a] [A000071, A000071.P17543778731970887199.a, A016116, A016116.P661627231399665482.a, A174959, A174959.P10307397227822754556.a, A000045, A000045.P11838749114346432762.a]

end A295730

/-! ## A295730.P15712913018962836462

`A000032(n+1)-(A016116(n+1)+A016116(n))`
-/

namespace A295730.P15712913018962836462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) - (A016116 (n + 1) + A016116 n)

end

end A295730.P15712913018962836462

namespace A295730

/-- `A000032(n+1)-(A016116(n+1)+A016116(n))` -/
def P15712913018962836462.Spec : Prop :=
  ∀ n, P15712913018962836462.a n = A295730 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15712913018962836462.correct : P15712913018962836462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295730] [A295730.P15712913018962836462.a, A295730.P16489745520247904694.a] [A000032, A000032.P8352177345629330861.a, A016116, A016116.P661627231399665482.a]

end A295730

/-!
# A295731: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = -1, a(2) = 0, a(3) = 1.

The programs for A295731, the canonical program `A295731.P5536216358514769439` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295731 has offset 0).

The definition of A295731 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295731.P5536216358514769439`, by `A295731.P5536216358514769439.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295731.P962150333708104307

`ogf((-1+4x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295731.P962150333708104307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 0, 4, 2] [1, -1, -3, 2, 2] n

end

end A295731.P962150333708104307

namespace A295731

/-- `ogf((-1+4x^2+2x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P962150333708104307.Spec : Prop :=
  ∀ n, P962150333708104307.a n = A295731 n

/-- Found by the tactic `generating_function`. -/
theorem P962150333708104307.correct : P962150333708104307.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295731, Nat.add_sub_cancel, A295731.P962150333708104307.a, A295731.P5536216358514769439.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295731

/-! ## A295731.P5536216358514769439

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=-1, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295731

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P5536216358514769439.Spec : Prop :=
  ∀ n, P5536216358514769439.a n = A295731 n

theorem P5536216358514769439.correct : P5536216358514769439.Spec := by
  intro n
  simp only [A295731]

end A295731

/-! ## A295731.P2001481542411427122

`A005673(2+n)-1`
-/

namespace A295731.P2001481542411427122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005673 (2 + n) - 1

end

end A295731.P2001481542411427122

namespace A295731

/-- `A005673(2+n)-1` -/
def P2001481542411427122.Spec : Prop :=
  ∀ n, P2001481542411427122.a n = A295731 n

end A295731

/-! ## A295731.P422217528218115757

`∑[A005672(n+1)]-1`
-/

namespace A295731.P422217528218115757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A295731.P422217528218115757

namespace A295731

/-- `∑[A005672(n+1)]-1` -/
def P422217528218115757.Spec : Prop :=
  ∀ n, P422217528218115757.a n = A295731 n

end A295731

/-! ## A295731.P10725130639047494240

`∑[A212804(n)]+2*a(n-2)` with `a(0)=-1, a(1)=-1`
-/

namespace A295731.P10725130639047494240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, -1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 2)

end

end A295731.P10725130639047494240

namespace A295731

/-- `∑[A212804(n)]+2*a(n-2)` -/
def P10725130639047494240.Spec : Prop :=
  ∀ n, P10725130639047494240.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10725130639047494240.correct : P10725130639047494240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P10725130639047494240.f1, A295731.P10725130639047494240.a, A295731.P5536216358514769439.a] [A212804, A212804.P11720252403142705008.a]

end A295731

/-! ## A295731.P10261436782938948759

`2*a(n-2)+A000045(n+1)` with `a(0)=-1, a(1)=-1`
-/

namespace A295731.P10261436782938948759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, -1] fun n a =>
  2 * a (n - 2) + A000045 (n + 1)

end

end A295731.P10261436782938948759

namespace A295731

/-- `2*a(n-2)+A000045(n+1)` -/
def P10261436782938948759.Spec : Prop :=
  ∀ n, P10261436782938948759.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10261436782938948759.correct : P10261436782938948759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P10261436782938948759.a, A295731.P5536216358514769439.a] [A000045, A000045.P11838749114346432762.a]

end A295731

/-! ## A295731.P14374633359857243085

`A000045(n+4)-2*2^floor((n+1)/2)-2^ceil((n+1)/2)`
-/

namespace A295731.P14374633359857243085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 4) : ℚ) - 2 * (2 : ℚ) ^ (⌊(n + 1 : ℚ) / 2⌋ : ℤ) - (2 : ℚ) ^ (⌈(n + 1 : ℚ) / 2⌉ : ℤ)

end

end A295731.P14374633359857243085

namespace A295731

/-- `A000045(n+4)-2*2^floor((n+1)/2)-2^ceil((n+1)/2)` -/
def P14374633359857243085.Spec : Prop :=
  ∀ n, P14374633359857243085.a n = (A295731 n : ℚ)

end A295731

/-! ## A295731.P6641764278647548840

`A295726(n)+A028892(n)`
-/

namespace A295731.P6641764278647548840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295726 n + A028892 n

end

end A295731.P6641764278647548840

namespace A295731

/-- `A295726(n)+A028892(n)` -/
def P6641764278647548840.Spec : Prop :=
  ∀ n, P6641764278647548840.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6641764278647548840.correct : P6641764278647548840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P6641764278647548840.a, A295731.P5536216358514769439.a] [A028892, A028892.P5173531447932648388.a, A295726, A295726.P14168090925821926102.a]

end A295731

/-! ## A295731.P3678905913044096242

`A295857(n)-A016116(n)`
-/

namespace A295731.P3678905913044096242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n - A016116 n

end

end A295731.P3678905913044096242

namespace A295731

/-- `A295857(n)-A016116(n)` -/
def P3678905913044096242.Spec : Prop :=
  ∀ n, P3678905913044096242.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3678905913044096242.correct : P3678905913044096242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P3678905913044096242.a, A295731.P5536216358514769439.a] [A016116, A016116.P661627231399665482.a, A295857, A295857.P1054551064563261168.a]

end A295731

/-! ## A295731.P17911304289429793849

`A295851(n)-A077957(n)`
-/

namespace A295731.P17911304289429793849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295851 n - A077957 n

end

end A295731.P17911304289429793849

namespace A295731

/-- `A295851(n)-A077957(n)` -/
def P17911304289429793849.Spec : Prop :=
  ∀ n, P17911304289429793849.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17911304289429793849.correct : P17911304289429793849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P17911304289429793849.a, A295731.P5536216358514769439.a] [A077957, A077957.P5207507075211113912.a, A295851, A295851.P15027967394644258020.a]

end A295731

/-! ## A295731.P1433826408898088631

`A295733(n+1)+A295725(n)`
-/

namespace A295731.P1433826408898088631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + A295725 n

end

end A295731.P1433826408898088631

namespace A295731

/-- `A295733(n+1)+A295725(n)` -/
def P1433826408898088631.Spec : Prop :=
  ∀ n, P1433826408898088631.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1433826408898088631.correct : P1433826408898088631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P1433826408898088631.a, A295731.P5536216358514769439.a] [A295725, A295725.P15870256712798276768.a, A295733, A295733.P3338413264248857186.a]

end A295731

/-! ## A295731.P11095619341206485373

`A020701(n)-A090989(n+1)`
-/

namespace A295731.P11095619341206485373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n - A090989 (n + 1)

end

end A295731.P11095619341206485373

namespace A295731

/-- `A020701(n)-A090989(n+1)` -/
def P11095619341206485373.Spec : Prop :=
  ∀ n, P11095619341206485373.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11095619341206485373.correct : P11095619341206485373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P11095619341206485373.a, A295731.P5536216358514769439.a] [A020701, A020701.P3023773977330208485.a, A090989, A090989.P6882462002057921049.a]

end A295731

/-! ## A295731.P8477964185590559243

`A020701(n)-A063759(n+2)`
-/

namespace A295731.P8477964185590559243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n - A063759 (n + 2)

end

end A295731.P8477964185590559243

namespace A295731

/-- `A020701(n)-A063759(n+2)` -/
def P8477964185590559243.Spec : Prop :=
  ∀ n, P8477964185590559243.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8477964185590559243.correct : P8477964185590559243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P8477964185590559243.a, A295731.P5536216358514769439.a] [A020701, A020701.P3023773977330208485.a, A063759, A063759.P13169766541335737416.a]

end A295731

/-! ## A295731.P4413805118528267947

`A020701(n)-A163978(n+2)`
-/

namespace A295731.P4413805118528267947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n - A163978 (n + 2)

end

end A295731.P4413805118528267947

namespace A295731

/-- `A020701(n)-A163978(n+2)` -/
def P4413805118528267947.Spec : Prop :=
  ∀ n, P4413805118528267947.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4413805118528267947.correct : P4413805118528267947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P4413805118528267947.a, A295731.P5536216358514769439.a] [A020701, A020701.P3023773977330208485.a, A163978, A163978.P8137718997564958741.a]

end A295731

/-! ## A295731.P10345722395870791909

`A020701(n)-A164090(n+3)`
-/

namespace A295731.P10345722395870791909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n - A164090 (n + 3)

end

end A295731.P10345722395870791909

namespace A295731

/-- `A020701(n)-A164090(n+3)` -/
def P10345722395870791909.Spec : Prop :=
  ∀ n, P10345722395870791909.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10345722395870791909.correct : P10345722395870791909.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P10345722395870791909.a, A295731.P5536216358514769439.a] [A020701, A020701.P3023773977330208485.a, A164090, A164090.P6257059095248151761.a]

end A295731

/-! ## A295731.P66863742453982457

`A020701(n)-A029744(n+4)`
-/

namespace A295731.P66863742453982457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n - A029744 (n + 4)

end

end A295731.P66863742453982457

namespace A295731

/-- `A020701(n)-A029744(n+4)` -/
def P66863742453982457.Spec : Prop :=
  ∀ n, P66863742453982457.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P66863742453982457.correct : P66863742453982457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P66863742453982457.a, A295731.P5536216358514769439.a] [A020701, A020701.P3023773977330208485.a, A029744, A029744.P1115822501332250061.a]

end A295731

/-! ## A295731.P16367222325025354456

`A006327(n+4)-A136252(n)`
-/

namespace A295731.P16367222325025354456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006327 (n + 4) - A136252 n

end

end A295731.P16367222325025354456

namespace A295731

/-- `A006327(n+4)-A136252(n)` -/
def P16367222325025354456.Spec : Prop :=
  ∀ n, P16367222325025354456.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16367222325025354456.correct : P16367222325025354456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P16367222325025354456.a, A295731.P5536216358514769439.a] [A006327, A006327.P16731944309453537489.a, A136252, A136252.P7551971410749650697.a, A000045, A000045.P11838749114346432762.a]

end A295731

/-! ## A295731.P11434322527532320632

`2*A295723(n)-A295718(n)`
-/

namespace A295731.P11434322527532320632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295723 n - A295718 n

end

end A295731.P11434322527532320632

namespace A295731

/-- `2*A295723(n)-A295718(n)` -/
def P11434322527532320632.Spec : Prop :=
  ∀ n, P11434322527532320632.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11434322527532320632.correct : P11434322527532320632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P11434322527532320632.a, A295731.P5536216358514769439.a] [A295718, A295718.P8205418940995138743.a, A295723, A295723.P13283734477630448909.a]

end A295731

/-! ## A295731.P14704707043334236684

`A001911(n+1)-A027383(n+1)`
-/

namespace A295731.P14704707043334236684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (n + 1) - A027383 (n + 1)

end

end A295731.P14704707043334236684

namespace A295731

/-- `A001911(n+1)-A027383(n+1)` -/
def P14704707043334236684.Spec : Prop :=
  ∀ n, P14704707043334236684.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14704707043334236684.correct : P14704707043334236684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P14704707043334236684.a, A295731.P5536216358514769439.a] [A001911, A001911.P2299546665043418976.a, A027383, A027383.P10469167402787846246.a, A000045, A000045.P11838749114346432762.a]

end A295731

/-! ## A295731.P8432538979713972872

`A295724(n+1)-A016116(n+1)`
-/

namespace A295731.P8432538979713972872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) - A016116 (n + 1)

end

end A295731.P8432538979713972872

namespace A295731

/-- `A295724(n+1)-A016116(n+1)` -/
def P8432538979713972872.Spec : Prop :=
  ∀ n, P8432538979713972872.a n = A295731 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8432538979713972872.correct : P8432538979713972872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295731] [A295731.P8432538979713972872.a, A295731.P5536216358514769439.a] [A016116, A016116.P661627231399665482.a, A295724, A295724.P6874627718881574676.a]

end A295731

/-!
# A295732: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = -1, a(1) = -1, a(2) = -1, a(3) = 1.

The programs for A295732, the canonical program `A295732.P11054702197522957929` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295732 has offset 0).

The definition of A295732 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295732.P11054702197522957929`, by `A295732.P11054702197522957929.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295732.P5340948155357324225

`ogf((-1+3x^2+3x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295732.P5340948155357324225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 0, 3, 3] [1, -1, -3, 2, 2] n

end

end A295732.P5340948155357324225

namespace A295732

/-- `ogf((-1+3x^2+3x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P5340948155357324225.Spec : Prop :=
  ∀ n, P5340948155357324225.a n = A295732 n

/-- Found by the tactic `generating_function`. -/
theorem P5340948155357324225.correct : P5340948155357324225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295732, Nat.add_sub_cancel, A295732.P5340948155357324225.a, A295732.P11054702197522957929.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295732

/-! ## A295732.P11054702197522957929

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=-1, a(1)=-1, a(2)=-1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295732

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P11054702197522957929.Spec : Prop :=
  ∀ n, P11054702197522957929.a n = A295732 n

theorem P11054702197522957929.correct : P11054702197522957929.Spec := by
  intro n
  simp only [A295732]

end A295732

/-! ## A295732.P9866585276690773823

`∑[A295850(lcm(n%2+1, n-1))]-1`
-/

namespace A295732.P9866585276690773823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 (Int.lcm ((n % 2 + 1 : ℕ) : ℤ) ((n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A295732.P9866585276690773823

namespace A295732

/-- `∑[A295850(lcm(n%2+1, n-1))]-1` -/
def P9866585276690773823.Spec : Prop :=
  ∀ n, P9866585276690773823.a n = A295732 n

end A295732

/-! ## A295732.P7913053513735477846

`A295735(n)+A028892(n)`
-/

namespace A295732.P7913053513735477846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A028892 n

end

end A295732.P7913053513735477846

namespace A295732

/-- `A295735(n)+A028892(n)` -/
def P7913053513735477846.Spec : Prop :=
  ∀ n, P7913053513735477846.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7913053513735477846.correct : P7913053513735477846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P7913053513735477846.a, A295732.P11054702197522957929.a] [A028892, A028892.P5173531447932648388.a, A295735, A295735.P14099339525112978363.a]

end A295732

/-! ## A295732.P9857826839211550585

`A295726(n)-A077957(n)`
-/

namespace A295732.P9857826839211550585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295726 n - A077957 n

end

end A295732.P9857826839211550585

namespace A295732

/-- `A295726(n)-A077957(n)` -/
def P9857826839211550585.Spec : Prop :=
  ∀ n, P9857826839211550585.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9857826839211550585.correct : P9857826839211550585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P9857826839211550585.a, A295732.P11054702197522957929.a] [A077957, A077957.P5207507075211113912.a, A295726, A295726.P14168090925821926102.a]

end A295732

/-! ## A295732.P4859625074982475805

`A295730(n+1)-A016116(n)`
-/

namespace A295732.P4859625074982475805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) - A016116 n

end

end A295732.P4859625074982475805

namespace A295732

/-- `A295730(n+1)-A016116(n)` -/
def P4859625074982475805.Spec : Prop :=
  ∀ n, P4859625074982475805.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4859625074982475805.correct : P4859625074982475805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P4859625074982475805.a, A295732.P11054702197522957929.a] [A016116, A016116.P661627231399665482.a, A295730, A295730.P16489745520247904694.a]

end A295732

/-! ## A295732.P14655274546584694549

`A295728(n)+2*A028892(n)`
-/

namespace A295732.P14655274546584694549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + 2 * A028892 n

end

end A295732.P14655274546584694549

namespace A295732

/-- `A295728(n)+2*A028892(n)` -/
def P14655274546584694549.Spec : Prop :=
  ∀ n, P14655274546584694549.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14655274546584694549.correct : P14655274546584694549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P14655274546584694549.a, A295732.P11054702197522957929.a] [A028892, A028892.P5173531447932648388.a, A295728, A295728.P2238248468902708364.a]

end A295732

/-! ## A295732.P6924541653439488418

`2*A295730(n)-A295727(n)`
-/

namespace A295732.P6924541653439488418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295730 n - A295727 n

end

end A295732.P6924541653439488418

namespace A295732

/-- `2*A295730(n)-A295727(n)` -/
def P6924541653439488418.Spec : Prop :=
  ∀ n, P6924541653439488418.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6924541653439488418.correct : P6924541653439488418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P6924541653439488418.a, A295732.P11054702197522957929.a] [A295727, A295727.P3336808629913119030.a, A295730, A295730.P16489745520247904694.a]

end A295732

/-! ## A295732.P4521005924881165539

`A005672(n)+∑[A005672(n)]-1`
-/

namespace A295732.P4521005924881165539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A295732.P4521005924881165539

namespace A295732

/-- `A005672(n)+∑[A005672(n)]-1` -/
def P4521005924881165539.Spec : Prop :=
  ∀ n, P4521005924881165539.a n = A295732 n

end A295732

/-! ## A295732.P1759125136890427786

`A295730(n)+A295733(n)-A005672(n)`
-/

namespace A295732.P1759125136890427786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n + (A295733 n - A005672 n)

end

end A295732.P1759125136890427786

namespace A295732

/-- `A295730(n)+A295733(n)-A005672(n)` -/
def P1759125136890427786.Spec : Prop :=
  ∀ n, P1759125136890427786.a n = A295732 n

end A295732

/-! ## A295732.P2451957159659364648

`A295735(n)+A295735(n)-A295728(n)`
-/

namespace A295732.P2451957159659364648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + (A295735 n - A295728 n)

end

end A295732.P2451957159659364648

namespace A295732

/-- `A295735(n)+A295735(n)-A295728(n)` -/
def P2451957159659364648.Spec : Prop :=
  ∀ n, P2451957159659364648.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2451957159659364648.correct : P2451957159659364648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P2451957159659364648.a, A295732.P11054702197522957929.a] [A295728, A295728.P2238248468902708364.a, A295735, A295735.P14099339525112978363.a]

end A295732

/-! ## A295732.P7336593324231492130

`A005672(n)+A295731(n)-A005672(n+1)`
-/

namespace A295732.P7336593324231492130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295731 n - A005672 (n + 1))

end

end A295732.P7336593324231492130

namespace A295732

/-- `A005672(n)+A295731(n)-A005672(n+1)` -/
def P7336593324231492130.Spec : Prop :=
  ∀ n, P7336593324231492130.a n = A295732 n

end A295732

/-! ## A295732.P16754695653374298637

`A295730(n)+A295735(n)-A005672(n+1)`
-/

namespace A295732.P16754695653374298637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 n + (A295735 n - A005672 (n + 1))

end

end A295732.P16754695653374298637

namespace A295732

/-- `A295730(n)+A295735(n)-A005672(n+1)` -/
def P16754695653374298637.Spec : Prop :=
  ∀ n, P16754695653374298637.a n = A295732 n

end A295732

/-! ## A295732.P1149037974462480652

`A295730(n+1)+A295730(n)-A295723(n)`
-/

namespace A295732.P1149037974462480652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A295730 n - A295723 n)

end

end A295732.P1149037974462480652

namespace A295732

/-- `A295730(n+1)+A295730(n)-A295723(n)` -/
def P1149037974462480652.Spec : Prop :=
  ∀ n, P1149037974462480652.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1149037974462480652.correct : P1149037974462480652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P1149037974462480652.a, A295732.P11054702197522957929.a] [A295723, A295723.P13283734477630448909.a, A295730, A295730.P16489745520247904694.a]

end A295732

/-! ## A295732.P27168770630584154

`A295733(n+1)+A295737(n)-A295728(n)`
-/

namespace A295732.P27168770630584154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 (n + 1) + (A295737 n - A295728 n)

end

end A295732.P27168770630584154

namespace A295732

/-- `A295733(n+1)+A295737(n)-A295728(n)` -/
def P27168770630584154.Spec : Prop :=
  ∀ n, P27168770630584154.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P27168770630584154.correct : P27168770630584154.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P27168770630584154.a, A295732.P11054702197522957929.a] [A295728, A295728.P2238248468902708364.a, A295733, A295733.P3338413264248857186.a, A295737, A295737.P8369836296426354131.a]

end A295732

/-! ## A295732.P9356946004239369474

`A295730(n+1)+A005672(n)-A000045(n+1)`
-/

namespace A295732.P9356946004239369474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A005672 n - A000045 (n + 1))

end

end A295732.P9356946004239369474

namespace A295732

/-- `A295730(n+1)+A005672(n)-A000045(n+1)` -/
def P9356946004239369474.Spec : Prop :=
  ∀ n, P9356946004239369474.a n = A295732 n

end A295732

/-! ## A295732.P11487366933146262482

`A295850(n+1)+A295850(n)-A000032(n+1)`
-/

namespace A295732.P11487366933146262482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 (n + 1) + (A295850 n - A000032 (n + 1))

end

end A295732.P11487366933146262482

namespace A295732

/-- `A295850(n+1)+A295850(n)-A000032(n+1)` -/
def P11487366933146262482.Spec : Prop :=
  ∀ n, P11487366933146262482.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11487366933146262482.correct : P11487366933146262482.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P11487366933146262482.a, A295732.P11054702197522957929.a] [A000032, A000032.P8352177345629330861.a, A295850, A295850.P6142610044031938681.a]

end A295732

/-! ## A295732.P1528195233223064890

`A295850(n+1)+A295850(n)-A000204(n+1)`
-/

namespace A295732.P1528195233223064890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 (n + 1) + (A295850 n - A000204 (n + 1))

end

end A295732.P1528195233223064890

namespace A295732

/-- `A295850(n+1)+A295850(n)-A000204(n+1)` -/
def P1528195233223064890.Spec : Prop :=
  ∀ n, P1528195233223064890.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1528195233223064890.correct : P1528195233223064890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P1528195233223064890.a, A295732.P11054702197522957929.a] [A000204, A000204.P16665566879852712575.a, A295850, A295850.P6142610044031938681.a]

end A295732

/-! ## A295732.P5934474936027403677

`2*A295735(n)-A295728(n)`
-/

namespace A295732.P5934474936027403677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295735 n - A295728 n

end

end A295732.P5934474936027403677

namespace A295732

/-- `2*A295735(n)-A295728(n)` -/
def P5934474936027403677.Spec : Prop :=
  ∀ n, P5934474936027403677.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5934474936027403677.correct : P5934474936027403677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P5934474936027403677.a, A295732.P11054702197522957929.a] [A295728, A295728.P2238248468902708364.a, A295735, A295735.P14099339525112978363.a]

end A295732

/-! ## A295732.P5016336035193996303

`∑[A295850(n)]-(A295850(n)+1)`
-/

namespace A295732.P5016336035193996303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295850 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A295850 n + 1)

end

end A295732.P5016336035193996303

namespace A295732

/-- `∑[A295850(n)]-(A295850(n)+1)` -/
def P5016336035193996303.Spec : Prop :=
  ∀ n, P5016336035193996303.a n = A295732 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5016336035193996303.correct : P5016336035193996303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295732] [A295732.P5016336035193996303.f1, A295732.P5016336035193996303.a, A295732.P11054702197522957929.a] [A295850, A295850.P6142610044031938681.a]

end A295732

/-!
# A295733: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = -1, a(2) = -1, a(3) = 1.

The programs for A295733, the canonical program `A295733.P3338413264248857186` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295733 has offset 0).

The definition of A295733 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295733.P3338413264248857186`, by `A295733.P3338413264248857186.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295733.P12545009599105583436

`ogf((-x+5x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295733.P12545009599105583436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 0, 5] [1, -1, -3, 2, 2] n

end

end A295733.P12545009599105583436

namespace A295733

/-- `ogf((-x+5x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P12545009599105583436.Spec : Prop :=
  ∀ n, P12545009599105583436.a n = A295733 n

/-- Found by the tactic `generating_function`. -/
theorem P12545009599105583436.correct : P12545009599105583436.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295733, Nat.add_sub_cancel, A295733.P12545009599105583436.a, A295733.P3338413264248857186.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295733

/-! ## A295733.P3338413264248857186

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=-1, a(2)=-1, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295733

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P3338413264248857186.Spec : Prop :=
  ∀ n, P3338413264248857186.a n = A295733 n

theorem P3338413264248857186.correct : P3338413264248857186.Spec := by
  intro n
  simp only [A295733]

end A295733

/-! ## A295733.P14315410692086344872

`A295728(n)-A077957(n)`
-/

namespace A295733.P14315410692086344872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n - A077957 n

end

end A295733.P14315410692086344872

namespace A295733

/-- `A295728(n)-A077957(n)` -/
def P14315410692086344872.Spec : Prop :=
  ∀ n, P14315410692086344872.a n = A295733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14315410692086344872.correct : P14315410692086344872.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P14315410692086344872.a, A295733.P3338413264248857186.a] [A077957, A077957.P5207507075211113912.a, A295728, A295728.P2238248468902708364.a]

end A295733

/-! ## A295733.P12492206419496858520

`A295860(n+1)-A016116(n)`
-/

namespace A295733.P12492206419496858520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295860 (n + 1) - A016116 n

end

end A295733.P12492206419496858520

namespace A295733

/-- `A295860(n+1)-A016116(n)` -/
def P12492206419496858520.Spec : Prop :=
  ∀ n, P12492206419496858520.a n = A295733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12492206419496858520.correct : P12492206419496858520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P12492206419496858520.a, A295733.P3338413264248857186.a] [A016116, A016116.P661627231399665482.a, A295860, A295860.P3988941888924118526.a]

end A295733

/-! ## A295733.P5634852025031081922

`A013655(n)-3*A016116(n)`
-/

namespace A295733.P5634852025031081922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 n - 3 * A016116 n

end

end A295733.P5634852025031081922

namespace A295733

/-- `A013655(n)-3*A016116(n)` -/
def P5634852025031081922.Spec : Prop :=
  ∀ n, P5634852025031081922.a n = A295733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5634852025031081922.correct : P5634852025031081922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P5634852025031081922.a, A295733.P3338413264248857186.a] [A013655, A013655.P8111097168935384148.a, A016116, A016116.P661627231399665482.a]

end A295733

/-! ## A295733.P3023999368752362407

`A013655(n)-A007283(A004526(n))`
-/

namespace A295733.P3023999368752362407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 n - A007283 (A004526 n).toNat

end

end A295733.P3023999368752362407

namespace A295733

/-- `A013655(n)-A007283(A004526(n))` -/
def P3023999368752362407.Spec : Prop :=
  ∀ n, P3023999368752362407.a n = A295733 n

end A295733

/-! ## A295733.P4865705973998009577

`A013655(n)-A003945(A008619(n))`
-/

namespace A295733.P4865705973998009577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013655 n - A003945 (A008619 n).toNat

end

end A295733.P4865705973998009577

namespace A295733

/-- `A013655(n)-A003945(A008619(n))` -/
def P4865705973998009577.Spec : Prop :=
  ∀ n, P4865705973998009577.a n = A295733 n

end A295733

/-! ## A295733.P6245420449179739161

`A295727(n)+A295737(n)-A000045(n)`
-/

namespace A295733.P6245420449179739161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n + (A295737 n - A000045 n)

end

end A295733.P6245420449179739161

namespace A295733

/-- `A295727(n)+A295737(n)-A000045(n)` -/
def P6245420449179739161.Spec : Prop :=
  ∀ n, P6245420449179739161.a n = A295733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6245420449179739161.correct : P6245420449179739161.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P6245420449179739161.a, A295733.P3338413264248857186.a] [A000045, A000045.P11838749114346432762.a, A295727, A295727.P3336808629913119030.a, A295737, A295737.P8369836296426354131.a]

end A295733

/-! ## A295733.P14196653224649471092

`A005672(n)+A295730(n)-A295727(n)`
-/

namespace A295733.P14196653224649471092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295730 n - A295727 n)

end

end A295733.P14196653224649471092

namespace A295733

/-- `A005672(n)+A295730(n)-A295727(n)` -/
def P14196653224649471092.Spec : Prop :=
  ∀ n, P14196653224649471092.a n = A295733 n

end A295733

/-! ## A295733.P294069932393882772

`A295735(n)+A295725(n)-A005672(n)`
-/

namespace A295733.P294069932393882772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295725 n - A005672 n

end

end A295733.P294069932393882772

namespace A295733

/-- `A295735(n)+A295725(n)-A005672(n)` -/
def P294069932393882772.Spec : Prop :=
  ∀ n, P294069932393882772.a n = A295733 n

end A295733

/-! ## A295733.P5836419662987599685

`A005672(n)+A295732(n)-A295730(n)`
-/

namespace A295733.P5836419662987599685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295732 n - A295730 n)

end

end A295733.P5836419662987599685

namespace A295733

/-- `A005672(n)+A295732(n)-A295730(n)` -/
def P5836419662987599685.Spec : Prop :=
  ∀ n, P5836419662987599685.a n = A295733 n

end A295733

/-! ## A295733.P15189755075533093800

`A005672(n)+A295735(n)-A005672(n+1)`
-/

namespace A295733.P15189755075533093800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295735 n - A005672 (n + 1))

end

end A295733.P15189755075533093800

namespace A295733

/-- `A005672(n)+A295735(n)-A005672(n+1)` -/
def P15189755075533093800.Spec : Prop :=
  ∀ n, P15189755075533093800.a n = A295733 n

end A295733

/-! ## A295733.P15315770632502443695

`A295723(n+1)-(A295718(n)+A005672(n))`
-/

namespace A295733.P15315770632502443695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295723 (n + 1) - (A295718 n + A005672 n)

end

end A295733.P15315770632502443695

namespace A295733

/-- `A295723(n+1)-(A295718(n)+A005672(n))` -/
def P15315770632502443695.Spec : Prop :=
  ∀ n, P15315770632502443695.a n = A295733 n

end A295733

/-! ## A295733.P8171026540653192485

`A295730(n+1)+A005672(n)-A295723(n)`
-/

namespace A295733.P8171026540653192485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) + (A005672 n - A295723 n)

end

end A295733.P8171026540653192485

namespace A295733

/-- `A295730(n+1)+A005672(n)-A295723(n)` -/
def P8171026540653192485.Spec : Prop :=
  ∀ n, P8171026540653192485.a n = A295733 n

end A295733

/-! ## A295733.P13761880467307929369

`A005672(n+1)+A295728(n+1)-A295721(n)`
-/

namespace A295733.P13761880467307929369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295728 (n + 1) - A295721 n)

end

end A295733.P13761880467307929369

namespace A295733

/-- `A005672(n+1)+A295728(n+1)-A295721(n)` -/
def P13761880467307929369.Spec : Prop :=
  ∀ n, P13761880467307929369.a n = A295733 n

end A295733

/-! ## A295733.P11789456348840219824

`A027557(n)-A295717(n)`
-/

namespace A295733.P11789456348840219824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027557 n - A295717 n

end

end A295733.P11789456348840219824

namespace A295733

/-- `A027557(n)-A295717(n)` -/
def P11789456348840219824.Spec : Prop :=
  ∀ n, P11789456348840219824.a n = A295733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11789456348840219824.correct : P11789456348840219824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P11789456348840219824.a, A295733.P3338413264248857186.a] [A027557, A027557.P14274752979935920469.a, A295717, A295717.P13414992717580965932.a]

end A295733

/-! ## A295733.P1247504412333377663

`2*A295735(n)-A295726(n)`
-/

namespace A295733.P1247504412333377663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295735 n - A295726 n

end

end A295733.P1247504412333377663

namespace A295733

/-- `2*A295735(n)-A295726(n)` -/
def P1247504412333377663.Spec : Prop :=
  ∀ n, P1247504412333377663.a n = A295733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1247504412333377663.correct : P1247504412333377663.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P1247504412333377663.a, A295733.P3338413264248857186.a] [A295726, A295726.P14168090925821926102.a, A295735, A295735.P14099339525112978363.a]

end A295733

/-! ## A295733.P7329345299564034530

`(A295736(n)+A295730(n))/2`
-/

namespace A295733.P7329345299564034530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A295736 n + A295730 n : ℚ) / 2

end

end A295733.P7329345299564034530

namespace A295733

/-- `(A295736(n)+A295730(n))/2` -/
def P7329345299564034530.Spec : Prop :=
  ∀ n, P7329345299564034530.a n = (A295733 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7329345299564034530.correct : P7329345299564034530.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P7329345299564034530.a, A295733.P3338413264248857186.a] [A295730, A295730.P16489745520247904694.a, A295736, A295736.P6165838987960836245.a]

end A295733

/-! ## A295733.P17435044324498393948

`A295731(n)+A005672(n)-A295729(n)`
-/

namespace A295733.P17435044324498393948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295731 n + A005672 n - A295729 n

end

end A295733.P17435044324498393948

namespace A295733

/-- `A295731(n)+A005672(n)-A295729(n)` -/
def P17435044324498393948.Spec : Prop :=
  ∀ n, P17435044324498393948.a n = A295733 n

end A295733

/-! ## A295733.P5211066459342590566

`A295735(n)+A295730(n)-A295729(n)`
-/

namespace A295733.P5211066459342590566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295735 n + A295730 n - A295729 n

end

end A295733.P5211066459342590566

namespace A295733

/-- `A295735(n)+A295730(n)-A295729(n)` -/
def P5211066459342590566.Spec : Prop :=
  ∀ n, P5211066459342590566.a n = A295733 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5211066459342590566.correct : P5211066459342590566.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295733] [A295733.P5211066459342590566.a, A295733.P3338413264248857186.a] [A295729, A295729.P6866657277444082549.a, A295730, A295730.P16489745520247904694.a, A295735, A295735.P14099339525112978363.a]

end A295733

/-!
# A295734: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = 0, a(2) = -1, a(3) = 2.

The programs for A295734, the canonical program `A295734.P3626441159553712081` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295734 has offset 0).

The definition of A295734 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295734.P3626441159553712081`, by `A295734.P3626441159553712081.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295734.P2404486462323545281

`ogf((-x^2+3x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295734.P2404486462323545281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, -1, 3] [1, -1, -3, 2, 2] n

end

end A295734.P2404486462323545281

namespace A295734

/-- `ogf((-x^2+3x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P2404486462323545281.Spec : Prop :=
  ∀ n, P2404486462323545281.a n = A295734 n

/-- Found by the tactic `generating_function`. -/
theorem P2404486462323545281.correct : P2404486462323545281.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295734, Nat.add_sub_cancel, A295734.P2404486462323545281.a, A295734.P3626441159553712081.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295734

/-! ## A295734.P3626441159553712081

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=0, a(2)=-1, a(3)=2`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295734

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P3626441159553712081.Spec : Prop :=
  ∀ n, P3626441159553712081.a n = A295734 n

theorem P3626441159553712081.correct : P3626441159553712081.Spec := by
  intro n
  simp only [A295734]

end A295734

/-! ## A295734.P15738033696540655509

`A000032(n)-Δ[record[2*a(n-3)]]` with `a(0)=3, a(1)=0, a(2)=5`
-/

namespace A295734.P15738033696540655509
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 5] fun n f2 =>
  2 * f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A295734.P15738033696540655509

namespace A295734

/-- `A000032(n)-Δ[record[2*a(n-3)]]` -/
def P15738033696540655509.Spec : Prop :=
  ∀ n, P15738033696540655509.a n = A295734 n

end A295734

/-! ## A295734.P6329357683648621443

`A295725(n)+A005672(n)`
-/

namespace A295734.P6329357683648621443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295725 n + A005672 n

end

end A295734.P6329357683648621443

namespace A295734

/-- `A295725(n)+A005672(n)` -/
def P6329357683648621443.Spec : Prop :=
  ∀ n, P6329357683648621443.a n = A295734 n

end A295734

/-! ## A295734.P12600786861352633431

`A000032(n)-A135530(n)`
-/

namespace A295734.P12600786861352633431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - A135530 n

end

end A295734.P12600786861352633431

namespace A295734

/-- `A000032(n)-A135530(n)` -/
def P12600786861352633431.Spec : Prop :=
  ∀ n, P12600786861352633431.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12600786861352633431.correct : P12600786861352633431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P12600786861352633431.a, A295734.P3626441159553712081.a] [A000032, A000032.P8352177345629330861.a, A135530, A135530.P18265954216865428694.a]

end A295734

/-! ## A295734.P5179042268817023816

`A098600(n)-A140407(n)`
-/

namespace A295734.P5179042268817023816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098600 n - A140407 n

end

end A295734.P5179042268817023816

namespace A295734

/-- `A098600(n)-A140407(n)` -/
def P5179042268817023816.Spec : Prop :=
  ∀ n, P5179042268817023816.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5179042268817023816.correct : P5179042268817023816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P5179042268817023816.a, A295734.P3626441159553712081.a] [A098600, A098600.P9313807844199052119.a, A140407, A140407.P15160888620125216908.a]

end A295734

/-! ## A295734.P4977832985544768248

`A001612(n)-(A135530(n)+1)`
-/

namespace A295734.P4977832985544768248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n - (A135530 n + 1)

end

end A295734.P4977832985544768248

namespace A295734

/-- `A001612(n)-(A135530(n)+1)` -/
def P4977832985544768248.Spec : Prop :=
  ∀ n, P4977832985544768248.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4977832985544768248.correct : P4977832985544768248.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P4977832985544768248.a, A295734.P3626441159553712081.a] [A001612, A001612.P7920110830441227794.a, A135530, A135530.P18265954216865428694.a]

end A295734

/-! ## A295734.P15924703220020386584

`A295727(n+1)-A016116(n)`
-/

namespace A295734.P15924703220020386584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 (n + 1) - A016116 n

end

end A295734.P15924703220020386584

namespace A295734

/-- `A295727(n+1)-A016116(n)` -/
def P15924703220020386584.Spec : Prop :=
  ∀ n, P15924703220020386584.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15924703220020386584.correct : P15924703220020386584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P15924703220020386584.a, A295734.P3626441159553712081.a] [A016116, A016116.P661627231399665482.a, A295727, A295727.P3336808629913119030.a]

end A295734

/-! ## A295734.P12765701940175501222

`A000032(n)-A076736(n+4)`
-/

namespace A295734.P12765701940175501222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - A076736 (n + 4)

end

end A295734.P12765701940175501222

namespace A295734

/-- `A000032(n)-A076736(n+4)` -/
def P12765701940175501222.Spec : Prop :=
  ∀ n, P12765701940175501222.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12765701940175501222.correct : P12765701940175501222.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P12765701940175501222.a, A295734.P3626441159553712081.a] [A000032, A000032.P8352177345629330861.a, A076736, A076736.P17828977214609758998.a]

end A295734

/-! ## A295734.P9341426871424568669

`A000032(n)-A000079(A028242(n))`
-/

namespace A295734.P9341426871424568669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - A000079 (A028242 n).toNat

end

end A295734.P9341426871424568669

namespace A295734

/-- `A000032(n)-A000079(A028242(n))` -/
def P9341426871424568669.Spec : Prop :=
  ∀ n, P9341426871424568669.a n = A295734 n

end A295734

/-! ## A295734.P15561060532982788209

`A212804(n)+∑[A212804(n)]-A135530(n)`
-/

namespace A295734.P15561060532982788209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + (∑ j ∈ Finset.range (n + 1), f1 j - A135530 n)

end

end A295734.P15561060532982788209

namespace A295734

/-- `A212804(n)+∑[A212804(n)]-A135530(n)` -/
def P15561060532982788209.Spec : Prop :=
  ∀ n, P15561060532982788209.a n = A295734 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15561060532982788209.correct : P15561060532982788209.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295734] [A295734.P15561060532982788209.f1, A295734.P15561060532982788209.a, A295734.P3626441159553712081.a] [A135530, A135530.P18265954216865428694.a, A212804, A212804.P11720252403142705008.a]

end A295734

/-! ## A295734.P14408187427683134752

`A212804(n)+A000045(n+1)-A135530(n)`
-/

namespace A295734.P14408187427683134752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A000045 (n + 1) - A135530 n

end

end A295734.P14408187427683134752

namespace A295734

/-- `A212804(n)+A000045(n+1)-A135530(n)` -/
def P14408187427683134752.Spec : Prop :=
  ∀ n, P14408187427683134752.a n = A295734 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14408187427683134752.correct : P14408187427683134752.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295734] [A295734.P14408187427683134752.a, A295734.P3626441159553712081.a] [A000045, A000045.P11838749114346432762.a, A135530, A135530.P18265954216865428694.a, A212804, A212804.P11720252403142705008.a]

end A295734

/-! ## A295734.P15158313148727371727

`Δ[A001611(n)]+A000045(n+1)-A135530(n)`
-/

namespace A295734.P15158313148727371727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + A000045 (n + 1) - A135530 n

end

end A295734.P15158313148727371727

namespace A295734

/-- `Δ[A001611(n)]+A000045(n+1)-A135530(n)` -/
def P15158313148727371727.Spec : Prop :=
  ∀ n, P15158313148727371727.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15158313148727371727.correct : P15158313148727371727.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P15158313148727371727.f1, A295734.P15158313148727371727.a, A295734.P3626441159553712081.a] [A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, A135530, A135530.P18265954216865428694.a]

end A295734

/-! ## A295734.P2526499383549945788

`A295727(n+1)+A005672(n)-A000045(n+1)`
-/

namespace A295734.P2526499383549945788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 (n + 1) + (A005672 n - A000045 (n + 1))

end

end A295734.P2526499383549945788

namespace A295734

/-- `A295727(n+1)+A005672(n)-A000045(n+1)` -/
def P2526499383549945788.Spec : Prop :=
  ∀ n, P2526499383549945788.a n = A295734 n

end A295734

/-! ## A295734.P2969215006110776376

`A000071(n+1)+A212804(n)+1-A135530(n)`
-/

namespace A295734.P2969215006110776376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 1) + (A212804 n + 1) - A135530 n

end

end A295734.P2969215006110776376

namespace A295734

/-- `A000071(n+1)+A212804(n)+1-A135530(n)` -/
def P2969215006110776376.Spec : Prop :=
  ∀ n, P2969215006110776376.a n = A295734 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2969215006110776376.correct : P2969215006110776376.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295734] [A295734.P2969215006110776376.a, A295734.P3626441159553712081.a] [A000071, A000071.P17543778731970887199.a, A135530, A135530.P18265954216865428694.a, A212804, A212804.P11720252403142705008.a, A000045, A000045.P11838749114346432762.a]

end A295734

/-! ## A295734.P2276414780111698731

`A295726(n-1)-a(n-1)` with `a(0)=0`
-/

namespace A295734.P2276414780111698731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A295726 (n - 1) - a (n - 1)

end

end A295734.P2276414780111698731

namespace A295734

/-- `A295726(n-1)-a(n-1)` -/
def P2276414780111698731.Spec : Prop :=
  ∀ n, P2276414780111698731.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2276414780111698731.correct : P2276414780111698731.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P2276414780111698731.a, A295734.P3626441159553712081.a] [A295726, A295726.P14168090925821926102.a]

end A295734

/-! ## A295734.P1830361906583038338

`A000045(n)+A295733(n)-A005672(n+1)`
-/

namespace A295734.P1830361906583038338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A295733 n - A005672 (n + 1))

end

end A295734.P1830361906583038338

namespace A295734

/-- `A000045(n)+A295733(n)-A005672(n+1)` -/
def P1830361906583038338.Spec : Prop :=
  ∀ n, P1830361906583038338.a n = A295734 n

end A295734

/-! ## A295734.P4824685718730967688

`A295727(n)+A295737(n)-A005672(n+1)`
-/

namespace A295734.P4824685718730967688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295727 n + (A295737 n - A005672 (n + 1))

end

end A295734.P4824685718730967688

namespace A295734

/-- `A295727(n)+A295737(n)-A005672(n+1)` -/
def P4824685718730967688.Spec : Prop :=
  ∀ n, P4824685718730967688.a n = A295734 n

end A295734

/-! ## A295734.P12517448437189566447

`A005672(n+1)+A295737(n)-A295728(n)`
-/

namespace A295734.P12517448437189566447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295737 n - A295728 n)

end

end A295734.P12517448437189566447

namespace A295734

/-- `A005672(n+1)+A295737(n)-A295728(n)` -/
def P12517448437189566447.Spec : Prop :=
  ∀ n, P12517448437189566447.a n = A295734 n

end A295734

/-! ## A295734.P9390902028771311153

`A295857(n)-A295856(n)`
-/

namespace A295734.P9390902028771311153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295857 n - A295856 n

end

end A295734.P9390902028771311153

namespace A295734

/-- `A295857(n)-A295856(n)` -/
def P9390902028771311153.Spec : Prop :=
  ∀ n, P9390902028771311153.a n = A295734 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9390902028771311153.correct : P9390902028771311153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295734] [A295734.P9390902028771311153.a, A295734.P3626441159553712081.a] [A295856, A295856.P16363189496221070720.a, A295857, A295857.P1054551064563261168.a]

end A295734

/-!
# A295735: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 0, a(1) = -1, a(2) = 0, a(3) = 1.

The programs for A295735, the canonical program `A295735.P14099339525112978363` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295735 has offset 0).

The definition of A295735 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295735.P14099339525112978363`, by `A295735.P14099339525112978363.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295735.P1991110335948042415

`ogf((-x+x^2+4x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295735.P1991110335948042415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 1, 4] [1, -1, -3, 2, 2] n

end

end A295735.P1991110335948042415

namespace A295735

/-- `ogf((-x+x^2+4x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P1991110335948042415.Spec : Prop :=
  ∀ n, P1991110335948042415.a n = A295735 n

/-- Found by the tactic `generating_function`. -/
theorem P1991110335948042415.correct : P1991110335948042415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295735, Nat.add_sub_cancel, A295735.P1991110335948042415.a, A295735.P14099339525112978363.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295735

/-! ## A295735.P14099339525112978363

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=0, a(1)=-1, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295735

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P14099339525112978363.Spec : Prop :=
  ∀ n, P14099339525112978363.a n = A295735 n

theorem P14099339525112978363.correct : P14099339525112978363.Spec := by
  intro n
  simp only [A295735]

end A295735

/-! ## A295735.P11298702003180409423

`A295728(n)+A028892(n)`
-/

namespace A295735.P11298702003180409423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + A028892 n

end

end A295735.P11298702003180409423

namespace A295735

/-- `A295728(n)+A028892(n)` -/
def P11298702003180409423.Spec : Prop :=
  ∀ n, P11298702003180409423.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11298702003180409423.correct : P11298702003180409423.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P11298702003180409423.a, A295735.P14099339525112978363.a] [A028892, A028892.P5173531447932648388.a, A295728, A295728.P2238248468902708364.a]

end A295735

/-! ## A295735.P1572923506633136831

`A111314(n)-A027383(n)`
-/

namespace A295735.P1572923506633136831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111314 n - A027383 n

end

end A295735.P1572923506633136831

namespace A295735

/-- `A111314(n)-A027383(n)` -/
def P1572923506633136831.Spec : Prop :=
  ∀ n, P1572923506633136831.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1572923506633136831.correct : P1572923506633136831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P1572923506633136831.a, A295735.P14099339525112978363.a] [A027383, A027383.P10469167402787846246.a, A111314, A111314.P12517068158908780936.a]

end A295735

/-! ## A295735.P11652974328472643986

`A295732(n)-A028892(n)`
-/

namespace A295735.P11652974328472643986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295732 n - A028892 n

end

end A295735.P11652974328472643986

namespace A295735

/-- `A295732(n)-A028892(n)` -/
def P11652974328472643986.Spec : Prop :=
  ∀ n, P11652974328472643986.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11652974328472643986.correct : P11652974328472643986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P11652974328472643986.a, A295735.P14099339525112978363.a] [A028892, A028892.P5173531447932648388.a, A295732, A295732.P11054702197522957929.a]

end A295735

/-! ## A295735.P9211815117365623829

`A295730(n+1)-A000045(n)`
-/

namespace A295735.P9211815117365623829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) - A000045 n

end

end A295735.P9211815117365623829

namespace A295735

/-- `A295730(n+1)-A000045(n)` -/
def P9211815117365623829.Spec : Prop :=
  ∀ n, P9211815117365623829.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9211815117365623829.correct : P9211815117365623829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P9211815117365623829.a, A295735.P14099339525112978363.a] [A000045, A000045.P11838749114346432762.a, A295730, A295730.P16489745520247904694.a]

end A295735

/-! ## A295735.P11063381274840152712

`A000032(n)+∑[A028892(n)]-1`
-/

namespace A295735.P11063381274840152712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n + (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A295735.P11063381274840152712

namespace A295735

/-- `A000032(n)+∑[A028892(n)]-1` -/
def P11063381274840152712.Spec : Prop :=
  ∀ n, P11063381274840152712.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11063381274840152712.correct : P11063381274840152712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P11063381274840152712.f1, A295735.P11063381274840152712.a, A295735.P14099339525112978363.a] [A000032, A000032.P8352177345629330861.a, A028892, A028892.P5173531447932648388.a]

end A295735

/-! ## A295735.P1158498968892095343

`A295730(n+1)-A212804(n+1)`
-/

namespace A295735.P1158498968892095343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) - A212804 (n + 1)

end

end A295735.P1158498968892095343

namespace A295735

/-- `A295730(n+1)-A212804(n+1)` -/
def P1158498968892095343.Spec : Prop :=
  ∀ n, P1158498968892095343.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1158498968892095343.correct : P1158498968892095343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P1158498968892095343.a, A295735.P14099339525112978363.a] [A212804, A212804.P11720252403142705008.a, A295730, A295730.P16489745520247904694.a]

end A295735

/-! ## A295735.P12853931799286437356

`A295724(n+1)-2*A000045(n)`
-/

namespace A295735.P12853931799286437356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) - 2 * A000045 n

end

end A295735.P12853931799286437356

namespace A295735

/-- `A295724(n+1)-2*A000045(n)` -/
def P12853931799286437356.Spec : Prop :=
  ∀ n, P12853931799286437356.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12853931799286437356.correct : P12853931799286437356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P12853931799286437356.a, A295735.P14099339525112978363.a] [A000045, A000045.P11838749114346432762.a, A295724, A295724.P6874627718881574676.a]

end A295735

/-! ## A295735.P12967081280238358642

`A295730(n+1)-A053602(2*n)`
-/

namespace A295735.P12967081280238358642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295730 (n + 1) - A053602 (2 * n)

end

end A295735.P12967081280238358642

namespace A295735

/-- `A295730(n+1)-A053602(2*n)` -/
def P12967081280238358642.Spec : Prop :=
  ∀ n, P12967081280238358642.a n = A295735 n

end A295735

/-! ## A295735.P11923029890468180697

`A295724(n+1)-2*A212804(n+1)`
-/

namespace A295735.P11923029890468180697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 (n + 1) - 2 * A212804 (n + 1)

end

end A295735.P11923029890468180697

namespace A295735

/-- `A295724(n+1)-2*A212804(n+1)` -/
def P11923029890468180697.Spec : Prop :=
  ∀ n, P11923029890468180697.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11923029890468180697.correct : P11923029890468180697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P11923029890468180697.a, A295735.P14099339525112978363.a] [A212804, A212804.P11720252403142705008.a, A295724, A295724.P6874627718881574676.a]

end A295735

/-! ## A295735.P17390202020559905705

`A005672(n)+A295724(n)-A000045(n)`
-/

namespace A295735.P17390202020559905705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295724 n - A000045 n)

end

end A295735.P17390202020559905705

namespace A295735

/-- `A005672(n)+A295724(n)-A000045(n)` -/
def P17390202020559905705.Spec : Prop :=
  ∀ n, P17390202020559905705.a n = A295735 n

end A295735

/-! ## A295735.P5444639370507498459

`A295729(n)+A005672(n)-A295727(n)`
-/

namespace A295735.P5444639370507498459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295729 n + A005672 n - A295727 n

end

end A295735.P5444639370507498459

namespace A295735

/-- `A295729(n)+A005672(n)-A295727(n)` -/
def P5444639370507498459.Spec : Prop :=
  ∀ n, P5444639370507498459.a n = A295735 n

end A295735

/-! ## A295735.P6299804533889820353

`A005672(n)+A295731(n)-A295730(n)`
-/

namespace A295735.P6299804533889820353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295731 n - A295730 n)

end

end A295735.P6299804533889820353

namespace A295735

/-- `A005672(n)+A295731(n)-A295730(n)` -/
def P6299804533889820353.Spec : Prop :=
  ∀ n, P6299804533889820353.a n = A295735 n

end A295735

/-! ## A295735.P11434558137545193427

`A005672(n)+A295726(n)-A005672(n+1)`
-/

namespace A295735.P11434558137545193427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295726 n - A005672 (n + 1))

end

end A295735.P11434558137545193427

namespace A295735

/-- `A005672(n)+A295726(n)-A005672(n+1)` -/
def P11434558137545193427.Spec : Prop :=
  ∀ n, P11434558137545193427.a n = A295735 n

end A295735

/-! ## A295735.P17645554848153455353

`A005672(n+1)+A295733(n)-A005672(n)`
-/

namespace A295735.P17645554848153455353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295733 n - A005672 n)

end

end A295735.P17645554848153455353

namespace A295735

/-- `A005672(n+1)+A295733(n)-A005672(n)` -/
def P17645554848153455353.Spec : Prop :=
  ∀ n, P17645554848153455353.a n = A295735 n

end A295735

/-! ## A295735.P122475659339935490

`A000045(n+1)+A295723(n)-A295718(n)`
-/

namespace A295735.P122475659339935490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295723 n - A295718 n)

end

end A295735.P122475659339935490

namespace A295735

/-- `A000045(n+1)+A295723(n)-A295718(n)` -/
def P122475659339935490.Spec : Prop :=
  ∀ n, P122475659339935490.a n = A295735 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P122475659339935490.correct : P122475659339935490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295735] [A295735.P122475659339935490.a, A295735.P14099339525112978363.a] [A000045, A000045.P11838749114346432762.a, A295718, A295718.P8205418940995138743.a, A295723, A295723.P13283734477630448909.a]

end A295735

/-! ## A295735.P16852465659834518149

`A005672(n+1)+A295730(n)-A295727(n)`
-/

namespace A295735.P16852465659834518149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295730 n - A295727 n)

end

end A295735.P16852465659834518149

namespace A295735

/-- `A005672(n+1)+A295730(n)-A295727(n)` -/
def P16852465659834518149.Spec : Prop :=
  ∀ n, P16852465659834518149.a n = A295735 n

end A295735

/-! ## A295735.P4195348617879200971

`A295728(n)+A295730(n)-A005672(n+1)`
-/

namespace A295735.P4195348617879200971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 n + (A295730 n - A005672 (n + 1))

end

end A295735.P4195348617879200971

namespace A295735

/-- `A295728(n)+A295730(n)-A005672(n+1)` -/
def P4195348617879200971.Spec : Prop :=
  ∀ n, P4195348617879200971.a n = A295735 n

end A295735

/-! ## A295735.P15746968255037698588

`A005672(n+1)+A295732(n)-A295730(n)`
-/

namespace A295735.P15746968255037698588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 (n + 1) + (A295732 n - A295730 n)

end

end A295735.P15746968255037698588

namespace A295735

/-- `A005672(n+1)+A295732(n)-A295730(n)` -/
def P15746968255037698588.Spec : Prop :=
  ∀ n, P15746968255037698588.a n = A295735 n

end A295735

/-!
# A295736: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = -2, a(2) = -2, a(3) = 1.

The programs for A295736, the canonical program `A295736.P6165838987960836245` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295736 has offset 0).

The definition of A295736 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295736.P6165838987960836245`, by `A295736.P6165838987960836245.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295736.P10267010425731865632

`ogf((1-3x-3x^2+11x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295736.P10267010425731865632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -3, 11] [1, -1, -3, 2, 2] n

end

end A295736.P10267010425731865632

namespace A295736

/-- `ogf((1-3x-3x^2+11x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P10267010425731865632.Spec : Prop :=
  ∀ n, P10267010425731865632.a n = A295736 n

/-- Found by the tactic `generating_function`. -/
theorem P10267010425731865632.correct : P10267010425731865632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295736, Nat.add_sub_cancel, A295736.P10267010425731865632.a, A295736.P6165838987960836245.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295736

/-! ## A295736.P6165838987960836245

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=-2, a(2)=-2, a(3)=1`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295736

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P6165838987960836245.Spec : Prop :=
  ∀ n, P6165838987960836245.a n = A295736 n

theorem P6165838987960836245.correct : P6165838987960836245.Spec := by
  intro n
  simp only [A295736]

end A295736

/-! ## A295736.P170586763272197886

`A005672(n)+A295737(n)-A000045(n)`
-/

namespace A295736.P170586763272197886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005672 n + (A295737 n - A000045 n)

end

end A295736.P170586763272197886

namespace A295736

/-- `A005672(n)+A295737(n)-A000045(n)` -/
def P170586763272197886.Spec : Prop :=
  ∀ n, P170586763272197886.a n = A295736 n

end A295736

/-! ## A295736.P9252954051674778801

`A295724(n)+A295737(n)-A295723(n)`
-/

namespace A295736.P9252954051674778801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295724 n + (A295737 n - A295723 n)

end

end A295736.P9252954051674778801

namespace A295736

/-- `A295724(n)+A295737(n)-A295723(n)` -/
def P9252954051674778801.Spec : Prop :=
  ∀ n, P9252954051674778801.a n = A295736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9252954051674778801.correct : P9252954051674778801.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295736] [A295736.P9252954051674778801.a, A295736.P6165838987960836245.a] [A295723, A295723.P13283734477630448909.a, A295724, A295724.P6874627718881574676.a, A295737, A295737.P8369836296426354131.a]

end A295736

/-! ## A295736.P16046055854979581545

`A295733(n)+A295733(n)-A295730(n)`
-/

namespace A295736.P16046055854979581545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 n + (A295733 n - A295730 n)

end

end A295736.P16046055854979581545

namespace A295736

/-- `A295733(n)+A295733(n)-A295730(n)` -/
def P16046055854979581545.Spec : Prop :=
  ∀ n, P16046055854979581545.a n = A295736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16046055854979581545.correct : P16046055854979581545.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295736] [A295736.P16046055854979581545.a, A295736.P6165838987960836245.a] [A295730, A295730.P16489745520247904694.a, A295733, A295733.P3338413264248857186.a]

end A295736

/-! ## A295736.P10107220661003336884

`A295725(n)+A295735(n)-A295727(n)`
-/

namespace A295736.P10107220661003336884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295725 n + (A295735 n - A295727 n)

end

end A295736.P10107220661003336884

namespace A295736

/-- `A295725(n)+A295735(n)-A295727(n)` -/
def P10107220661003336884.Spec : Prop :=
  ∀ n, P10107220661003336884.a n = A295736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10107220661003336884.correct : P10107220661003336884.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295736] [A295736.P10107220661003336884.a, A295736.P6165838987960836245.a] [A295725, A295725.P15870256712798276768.a, A295727, A295727.P3336808629913119030.a, A295735, A295735.P14099339525112978363.a]

end A295736

/-! ## A295736.P12876801462450433101

`A295733(n)+A295735(n)-A295729(n)`
-/

namespace A295736.P12876801462450433101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295733 n + (A295735 n - A295729 n)

end

end A295736.P12876801462450433101

namespace A295736

/-- `A295733(n)+A295735(n)-A295729(n)` -/
def P12876801462450433101.Spec : Prop :=
  ∀ n, P12876801462450433101.a n = A295736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12876801462450433101.correct : P12876801462450433101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295736] [A295736.P12876801462450433101.a, A295736.P6165838987960836245.a] [A295729, A295729.P6866657277444082549.a, A295733, A295733.P3338413264248857186.a, A295735, A295735.P14099339525112978363.a]

end A295736

/-! ## A295736.P16808893159998862402

`A295858(n+1)-A295721(n)`
-/

namespace A295736.P16808893159998862402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295858 (n + 1) - A295721 n

end

end A295736.P16808893159998862402

namespace A295736

/-- `A295858(n+1)-A295721(n)` -/
def P16808893159998862402.Spec : Prop :=
  ∀ n, P16808893159998862402.a n = A295736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16808893159998862402.correct : P16808893159998862402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295736] [A295736.P16808893159998862402.a, A295736.P6165838987960836245.a] [A295721, A295721.P3379632860584706296.a, A295858, A295858.P17207784706792691384.a]

end A295736

/-! ## A295736.P9145098547759346439

`2*A295733(n)-A295730(n)`
-/

namespace A295736.P9145098547759346439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295733 n - A295730 n

end

end A295736.P9145098547759346439

namespace A295736

/-- `2*A295733(n)-A295730(n)` -/
def P9145098547759346439.Spec : Prop :=
  ∀ n, P9145098547759346439.a n = A295736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9145098547759346439.correct : P9145098547759346439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295736] [A295736.P9145098547759346439.a, A295736.P6165838987960836245.a] [A295730, A295730.P16489745520247904694.a, A295733, A295733.P3338413264248857186.a]

end A295736

/-! ## A295736.P7355467787548236579

`Δ[A295859(n)]-A164073(n+1)`
-/

namespace A295736.P7355467787548236579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295859 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A164073 (n + 1)

end

end A295736.P7355467787548236579

namespace A295736

/-- `Δ[A295859(n)]-A164073(n+1)` -/
def P7355467787548236579.Spec : Prop :=
  ∀ n, P7355467787548236579.a n = A295736 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7355467787548236579.correct : P7355467787548236579.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295736] [A295736.P7355467787548236579.f1, A295736.P7355467787548236579.a, A295736.P6165838987960836245.a] [A164073, A164073.P6166109323877883918.a, A295859, A295859.P6355076545925341904.a]

end A295736

/-!
# A295737: a(n) = a(n-1) + 3*a(n-2) -2*a(n-3) - 2*a(n-4), where a(0) = 1, a(1) = -1, a(2) = -1, a(3) = 2.

The programs for A295737, the canonical program `A295737.P8369836296426354131` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295737 has offset 0).

The definition of A295737 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` (program `A295737.P8369836296426354131`, by `A295737.P8369836296426354131.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295737.P6180961395861027636

`ogf((1-2x-3x^2+8x^3)/(1-x-3x^2+2x^3+2x^4))`
-/

namespace A295737.P6180961395861027636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -3, 8] [1, -1, -3, 2, 2] n

end

end A295737.P6180961395861027636

namespace A295737

/-- `ogf((1-2x-3x^2+8x^3)/(1-x-3x^2+2x^3+2x^4))` -/
def P6180961395861027636.Spec : Prop :=
  ∀ n, P6180961395861027636.a n = A295737 n

/-- Found by the tactic `generating_function`. -/
theorem P6180961395861027636.correct : P6180961395861027636.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A295737, Nat.add_sub_cancel, A295737.P6180961395861027636.a, A295737.P8369836296426354131.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A295737

/-! ## A295737.P8369836296426354131

`a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=-1, a(2)=-1, a(3)=2`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295737

/-- `a(n-1)+3*a(n-2)-2*a(n-3)-2*a(n-4)` -/
def P8369836296426354131.Spec : Prop :=
  ∀ n, P8369836296426354131.a n = A295737 n

theorem P8369836296426354131.correct : P8369836296426354131.Spec := by
  intro n
  simp only [A295737]

end A295737

/-! ## A295737.P3984779829600091393

`A000045(n)+A295736(n)-A005672(n)`
-/

namespace A295737.P3984779829600091393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A295736 n - A005672 n)

end

end A295737.P3984779829600091393

namespace A295737

/-- `A000045(n)+A295736(n)-A005672(n)` -/
def P3984779829600091393.Spec : Prop :=
  ∀ n, P3984779829600091393.a n = A295737 n

end A295737

/-! ## A295737.P395353265186986638

`A000045(n+1)+A295727(n+1)-A295718(n)`
-/

namespace A295737.P395353265186986638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A295727 (n + 1) - A295718 n)

end

end A295737.P395353265186986638

namespace A295737

/-- `A000045(n+1)+A295727(n+1)-A295718(n)` -/
def P395353265186986638.Spec : Prop :=
  ∀ n, P395353265186986638.a n = A295737 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P395353265186986638.correct : P395353265186986638.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295737] [A295737.P395353265186986638.a, A295737.P8369836296426354131.a] [A000045, A000045.P11838749114346432762.a, A295718, A295718.P8205418940995138743.a, A295727, A295727.P3336808629913119030.a]

end A295737

/-! ## A295737.P2799587808912439549

`A295728(n+1)-2*A295727(n)`
-/

namespace A295737.P2799587808912439549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295728 (n + 1) - 2 * A295727 n

end

end A295737.P2799587808912439549

namespace A295737

/-- `A295728(n+1)-2*A295727(n)` -/
def P2799587808912439549.Spec : Prop :=
  ∀ n, P2799587808912439549.a n = A295737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2799587808912439549.correct : P2799587808912439549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295737] [A295737.P2799587808912439549.a, A295737.P8369836296426354131.a] [A295727, A295727.P3336808629913119030.a, A295728, A295728.P2238248468902708364.a]

end A295737

/-! ## A295737.P1357683651796219915

`Δ[A295858(n)]-A016116(n)`
-/

namespace A295737.P1357683651796219915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016116 n

end

end A295737.P1357683651796219915

namespace A295737

/-- `Δ[A295858(n)]-A016116(n)` -/
def P1357683651796219915.Spec : Prop :=
  ∀ n, P1357683651796219915.a n = A295737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1357683651796219915.correct : P1357683651796219915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295737] [A295737.P1357683651796219915.f1, A295737.P1357683651796219915.a, A295737.P8369836296426354131.a] [A016116, A016116.P661627231399665482.a, A295858, A295858.P17207784706792691384.a]

end A295737

/-! ## A295737.P5093371103478007915

`Δ[A295858(n)-A052955(n)]`
-/

namespace A295737.P5093371103478007915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295858 n - A052955 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295737.P5093371103478007915

namespace A295737

/-- `Δ[A295858(n)-A052955(n)]` -/
def P5093371103478007915.Spec : Prop :=
  ∀ n, P5093371103478007915.a n = A295737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5093371103478007915.correct : P5093371103478007915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295737] [A295737.P5093371103478007915.f1, A295737.P5093371103478007915.a, A295737.P8369836296426354131.a] [A052955, A052955.P5313474801376957548.a, A295858, A295858.P17207784706792691384.a]

end A295737

/-! ## A295737.P9244102749134718229

`2*A295735(n)-A295733(n+1)`
-/

namespace A295737.P9244102749134718229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A295735 n - A295733 (n + 1)

end

end A295737.P9244102749134718229

namespace A295737

/-- `2*A295735(n)-A295733(n+1)` -/
def P9244102749134718229.Spec : Prop :=
  ∀ n, P9244102749134718229.a n = A295737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9244102749134718229.correct : P9244102749134718229.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295737] [A295737.P9244102749134718229.a, A295737.P8369836296426354131.a] [A295733, A295733.P3338413264248857186.a, A295735, A295735.P14099339525112978363.a]

end A295737

/-! ## A295737.P6220196836122619643

`A295721(n+1)-(A000045(n)+A000032(n+1))`
-/

namespace A295737.P6220196836122619643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295721 (n + 1) - (A000045 n + A000032 (n + 1))

end

end A295737.P6220196836122619643

namespace A295737

/-- `A295721(n+1)-(A000045(n)+A000032(n+1))` -/
def P6220196836122619643.Spec : Prop :=
  ∀ n, P6220196836122619643.a n = A295737 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6220196836122619643.correct : P6220196836122619643.Spec := by
  sequence_tactic Tactics.window7_closers_references [A295737] [A295737.P6220196836122619643.a, A295737.P8369836296426354131.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A295721, A295721.P3379632860584706296.a]

end A295737

/-! ## A295737.P11376668858542347875

`Δ[A295861(n)-A001595(n)]`
-/

namespace A295737.P11376668858542347875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295861 n - A001595 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295737.P11376668858542347875

namespace A295737

/-- `Δ[A295861(n)-A001595(n)]` -/
def P11376668858542347875.Spec : Prop :=
  ∀ n, P11376668858542347875.a n = A295737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11376668858542347875.correct : P11376668858542347875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295737] [A295737.P11376668858542347875.f1, A295737.P11376668858542347875.a, A295737.P8369836296426354131.a] [A001595, A001595.P7415644279485961533.a, A295861, A295861.P7273878213640617369.a]

end A295737

/-! ## A295737.P17755752819375851575

`Δ[A295861(n)]-2*A000045(n)`
-/

namespace A295737.P17755752819375851575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 2 * A000045 n

end

end A295737.P17755752819375851575

namespace A295737

/-- `Δ[A295861(n)]-2*A000045(n)` -/
def P17755752819375851575.Spec : Prop :=
  ∀ n, P17755752819375851575.a n = A295737 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17755752819375851575.correct : P17755752819375851575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A295737] [A295737.P17755752819375851575.f1, A295737.P17755752819375851575.a, A295737.P8369836296426354131.a] [A000045, A000045.P11838749114346432762.a, A295861, A295861.P7273878213640617369.a]

end A295737

/-!
# A295738: a(1)=2, a(2)=3; for n > 2, a(n) is the smallest prime number greater than a(n-1) which has the form a(n-2)*2^k - a(n-1) for some integer k.

The programs for A295738, there is no canonical definition to state claims against.
-/

/-! ## A295738.P6659543965461487794

`∩[A106639(n+1), A337567(n)]`
-/

namespace A295738.P6659543965461487794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337567 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295738.P6659543965461487794

/-! ## A295738.P14384467176379844190

`p?[∑[A008621(A174094(n+1))]]`
-/

namespace A295738.P14384467176379844190
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A174094 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A295738.P14384467176379844190

/-! ## A295738.P1685429664237074631

`p?[∑[A008621(A174094(n))]-1]`
-/

namespace A295738.P1685429664237074631
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A174094 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A295738.P1685429664237074631

/-!
# A295739: Expansion of e.g.f. exp(Sum_{k>=1} d(k)*x^k/k!), where d(k) is the number of divisors of k (A000005).

The programs for A295739, there is no canonical definition to state claims against.
-/

/-! ## A295739.P17930926384870141230

`A269805(a(n-1))-floor(n²/e+n)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A295739.P17930926384870141230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A269805 (a (n - 1)).toNat - ⌊(n ^ 2 : ℝ) / Real.exp 1 + (n : ℝ)⌋

end

end A295739.P17930926384870141230

/-! ## A295739.P2798577893041322672

`A221490(A259357(2*n+1))+A130497(A323788(n)+1)`
-/

namespace A295739.P2798577893041322672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221490 (A259357 (2 * n + 1)).toNat + A130497 (A323788 n + 1).toNat

end

end A295739.P2798577893041322672

/-! ## A295739.P10016375493344110502

`A003074(4*A178119(n))+A240065(n)-A003074(n+1)`
-/

namespace A295739.P10016375493344110502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003074 (4 * A178119 n).toNat + (A240065 n - A003074 (n + 1))

end

end A295739.P10016375493344110502

/-!
# A295746: Distinct second differences in the sequence of primes in order of appearance.

The programs for A295746, there is no canonical definition to state claims against.
-/

/-! ## A295746.P6265919642077610781

`A036263(A376656(n+1))`
-/

namespace A295746.P6265919642077610781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036263 (A376656 (n + 1)).toNat

end

end A295746.P6265919642077610781

/-! ## A295746.P10396921198081198732

`A093667(A376656(n+1))-A295973(n+1)`
-/

namespace A295746.P10396921198081198732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093667 (A376656 (n + 1)).toNat - A295973 (n + 1)

end

end A295746.P10396921198081198732

/-! ## A295746.P12100956236556606088

`A093667(A376656(n+1))-A000040(A376656(n+1)+1)`
-/

namespace A295746.P12100956236556606088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093667 (A376656 (n + 1)).toNat - A000040 (A376656 (n + 1) + 1).toNat

end

end A295746.P12100956236556606088

/-! ## A295746.P4320266974108541204

`A093667(A376656(n+1))-A008578(A376656(n+1)+2)`
-/

namespace A295746.P4320266974108541204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093667 (A376656 (n + 1)).toNat - A008578 (A376656 (n + 1) + 2).toNat

end

end A295746.P4320266974108541204

/-!
# A295752: Smallest number with exactly n representations as a sum of seven nonnegative squares.

The programs for A295752, there is no canonical definition to state claims against.
-/

/-! ## A295752.P9543072263777318517

`fo[A025422(n)-1]`
-/

namespace A295752.P9543072263777318517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025422 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A295752.P9543072263777318517

/-! ## A295752.P9884719000366594938

`A016825(n)-A060990(A122448(n))`
-/

namespace A295752.P9884719000366594938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016825 n - A060990 (A122448 n).toNat

end

end A295752.P9884719000366594938

/-! ## A295752.P3145637686205748299

`A313534(n)-A000188(A052945(n))`
-/

namespace A295752.P3145637686205748299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A313534 n - A000188 (A052945 n).toNat

end

end A295752.P3145637686205748299

/-! ## A295752.P4495001240854432897

`A311898(A276142(n+1))-4`
-/

namespace A295752.P4495001240854432897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A311898 (A276142 (n + 1)).toNat - 4

end

end A295752.P4495001240854432897

/-! ## A295752.P18432432030918471338

`A056169(A101052(n))+4*n`
-/

namespace A295752.P18432432030918471338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056169 (A101052 n).toNat + (4 * n : ℤ)

end

end A295752.P18432432030918471338

/-!
# A295753: The longest side of a minimal rectangle made from n squares.

The programs for A295753, there is no canonical definition to state claims against.
-/

/-! ## A295753.P11874140493862409949

`A014709(A304912(n))+A000196(n)`
-/

namespace A295753.P11874140493862409949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014709 (A304912 n).toNat + A000196 n

end

end A295753.P11874140493862409949

/-! ## A295753.P8564523389768094244

`A043558(A007913(n+1)*A183782(n+1))`
-/

namespace A295753.P8564523389768094244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043558 (A007913 (n + 1) * A183782 (n + 1)).toNat

end

end A295753.P8564523389768094244

/-! ## A295753.P16543065802119532676

`A001221(A030101(2*n+3)*A143176(n+1))`
-/

namespace A295753.P16543065802119532676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A030101 (2 * n + 3) * A143176 (n + 1)).toNat

end

end A295753.P16543065802119532676

/-! ## A295753.P13954475573132857884

`A007895(∑[A213398(A056964(n))])`
-/

namespace A295753.P13954475573132857884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213398 (A056964 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007895 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A295753.P13954475573132857884

/-! ## A295753.P2344077368591037581

`A316844(A326989(n+1)+A187829(n+1))`
-/

namespace A295753.P2344077368591037581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316844 (A326989 (n + 1) + A187829 (n + 1)).toNat

end

end A295753.P2344077368591037581

/-!
# A295754: Solution of the complementary equation a(n) = a(n-1) + a(n-3) + a(n-4) + b(n-4), where a(0) = 1, a(1) = 2, a(2) = 3, a(3) = 4, b(0) = 5, b(1) = 6, b(2) = 7, b(3) = 8, and (a(n)) and (b(n)) are increasing complementary sequences.

The programs for A295754, there is no canonical definition to state claims against.
-/

/-! ## A295754.P15899753155841662165

`A004277(A295755(n))-A295756(n)`
-/

namespace A295754.P15899753155841662165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A295755 n).toNat - A295756 n

end

end A295754.P15899753155841662165

/-!
# A295755: Solution of the complementary equation a(n) = a(n-1) + a(n-3) + a(n-4) + b(n-3), where a(0) = 1, a(1) = 2, a(2) = 3, a(3) = 4, b(0) = 5, b(1) = 6, b(2) = 7, b(3) = 8, and (a(n)) and (b(n)) are increasing complementary sequences.

The programs for A295755, there is no canonical definition to state claims against.
-/

/-! ## A295755.P3950113281093378036

`A295756(n)-A004526(A126116(n))`
-/

namespace A295755.P3950113281093378036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295756 n - A004526 (A126116 n).toNat

end

end A295755.P3950113281093378036

/-! ## A295755.P7245690965772516548

`A295756(n)-A060143(A074677(n))`
-/

namespace A295755.P7245690965772516548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295756 n - A060143 (A074677 n).toNat

end

end A295755.P7245690965772516548

/-! ## A295755.P15003576662219447741

`A295757(n)-2*A060143(A074677(n))`
-/

namespace A295755.P15003576662219447741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295757 n - 2 * A060143 (A074677 n).toNat

end

end A295755.P15003576662219447741

/-! ## A295755.P14783443524062821517

`2*(A295757(n)-A004526(A126116(n)))-A295757(n)`
-/

namespace A295755.P14783443524062821517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A295757 n - A004526 (A126116 n).toNat) - A295757 n

end

end A295755.P14783443524062821517

/-! ## A295755.P9511477231287663257

`A014682(A295756(n)+A295754(n))`
-/

namespace A295755.P9511477231287663257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A295756 n + A295754 n).toNat

end

end A295755.P9511477231287663257

/-!
# A295756: Solution of the complementary equation a(n) = a(n-1) + a(n-3) + a(n-4) + b(n-2), where a(0) = 1, a(1) = 2, a(2) = 3, a(3) = 4, b(0) = 5, b(1) = 6, b(2) = 7, b(3) = 8, and (a(n)) and (b(n)) are increasing complementary sequences.

The programs for A295756, there is no canonical definition to state claims against.
-/

/-! ## A295756.P6188774612199336544

`A295755(n)+A004526(A126116(n))`
-/

namespace A295756.P6188774612199336544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295755 n + A004526 (A126116 n).toNat

end

end A295756.P6188774612199336544

/-! ## A295756.P11974896027019940176

`A295755(n)+A060143(A074677(n))`
-/

namespace A295756.P11974896027019940176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295755 n + A060143 (A074677 n).toNat

end

end A295756.P11974896027019940176

/-! ## A295756.P13491578057284374652

`A295757(n)-A004526(A126116(n))`
-/

namespace A295756.P13491578057284374652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295757 n - A004526 (A126116 n).toNat

end

end A295756.P13491578057284374652

/-! ## A295756.P16035686599565842780

`A295757(n)-A060143(A074677(n))`
-/

namespace A295756.P16035686599565842780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295757 n - A060143 (A074677 n).toNat

end

end A295756.P16035686599565842780

/-!
# A295757: Solution of the complementary equation a(n) = a(n-1) + a(n-3) + a(n-4) + b(n-1), where a(0) = 1, a(1) = 2, a(2) = 3, a(3) = 4, b(0) = 5, b(1) = 6, b(2) = 7, b(3) = 8, and (a(n)) and (b(n)) are increasing complementary sequences.

The programs for A295757, there is no canonical definition to state claims against.
-/

/-! ## A295757.P161355312648308764

`A295756(n)+A004526(A126116(n))`
-/

namespace A295757.P161355312648308764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295756 n + A004526 (A126116 n).toNat

end

end A295757.P161355312648308764

/-! ## A295757.P8521797561265944171

`A295756(n)+A060143(A074677(n))`
-/

namespace A295757.P8521797561265944171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295756 n + A060143 (A074677 n).toNat

end

end A295757.P8521797561265944171

/-! ## A295757.P15207306819929318990

`2*(A295755(n)+A004526(A126116(n)))-A295755(n)`
-/

namespace A295757.P15207306819929318990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A295755 n + A004526 (A126116 n).toNat) - A295755 n

end

end A295757.P15207306819929318990

/-! ## A295757.P7942785551788094408

`2*(A295755(n)+A060143(A074677(n)))-A295755(n)`
-/

namespace A295757.P7942785551788094408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A295755 n + A060143 (A074677 n).toNat) - A295755 n

end

end A295757.P7942785551788094408

/-! ## A295757.P523989968140537468

`A004277(A295756(n))-A295755(n)`
-/

namespace A295757.P523989968140537468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A295756 n).toNat - A295755 n

end

end A295757.P523989968140537468

/-!
# A295758: O.g.f.: Sum_{n>=0} Product_{k=1..n} tan( (2*k-1)*arctan(x) ).

The programs for A295758, there is no canonical definition to state claims against.
-/

/-! ## A295758.P18169812976225351802

`A399677(A243156(n))`
-/

namespace A295758.P18169812976225351802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399677 (A243156 n).toNat

end

end A295758.P18169812976225351802

/-! ## A295758.P16370846741028432103

`A304804(A305207(n))-2`
-/

namespace A295758.P16370846741028432103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304804 (A305207 n).toNat - 2

end

end A295758.P16370846741028432103

/-!
# A295759: O.g.f.: Sum_{n>=0} Product_{k=1..n} tan( (2*k)*arctan(x) ).

The programs for A295759, there is no canonical definition to state claims against.
-/

/-! ## A295759.P1147290775688100713

`A058864(n+1)+A051908(A066195(n))`
-/

namespace A295759.P1147290775688100713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058864 (n + 1) + A051908 (A066195 n).toNat

end

end A295759.P1147290775688100713

/-! ## A295759.P13505750795140522015

`A230121(A000172(n))+A038052(n+1)`
-/

namespace A295759.P13505750795140522015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230121 (A000172 n).toNat + A038052 (n + 1)

end

end A295759.P13505750795140522015

/-!
# A295760: G.f. A(x) satisfies: A(x - A(x^2)) = x + A(x^2).

The programs for A295760, there is no canonical definition to state claims against.
-/

/-! ## A295760.P7319258622474024678

`A007947(A000302(n))*A271844(n+1)`
-/

namespace A295760.P7319258622474024678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A000302 n).toNat * A271844 (n + 1)

end

end A295760.P7319258622474024678

/-! ## A295760.P4667549905071731839

`A020639(A006318(n))*A271844(n+1)`
-/

namespace A295760.P4667549905071731839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A006318 n).toNat * A271844 (n + 1)

end

end A295760.P4667549905071731839

/-! ## A295760.P11200147921834631554

`A034444(A000244(n))*A271844(n+1)`
-/

namespace A295760.P11200147921834631554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034444 (A000244 n).toNat * A271844 (n + 1)

end

end A295760.P11200147921834631554

/-! ## A295760.P5500631008588688823

`A040000(A001353(n))*A271844(n+1)`
-/

namespace A295760.P5500631008588688823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 (A001353 n).toNat * A271844 (n + 1)

end

end A295760.P5500631008588688823

/-! ## A295760.P12634850089508828829

`A020639(A047009(n))*A271844(n+1)`
-/

namespace A295760.P12634850089508828829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A047009 n).toNat * A271844 (n + 1)

end

end A295760.P12634850089508828829

/-!
# A295761: G.f. A(x) satisfies: A(x - A(x^2)) = x + 2*A(x^2).

The programs for A295761, there is no canonical definition to state claims against.
-/

/-! ## A295761.P11275136651643090146

`A088637(A058766(n))`
-/

namespace A295761.P11275136651643090146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088637 (A058766 n).toNat

end

end A295761.P11275136651643090146

/-! ## A295761.P6601026558294614333

`∑[A366028(∑[A006882(n)])]`
-/

namespace A295761.P6601026558294614333
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366028 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295761.P6601026558294614333

/-!
# A295762: G.f. A(x) satisfies: A(x - 2*A(x^2)) = x + A(x^2).

The programs for A295762, there is no canonical definition to state claims against.
-/

/-! ## A295762.P14033678087414053871

`A008612(4^n+7^n+1)`
-/

namespace A295762.P14033678087414053871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008612 (4 ^ n + (7 ^ n + 1))

end

end A295762.P14033678087414053871

/-!
# A295763: G.f. satisfies: A(x) = Sum_{n>=0} binomial(n*(n+1),n)/(n+1) * x^n/A(x)^n.

The programs for A295763, there is no canonical definition to state claims against.
-/

/-! ## A295763.P15041132981803960478

`n!*A048263(n!)`
-/

namespace A295763.P15041132981803960478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A048263 (Nat.factorial n)

end

end A295763.P15041132981803960478

/-!
# A295764: G.f. satisfies: A(x) = Sum_{n>=0} binomial((n+1)^2,n)/(n+1) * x^n/A(x)^n.

The programs for A295764, there is no canonical definition to state claims against.
-/

/-! ## A295764.P17697866492358224245

`A210062(A187647(n))`
-/

namespace A295764.P17697866492358224245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210062 (A187647 n).toNat

end

end A295764.P17697866492358224245

/-!
# A295765: G.f. satisfies: A(x) = Sum_{n>=0} binomial((n+1)^2,n)/(n+1)^2 * x^n/A(x)^n.

The programs for A295765, there is no canonical definition to state claims against.
-/

/-! ## A295765.P13659533964622738630

`or(5, A334928(a(n-1)+1))+2` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A295765.P13659533964622738630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  Int.lor 5 (A334928 (a (n - 1) + 1).toNat) + 2

end

end A295765.P13659533964622738630

/-!
# A295766: G.f. A(x) satisfies: [x^(n-1)] A(x)^(n^2)/n^2 = [x^(n-2)] A(x)^(n^2) for n>=2 with A'(0) = 1.

The programs for A295766, there is no canonical definition to state claims against.
-/

/-! ## A295766.P11669969720467161778

`A060151(A006121(n))-n`
-/

namespace A295766.P11669969720467161778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060151 (A006121 n).toNat - (n : ℤ)

end

end A295766.P11669969720467161778

/-!
# A295767: G.f. A(x) satisfies: A(x + A(x)*A(-x)) = x - A(x)*A(-x).

The programs for A295767, there is no canonical definition to state claims against.
-/

/-! ## A295767.P10617918309943050509

`∑[A193231(A317079(n))]`
-/

namespace A295767.P10617918309943050509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 (A317079 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295767.P10617918309943050509

/-! ## A295767.P1498866648123322204

`round(1/acot(n))*A134478(A162053(n+1))`
-/

namespace A295767.P1498866648123322204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)) * A134478 (A162053 (n + 1)).toNat

end

end A295767.P1498866648123322204

/-!
# A295768: Triangular numbers that can be represented as a sum of two distinct triangular numbers, and as a product of two triangular numbers greater than 1.

The programs for A295768, there is no canonical definition to state claims against.
-/

/-! ## A295768.P2130044879639115518

`filter[A188630(n+1), A288213(#)]`
-/

namespace A295768.P2130044879639115518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A288213 (f1 j).toNat = 1) n)

end

end A295768.P2130044879639115518

/-!
# A295769: Triangular numbers that can be represented as a product of two triangular numbers greater than 1, and as a product of three triangular numbers greater than 1.

The programs for A295769, there is no canonical definition to state claims against.
-/

/-! ## A295769.P8175733710167445128

`∩[A188630(n+1), A225440(n+1)]`
-/

namespace A295769.P8175733710167445128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188630 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225440 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295769.P8175733710167445128

/-! ## A295769.P5536067889232639049

`∩[A225440(n+1), A264961(n+1)]`
-/

namespace A295769.P5536067889232639049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225440 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295769.P5536067889232639049

/-!
# A295771: a(n) is the minimum size of a planar additive basis for the square [0,n]^2.

The programs for A295771, there is no canonical definition to state claims against.
-/

/-! ## A295771.P1738675167992777984

`char[∏{p}[n, 2-#]]+2*n`
-/

namespace A295771.P1738675167992777984
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (2 - (p : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = (n : ℤ) then 1 else 0) + 2 * n

end

end A295771.P1738675167992777984

/-! ## A295771.P14768453542690635487

`or(2*n, char[∏{p}[n, 2-#]])`
-/

namespace A295771.P14768453542690635487
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (2 - (p : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (2 * n) (if ∃ j, f1 j = (n : ℤ) then 1 else 0)

end

end A295771.P14768453542690635487

/-! ## A295771.P7768759425836044365

`n!²%(n+2)+2*n`
-/

namespace A295771.P7768759425836044365
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 2 % (n + 2) + 2 * n

end

end A295771.P7768759425836044365

/-! ## A295771.P12237181917188627566

`round(acot(∑{e}[n+2, #])+2*n)`
-/

namespace A295771.P12237181917188627566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℝ) + (2 * n : ℝ))

end

end A295771.P12237181917188627566

/-! ## A295771.P14772875161157907030

`C(2, ∑{e}[(n+2)², #])+2*n`
-/

namespace A295771.P14772875161157907030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) + 2 * n

end

end A295771.P14772875161157907030

/-!
# A295772: a(n) = Sum_{k=0..n} binomial((n-k)*k, k).

The programs for A295772, the canonical program `A295772.P11564408599115826949` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295772 has offset 0).

The definition of A295772 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C((n-#)*#, #)]` (program `A295772.P11564408599115826949`, by `A295772.P11564408599115826949.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A295772.P11564408599115826949

`∑{#}[n, C((n-#)*#, #)]`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295772

/-- `∑{#}[n, C((n-#)*#, #)]` -/
def P11564408599115826949.Spec : Prop :=
  ∀ n, (P11564408599115826949.a n : ℤ) = A295772 n

theorem P11564408599115826949.correct : P11564408599115826949.Spec := by
  intro n
  simp only [A295772]

end A295772

/-! ## A295772.P15262054381746643475

`floor(root(A202026(n+1), 7))`
-/

namespace A295772.P15262054381746643475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A202026 (n + 1) : ℝ) ^ (1 / (7 : ℝ))⌋

end

end A295772.P15262054381746643475

namespace A295772

/-- `floor(root(A202026(n+1), 7))` -/
def P15262054381746643475.Spec : Prop :=
  ∀ n, P15262054381746643475.a n = A295772 n

end A295772

/-! ## A295772.P858257489981883916

`A024417(A067340(n!))`
-/

namespace A295772.P858257489981883916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A067340 (Nat.factorial n)).toNat

end

end A295772.P858257489981883916

namespace A295772

/-- `A024417(A067340(n!))` -/
def P858257489981883916.Spec : Prop :=
  ∀ n, P858257489981883916.a n = A295772 n

end A295772

/-!
# A295773: a(n) = Sum_{k=0..n} binomial(k^2, k).

The programs for A295773, there is no canonical definition to state claims against.
-/

/-! ## A295773.P15548385866121541060

`∑[C(n², n)]`
-/

namespace A295773.P15548385866121541060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n ^ 2) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295773.P15548385866121541060

/-! ## A295773.P13620886541433019435

`a(n-1)+C(n², n)` with `a(0)=1`
-/

namespace A295773.P13620886541433019435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Nat.choose (n ^ 2) n

end

end A295773.P13620886541433019435

/-! ## A295773.P8298292479810001180

`∑{#}[n, C(C(2, n+2)+#*#, #)]`
-/

namespace A295773.P8298292479810001180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (Nat.choose 2 (n + 2) + k * k) k

end

end A295773.P8298292479810001180

/-! ## A295773.P10197401493735657274

`∑{#}[n, C(#*(#-C(n, 2*n)), #)]`
-/

namespace A295773.P10197401493735657274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((k : ℤ) * ((k : ℤ) - (Nat.choose n (2 * n) : ℤ))).toNat k

end

end A295773.P10197401493735657274

/-! ## A295773.P3972939588564940001

`∑[A014062(n)]`
-/

namespace A295773.P3972939588564940001
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A295773.P3972939588564940001

/-!
# A295775: Number of n X n 0..1 arrays with each 1 adjacent to 0 or 2 king-move neighboring 1's.

The programs for A295775, there is no canonical definition to state claims against.
-/

/-! ## A295775.P4809021513351426241

`A295781(∑[4*n]+1)`
-/

namespace A295775.P4809021513351426241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A295775.P4809021513351426241

/-! ## A295775.P5201190038376733552

`record[A295781(A330613(n+1))]`
-/

namespace A295775.P5201190038376733552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295775.P5201190038376733552

/-! ## A295775.P4991748662784181141

`record[A003982(n)*A295781(n+1)]`
-/

namespace A295775.P4991748662784181141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A295781 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295775.P4991748662784181141

/-! ## A295775.P12939869275702231547

`record[gcd(A049581(n), A295781(n+1))]`
-/

namespace A295775.P12939869275702231547
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049581 n) (A295781 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A295775.P12939869275702231547

/-!
# A295776: Number of n X 3 0..1 arrays with each 1 adjacent to 0 or 2 king-move neighboring 1s.

The programs for A295776, the canonical program `A295776.P1558206976499055395` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295776 has offset 1).

The definition of A295776 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 189 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295776.P1558206976499055395

`ogf((5+9x+3x^2-x^3+2x^4)/(1-2x-3x^2-6x^3+3x^4-2x^5))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A295776

/-- `ogf((5+9x+3x^2-x^3+2x^4)/(1-2x-3x^2-6x^3+3x^4-2x^5))` -/
def P1558206976499055395.Spec : Prop :=
  ∀ n, P1558206976499055395.a n = A295776 (n + 1)

theorem P1558206976499055395.correct : P1558206976499055395.Spec := by
  intro n
  simp only [A295776, Nat.add_sub_cancel]

end A295776

/-! ## A295776.P15103465165516080869

`A295781(∑[n+2]+4)`
-/

namespace A295776.P15103465165516080869
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A295776.P15103465165516080869

namespace A295776

/-- `A295781(∑[n+2]+4)` -/
def P15103465165516080869.Spec : Prop :=
  ∀ n, P15103465165516080869.a n = A295776 (n + 1)

end A295776

/-!
# A295777: Number of nX4 0..1 arrays with each 1 adjacent to 0 or 2 king-move neighboring 1s.

The programs for A295777, there is no canonical definition to state claims against.
-/

/-! ## A295777.P11785800682238506083

`A295781(A374004(n+1))`
-/

namespace A295777.P11785800682238506083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (A374004 (n + 1)).toNat

end

end A295777.P11785800682238506083

/-! ## A295777.P16528951055575695067

`A295781(A141214(n+1))`
-/

namespace A295777.P16528951055575695067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (A141214 (n + 1)).toNat

end

end A295777.P16528951055575695067

/-!
# A295778: Number of nX5 0..1 arrays with each 1 adjacent to 0 or 2 king-move neighboring 1s.

The programs for A295778, there is no canonical definition to state claims against.
-/

/-! ## A295778.P17800483331553523253

`A295781(∑[n+4]+11)`
-/

namespace A295778.P17800483331553523253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A295778.P17800483331553523253

/-!
# A295779: Number of nX6 0..1 arrays with each 1 adjacent to 0 or 2 king-move neighboring 1s.

The programs for A295779, there is no canonical definition to state claims against.
-/

/-! ## A295779.P3626760525268035010

`A295781(A374007(n+1))`
-/

namespace A295779.P3626760525268035010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (A374007 (n + 1)).toNat

end

end A295779.P3626760525268035010

/-!
# A295780: Number of nX7 0..1 arrays with each 1 adjacent to 0 or 2 king-move neighboring 1s.

The programs for A295780, there is no canonical definition to state claims against.
-/

/-! ## A295780.P17919950922314444225

`A295781(A374008(n+1))`
-/

namespace A295780.P17919950922314444225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295781 (A374008 (n + 1)).toNat

end

end A295780.P17919950922314444225

/-!
# A295781: T(n,k)=Number of nXk 0..1 arrays with each 1 adjacent to 0 or 2 king-move neighboring 1s.

The programs for A295781, there is no canonical definition to state claims against.
-/

/-! ## A295781.P11527341840484933338

`or(A295051(n+1), A360113(A005248(n)))`
-/

namespace A295781.P11527341840484933338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A295051 (n + 1)) (A360113 (A005248 n).toNat)

end

end A295781.P11527341840484933338

/-! ## A295781.P16344202827583717864

`or(A295379(n+1), A360113(A005248(n)))`
-/

namespace A295781.P16344202827583717864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A295379 (n + 1)) (A360113 (A005248 n).toNat)

end

end A295781.P16344202827583717864

/-! ## A295781.P8572445761513283002

`A295051(n+1)+A280710(A078224(n+1))`
-/

namespace A295781.P8572445761513283002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295051 (n + 1) + A280710 (A078224 (n + 1)).toNat

end

end A295781.P8572445761513283002

/-! ## A295781.P16510200828046425289

`A295379(n+1)+A280710(A078224(n+1))`
-/

namespace A295781.P16510200828046425289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295379 (n + 1) + A280710 (A078224 (n + 1)).toNat

end

end A295781.P16510200828046425289

/-! ## A295781.P3868036137983445022

`A212213(n+2)+A089867(A295051(n+1))`
-/

namespace A295781.P3868036137983445022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212213 (n + 2) + A089867 (A295051 (n + 1)).toNat

end

end A295781.P3868036137983445022

/-!
# A295782: Square array A(n,k), n >= 1, k >= 1, read by antidiagonals, where A(n,k) is the number of coprime pairs (a,b) with -n <= a <= n, -k <= b <= k.

The programs for A295782, the canonical program `A295782.P9481144207788230309` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A295782 has offset 1).

The definition of A295782 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1275 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A295782.P9481144207788230309

`4*(1+A135646(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A295782

/-- `4*(1+A135646(n+1))` -/
def P9481144207788230309.Spec : Prop :=
  ∀ n, P9481144207788230309.a n = A295782 (n + 1)

theorem P9481144207788230309.correct : P9481144207788230309.Spec := by
  intro n
  simp only [A295782, Nat.add_sub_cancel]

end A295782

/-! ## A295782.P2584964376424008624

`A192544(A135646(1+n))`
-/

namespace A295782.P2584964376424008624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192544 (A135646 (1 + n)).toNat

end

end A295782.P2584964376424008624

namespace A295782

/-- `A192544(A135646(1+n))` -/
def P2584964376424008624.Spec : Prop :=
  ∀ n, P2584964376424008624.a n = A295782 (n + 1)

end A295782

/-! ## A295782.P9998163890698763474

`A008574(A135646(1+n)+1)`
-/

namespace A295782.P9998163890698763474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A135646 (1 + n) + 1).toNat

end

end A295782.P9998163890698763474

namespace A295782

/-- `A008574(A135646(1+n)+1)` -/
def P9998163890698763474.Spec : Prop :=
  ∀ n, P9998163890698763474.a n = A295782 (n + 1)

end A295782

/-! ## A295782.P14241749704626427374

`A008586(A135646(n+1)+1)`
-/

namespace A295782.P14241749704626427374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (A135646 (n + 1) + 1).toNat

end

end A295782.P14241749704626427374

namespace A295782

/-- `A008586(A135646(n+1)+1)` -/
def P14241749704626427374.Spec : Prop :=
  ∀ n, P14241749704626427374.a n = A295782 (n + 1)

end A295782

/-! ## A295782.P7256114073774519872

`A059558(A135646(n+1)+1)`
-/

namespace A295782.P7256114073774519872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059558 (A135646 (n + 1) + 1).toNat

end

end A295782.P7256114073774519872

namespace A295782

/-- `A059558(A135646(n+1)+1)` -/
def P7256114073774519872.Spec : Prop :=
  ∀ n, P7256114073774519872.a n = A295782 (n + 1)

end A295782

/-! ## A295782.P9334282234818767749

`A135646(n+1)+A016777(A135646(n+1)+1)`
-/

namespace A295782.P9334282234818767749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135646 (n + 1) + A016777 (A135646 (n + 1) + 1).toNat

end

end A295782.P9334282234818767749

namespace A295782

/-- `A135646(n+1)+A016777(A135646(n+1)+1)` -/
def P9334282234818767749.Spec : Prop :=
  ∀ n, P9334282234818767749.a n = A295782 (n + 1)

end A295782

/-!
# A295783: First differences of A293160.

The programs for A295783, there is no canonical definition to state claims against.
-/

/-! ## A295783.P14509212439125618391

`Δ[A293160(n)]`
-/

namespace A295783.P14509212439125618391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293160 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295783.P14509212439125618391

/-! ## A295783.P5607870530339485299

`Δ[A293165(n+1)]`
-/

namespace A295783.P5607870530339485299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293165 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A295783.P5607870530339485299

/-! ## A295783.P17928612899669567834

`A293160(1+n)-A293160(n)`
-/

namespace A295783.P17928612899669567834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293160 (1 + n) - A293160 n

end

end A295783.P17928612899669567834

/-! ## A295783.P11028156913869308963

`A293165(n+2)-A293165(n+1)`
-/

namespace A295783.P11028156913869308963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293165 (n + 2) - A293165 (n + 1)

end

end A295783.P11028156913869308963

/-! ## A295783.P1064449152595797958

`A293165(A349294(n+2))%A293165(n+1)`
-/

namespace A295783.P1064449152595797958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A293165 (A349294 (n + 2)).toNat) (A293165 (n + 1))

end

end A295783.P1064449152595797958

/-!
# A295784: Length of the longest arithmetic progression in squares mod n with slope coprime to n.

The programs for A295784, there is no canonical definition to state claims against.
-/

/-! ## A295784.P10428733844801429605

`A297033(A090370(n+4)^3)`
-/

namespace A295784.P10428733844801429605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297033 (A090370 (n + 4) ^ 3).toNat

end

end A295784.P10428733844801429605

/-! ## A295784.P937174146521208479

`A001222((A090370(n+4)-2)*A000043(n+1))`
-/

namespace A295784.P937174146521208479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((A090370 (n + 4) - 2) * A000043 (n + 1)).toNat

end

end A295784.P937174146521208479

/-! ## A295784.P16675895004966981270

`A137734(A245689(n+3)+A072189(n))`
-/

namespace A295784.P16675895004966981270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137734 (A245689 (n + 3) + A072189 n).toNat

end

end A295784.P16675895004966981270

/-! ## A295784.P11310428351335406749

`A102640(A272938(n+1))`
-/

namespace A295784.P11310428351335406749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102640 (A272938 (n + 1)).toNat

end

end A295784.P11310428351335406749

/-! ## A295784.P11687603673621603825

`A225638(A367689(n+3))`
-/

namespace A295784.P11687603673621603825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225638 (A367689 (n + 3)).toNat

end

end A295784.P11687603673621603825

/-!
# A295785: a(n) = A179926(A025487(n)).

The programs for A295785, there is no canonical definition to state claims against.
-/

/-! ## A295785.P11605632663337704843

`A179926(A025487(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A295785.P11605632663337704843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179926 (A025487 (n + 1)).toNat

end

end A295785.P11605632663337704843

/-!
# A295786: a(n) = A173675(A025487(n)).

The programs for A295786, there is no canonical definition to state claims against.
-/

/-! ## A295786.P9752104949035206755

`A173675(A025487(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A295786.P9752104949035206755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173675 (A025487 (n + 1)).toNat

end

end A295786.P9752104949035206755

/-!
# A295787: Positive integers m such that m, m + 1 and m + 2 are a sum of a positive square and a positive cube.

The programs for A295787, there is no canonical definition to state claims against.
-/

/-! ## A295787.P3424995672025167853

`∩[A329808(n+1)-1, A329808(n+1)]`
-/

namespace A295787.P3424995672025167853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329808 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329808 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295787.P3424995672025167853

/-! ## A295787.P5216248697464586681

`∩[A023443(A329808(n+1)), A055394(n+1)]`
-/

namespace A295787.P5216248697464586681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A329808 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055394 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295787.P5216248697464586681

/-! ## A295787.P10825613552103846715

`∩[A055394(n+2), A233583(A329808(n+1))]`
-/

namespace A295787.P10825613552103846715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055394 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A329808 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295787.P10825613552103846715

/-! ## A295787.P9543357818406140576

`∩[A329808(n+1), A233583(A329808(n+3))]`
-/

namespace A295787.P9543357818406140576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329808 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A329808 (n + 3)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A295787.P9543357818406140576

/-!
# A295793: a(n) is the least k such that A295520(k) = n.

The programs for A295793, there is no canonical definition to state claims against.
-/

/-! ## A295793.P13308174411385267639

`fo[A295520(n)]`
-/

namespace A295793.P13308174411385267639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295520 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A295793.P13308174411385267639

/-!
# A295794: Expansion of e.g.f. Product_{k>=1} exp(x^k/(1 + x^k)).

The programs for A295794, there is no canonical definition to state claims against.
-/

/-! ## A295794.P11295376459597224707

`A004277(A356628(n))-A356629(n)`
-/

namespace A295794.P11295376459597224707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A356628 n).toNat - A356629 n

end

end A295794.P11295376459597224707

/-! ## A295794.P10015662140566927710

`A002517(A400527(n))-A367719(n)`
-/

namespace A295794.P10015662140566927710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002517 (A400527 n).toNat - A367719 n

end

end A295794.P10015662140566927710

/-! ## A295794.P7116912849354068394

`A392334(A400527(n)-A367719(n))`
-/

namespace A295794.P7116912849354068394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392334 (A400527 n - A367719 n).toNat

end

end A295794.P7116912849354068394

/-!
# A295797: Numbers that have exactly one representation as a sum of seven positive squares.

The programs for A295797, there is no canonical definition to state claims against.
-/

/-! ## A295797.P4695266198624427180

`eq[1, A025431(n)]`
-/

namespace A295797.P4695266198624427180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025431 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A295797.P4695266198624427180

/-! ## A295797.P10796118852660606750

`lt[0, A178333(A025431(n)²)]`
-/

namespace A295797.P10796118852660606750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178333 (A025431 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A295797.P10796118852660606750

/-! ## A295797.P169734289396073633

`lt[A000032(A025431(n)²), 2]`
-/

namespace A295797.P169734289396073633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (A025431 n ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A295797.P169734289396073633

/-! ## A295797.P17602695385033872334

`lt[A070297(A025431(n)+1), 2]`
-/

namespace A295797.P17602695385033872334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070297 (A025431 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A295797.P17602695385033872334

/-! ## A295797.P15104849618063342516

`lt[A204922(A025431(n)+2), 2]`
-/

namespace A295797.P15104849618063342516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204922 (A025431 n + 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A295797.P15104849618063342516

