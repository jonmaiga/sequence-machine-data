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
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B003.C000
import Seq.B003.C001
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A054600: Sum_{d|n, d odd} d*2^(n/d).

The programs for A054600, the canonical program `A054600.P7094285024060666595` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054600 has offset 0).

The definition of A054600 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054600.P6137560789645751387

`2*A054601(n)`
-/

namespace A054600.P6137560789645751387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054601 n

end

end A054600.P6137560789645751387

namespace A054600

/-- `2*A054601(n)` -/
def P6137560789645751387.Spec : Prop :=
  ∀ n, P6137560789645751387.a n = A054600 n

end A054600

/-! ## A054600.P267314038891670860

`A054601(A005843(n)/2)+A054601(n)`
-/

namespace A054600.P267314038891670860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054601 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A054601 n

end

end A054600.P267314038891670860

namespace A054600

/-- `A054601(A005843(n)/2)+A054601(n)` -/
def P267314038891670860.Spec : Prop :=
  ∀ n, P267314038891670860.a n = A054600 n

end A054600

/-! ## A054600.P7094285024060666595

`A054598(n)-2*A054598(A142150(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054600

/-- `A054598(n)-2*A054598(A142150(n))` -/
def P7094285024060666595.Spec : Prop :=
  ∀ n, P7094285024060666595.a n = A054600 n

theorem P7094285024060666595.correct : P7094285024060666595.Spec := by
  intro n
  simp only [A054600]

end A054600

/-! ## A054600.P15475745462010748652

`A054601(A005843(n)-n)+A054601(n)`
-/

namespace A054600.P15475745462010748652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054601 (A005843 n - (n : ℤ)).toNat + A054601 n

end

end A054600.P15475745462010748652

namespace A054600

/-- `A054601(A005843(n)-n)+A054601(n)` -/
def P15475745462010748652.Spec : Prop :=
  ∀ n, P15475745462010748652.a n = A054600 n

end A054600

/-! ## A054600.P3626144472500072340

`A054601(n)+A054601(n)%A002714(n)`
-/

namespace A054600.P3626144472500072340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054601 n + Int.tmod (A054601 n) (A002714 n)

end

end A054600.P3626144472500072340

namespace A054600

/-- `A054601(n)+A054601(n)%A002714(n)` -/
def P3626144472500072340.Spec : Prop :=
  ∀ n, P3626144472500072340.a n = A054600 n

end A054600

/-! ## A054600.P11334094543803364850

`A054601(n)+record[A054601(A059905(n))]`
-/

namespace A054600.P11334094543803364850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054601 (A059905 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054601 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054600.P11334094543803364850

namespace A054600

/-- `A054601(n)+record[A054601(A059905(n))]` -/
def P11334094543803364850.Spec : Prop :=
  ∀ n, P11334094543803364850.a n = A054600 n

end A054600

/-!
# A054601: a(n) = Sum_{d|n, d odd} d*2^(n/d - 1), a(0)=0.

The programs for A054601, the canonical program `A054601.P14114910227536714151` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054601 has offset 0).

The definition of A054601 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054601.P14114910227536714151

`A054599(n)-A054598(n-gcd(n, ∑[n]))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054601

/-- `A054599(n)-A054598(n-gcd(n, ∑[n]))` -/
def P14114910227536714151.Spec : Prop :=
  ∀ n, P14114910227536714151.a n = A054601 n

theorem P14114910227536714151.correct : P14114910227536714151.Spec := by
  intro n
  simp only [A054601]

end A054601

/-! ## A054601.P17963240704999819944

`A054599(n)-A054598(A142150(n))`
-/

namespace A054601.P17963240704999819944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054599 n - A054598 (A142150 n).toNat

end

end A054601.P17963240704999819944

namespace A054601

/-- `A054599(n)-A054598(A142150(n))` -/
def P17963240704999819944.Spec : Prop :=
  ∀ n, P17963240704999819944.a n = A054601 n

end A054601

/-! ## A054601.P8816623691990965206

`∑{d}[n, #/2*A000031(#)]-A054598(A142150(n))`
-/

namespace A054601.P8816623691990965206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℚ) / 2 * (A000031 d : ℚ) - (A054598 (A142150 n).toNat : ℚ)

end

end A054601.P8816623691990965206

namespace A054601

/-- `∑{d}[n, #/2*A000031(#)]-A054598(A142150(n))` -/
def P8816623691990965206.Spec : Prop :=
  ∀ n, P8816623691990965206.a n = (A054601 n : ℚ)

end A054601

/-! ## A054601.P9291660017486228767

`A054600(n)/2`
-/

namespace A054601.P9291660017486228767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054600 n : ℚ) / 2

end

end A054601.P9291660017486228767

namespace A054601

/-- `A054600(n)/2` -/
def P9291660017486228767.Spec : Prop :=
  ∀ n, P9291660017486228767.a n = (A054601 n : ℚ)

end A054601

/-! ## A054601.P721973347042440000

`A054598(n)/2-A054598(A142150(n))`
-/

namespace A054601.P721973347042440000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054598 n : ℚ) / 2 - (A054598 (A142150 n).toNat : ℚ)

end

end A054601.P721973347042440000

namespace A054601

/-- `A054598(n)/2-A054598(A142150(n))` -/
def P721973347042440000.Spec : Prop :=
  ∀ n, P721973347042440000.a n = (A054601 n : ℚ)

end A054601

/-!
# A054602: a(n) = Sum_{d|3} phi(d)*n^(3/d).

The programs for A054602, the canonical program `A054602.P284734914928046851` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054602 has offset 0).

The definition of A054602 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054602.P284734914928046851

`n^3+2*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054602

/-- `n^3+2*n` -/
def P284734914928046851.Spec : Prop :=
  ∀ n, (P284734914928046851.a n : ℤ) = A054602 n

theorem P284734914928046851.correct : P284734914928046851.Spec := by
  intro n
  simp only [A054602]

end A054602

/-! ## A054602.P17625473281730859860

`ogf((3x+3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A054602.P17625473281730859860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 0, 3] [1, -4, 6, -4, 1] n

end

end A054602.P17625473281730859860

namespace A054602

/-- `ogf((3x+3x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P17625473281730859860.Spec : Prop :=
  ∀ n, P17625473281730859860.a n = A054602 n

/-- Found by the tactic `generating_function`. -/
theorem P17625473281730859860.correct : P17625473281730859860.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054602, Nat.add_sub_cancel, A054602.P17625473281730859860.a, A054602.P284734914928046851.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054602

/-! ## A054602.P9918041610984343015

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=12, a(3)=33`
-/

namespace A054602.P9918041610984343015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 12, 33] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A054602.P9918041610984343015

namespace A054602

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P9918041610984343015.Spec : Prop :=
  ∀ n, P9918041610984343015.a n = A054602 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9918041610984343015.correct : P9918041610984343015.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A054602, Nat.add_sub_cancel, A054602.P9918041610984343015.a, A054602.P284734914928046851.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A054602, Nat.add_sub_cancel, A054602.P9918041610984343015.a, A054602.P284734914928046851.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A054602

/-! ## A054602.P17511868349821503647

`3*A006527(n)`
-/

namespace A054602.P17511868349821503647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A006527 n

end

end A054602.P17511868349821503647

namespace A054602

/-- `3*A006527(n)` -/
def P17511868349821503647.Spec : Prop :=
  ∀ n, P17511868349821503647.a n = A054602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17511868349821503647.correct : P17511868349821503647.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054602] [A054602.P17511868349821503647.a, A054602.P284734914928046851.a] [A006527, A006527.P9716304181650537426.a]

end A054602

/-! ## A054602.P13408802661749972294

`or(2, n²)*n`
-/

namespace A054602.P13408802661749972294
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 2 (n ^ 2) * n

end

end A054602.P13408802661749972294

namespace A054602

/-- `or(2, n²)*n` -/
def P13408802661749972294.Spec : Prop :=
  ∀ n, (P13408802661749972294.a n : ℤ) = A054602 n

end A054602

/-! ## A054602.P13129420637502000356

`xor(2, n²)*n`
-/

namespace A054602.P13129420637502000356
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (n ^ 2) * n

end

end A054602.P13129420637502000356

namespace A054602

/-- `xor(2, n²)*n` -/
def P13129420637502000356.Spec : Prop :=
  ∀ n, (P13129420637502000356.a n : ℤ) = A054602 n

end A054602

/-! ## A054602.P16122231109480195776

`Δ[(1+C(n, 2))²]`
-/

namespace A054602.P16122231109480195776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + Nat.choose n 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A054602.P16122231109480195776

namespace A054602

/-- `Δ[(1+C(n, 2))²]` -/
def P16122231109480195776.Spec : Prop :=
  ∀ n, P16122231109480195776.a n = A054602 n

/-- Found by the tactic `unfold_references`. -/
theorem P16122231109480195776.correct : P16122231109480195776.Spec := by
  intro n
  simp only [A054602, Nat.add_sub_cancel, A054602.P16122231109480195776.f1, A054602.P16122231109480195776.a, A054602.P284734914928046851.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054602

/-! ## A054602.P15939313120075531666

`lcm(3, n*(n²+2))`
-/

namespace A054602.P15939313120075531666
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (n * (n ^ 2 + 2))

end

end A054602.P15939313120075531666

namespace A054602

/-- `lcm(3, n*(n²+2))` -/
def P15939313120075531666.Spec : Prop :=
  ∀ n, (P15939313120075531666.a n : ℤ) = A054602 n

end A054602

/-! ## A054602.P4603954798891861593

`floor(n/acot(n²+2))`
-/

namespace A054602.P4603954798891861593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / SequenceMachineLib.acot (n ^ 2 + 2 : ℝ)⌋

end

end A054602.P4603954798891861593

namespace A054602

/-- `floor(n/acot(n²+2))` -/
def P4603954798891861593.Spec : Prop :=
  ∀ n, P4603954798891861593.a n = A054602 n

end A054602

/-! ## A054602.P12017316847823325032

`round(n/acot(n²+2))`
-/

namespace A054602.P12017316847823325032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) / SequenceMachineLib.acot (n ^ 2 + 2 : ℝ))

end

end A054602.P12017316847823325032

namespace A054602

/-- `round(n/acot(n²+2))` -/
def P12017316847823325032.Spec : Prop :=
  ∀ n, P12017316847823325032.a n = A054602 n

end A054602

/-! ## A054602.P5420461512642875579

`n/tan(acot(n²+2))`
-/

namespace A054602.P5420461512642875579
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / Real.tan (SequenceMachineLib.acot (n ^ 2 + 2 : ℝ))

end

end A054602.P5420461512642875579

namespace A054602

/-- `n/tan(acot(n²+2))` -/
def P5420461512642875579.Spec : Prop :=
  ∀ n, P5420461512642875579.a n = (A054602 n : ℝ)

end A054602

/-! ## A054602.P37691219453656391

`∑[∑[a(n-1)+6]]` with `a(0)=0, a(1)=3, a(2)=6`
-/

namespace A054602.P37691219453656391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 3, 6] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054602.P37691219453656391

namespace A054602

/-- `∑[∑[a(n-1)+6]]` -/
def P37691219453656391.Spec : Prop :=
  ∀ n, (P37691219453656391.a n : ℤ) = A054602 n

/-- Found by the tactic `keepers_merged`. -/
theorem P37691219453656391.correct : P37691219453656391.Spec := by
  sequence_tactic Tactics.keepers_merged [A054602] [A054602.P37691219453656391.f2, A054602.P37691219453656391.f1, A054602.P37691219453656391.a, A054602.P284734914928046851.a] []

end A054602

/-! ## A054602.P612057275387419674

`Δ[∑[gcd(n-1, n²-1)]²]`
-/

namespace A054602.P612057275387419674
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) - 1) ((n ^ 2 : ℤ) - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A054602.P612057275387419674

namespace A054602

/-- `Δ[∑[gcd(n-1, n²-1)]²]` -/
def P612057275387419674.Spec : Prop :=
  ∀ n, P612057275387419674.a n = A054602 n

end A054602

/-! ## A054602.P2045277907026226517

`Δ[∑[lcm(n-1, ϕ²-ϕ)]²]`
-/

namespace A054602.P2045277907026226517
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1) (SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 - Real.goldenRatio))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A054602.P2045277907026226517

namespace A054602

/-- `Δ[∑[lcm(n-1, ϕ²-ϕ)]²]` -/
def P2045277907026226517.Spec : Prop :=
  ∀ n, P2045277907026226517.a n = A054602 n

end A054602

/-! ## A054602.P7887422767020953323

`n*(3-∑[a(n-1)-2])` with `a(0)=1`
-/

namespace A054602.P7887422767020953323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (3 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054602.P7887422767020953323

namespace A054602

/-- `n*(3-∑[a(n-1)-2])` -/
def P7887422767020953323.Spec : Prop :=
  ∀ n, P7887422767020953323.a n = A054602 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7887422767020953323.correct : P7887422767020953323.Spec := by
  sequence_tactic Tactics.keepers_merged [A054602] [A054602.P7887422767020953323.f1, A054602.P7887422767020953323.a, A054602.P284734914928046851.a] []

end A054602

/-! ## A054602.P4118388468308464401

`Δ[(∑[a(n-1)-1]-2)²]` with `a(0)=1`
-/

namespace A054602.P4118388468308464401
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j - 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054602.P4118388468308464401

namespace A054602

/-- `Δ[(∑[a(n-1)-1]-2)²]` -/
def P4118388468308464401.Spec : Prop :=
  ∀ n, P4118388468308464401.a n = A054602 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4118388468308464401.correct : P4118388468308464401.Spec := by
  sequence_tactic Tactics.keepers_merged [A054602] [A054602.P4118388468308464401.f2, A054602.P4118388468308464401.f1, A054602.P4118388468308464401.a, A054602.P284734914928046851.a] []

end A054602

/-! ## A054602.P11466396390158409814

`n*(2%a(n-1)+n²)` with `a(0)=0, a(1)=3`
-/

namespace A054602.P11466396390158409814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n a =>
  n * (2 % a (n - 1) + n ^ 2)

end

end A054602.P11466396390158409814

namespace A054602

/-- `n*(2%a(n-1)+n²)` -/
def P11466396390158409814.Spec : Prop :=
  ∀ n, (P11466396390158409814.a n : ℤ) = A054602 n

end A054602

/-! ## A054602.P4273028068863323168

`n*(gcd(2, 2*a(n-1))+n²)` with `a(0)=0`
-/

namespace A054602.P4273028068863323168
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  n * (Nat.gcd 2 (2 * a (n - 1)) + n ^ 2)

end

end A054602.P4273028068863323168

namespace A054602

/-- `n*(gcd(2, 2*a(n-1))+n²)` -/
def P4273028068863323168.Spec : Prop :=
  ∀ n, (P4273028068863323168.a n : ℤ) = A054602 n

end A054602

/-! ## A054602.P6858680359039221456

`n*A010000(n)`
-/

namespace A054602.P6858680359039221456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A010000 n

end

end A054602.P6858680359039221456

namespace A054602

/-- `n*A010000(n)` -/
def P6858680359039221456.Spec : Prop :=
  ∀ n, P6858680359039221456.a n = A054602 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6858680359039221456.correct : P6858680359039221456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054602] [A054602.P6858680359039221456.a, A054602.P284734914928046851.a] [A010000, A010000.P1819067532629414312.a]

end A054602

/-! ## A054602.P10728241673675790516

`n*A059100(n)`
-/

namespace A054602.P10728241673675790516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A059100 n

end

end A054602.P10728241673675790516

namespace A054602

/-- `n*A059100(n)` -/
def P10728241673675790516.Spec : Prop :=
  ∀ n, P10728241673675790516.a n = A054602 n

/-- Found by the tactic `unfold_references`. -/
theorem P10728241673675790516.correct : P10728241673675790516.Spec := by
  intro n
  simp only [A054602, Nat.add_sub_cancel, A054602.P10728241673675790516.a, A054602.P284734914928046851.a, A059100, A059100.P4969484960020007252.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054602

/-!
# A054603: a(n) = Sum_{d|4} phi(d)*n^(4/d).

The programs for A054603, the canonical program `A054603.P10637400569586555311` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054603 has offset 0).

The definition of A054603 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054603.P10637400569586555311

`n^4+n²+2*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054603

/-- `n^4+n²+2*n` -/
def P10637400569586555311.Spec : Prop :=
  ∀ n, (P10637400569586555311.a n : ℤ) = A054603 n

theorem P10637400569586555311.correct : P10637400569586555311.Spec := by
  intro n
  simp only [A054603]

end A054603

/-! ## A054603.P16719840820831755749

`ogf((4x+4x^2+16x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A054603.P16719840820831755749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 4, 16] [1, -5, 10, -10, 5, -1] n

end

end A054603.P16719840820831755749

namespace A054603

/-- `ogf((4x+4x^2+16x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P16719840820831755749.Spec : Prop :=
  ∀ n, P16719840820831755749.a n = A054603 n

/-- Found by the tactic `generating_function`. -/
theorem P16719840820831755749.correct : P16719840820831755749.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054603, Nat.add_sub_cancel, A054603.P16719840820831755749.a, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054603

/-! ## A054603.P14376640736870720530

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=0, a(1)=4, a(2)=24, a(3)=96, a(4)=280`
-/

namespace A054603.P14376640736870720530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 24, 96, 280] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A054603.P14376640736870720530

namespace A054603

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P14376640736870720530.Spec : Prop :=
  ∀ n, P14376640736870720530.a n = A054603 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14376640736870720530.correct : P14376640736870720530.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A054603, Nat.add_sub_cancel, A054603.P14376640736870720530.a, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A054603, Nat.add_sub_cancel, A054603.P14376640736870720530.a, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A054603

/-! ## A054603.P10853341827711593973

`4*A006528(n)`
-/

namespace A054603.P10853341827711593973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A006528 n

end

end A054603.P10853341827711593973

namespace A054603

/-- `4*A006528(n)` -/
def P10853341827711593973.Spec : Prop :=
  ∀ n, P10853341827711593973.a n = A054603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10853341827711593973.correct : P10853341827711593973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054603] [A054603.P10853341827711593973.a, A054603.P10637400569586555311.a] [A006528, A006528.P15588600356386765546.a]

end A054603

/-! ## A054603.P8535517485061664191

`2*(C(1+n², 2)+n)`
-/

namespace A054603.P8535517485061664191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.choose (1 + n ^ 2) 2 + n)

end

end A054603.P8535517485061664191

namespace A054603

/-- `2*(C(1+n², 2)+n)` -/
def P8535517485061664191.Spec : Prop :=
  ∀ n, (P8535517485061664191.a n : ℤ) = A054603 n

/-- Found by the tactic `unfold_references`. -/
theorem P8535517485061664191.correct : P8535517485061664191.Spec := by
  intro n
  simp only [A054603, Nat.add_sub_cancel, A054603.P8535517485061664191.a, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054603

/-! ## A054603.P4154582693961752228

`xor(1, n^4+(n+1)²)`
-/

namespace A054603.P4154582693961752228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n ^ 4 + (n + 1) ^ 2)

end

end A054603.P4154582693961752228

namespace A054603

/-- `xor(1, n^4+(n+1)²)` -/
def P4154582693961752228.Spec : Prop :=
  ∀ n, (P4154582693961752228.a n : ℤ) = A054603 n

end A054603

/-! ## A054603.P14670651956266551556

`(C(n, 2)+1)*∑[4*n]`
-/

namespace A054603.P14670651956266551556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054603.P14670651956266551556

namespace A054603

/-- `(C(n, 2)+1)*∑[4*n]` -/
def P14670651956266551556.Spec : Prop :=
  ∀ n, (P14670651956266551556.a n : ℤ) = A054603 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14670651956266551556.correct : P14670651956266551556.Spec := by
  sequence_tactic Tactics.keepers_merged [A054603] [A054603.P14670651956266551556.f1, A054603.P14670651956266551556.a, A054603.P10637400569586555311.a] []

end A054603

/-! ## A054603.P12404730347548227706

`n*∑[∑[a(n-1)+6]]` with `a(0)=2, a(1)=0`
-/

namespace A054603.P12404730347548227706
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 0] fun n f2 =>
  f2 (n - 1) + 6

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054603.P12404730347548227706

namespace A054603

/-- `n*∑[∑[a(n-1)+6]]` -/
def P12404730347548227706.Spec : Prop :=
  ∀ n, (P12404730347548227706.a n : ℤ) = A054603 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12404730347548227706.correct : P12404730347548227706.Spec := by
  sequence_tactic Tactics.offset_window_closers [A054603] [A054603.P12404730347548227706.f2, A054603.P12404730347548227706.f1, A054603.P12404730347548227706.a, A054603.P10637400569586555311.a] []

end A054603

/-! ## A054603.P7876336688242364269

`∑[a(n-1)+2]+n^4` with `a(0)=0, a(1)=3`
-/

namespace A054603.P7876336688242364269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 4

end

end A054603.P7876336688242364269

namespace A054603

/-- `∑[a(n-1)+2]+n^4` -/
def P7876336688242364269.Spec : Prop :=
  ∀ n, (P7876336688242364269.a n : ℤ) = A054603 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7876336688242364269.correct : P7876336688242364269.Spec := by
  sequence_tactic Tactics.keepers_merged [A054603] [A054603.P7876336688242364269.f1, A054603.P7876336688242364269.a, A054603.P10637400569586555311.a] []

end A054603

/-! ## A054603.P2449144854167386764

`Δ[(n-1)²²]+a(n-1)+2*n+1` with `a(0)=0`
-/

namespace A054603.P2449144854167386764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1) ^ 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  f1 (n + 1) - f1 n + a (n - 1) + (2 * n + 1 : ℤ)

end

end A054603.P2449144854167386764

namespace A054603

/-- `Δ[(n-1)²²]+a(n-1)+2*n+1` -/
def P2449144854167386764.Spec : Prop :=
  ∀ n, P2449144854167386764.a n = A054603 n

/-- Found by the tactic `induction_first_order`. -/
theorem P2449144854167386764.correct : P2449144854167386764.Spec := by
  intro n
  induction n with
  | zero => simp [A054603, A054603.P2449144854167386764.f1, A054603.P2449144854167386764.a, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A054603, Nat.add_sub_cancel, A054603.P2449144854167386764.f1, A054603.P2449144854167386764.a, A054603.P10637400569586555311.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A054603

/-! ## A054603.P2303061655538570085

`n*∑[A242658(n)]`
-/

namespace A054603.P2303061655538570085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242658 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054603.P2303061655538570085

namespace A054603

/-- `n*∑[A242658(n)]` -/
def P2303061655538570085.Spec : Prop :=
  ∀ n, P2303061655538570085.a n = A054603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2303061655538570085.correct : P2303061655538570085.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054603] [A054603.P2303061655538570085.f1, A054603.P2303061655538570085.a, A054603.P10637400569586555311.a] [A242658, A242658.P4259220868081591915.a]

end A054603

/-! ## A054603.P5261561008275548269

`n*(A071568(n)+1)`
-/

namespace A054603.P5261561008275548269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A071568 n + 1)

end

end A054603.P5261561008275548269

namespace A054603

/-- `n*(A071568(n)+1)` -/
def P5261561008275548269.Spec : Prop :=
  ∀ n, P5261561008275548269.a n = A054603 n

/-- Found by the tactic `unfold_references`. -/
theorem P5261561008275548269.correct : P5261561008275548269.Spec := by
  intro n
  simp only [A054603, Nat.add_sub_cancel, A054603.P5261561008275548269.a, A054603.P10637400569586555311.a, A071568, A071568.P7566850844924228464.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054603

/-! ## A054603.P11512771516974382297

`n*(A034262(n)+2)`
-/

namespace A054603.P11512771516974382297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A034262 n + 2)

end

end A054603.P11512771516974382297

namespace A054603

/-- `n*(A034262(n)+2)` -/
def P11512771516974382297.Spec : Prop :=
  ∀ n, P11512771516974382297.a n = A054603 n

/-- Found by the tactic `unfold_references`. -/
theorem P11512771516974382297.correct : P11512771516974382297.Spec := by
  intro n
  simp only [A054603, Nat.add_sub_cancel, A054603.P11512771516974382297.a, A054603.P10637400569586555311.a, A034262, A034262.P1986901683698587680.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054603

/-! ## A054603.P10108757600166655050

`2*(A037270(n)+n)`
-/

namespace A054603.P10108757600166655050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A037270 n + (n : ℤ))

end

end A054603.P10108757600166655050

namespace A054603

/-- `2*(A037270(n)+n)` -/
def P10108757600166655050.Spec : Prop :=
  ∀ n, P10108757600166655050.a n = A054603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10108757600166655050.correct : P10108757600166655050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054603] [A054603.P10108757600166655050.a, A054603.P10637400569586555311.a] [A037270, A037270.P2151832567254615611.a]

end A054603

/-! ## A054603.P11614001196723725501

`n*(A084380(n)+n)`
-/

namespace A054603.P11614001196723725501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A084380 n + (n : ℤ))

end

end A054603.P11614001196723725501

namespace A054603

/-- `n*(A084380(n)+n)` -/
def P11614001196723725501.Spec : Prop :=
  ∀ n, P11614001196723725501.a n = A054603 n

/-- Found by the tactic `unfold_references`. -/
theorem P11614001196723725501.correct : P11614001196723725501.Spec := by
  intro n
  simp only [A054603, Nat.add_sub_cancel, A054603.P11614001196723725501.a, A054603.P10637400569586555311.a, A084380, A084380.P6829574100812521440.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054603

/-! ## A054603.P12774063590225614518

`∑[2*(A212133(n)+n)]`
-/

namespace A054603.P12774063590225614518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A212133 n + (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054603.P12774063590225614518

namespace A054603

/-- `∑[2*(A212133(n)+n)]` -/
def P12774063590225614518.Spec : Prop :=
  ∀ n, P12774063590225614518.a n = A054603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12774063590225614518.correct : P12774063590225614518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054603] [A054603.P12774063590225614518.f1, A054603.P12774063590225614518.a, A054603.P10637400569586555311.a] [A212133, A212133.P14369258408973180320.a]

end A054603

/-! ## A054603.P7250960643198393980

`(n+1)*n*A386480(n)`
-/

namespace A054603.P7250960643198393980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n : ℤ) * A386480 n)

end

end A054603.P7250960643198393980

namespace A054603

/-- `(n+1)*n*A386480(n)` -/
def P7250960643198393980.Spec : Prop :=
  ∀ n, P7250960643198393980.a n = A054603 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7250960643198393980.correct : P7250960643198393980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054603] [A054603.P7250960643198393980.a, A054603.P10637400569586555311.a] [A386480, A386480.P13010790246014667856.a]

end A054603

/-! ## A054603.P15922881399530619064

`(n+1)*(A062158(n)+n+1)`
-/

namespace A054603.P15922881399530619064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A062158 n + (n + 1 : ℤ))

end

end A054603.P15922881399530619064

namespace A054603

/-- `(n+1)*(A062158(n)+n+1)` -/
def P15922881399530619064.Spec : Prop :=
  ∀ n, P15922881399530619064.a n = A054603 n

/-- Found by the tactic `unfold_references`. -/
theorem P15922881399530619064.correct : P15922881399530619064.Spec := by
  intro n
  simp only [A054603, Nat.add_sub_cancel, A054603.P15922881399530619064.a, A054603.P10637400569586555311.a, A062158, A062158.P5395940326210202878.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054603

/-! ## A054603.P3300754008645242430

`(A239229(n)+A002378(n))*A002378(n)`
-/

namespace A054603.P3300754008645242430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A239229 n + A002378 n) * A002378 n

end

end A054603.P3300754008645242430

namespace A054603

/-- `(A239229(n)+A002378(n))*A002378(n)` -/
def P3300754008645242430.Spec : Prop :=
  ∀ n, P3300754008645242430.a n = A054603 n

/-- Found by the tactic `unfold_references`. -/
theorem P3300754008645242430.correct : P3300754008645242430.Spec := by
  intro n
  simp only [A054603, Nat.add_sub_cancel, A054603.P3300754008645242430.a, A054603.P10637400569586555311.a, A002378, A002378.P6342434596694243671.a, A239229, A239229.P5034501012662024907.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054603

/-!
# A054604: a(n) = Sum_{d|5} phi(d)*n^(5/d).

The programs for A054604, the canonical program `A054604.P9632643687677748139` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054604 has offset 0).

The definition of A054604 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054604.P9632643687677748139

`n^5+4*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054604

/-- `n^5+4*n` -/
def P9632643687677748139.Spec : Prop :=
  ∀ n, (P9632643687677748139.a n : ℤ) = A054604 n

theorem P9632643687677748139.correct : P9632643687677748139.Spec := by
  intro n
  simp only [A054604]

end A054604

/-! ## A054604.P11992684070010994097

`ogf((5x+10x^2+90x^3+10x^4+5x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A054604.P11992684070010994097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 10, 90, 10, 5] [1, -6, 15, -20, 15, -6, 1] n

end

end A054604.P11992684070010994097

namespace A054604

/-- `ogf((5x+10x^2+90x^3+10x^4+5x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P11992684070010994097.Spec : Prop :=
  ∀ n, P11992684070010994097.a n = A054604 n

/-- Found by the tactic `generating_function`. -/
theorem P11992684070010994097.correct : P11992684070010994097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054604, Nat.add_sub_cancel, A054604.P11992684070010994097.a, A054604.P9632643687677748139.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054604

/-! ## A054604.P16826790759891068727

`or(4, n^4)*n`
-/

namespace A054604.P16826790759891068727
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 4 (n ^ 4) * n

end

end A054604.P16826790759891068727

namespace A054604

/-- `or(4, n^4)*n` -/
def P16826790759891068727.Spec : Prop :=
  ∀ n, (P16826790759891068727.a n : ℤ) = A054604 n

end A054604

/-! ## A054604.P14530840436741644554

`xor(4, n^4)*n`
-/

namespace A054604.P14530840436741644554
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (n ^ 4) * n

end

end A054604.P14530840436741644554

namespace A054604

/-- `xor(4, n^4)*n` -/
def P14530840436741644554.Spec : Prop :=
  ∀ n, (P14530840436741644554.a n : ℤ) = A054604 n

end A054604

/-! ## A054604.P5826107507928550522

`n*or(4, n²²)`
-/

namespace A054604.P5826107507928550522
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.lor 4 ((n ^ 2) ^ 2)

end

end A054604.P5826107507928550522

namespace A054604

/-- `n*or(4, n²²)` -/
def P5826107507928550522.Spec : Prop :=
  ∀ n, (P5826107507928550522.a n : ℤ) = A054604 n

end A054604

/-! ## A054604.P4942189785294768119

`n*xor(4, n²²)`
-/

namespace A054604.P4942189785294768119
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.xor 4 ((n ^ 2) ^ 2)

end

end A054604.P4942189785294768119

namespace A054604

/-- `n*xor(4, n²²)` -/
def P4942189785294768119.Spec : Prop :=
  ∀ n, (P4942189785294768119.a n : ℤ) = A054604 n

end A054604

/-! ## A054604.P9407628939577160811

`5*A054620(n)`
-/

namespace A054604.P9407628939577160811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A054620 n

end

end A054604.P9407628939577160811

namespace A054604

/-- `5*A054620(n)` -/
def P9407628939577160811.Spec : Prop :=
  ∀ n, P9407628939577160811.a n = A054604 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9407628939577160811.correct : P9407628939577160811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054604] [A054604.P9407628939577160811.a, A054604.P9632643687677748139.a] [A054620, A054620.P7685522058325875740.a]

end A054604

/-! ## A054604.P6239721731201185069

`n*A057781(n)`
-/

namespace A054604.P6239721731201185069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A057781 n

end

end A054604.P6239721731201185069

namespace A054604

/-- `n*A057781(n)` -/
def P6239721731201185069.Spec : Prop :=
  ∀ n, P6239721731201185069.a n = A054604 n

/-- Found by the tactic `unfold_references`. -/
theorem P6239721731201185069.correct : P6239721731201185069.Spec := by
  intro n
  simp only [A054604, Nat.add_sub_cancel, A054604.P6239721731201185069.a, A054604.P9632643687677748139.a, A057781, A057781.P5803759320674587886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054604

/-! ## A054604.P1188745721029200220

`n*(A002523(n)+3)`
-/

namespace A054604.P1188745721029200220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A002523 n + 3)

end

end A054604.P1188745721029200220

namespace A054604

/-- `n*(A002523(n)+3)` -/
def P1188745721029200220.Spec : Prop :=
  ∀ n, P1188745721029200220.a n = A054604 n

/-- Found by the tactic `unfold_references`. -/
theorem P1188745721029200220.correct : P1188745721029200220.Spec := by
  intro n
  simp only [A054604, Nat.add_sub_cancel, A054604.P1188745721029200220.a, A054604.P9632643687677748139.a, A002523, A002523.P178649398705969946.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054604

/-! ## A054604.P16402069793830141374

`n*(A000583(n)+4)`
-/

namespace A054604.P16402069793830141374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A000583 n + 4)

end

end A054604.P16402069793830141374

namespace A054604

/-- `n*(A000583(n)+4)` -/
def P16402069793830141374.Spec : Prop :=
  ∀ n, P16402069793830141374.a n = A054604 n

/-- Found by the tactic `unfold_references`. -/
theorem P16402069793830141374.correct : P16402069793830141374.Spec := by
  intro n
  simp only [A054604, Nat.add_sub_cancel, A054604.P16402069793830141374.a, A054604.P9632643687677748139.a, A000583, A000583.P14547500281748394449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054604

/-! ## A054604.P18275771153856870509

`n*(5-A024002(n))`
-/

namespace A054604.P18275771153856870509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (5 - A024002 n)

end

end A054604.P18275771153856870509

namespace A054604

/-- `n*(5-A024002(n))` -/
def P18275771153856870509.Spec : Prop :=
  ∀ n, P18275771153856870509.a n = A054604 n

/-- Found by the tactic `unfold_references`. -/
theorem P18275771153856870509.correct : P18275771153856870509.Spec := by
  intro n
  simp only [A054604, Nat.add_sub_cancel, A054604.P18275771153856870509.a, A054604.P9632643687677748139.a, A024002, A024002.P17733923598411083701.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054604

/-! ## A054604.P2062174578111570287

`5*(A208536(n+1)+n)`
-/

namespace A054604.P2062174578111570287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (A208536 (n + 1) + (n : ℤ))

end

end A054604.P2062174578111570287

namespace A054604

/-- `5*(A208536(n+1)+n)` -/
def P2062174578111570287.Spec : Prop :=
  ∀ n, P2062174578111570287.a n = A054604 n

end A054604

/-! ## A054604.P2734706535126946990

`lcm(A057781(n), A195161(n))`
-/

namespace A054604.P2734706535126946990
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A057781 n) (A195161 n)

end

end A054604.P2734706535126946990

namespace A054604

/-- `lcm(A057781(n), A195161(n))` -/
def P2734706535126946990.Spec : Prop :=
  ∀ n, (P2734706535126946990.a n : ℤ) = A054604 n

end A054604

/-! ## A054604.P14000809677976169332

`(A027444(n)+A002378(n))*A160457(n)`
-/

namespace A054604.P14000809677976169332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A027444 n + A002378 n) * A160457 n

end

end A054604.P14000809677976169332

namespace A054604

/-- `(A027444(n)+A002378(n))*A160457(n)` -/
def P14000809677976169332.Spec : Prop :=
  ∀ n, P14000809677976169332.a n = A054604 n

/-- Found by the tactic `unfold_references`. -/
theorem P14000809677976169332.correct : P14000809677976169332.Spec := by
  intro n
  simp only [A054604, Nat.add_sub_cancel, A054604.P14000809677976169332.a, A054604.P9632643687677748139.a, A002378, A002378.P6342434596694243671.a, A027444, A027444.P13486811862535796769.a, A160457, A160457.P13231799295759563819.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054604

/-! ## A054604.P8227610879674827229

`n*(fp[sqrt(n+1)]²+4)`
-/

namespace A054604.P8227610879674827229
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 ^ 2 + 4)

end

end A054604.P8227610879674827229

namespace A054604

/-- `n*(fp[sqrt(n+1)]²+4)` -/
def P8227610879674827229.Spec : Prop :=
  ∀ n, (P8227610879674827229.a n : ℤ) = A054604 n

end A054604

/-! ## A054604.P17901246098443110807

`n*A087475(n²)`
-/

namespace A054604.P17901246098443110807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A087475 (n ^ 2)

end

end A054604.P17901246098443110807

namespace A054604

/-- `n*A087475(n²)` -/
def P17901246098443110807.Spec : Prop :=
  ∀ n, P17901246098443110807.a n = A054604 n

/-- Found by the tactic `unfold_references`. -/
theorem P17901246098443110807.correct : P17901246098443110807.Spec := by
  intro n
  simp only [A054604, Nat.add_sub_cancel, A054604.P17901246098443110807.a, A054604.P9632643687677748139.a, A087475, A087475.P4372105407425732933.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054604

/-! ## A054604.P13923962633973853671

`A195161(n)*A261327(n²)`
-/

namespace A054604.P13923962633973853671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195161 n * A261327 (n ^ 2)

end

end A054604.P13923962633973853671

namespace A054604

/-- `A195161(n)*A261327(n²)` -/
def P13923962633973853671.Spec : Prop :=
  ∀ n, P13923962633973853671.a n = A054604 n

end A054604

/-!
# A054605: a(n) = Sum_{d|6} phi(d)*n^(6/d).

The programs for A054605, the canonical program `A054605.P3836599418846571096` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054605 has offset 0).

The definition of A054605 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054605.P3836599418846571096

`n^6+n^3+2*n²+2*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054605

/-- `n^6+n^3+2*n²+2*n` -/
def P3836599418846571096.Spec : Prop :=
  ∀ n, (P3836599418846571096.a n : ℤ) = A054605 n

theorem P3836599418846571096.correct : P3836599418846571096.Spec := by
  intro n
  simp only [A054605]

end A054605

/-! ## A054605.P14992740418834942324

`ogf((6x+42x^2+318x^3+294x^4+60x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A054605.P14992740418834942324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 42, 318, 294, 60] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A054605.P14992740418834942324

namespace A054605

/-- `ogf((6x+42x^2+318x^3+294x^4+60x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14992740418834942324.Spec : Prop :=
  ∀ n, P14992740418834942324.a n = A054605 n

/-- Found by the tactic `generating_function`. -/
theorem P14992740418834942324.correct : P14992740418834942324.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054605, Nat.add_sub_cancel, A054605.P14992740418834942324.a, A054605.P3836599418846571096.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054605

/-! ## A054605.P3462740591932211876

`6*A006565(n)`
-/

namespace A054605.P3462740591932211876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A006565 n

end

end A054605.P3462740591932211876

namespace A054605

/-- `6*A006565(n)` -/
def P3462740591932211876.Spec : Prop :=
  ∀ n, P3462740591932211876.a n = A054605 n

/-- Found by the tactic `unfold_references`. -/
theorem P3462740591932211876.correct : P3462740591932211876.Spec := by
  intro n
  simp only [A054605, Nat.add_sub_cancel, A054605.P3462740591932211876.a, A054605.P3836599418846571096.a, A006565, A006565.P11183135571327563868.a, A000125, A000125.P10762125132202112265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054605

/-! ## A054605.P3938831384145368641

`((n+1)²+A000584(n)+1)*n`
-/

namespace A054605.P3938831384145368641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) + A000584 n + 1) * (n : ℤ)

end

end A054605.P3938831384145368641

namespace A054605

/-- `((n+1)²+A000584(n)+1)*n` -/
def P3938831384145368641.Spec : Prop :=
  ∀ n, P3938831384145368641.a n = A054605 n

/-- Found by the tactic `unfold_references`. -/
theorem P3938831384145368641.correct : P3938831384145368641.Spec := by
  intro n
  simp only [A054605, Nat.add_sub_cancel, A054605.P3938831384145368641.a, A054605.P3836599418846571096.a, A000584, A000584.P5477385692209315495.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054605

/-! ## A054605.P10865355428919298653

`((n+1)²+n*A000583(n)+1)*n`
-/

namespace A054605.P10865355428919298653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 : ℤ) + ((n : ℤ) * A000583 n + 1)) * (n : ℤ)

end

end A054605.P10865355428919298653

namespace A054605

/-- `((n+1)²+n*A000583(n)+1)*n` -/
def P10865355428919298653.Spec : Prop :=
  ∀ n, P10865355428919298653.a n = A054605 n

/-- Found by the tactic `unfold_references`. -/
theorem P10865355428919298653.correct : P10865355428919298653.Spec := by
  intro n
  simp only [A054605, Nat.add_sub_cancel, A054605.P10865355428919298653.a, A054605.P3836599418846571096.a, A000583, A000583.P14547500281748394449.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054605

/-! ## A054605.P9353277977754839178

`(A010000(n+1)-1+n^5)*n`
-/

namespace A054605.P9353277977754839178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010000 (n + 1) - 1 + (n ^ 5 : ℤ)) * (n : ℤ)

end

end A054605.P9353277977754839178

namespace A054605

/-- `(A010000(n+1)-1+n^5)*n` -/
def P9353277977754839178.Spec : Prop :=
  ∀ n, P9353277977754839178.a n = A054605 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9353277977754839178.correct : P9353277977754839178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054605] [A054605.P9353277977754839178.a, A054605.P3836599418846571096.a] [A010000, A010000.P1819067532629414312.a]

end A054605

/-! ## A054605.P4210657749241813013

`6*(A000125(n²)+C(n, 3)-1)`
-/

namespace A054605.P4210657749241813013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A000125 (n ^ 2) + ((Nat.choose n 3 : ℤ) - 1))

end

end A054605.P4210657749241813013

namespace A054605

/-- `6*(A000125(n²)+C(n, 3)-1)` -/
def P4210657749241813013.Spec : Prop :=
  ∀ n, P4210657749241813013.a n = A054605 n

/-- Found by the tactic `unfold_references`. -/
theorem P4210657749241813013.correct : P4210657749241813013.Spec := by
  intro n
  simp only [A054605, Nat.add_sub_cancel, A054605.P4210657749241813013.a, A054605.P3836599418846571096.a, A000125, A000125.P10762125132202112265.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054605

/-! ## A054605.P2269495790245123993

`A002378(A002378(n))*A160457(n)`
-/

namespace A054605.P2269495790245123993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 (A002378 n).toNat * A160457 n

end

end A054605.P2269495790245123993

namespace A054605

/-- `A002378(A002378(n))*A160457(n)` -/
def P2269495790245123993.Spec : Prop :=
  ∀ n, P2269495790245123993.a n = A054605 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2269495790245123993.correct : P2269495790245123993.Spec := by
  sequence_tactic Tactics.window7_closers_references [A054605] [A054605.P2269495790245123993.a, A054605.P3836599418846571096.a] [A002378, A002378.P6342434596694243671.a, A160457, A160457.P13231799295759563819.a]

end A054605

/-! ## A054605.P14879536562892168966

`6*(A004006(n²)+A004006(n)-A000217(n))`
-/

namespace A054605.P14879536562892168966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (A004006 (n ^ 2) + (A004006 n - A000217 n))

end

end A054605.P14879536562892168966

namespace A054605

/-- `6*(A004006(n²)+A004006(n)-A000217(n))` -/
def P14879536562892168966.Spec : Prop :=
  ∀ n, P14879536562892168966.a n = A054605 n

/-- Found by the tactic `unfold_references`. -/
theorem P14879536562892168966.correct : P14879536562892168966.Spec := by
  intro n
  simp only [A054605, Nat.add_sub_cancel, A054605.P14879536562892168966.a, A054605.P3836599418846571096.a, A000217, A000217.P10269402890581615239.a, A004006, A004006.P3732720668660365450.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054605

/-! ## A054605.P1241404042937800081

`A185651(eq[6, A144328(n+1)])`
-/

namespace A054605.P1241404042937800081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A054605.P1241404042937800081

namespace A054605

/-- `A185651(eq[6, A144328(n+1)])` -/
def P1241404042937800081.Spec : Prop :=
  ∀ n, P1241404042937800081.a n = A054605 n

end A054605

/-!
# A054606: a(n) = Sum_{d|7} phi(d)*n^(7/d).

The programs for A054606, the canonical program `A054606.P1326187533532965026` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054606 has offset 0).

The definition of A054606 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054606.P1326187533532965026

`n*(n^6+6)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054606

/-- `n*(n^6+6)` -/
def P1326187533532965026.Spec : Prop :=
  ∀ n, (P1326187533532965026.a n : ℤ) = A054606 n

theorem P1326187533532965026.correct : P1326187533532965026.Spec := by
  intro n
  simp only [A054606]

end A054606

/-! ## A054606.P2618450185678602195

`A180357(n)-n`
-/

namespace A054606.P2618450185678602195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180357 n - (n : ℤ)

end

end A054606.P2618450185678602195

namespace A054606

/-- `A180357(n)-n` -/
def P2618450185678602195.Spec : Prop :=
  ∀ n, P2618450185678602195.a n = A054606 n

/-- Found by the tactic `unfold_references`. -/
theorem P2618450185678602195.correct : P2618450185678602195.Spec := by
  intro n
  simp only [A054606, Nat.add_sub_cancel, A054606.P2618450185678602195.a, A054606.P1326187533532965026.a, A180357, A180357.P1929126124502109508.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054606

/-! ## A054606.P12170898009809412350

`A190578(n)+5*n`
-/

namespace A054606.P12170898009809412350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190578 n + (5 * n : ℤ)

end

end A054606.P12170898009809412350

namespace A054606

/-- `A190578(n)+5*n` -/
def P12170898009809412350.Spec : Prop :=
  ∀ n, P12170898009809412350.a n = A054606 n

/-- Found by the tactic `unfold_references`. -/
theorem P12170898009809412350.correct : P12170898009809412350.Spec := by
  intro n
  simp only [A054606, Nat.add_sub_cancel, A054606.P12170898009809412350.a, A054606.P1326187533532965026.a, A190578, A190578.P12146952088927153810.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054606

/-! ## A054606.P13759436912702574449

`A001015(n)+6*n`
-/

namespace A054606.P13759436912702574449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001015 n + (6 * n : ℤ)

end

end A054606.P13759436912702574449

namespace A054606

/-- `A001015(n)+6*n` -/
def P13759436912702574449.Spec : Prop :=
  ∀ n, P13759436912702574449.a n = A054606 n

/-- Found by the tactic `unfold_references`. -/
theorem P13759436912702574449.correct : P13759436912702574449.Spec := by
  intro n
  simp only [A054606, Nat.add_sub_cancel, A054606.P13759436912702574449.a, A054606.P1326187533532965026.a, A001015, A001015.P16876498052081657174.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054606

/-! ## A054606.P9396682608455633064

`A133499(n)+7*n`
-/

namespace A054606.P9396682608455633064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133499 n + (7 * n : ℤ)

end

end A054606.P9396682608455633064

namespace A054606

/-- `A133499(n)+7*n` -/
def P9396682608455633064.Spec : Prop :=
  ∀ n, P9396682608455633064.a n = A054606 n

/-- Found by the tactic `unfold_references`. -/
theorem P9396682608455633064.correct : P9396682608455633064.Spec := by
  intro n
  simp only [A054606, Nat.add_sub_cancel, A054606.P9396682608455633064.a, A054606.P1326187533532965026.a, A133499, A133499.P2764592321123628394.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054606

/-! ## A054606.P10716467037028403835

`A008588(n)+A001015(n)`
-/

namespace A054606.P10716467037028403835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008588 n + A001015 n

end

end A054606.P10716467037028403835

namespace A054606

/-- `A008588(n)+A001015(n)` -/
def P10716467037028403835.Spec : Prop :=
  ∀ n, P10716467037028403835.a n = A054606 n

/-- Found by the tactic `unfold_references`. -/
theorem P10716467037028403835.correct : P10716467037028403835.Spec := by
  intro n
  simp only [A054606, Nat.add_sub_cancel, A054606.P10716467037028403835.a, A054606.P1326187533532965026.a, A001015, A001015.P16876498052081657174.a, A008588, A008588.P12386450284809463491.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054606

/-! ## A054606.P12914819394237129219

`A240930(n)+A180356(n)`
-/

namespace A054606.P12914819394237129219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240930 n + A180356 n

end

end A054606.P12914819394237129219

namespace A054606

/-- `A240930(n)+A180356(n)` -/
def P12914819394237129219.Spec : Prop :=
  ∀ n, P12914819394237129219.a n = A054606 n

/-- Found by the tactic `unfold_references`. -/
theorem P12914819394237129219.correct : P12914819394237129219.Spec := by
  intro n
  simp only [A054606, Nat.add_sub_cancel, A054606.P12914819394237129219.a, A054606.P1326187533532965026.a, A180356, A180356.P12617326361927608292.a, A240930, A240930.P4459008851257504207.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054606

/-! ## A054606.P5323766545511960387

`A016921(n)-A024005(n)`
-/

namespace A054606.P5323766545511960387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 n - A024005 n

end

end A054606.P5323766545511960387

namespace A054606

/-- `A016921(n)-A024005(n)` -/
def P5323766545511960387.Spec : Prop :=
  ∀ n, P5323766545511960387.a n = A054606 n

/-- Found by the tactic `unfold_references`. -/
theorem P5323766545511960387.correct : P5323766545511960387.Spec := by
  intro n
  simp only [A054606, Nat.add_sub_cancel, A054606.P5323766545511960387.a, A054606.P1326187533532965026.a, A016921, A016921.P18318603358862595186.a, A024005, A024005.P8923362675459539356.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054606

/-!
# A054607: a(n) = Sum_{d|8} phi(d)*n^(8/d).

The programs for A054607, the canonical program `A054607.P2335421051674643389` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054607 has offset 0).

The definition of A054607 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054607.P2335421051674643389

`n^8+n^4+2*n²+4*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054607

/-- `n^8+n^4+2*n²+4*n` -/
def P2335421051674643389.Spec : Prop :=
  ∀ n, (P2335421051674643389.a n : ℤ) = A054607 n

theorem P2335421051674643389.correct : P2335421051674643389.Spec := by
  intro n
  simp only [A054607]

end A054607

/-! ## A054607.P11571432606871929646

`8*A054622(n)`
-/

namespace A054607.P11571432606871929646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A054622 n

end

end A054607.P11571432606871929646

namespace A054607

/-- `8*A054622(n)` -/
def P11571432606871929646.Spec : Prop :=
  ∀ n, P11571432606871929646.a n = A054607 n

end A054607

/-! ## A054607.P7245823289083427972

`2*(A168179(n)+2+n)*n`
-/

namespace A054607.P7245823289083427972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((A168179 n + 2 + (n : ℤ)) * (n : ℤ))

end

end A054607.P7245823289083427972

namespace A054607

/-- `2*(A168179(n)+2+n)*n` -/
def P7245823289083427972.Spec : Prop :=
  ∀ n, P7245823289083427972.a n = A054607 n

/-- Found by the tactic `unfold_references`. -/
theorem P7245823289083427972.correct : P7245823289083427972.Spec := by
  intro n
  simp only [A054607, Nat.add_sub_cancel, A054607.P7245823289083427972.a, A054607.P2335421051674643389.a, A168179, A168179.P8566416021942520231.a, A021003, A021003.P1631402243745340027.a, A071252, A071252.P13937739183146272210.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A054607

/-! ## A054607.P14070502604114595079

`8*(A060560(n)+A060560(n)-A019583(n+1))`
-/

namespace A054607.P14070502604114595079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (A060560 n + (A060560 n - A019583 (n + 1)))

end

end A054607.P14070502604114595079

namespace A054607

/-- `8*(A060560(n)+A060560(n)-A019583(n+1))` -/
def P14070502604114595079.Spec : Prop :=
  ∀ n, P14070502604114595079.a n = A054607 n

end A054607

/-! ## A054607.P13977139369569863006

`4*(A006528(n²)+n)`
-/

namespace A054607.P13977139369569863006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A006528 (n ^ 2) + (n : ℤ))

end

end A054607.P13977139369569863006

namespace A054607

/-- `4*(A006528(n²)+n)` -/
def P13977139369569863006.Spec : Prop :=
  ∀ n, P13977139369569863006.a n = A054607 n

end A054607

/-! ## A054607.P1492052475517500867

`A185651(A000217(n+8)+8)`
-/

namespace A054607.P1492052475517500867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A000217 (n + 8) + 8).toNat

end

end A054607.P1492052475517500867

namespace A054607

/-- `A185651(A000217(n+8)+8)` -/
def P1492052475517500867.Spec : Prop :=
  ∀ n, P1492052475517500867.a n = A054607 n

end A054607

/-!
# A054608: a(n) = Sum_{d|9} phi(d)*n^(9/d).

The programs for A054608, the canonical program `A054608.P9996785926528127259` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054608 has offset 0).

The definition of A054608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054608.P9996785926528127259

`n^9+2*n^3+6*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054608

/-- `n^9+2*n^3+6*n` -/
def P9996785926528127259.Spec : Prop :=
  ∀ n, (P9996785926528127259.a n : ℤ) = A054608 n

theorem P9996785926528127259.correct : P9996785926528127259.Spec := by
  intro n
  simp only [A054608]

end A054608

/-! ## A054608.P5811502228949620989

`9*A054623(n)`
-/

namespace A054608.P5811502228949620989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 * A054623 n

end

end A054608.P5811502228949620989

namespace A054608

/-- `9*A054623(n)` -/
def P5811502228949620989.Spec : Prop :=
  ∀ n, P5811502228949620989.a n = A054608 n

end A054608

/-! ## A054608.P4894355575075807042

`A185651(A000124(n+10)-(n+2))`
-/

namespace A054608.P4894355575075807042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A000124 (n + 10) - (n + 2 : ℤ)).toNat

end

end A054608.P4894355575075807042

namespace A054608

/-- `A185651(A000124(n+10)-(n+2))` -/
def P4894355575075807042.Spec : Prop :=
  ∀ n, P4894355575075807042.a n = A054608 n

end A054608

/-!
# A054609: a(n) = Sum_{d|10} phi(d)*n^(10/d).

The programs for A054609, the canonical program `A054609.P573320127687223490` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054609 has offset 0).

The definition of A054609 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054609.P573320127687223490

`n*(n+1)*((n-1)*n^7+n^6-n^5+n^4+4)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054609

/-- `n*(n+1)*((n-1)*n^7+n^6-n^5+n^4+4)` -/
def P573320127687223490.Spec : Prop :=
  ∀ n, P573320127687223490.a n = A054609 n

theorem P573320127687223490.correct : P573320127687223490.Spec := by
  intro n
  simp only [A054609]

end A054609

/-! ## A054609.P4804684072689776092

`A000584(n)+A033996(n)+A000584(n)²`
-/

namespace A054609.P4804684072689776092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n + (A033996 n + A000584 n ^ 2)

end

end A054609.P4804684072689776092

namespace A054609

/-- `A000584(n)+A033996(n)+A000584(n)²` -/
def P4804684072689776092.Spec : Prop :=
  ∀ n, P4804684072689776092.a n = A054609 n

/-- Found by the tactic `unfold_references`. -/
theorem P4804684072689776092.correct : P4804684072689776092.Spec := by
  intro n
  simp only [A054609, Nat.add_sub_cancel, A054609.P4804684072689776092.a, A054609.P573320127687223490.a, A000584, A000584.P5477385692209315495.a, A033996, A033996.P3972738276246908348.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054609

/-! ## A054609.P6246841645070870301

`A054604(n²)+A054604(n)`
-/

namespace A054609.P6246841645070870301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054604 (n ^ 2) + A054604 n

end

end A054609.P6246841645070870301

namespace A054609

/-- `A054604(n²)+A054604(n)` -/
def P6246841645070870301.Spec : Prop :=
  ∀ n, P6246841645070870301.a n = A054609 n

/-- Found by the tactic `unfold_references`. -/
theorem P6246841645070870301.correct : P6246841645070870301.Spec := by
  intro n
  simp only [A054609, Nat.add_sub_cancel, A054609.P6246841645070870301.a, A054609.P573320127687223490.a, A054604, A054604.P9632643687677748139.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054609

/-! ## A054609.P1786007519941726735

`A000584(n)+A033996(n)+A000584(n²)`
-/

namespace A054609.P1786007519941726735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000584 n + (A033996 n + A000584 (n ^ 2))

end

end A054609.P1786007519941726735

namespace A054609

/-- `A000584(n)+A033996(n)+A000584(n²)` -/
def P1786007519941726735.Spec : Prop :=
  ∀ n, P1786007519941726735.a n = A054609 n

/-- Found by the tactic `unfold_references`. -/
theorem P1786007519941726735.correct : P1786007519941726735.Spec := by
  intro n
  simp only [A054609, Nat.add_sub_cancel, A054609.P1786007519941726735.a, A054609.P573320127687223490.a, A000584, A000584.P5477385692209315495.a, A033996, A033996.P3972738276246908348.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054609

/-! ## A054609.P6039493333005722498

`A185651(A046691(n+8)+14)`
-/

namespace A054609.P6039493333005722498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A046691 (n + 8) + 14).toNat

end

end A054609.P6039493333005722498

namespace A054609

/-- `A185651(A046691(n+8)+14)` -/
def P6039493333005722498.Spec : Prop :=
  ∀ n, P6039493333005722498.a n = A054609 n

end A054609

/-!
# A054610: a(n) = Sum_{d|n} phi(d)*3^(n/d).

The programs for A054610, the canonical program `A054610.P16803001812894648101` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054610 has offset 0).

The definition of A054610 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054610.P16803001812894648101

`∑{#}[n-1, 3^gcd(n, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054610

/-- `∑{#}[n-1, 3^gcd(n, #)]` -/
def P16803001812894648101.Spec : Prop :=
  ∀ n, (P16803001812894648101.a n : ℤ) = A054610 n

theorem P16803001812894648101.correct : P16803001812894648101.Spec := by
  intro n
  simp only [A054610]

end A054610

/-! ## A054610.P1890785819909110431

`n*A001867(n)`
-/

namespace A054610.P1890785819909110431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001867 n

end

end A054610.P1890785819909110431

namespace A054610

/-- `n*A001867(n)` -/
def P1890785819909110431.Spec : Prop :=
  ∀ n, P1890785819909110431.a n = A054610 n

end A054610

/-! ## A054610.P13763326780114971711

`∑{d}[n, A000010(#)*3^(n/#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054610.P13763326780114971711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) * (3 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ)

end

end A054610.P13763326780114971711

namespace A054610

/-- `∑{d}[n, A000010(#)*3^(n/#)]` -/
def P13763326780114971711.Spec : Prop :=
  ∀ n, P13763326780114971711.a n = (A054610 n : ℝ)

end A054610

/-! ## A054610.P4840531228756358227

`∑{d}[n, n*A027376(#)]`
-/

namespace A054610.P4840531228756358227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n : ℤ) * A027376 d

end

end A054610.P4840531228756358227

namespace A054610

/-- `∑{d}[n, n*A027376(#)]` -/
def P4840531228756358227.Spec : Prop :=
  ∀ n, P4840531228756358227.a n = A054610 n

end A054610

/-! ## A054610.P15875004185397464295

`n*(A278663(n)+A027376(n))`
-/

namespace A054610.P15875004185397464295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A278663 n + A027376 n)

end

end A054610.P15875004185397464295

namespace A054610

/-- `n*(A278663(n)+A027376(n))` -/
def P15875004185397464295.Spec : Prop :=
  ∀ n, P15875004185397464295.a n = A054610 n

end A054610

/-! ## A054610.P18446498560768143461

`n*(A278639(n)+A027671(n))`
-/

namespace A054610.P18446498560768143461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A278639 n + A027671 n)

end

end A054610.P18446498560768143461

namespace A054610

/-- `n*(A278639(n)+A027671(n))` -/
def P18446498560768143461.Spec : Prop :=
  ∀ n, P18446498560768143461.a n = A054610 n

end A054610

/-! ## A054610.P16885090630097914827

`n*(A051137(A000217(n+2)+2)+A027671(n)-A182751(n+1))`
-/

namespace A054610.P16885090630097914827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A051137 (A000217 (n + 2) + 2).toNat + (A027671 n - A182751 (n + 1)))

end

end A054610.P16885090630097914827

namespace A054610

/-- `n*(A051137(A000217(n+2)+2)+A027671(n)-A182751(n+1))` -/
def P16885090630097914827.Spec : Prop :=
  ∀ n, P16885090630097914827.a n = A054610 n

end A054610

/-! ## A054610.P10241509731856550805

`n*(A278663(n)+A074650(A034856(n+1)))`
-/

namespace A054610.P10241509731856550805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A278663 n + A074650 (A034856 (n + 1)).toNat)

end

end A054610.P10241509731856550805

namespace A054610

/-- `n*(A278663(n)+A074650(A034856(n+1)))` -/
def P10241509731856550805.Spec : Prop :=
  ∀ n, P10241509731856550805.a n = A054610 n

end A054610

/-! ## A054610.P8956047731448503524

`A185651(∑[n+3]+n+3)`
-/

namespace A054610.P8956047731448503524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A054610.P8956047731448503524

namespace A054610

/-- `A185651(∑[n+3]+n+3)` -/
def P8956047731448503524.Spec : Prop :=
  ∀ n, P8956047731448503524.a n = A054610 n

end A054610

/-! ## A054610.P3167811873640377060

`record[A185651(A046691(A133310(n)))]`
-/

namespace A054610.P3167811873640377060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A046691 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054610.P3167811873640377060

namespace A054610

/-- `record[A185651(A046691(A133310(n)))]` -/
def P3167811873640377060.Spec : Prop :=
  ∀ n, P3167811873640377060.a n = A054610 n

end A054610

/-!
# A054611: a(n) = Sum_{d|n} phi(d)*4^(n/d).

The programs for A054611, the canonical program `A054611.P8729778112367523733` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054611 has offset 0).

The definition of A054611 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054611.P8167525497691665460

`∑{#}[n-1, 4^gcd(n, #)]`
-/

namespace A054611.P8167525497691665460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 4 ^ Nat.gcd n k

end

end A054611.P8167525497691665460

namespace A054611

/-- `∑{#}[n-1, 4^gcd(n, #)]` -/
def P8167525497691665460.Spec : Prop :=
  ∀ n, (P8167525497691665460.a n : ℤ) = A054611 n

end A054611

/-! ## A054611.P7803675878190989433

`n*A001868(n)`
-/

namespace A054611.P7803675878190989433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001868 n

end

end A054611.P7803675878190989433

namespace A054611

/-- `n*A001868(n)` -/
def P7803675878190989433.Spec : Prop :=
  ∀ n, P7803675878190989433.a n = A054611 n

end A054611

/-! ## A054611.P8729778112367523733

`∑{d}[n, A000010(#)*4^(n/#)]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A054611

/-- `∑{d}[n, A000010(#)*4^(n/#)]` -/
def P8729778112367523733.Spec : Prop :=
  ∀ n, P8729778112367523733.a n = (A054611 n : ℝ)

end A054611

/-! ## A054611.P9191779917088660317

`∑{d}[n, n*A027377(#)]`
-/

namespace A054611.P9191779917088660317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n : ℤ) * A027377 d

end

end A054611.P9191779917088660317

namespace A054611

/-- `∑{d}[n, n*A027377(#)]` -/
def P9191779917088660317.Spec : Prop :=
  ∀ n, P9191779917088660317.a n = A054611 n

end A054611

/-! ## A054611.P10871426172242011577

`∑{d}[n, n/#*A054719(#)]`
-/

namespace A054611.P10871426172242011577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (n : ℚ) / (d : ℚ) * (A054719 d : ℚ)

end

end A054611.P10871426172242011577

namespace A054611

/-- `∑{d}[n, n/#*A054719(#)]` -/
def P10871426172242011577.Spec : Prop :=
  ∀ n, P10871426172242011577.a n = (A054611 n : ℚ)

end A054611

/-! ## A054611.P6014989335463352612

`A185651(A052905(n+2))`
-/

namespace A054611.P6014989335463352612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A052905 (n + 2)).toNat

end

end A054611.P6014989335463352612

namespace A054611

/-- `A185651(A052905(n+2))` -/
def P6014989335463352612.Spec : Prop :=
  ∀ n, P6014989335463352612.a n = A054611 n

end A054611

/-!
# A054612: a(n) = Sum_{d|n} phi(d)*5^(n/d).

The programs for A054612, the canonical program `A054612.P10930703136900829833` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054612 has offset 0).

The definition of A054612 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054612.P10930703136900829833

`∑{#}[n-1, 5^gcd(n, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054612

/-- `∑{#}[n-1, 5^gcd(n, #)]` -/
def P10930703136900829833.Spec : Prop :=
  ∀ n, (P10930703136900829833.a n : ℤ) = A054612 n

theorem P10930703136900829833.correct : P10930703136900829833.Spec := by
  intro n
  simp only [A054612]

end A054612

/-! ## A054612.P15163803312242540494

`∑{d}[n, A000010(#)*5^(n/#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054612.P15163803312242540494
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) * (5 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ)

end

end A054612.P15163803312242540494

namespace A054612

/-- `∑{d}[n, A000010(#)*5^(n/#)]` -/
def P15163803312242540494.Spec : Prop :=
  ∀ n, P15163803312242540494.a n = (A054612 n : ℝ)

end A054612

/-! ## A054612.P4320254190560026673

`n*A001869(n)`
-/

namespace A054612.P4320254190560026673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001869 n

end

end A054612.P4320254190560026673

namespace A054612

/-- `n*A001869(n)` -/
def P4320254190560026673.Spec : Prop :=
  ∀ n, P4320254190560026673.a n = A054612 n

end A054612

/-! ## A054612.P17040189280116658556

`n*A075195(∑[n+4]+2)`
-/

namespace A054612.P17040189280116658556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A075195 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A054612.P17040189280116658556

namespace A054612

/-- `n*A075195(∑[n+4]+2)` -/
def P17040189280116658556.Spec : Prop :=
  ∀ n, P17040189280116658556.a n = A054612 n

end A054612

/-! ## A054612.P6083804676836820716

`A185651(n+10+∑[n+5])`
-/

namespace A054612.P6083804676836820716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (n + 10 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054612.P6083804676836820716

namespace A054612

/-- `A185651(n+10+∑[n+5])` -/
def P6083804676836820716.Spec : Prop :=
  ∀ n, P6083804676836820716.a n = A054612 n

end A054612

/-! ## A054612.P2044550047679997457

`A185651(eq[5, A129713(n)])%A025977(n)`
-/

namespace A054612.P2044550047679997457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129713 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185651 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A025977 n)

end

end A054612.P2044550047679997457

namespace A054612

/-- `A185651(eq[5, A129713(n)])%A025977(n)` -/
def P2044550047679997457.Spec : Prop :=
  ∀ n, P2044550047679997457.a n = A054612 n

end A054612

/-! ## A054612.P5226884902741268755

`A019426(2*n)*A185651(eq[5, A129713(n)])`
-/

namespace A054612.P5226884902741268755
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129713 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 (2 * n) * A185651 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A054612.P5226884902741268755

namespace A054612

/-- `A019426(2*n)*A185651(eq[5, A129713(n)])` -/
def P5226884902741268755.Spec : Prop :=
  ∀ n, P5226884902741268755.a n = A054612 n

end A054612

/-!
# A054613: a(n) = Sum_{d|n} phi(d)*6^(n/d).

The programs for A054613, the canonical program `A054613.P195531679476304738` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054613 has offset 0).

The definition of A054613 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054613.P195531679476304738

`∑{#}[n-1, 6^gcd(n, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054613

/-- `∑{#}[n-1, 6^gcd(n, #)]` -/
def P195531679476304738.Spec : Prop :=
  ∀ n, (P195531679476304738.a n : ℤ) = A054613 n

theorem P195531679476304738.correct : P195531679476304738.Spec := by
  intro n
  simp only [A054613]

end A054613

/-! ## A054613.P11411121198662471523

`n*A054625(n)`
-/

namespace A054613.P11411121198662471523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A054625 n

end

end A054613.P11411121198662471523

namespace A054613

/-- `n*A054625(n)` -/
def P11411121198662471523.Spec : Prop :=
  ∀ n, P11411121198662471523.a n = A054613 n

end A054613

/-! ## A054613.P4827855853809213154

`∑{d}[n, A000010(#)*6^(n/#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054613.P4827855853809213154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) * (6 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ)

end

end A054613.P4827855853809213154

namespace A054613

/-- `∑{d}[n, A000010(#)*6^(n/#)]` -/
def P4827855853809213154.Spec : Prop :=
  ∀ n, P4827855853809213154.a n = (A054613 n : ℝ)

end A054613

/-! ## A054613.P8610858733913353941

`A185651(eq[6, A025581(n)])`
-/

namespace A054613.P8610858733913353941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A054613.P8610858733913353941

namespace A054613

/-- `A185651(eq[6, A025581(n)])` -/
def P8610858733913353941.Spec : Prop :=
  ∀ n, P8610858733913353941.a n = A054613 n

end A054613

/-!
# A054614: a(n) = Sum_{d|n} phi(d)*7^(n/d).

The programs for A054614, the canonical program `A054614.P12435713144432469999` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054614 has offset 0).

The definition of A054614 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054614.P12435713144432469999

`∑{#}[n-1, 7^gcd(n, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054614

/-- `∑{#}[n-1, 7^gcd(n, #)]` -/
def P12435713144432469999.Spec : Prop :=
  ∀ n, (P12435713144432469999.a n : ℤ) = A054614 n

theorem P12435713144432469999.correct : P12435713144432469999.Spec := by
  intro n
  simp only [A054614]

end A054614

/-! ## A054614.P3356402115689952925

`∑{d}[n, A000010(#)*7^(n/#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054614.P3356402115689952925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) * (7 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ)

end

end A054614.P3356402115689952925

namespace A054614

/-- `∑{d}[n, A000010(#)*7^(n/#)]` -/
def P3356402115689952925.Spec : Prop :=
  ∀ n, P3356402115689952925.a n = (A054614 n : ℝ)

end A054614

/-! ## A054614.P15918786087436520638

`n*A054626(n)`
-/

namespace A054614.P15918786087436520638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A054626 n

end

end A054614.P15918786087436520638

namespace A054614

/-- `n*A054626(n)` -/
def P15918786087436520638.Spec : Prop :=
  ∀ n, P15918786087436520638.a n = A054614 n

end A054614

/-! ## A054614.P5448107305891342804

`n*A075195(Δ[A023551(n+1)])`
-/

namespace A054614.P5448107305891342804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023551 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A075195 (f1 (n + 1) - f1 n).toNat

end

end A054614.P5448107305891342804

namespace A054614

/-- `n*A075195(Δ[A023551(n+1)])` -/
def P5448107305891342804.Spec : Prop :=
  ∀ n, P5448107305891342804.a n = A054614 n

end A054614

/-! ## A054614.P3508621127090082620

`A185651(A046691(n+6)-4)`
-/

namespace A054614.P3508621127090082620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A046691 (n + 6) - 4).toNat

end

end A054614.P3508621127090082620

namespace A054614

/-- `A185651(A046691(n+6)-4)` -/
def P3508621127090082620.Spec : Prop :=
  ∀ n, P3508621127090082620.a n = A054614 n

end A054614

/-!
# A054615: a(n) = Sum_{d|n} phi(d)*8^(n/d).

The programs for A054615, the canonical program `A054615.P9818743615839349419` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054615 has offset 0).

The definition of A054615 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054615.P9818743615839349419

`∑{#}[n-1, 8^gcd(n, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054615

/-- `∑{#}[n-1, 8^gcd(n, #)]` -/
def P9818743615839349419.Spec : Prop :=
  ∀ n, (P9818743615839349419.a n : ℤ) = A054615 n

theorem P9818743615839349419.correct : P9818743615839349419.Spec := by
  intro n
  simp only [A054615]

end A054615

/-! ## A054615.P10640093843904341803

`∑{d}[n, A000010(#)*8^(n/#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054615.P10640093843904341803
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) * (8 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ)

end

end A054615.P10640093843904341803

namespace A054615

/-- `∑{d}[n, A000010(#)*8^(n/#)]` -/
def P10640093843904341803.Spec : Prop :=
  ∀ n, P10640093843904341803.a n = (A054615 n : ℝ)

end A054615

/-! ## A054615.P17745281280138222203

`n*A054627(n)`
-/

namespace A054615.P17745281280138222203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A054627 n

end

end A054615.P17745281280138222203

namespace A054615

/-- `n*A054627(n)` -/
def P17745281280138222203.Spec : Prop :=
  ∀ n, P17745281280138222203.a n = A054615 n

end A054615

/-! ## A054615.P3776122685544429874

`A185651(A155212(n+5)-1)`
-/

namespace A054615.P3776122685544429874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A155212 (n + 5) - 1).toNat

end

end A054615.P3776122685544429874

namespace A054615

/-- `A185651(A155212(n+5)-1)` -/
def P3776122685544429874.Spec : Prop :=
  ∀ n, P3776122685544429874.a n = A054615 n

end A054615

/-!
# A054616: a(n) = Sum_{d|n} phi(d)*9^(n/d).

The programs for A054616, the canonical program `A054616.P4333203759357430352` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054616 has offset 0).

The definition of A054616 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054616.P4333203759357430352

`∑{#}[n-1, 9^gcd(n, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054616

/-- `∑{#}[n-1, 9^gcd(n, #)]` -/
def P4333203759357430352.Spec : Prop :=
  ∀ n, (P4333203759357430352.a n : ℤ) = A054616 n

theorem P4333203759357430352.correct : P4333203759357430352.Spec := by
  intro n
  simp only [A054616]

end A054616

/-! ## A054616.P6885404987101378724

`∑{d}[n, A000010(#)*9^(n/#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054616.P6885404987101378724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) * (9 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ)

end

end A054616.P6885404987101378724

namespace A054616

/-- `∑{d}[n, A000010(#)*9^(n/#)]` -/
def P6885404987101378724.Spec : Prop :=
  ∀ n, P6885404987101378724.a n = (A054616 n : ℝ)

end A054616

/-! ## A054616.P10806062825811351144

`n*A054628(n)`
-/

namespace A054616.P10806062825811351144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A054628 n

end

end A054616.P10806062825811351144

namespace A054616

/-- `n*A054628(n)` -/
def P10806062825811351144.Spec : Prop :=
  ∀ n, P10806062825811351144.a n = A054616 n

end A054616

/-! ## A054616.P15174938244460343568

`n*A075195(C(n+8, 2)+n)`
-/

namespace A054616.P15174938244460343568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A075195 (Nat.choose (n + 8) 2 + n)

end

end A054616.P15174938244460343568

namespace A054616

/-- `n*A075195(C(n+8, 2)+n)` -/
def P15174938244460343568.Spec : Prop :=
  ∀ n, P15174938244460343568.a n = A054616 n

end A054616

/-! ## A054616.P3333609662364099395

`A185651(A052905(n+7)-5)`
-/

namespace A054616.P3333609662364099395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A052905 (n + 7) - 5).toNat

end

end A054616.P3333609662364099395

namespace A054616

/-- `A185651(A052905(n+7)-5)` -/
def P3333609662364099395.Spec : Prop :=
  ∀ n, P3333609662364099395.a n = A054616 n

end A054616

/-!
# A054617: a(n) = Sum_{d|n} phi(d)*10^(n/d).

The programs for A054617, the canonical program `A054617.P13366521450547617572` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054617 has offset 0).

The definition of A054617 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054617.P13366521450547617572

`∑{#}[n-1, 10^gcd(n, #)]`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054617

/-- `∑{#}[n-1, 10^gcd(n, #)]` -/
def P13366521450547617572.Spec : Prop :=
  ∀ n, (P13366521450547617572.a n : ℤ) = A054617 n

theorem P13366521450547617572.correct : P13366521450547617572.Spec := by
  intro n
  simp only [A054617]

end A054617

/-! ## A054617.P11625102593584214526

`∑{d}[n, A000010(#)*10^(n/#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A054617.P11625102593584214526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A000010 d : ℝ) * (10 : ℝ) ^ ((n : ℚ) / (d : ℚ) : ℝ)

end

end A054617.P11625102593584214526

namespace A054617

/-- `∑{d}[n, A000010(#)*10^(n/#)]` -/
def P11625102593584214526.Spec : Prop :=
  ∀ n, P11625102593584214526.a n = (A054617 n : ℝ)

end A054617

/-! ## A054617.P13068903485150272047

`n*A054629(n)`
-/

namespace A054617.P13068903485150272047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A054629 n

end

end A054617.P13068903485150272047

namespace A054617

/-- `n*A054629(n)` -/
def P13068903485150272047.Spec : Prop :=
  ∀ n, P13068903485150272047.a n = A054617 n

end A054617

/-! ## A054617.P17008892688291387011

`A185651(A000217(n+11)-11)`
-/

namespace A054617.P17008892688291387011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185651 (A000217 (n + 11) - 11).toNat

end

end A054617.P17008892688291387011

namespace A054617

/-- `A185651(A000217(n+11)-11)` -/
def P17008892688291387011.Spec : Prop :=
  ∀ n, P17008892688291387011.a n = A054617 n

end A054617

/-!
# A054618: Triangle T(n,k) = Sum_{d|n} phi(d)*k^(n/d).

The programs for A054618, there is no canonical definition to state claims against.
-/

/-! ## A054618.P470413765072666491

`∑[char[∑[n]]]*A054631(n+1)`
-/

namespace A054618.P470413765072666491
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A054631 (n + 1)

end

end A054618.P470413765072666491

/-! ## A054618.P10786660542406499893

`A054631(n+1)*A349520(2*(n+1))`
-/

namespace A054618.P10786660542406499893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054631 (n + 1) * A349520 (2 * (n + 1))

end

end A054618.P10786660542406499893

/-! ## A054618.P39356212009214960

`A054631(n+1)*A113881(A127739(n+1))`
-/

namespace A054618.P39356212009214960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054631 (n + 1) * A113881 (A127739 (n + 1)).toNat

end

end A054618.P39356212009214960

/-! ## A054618.P8186668620204404731

`A054631(n+1)+A003056(n)*A054631(n+1)`
-/

namespace A054618.P8186668620204404731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054631 (n + 1) + A003056 n * A054631 (n + 1)

end

end A054618.P8186668620204404731

/-! ## A054618.P15579435011591600221

`A003057(n+2)*A054631(n+1)-A054631(n+1)`
-/

namespace A054618.P15579435011591600221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003057 (n + 2) * A054631 (n + 1) - A054631 (n + 1)

end

end A054618.P15579435011591600221

/-!
# A054619: Triangle T(n,k) = Sum_{d|k} phi(d)*n^(k/d).

The programs for A054619, there is no canonical definition to state claims against.
-/

/-! ## A054619.P4953125920261366201

`(col(n)+1)*A054630(n+1)`
-/

namespace A054619.P4953125920261366201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A054630 (n + 1)

end

end A054619.P4953125920261366201

/-! ## A054619.P15257223033860572322

`A002260(n+1)*A054630(n+1)`
-/

namespace A054619.P15257223033860572322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A054630 (n + 1)

end

end A054619.P15257223033860572322

/-! ## A054619.P11442812198888868601

`(A002262(n)+1)*A054630(n+1)`
-/

namespace A054619.P11442812198888868601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A054630 (n + 1)

end

end A054619.P11442812198888868601

/-! ## A054619.P1449097093779316658

`sqrt(A133819(n+1))*A054630(n+1)`
-/

namespace A054619.P1449097093779316658
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A133819 (n + 1) : ℝ) * (A054630 (n + 1) : ℝ)

end

end A054619.P1449097093779316658

/-! ## A054619.P2073099549285959039

`A054630(n+1)*A349520(2*n+1)`
-/

namespace A054619.P2073099549285959039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054630 (n + 1) * A349520 (2 * n + 1)

end

end A054619.P2073099549285959039

/-! ## A054619.P12199258600615626821

`A000720(A037126(n+1))*A054630(n+1)`
-/

namespace A054619.P12199258600615626821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A037126 (n + 1)).toNat * A054630 (n + 1)

end

end A054619.P12199258600615626821

/-! ## A054619.P1837948976121367589

`A004736(A038722(n+1))*A054630(n+1)`
-/

namespace A054619.P1837948976121367589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A038722 (n + 1)).toNat * A054630 (n + 1)

end

end A054619.P1837948976121367589

/-! ## A054619.P14815858723294611780

`A000005(A059268(n))*A054630(n+1)`
-/

namespace A054619.P14815858723294611780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A059268 n).toNat * A054630 (n + 1)

end

end A054619.P14815858723294611780

/-!
# A054620: Number of ways to color vertices of a pentagon using <= n colors, allowing only rotations.

The programs for A054620, the canonical program `A054620.P7685522058325875740` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054620 has offset 0).

The definition of A054620 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054620.P5239882790409538499

`(n^5+4*n)/5`
-/

namespace A054620.P5239882790409538499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 5 + 4 * n : ℚ) / 5

end

end A054620.P5239882790409538499

namespace A054620

/-- `(n^5+4*n)/5` -/
def P5239882790409538499.Spec : Prop :=
  ∀ n, P5239882790409538499.a n = (A054620 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5239882790409538499.correct : P5239882790409538499.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054620, Nat.add_sub_cancel, A054620.P5239882790409538499.a, A054620.P7685522058325875740.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A054620

/-! ## A054620.P7685522058325875740

`ogf((x+2x^2+18x^3+2x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054620

/-- `ogf((x+2x^2+18x^3+2x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P7685522058325875740.Spec : Prop :=
  ∀ n, P7685522058325875740.a n = A054620 n

theorem P7685522058325875740.correct : P7685522058325875740.Spec := by
  intro n
  simp only [A054620]

end A054620

/-! ## A054620.P9891636929583363878

`∑[(n^5)%(n²+1)²]`
-/

namespace A054620.P9891636929583363878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 5 % (n ^ 2 + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054620.P9891636929583363878

namespace A054620

/-- `∑[(n^5)%(n²+1)²]` -/
def P9891636929583363878.Spec : Prop :=
  ∀ n, (P9891636929583363878.a n : ℤ) = A054620 n

end A054620

/-! ## A054620.P4189628733044345232

`∑[C((1-n)², 2)+C(n², 2)]+n`
-/

namespace A054620.P4189628733044345232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((1 - (n : ℤ)) ^ 2).toNat 2 + Nat.choose (n ^ 2) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A054620.P4189628733044345232

namespace A054620

/-- `∑[C((1-n)², 2)+C(n², 2)]+n` -/
def P4189628733044345232.Spec : Prop :=
  ∀ n, (P4189628733044345232.a n : ℤ) = A054620 n

end A054620

/-! ## A054620.P1906035756761158948

`∑[lcm(n²-n, (1-n)²+n)]+n`
-/

namespace A054620.P1906035756761158948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n ^ 2 : ℤ) - (n : ℤ)) ((1 - (n : ℤ)) ^ 2 + (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n

end

end A054620.P1906035756761158948

namespace A054620

/-- `∑[lcm(n²-n, (1-n)²+n)]+n` -/
def P1906035756761158948.Spec : Prop :=
  ∀ n, (P1906035756761158948.a n : ℤ) = A054620 n

end A054620

/-! ## A054620.P12010169998625453071

`∑[(n²-n)*xor(1, n²-n)]+n`
-/

namespace A054620.P12010169998625453071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n ^ 2 : ℤ) - (n : ℤ)) * Int.xor 1 ((n ^ 2 : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A054620.P12010169998625453071

namespace A054620

/-- `∑[(n²-n)*xor(1, n²-n)]+n` -/
def P12010169998625453071.Spec : Prop :=
  ∀ n, P12010169998625453071.a n = A054620 n

end A054620

/-! ## A054620.P849333174435683391

`∑[or(1, n²-n)²-or(1, n²-n)]+n`
-/

namespace A054620.P849333174435683391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n ^ 2 : ℤ) - (n : ℤ)) ^ 2 - Int.lor 1 ((n ^ 2 : ℤ) - (n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A054620.P849333174435683391

namespace A054620

/-- `∑[or(1, n²-n)²-or(1, n²-n)]+n` -/
def P849333174435683391.Spec : Prop :=
  ∀ n, P849333174435683391.a n = A054620 n

end A054620

/-! ## A054620.P10699129174699321380

`A134327(n)+1+n`
-/

namespace A054620.P10699129174699321380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134327 n + 1 + (n : ℤ)

end

end A054620.P10699129174699321380

namespace A054620

/-- `A134327(n)+1+n` -/
def P10699129174699321380.Spec : Prop :=
  ∀ n, P10699129174699321380.a n = A054620 n

end A054620

/-! ## A054620.P1187863947065332462

`A208536(n+1)+n`
-/

namespace A054620.P1187863947065332462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208536 (n + 1) + (n : ℤ)

end

end A054620.P1187863947065332462

namespace A054620

/-- `A208536(n+1)+n` -/
def P1187863947065332462.Spec : Prop :=
  ∀ n, P1187863947065332462.a n = A054620 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1187863947065332462.correct : P1187863947065332462.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054620, Nat.add_sub_cancel, A054620.P1187863947065332462.a, A054620.P7685522058325875740.a, A208536, A208536.P6488876444479794857.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 2, 18, 2, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 6, 12, 6] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054620

/-! ## A054620.P8027951003510171646

`A061167(n)/5+n`
-/

namespace A054620.P8027951003510171646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061167 n : ℚ) / 5 + (n : ℚ)

end

end A054620.P8027951003510171646

namespace A054620

/-- `A061167(n)/5+n` -/
def P8027951003510171646.Spec : Prop :=
  ∀ n, P8027951003510171646.a n = (A054620 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8027951003510171646.correct : P8027951003510171646.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054620, Nat.add_sub_cancel, A054620.P8027951003510171646.a, A054620.P7685522058325875740.a, A061167, A061167.P10314290942309870978.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 2, 18, 2, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054620

/-! ## A054620.P7211279082906671920

`n/5*A057781(n)`
-/

namespace A054620.P7211279082906671920
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 5 * (A057781 n : ℚ)

end

end A054620.P7211279082906671920

namespace A054620

/-- `n/5*A057781(n)` -/
def P7211279082906671920.Spec : Prop :=
  ∀ n, P7211279082906671920.a n = (A054620 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7211279082906671920.correct : P7211279082906671920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054620] [A054620.P7211279082906671920.a, A054620.P7685522058325875740.a] [A057781, A057781.P5803759320674587886.a]

end A054620

/-! ## A054620.P10160305169565096040

`∑[6*A006325(n)]+n`
-/

namespace A054620.P10160305169565096040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A006325 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A054620.P10160305169565096040

namespace A054620

/-- `∑[6*A006325(n)]+n` -/
def P10160305169565096040.Spec : Prop :=
  ∀ n, P10160305169565096040.a n = A054620 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10160305169565096040.correct : P10160305169565096040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054620] [A054620.P10160305169565096040.f1, A054620.P10160305169565096040.a, A054620.P7685522058325875740.a] [A006325, A006325.P18271760623299916430.a]

end A054620

/-! ## A054620.P1313507418238087207

`2*A131176(n)+n+2`
-/

namespace A054620.P1313507418238087207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131176 n + (n + 2 : ℤ)

end

end A054620.P1313507418238087207

namespace A054620

/-- `2*A131176(n)+n+2` -/
def P1313507418238087207.Spec : Prop :=
  ∀ n, P1313507418238087207.a n = A054620 n

end A054620

/-! ## A054620.P7996937560162370914

`A000538(n)+n-A212560(n)`
-/

namespace A054620.P7996937560162370914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000538 n + ((n : ℤ) - A212560 n)

end

end A054620.P7996937560162370914

namespace A054620

/-- `A000538(n)+n-A212560(n)` -/
def P7996937560162370914.Spec : Prop :=
  ∀ n, P7996937560162370914.a n = A054620 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7996937560162370914.correct : P7996937560162370914.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054620, Nat.add_sub_cancel, A054620.P7996937560162370914.a, A054620.P7685522058325875740.a, A000538, A000538.P7484302140076082717.a, A212560, A212560.P14721854543436764219.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 2, 18, 2, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 11, 11, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054620

/-! ## A054620.P6806981864588228964

`A136008(n)/A008706(n)+n`
-/

namespace A054620.P6806981864588228964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136008 n : ℚ) / (A008706 n : ℚ) + (n : ℚ)

end

end A054620.P6806981864588228964

namespace A054620

/-- `A136008(n)/A008706(n)+n` -/
def P6806981864588228964.Spec : Prop :=
  ∀ n, P6806981864588228964.a n = (A054620 n : ℚ)

end A054620

/-! ## A054620.P7111114774568749737

`A136008(n)/A168101(n)+n`
-/

namespace A054620.P7111114774568749737
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136008 n : ℚ) / (A168101 n : ℚ) + (n : ℚ)

end

end A054620.P7111114774568749737

namespace A054620

/-- `A136008(n)/A168101(n)+n` -/
def P7111114774568749737.Spec : Prop :=
  ∀ n, P7111114774568749737.a n = (A054620 n : ℚ)

end A054620

/-! ## A054620.P18059592190800198015

`∑[2*A000217(n²-n)]+n`
-/

namespace A054620.P18059592190800198015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000217 (n ^ 2 - n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A054620.P18059592190800198015

namespace A054620

/-- `∑[2*A000217(n²-n)]+n` -/
def P18059592190800198015.Spec : Prop :=
  ∀ n, P18059592190800198015.a n = A054620 n

end A054620

/-! ## A054620.P13334125436753765216

`∑[A002061(A002061(n))]-1`
-/

namespace A054620.P13334125436753765216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (A002061 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054620.P13334125436753765216

namespace A054620

/-- `∑[A002061(A002061(n))]-1` -/
def P13334125436753765216.Spec : Prop :=
  ∀ n, P13334125436753765216.a n = A054620 n

end A054620

/-!
# A054621: Number of ways to color vertices of a heptagon using <= n colors, allowing only rotations.

The programs for A054621, the canonical program `A054621.P17770204875253661082` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054621 has offset 0).

The definition of A054621 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054621.P1581206856950397165

`1/7*(n^7+6*n)`
-/

namespace A054621.P1581206856950397165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 7 * (n ^ 7 + 6 * n : ℚ)

end

end A054621.P1581206856950397165

namespace A054621

/-- `1/7*(n^7+6*n)` -/
def P1581206856950397165.Spec : Prop :=
  ∀ n, P1581206856950397165.a n = (A054621 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1581206856950397165.correct : P1581206856950397165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054621, Nat.add_sub_cancel, A054621.P1581206856950397165.a, A054621.P17770204875253661082.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A054621

/-! ## A054621.P17770204875253661082

`ogf((x+12x^2+183x^3+328x^4+183x^5+12x^6+x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054621

/-- `ogf((x+12x^2+183x^3+328x^4+183x^5+12x^6+x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P17770204875253661082.Spec : Prop :=
  ∀ n, P17770204875253661082.a n = A054621 n

theorem P17770204875253661082.correct : P17770204875253661082.Spec := by
  intro n
  simp only [A054621]

end A054621

/-! ## A054621.P1369922529387663669

`A054606(n)/7`
-/

namespace A054621.P1369922529387663669
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054606 n : ℚ) / 7

end

end A054621.P1369922529387663669

namespace A054621

/-- `A054606(n)/7` -/
def P1369922529387663669.Spec : Prop :=
  ∀ n, P1369922529387663669.a n = (A054621 n : ℚ)

end A054621

/-! ## A054621.P3497852484713378942

`A208537(1+n)+n`
-/

namespace A054621.P3497852484713378942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208537 (1 + n) + (n : ℤ)

end

end A054621.P3497852484713378942

namespace A054621

/-- `A208537(1+n)+n` -/
def P3497852484713378942.Spec : Prop :=
  ∀ n, P3497852484713378942.a n = A054621 n

end A054621

/-! ## A054621.P13974164093680615761

`6*A030180(n)+n`
-/

namespace A054621.P13974164093680615761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A030180 n + (n : ℤ)

end

end A054621.P13974164093680615761

namespace A054621

/-- `6*A030180(n)+n` -/
def P13974164093680615761.Spec : Prop :=
  ∀ n, P13974164093680615761.a n = A054621 n

end A054621

/-! ## A054621.P6671560237277701289

`2*A208545(n+1)+n`
-/

namespace A054621.P6671560237277701289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A208545 (n + 1) + (n : ℤ)

end

end A054621.P6671560237277701289

namespace A054621

/-- `2*A208545(n+1)+n` -/
def P6671560237277701289.Spec : Prop :=
  ∀ n, P6671560237277701289.a n = A054621 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6671560237277701289.correct : P6671560237277701289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054621, Nat.add_sub_cancel, A054621.P6671560237277701289.a, A054621.P17770204875253661082.a, A208545, A208545.P10861973820156234785.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 12, 183, 328, 183, 12, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 0, 9, 84, 174, 84, 9] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054621

/-! ## A054621.P2309144971059458393

`(A133499(n)+7*n)/7`
-/

namespace A054621.P2309144971059458393
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A133499 n + (7 * n : ℤ) : ℚ) / 7

end

end A054621.P2309144971059458393

namespace A054621

/-- `(A133499(n)+7*n)/7` -/
def P2309144971059458393.Spec : Prop :=
  ∀ n, P2309144971059458393.a n = (A054621 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2309144971059458393.correct : P2309144971059458393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A054621, Nat.add_sub_cancel, A054621.P2309144971059458393.a, A054621.P17770204875253661082.a, A133499, A133499.P2764592321123628394.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 12, 183, 328, 183, 12, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] [1] [1, -8, 28, -56, 70, -56, 28, -8, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A054621

/-! ## A054621.P1553460063478431302

`2*(A168029(n)-n)/7+n`
-/

namespace A054621.P1553460063478431302
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A168029 n - (n : ℤ) : ℚ) / 7) + (n : ℚ)

end

end A054621.P1553460063478431302

namespace A054621

/-- `2*(A168029(n)-n)/7+n` -/
def P1553460063478431302.Spec : Prop :=
  ∀ n, P1553460063478431302.a n = (A054621 n : ℚ)

end A054621

/-! ## A054621.P11413598658324924924

`A108495(n)+n-A030180(n)`
-/

namespace A054621.P11413598658324924924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108495 n + ((n : ℤ) - A030180 n)

end

end A054621.P11413598658324924924

namespace A054621

/-- `A108495(n)+n-A030180(n)` -/
def P11413598658324924924.Spec : Prop :=
  ∀ n, P11413598658324924924.a n = A054621 n

end A054621

/-!
# A054622: Number of ways to color vertices of an octagon using <= n colors, allowing only rotations.

The programs for A054622, the canonical program `A054622.P9035516813408174709` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054622 has offset 0).

The definition of A054622 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054622.P1944996433644938852

`(C(n, 2)+1)*∑[n]+C(n², 2)/2*C(n²+1, 2)`
-/

namespace A054622.P1944996433644938852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((Nat.choose n 2 + 1) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℚ) + (Nat.choose (n ^ 2) 2 : ℚ) / 2 * (Nat.choose (n ^ 2 + 1) 2 : ℚ)

end

end A054622.P1944996433644938852

namespace A054622

/-- `(C(n, 2)+1)*∑[n]+C(n², 2)/2*C(n²+1, 2)` -/
def P1944996433644938852.Spec : Prop :=
  ∀ n, P1944996433644938852.a n = (A054622 n : ℚ)

end A054622

/-! ## A054622.P5103759195907824599

`A054607(n)/8`
-/

namespace A054622.P5103759195907824599
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054607 n : ℚ) / 8

end

end A054622.P5103759195907824599

namespace A054622

/-- `A054607(n)/8` -/
def P5103759195907824599.Spec : Prop :=
  ∀ n, P5103759195907824599.a n = (A054622 n : ℚ)

end A054622

/-! ## A054622.P7515959766501419650

`n*(A168179(n)+2+n)/4`
-/

namespace A054622.P7515959766501419650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * ((A168179 n + 2 + (n : ℤ) : ℚ) / 4)

end

end A054622.P7515959766501419650

namespace A054622

/-- `n*(A168179(n)+2+n)/4` -/
def P7515959766501419650.Spec : Prop :=
  ∀ n, P7515959766501419650.a n = (A054622 n : ℚ)

end A054622

/-! ## A054622.P9035516813408174709

`A006528(n)+A006011(n)*A037270(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054622

/-- `A006528(n)+A006011(n)*A037270(n)` -/
def P9035516813408174709.Spec : Prop :=
  ∀ n, P9035516813408174709.a n = A054622 n

theorem P9035516813408174709.correct : P9035516813408174709.Spec := by
  intro n
  simp only [A054622]

end A054622

/-! ## A054622.P17834527580085388036

`A060560(n)+A060560(n)-A019583(n+1)`
-/

namespace A054622.P17834527580085388036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060560 n + (A060560 n - A019583 (n + 1))

end

end A054622.P17834527580085388036

namespace A054622

/-- `A060560(n)+A060560(n)-A019583(n+1)` -/
def P17834527580085388036.Spec : Prop :=
  ∀ n, P17834527580085388036.a n = A054622 n

end A054622

/-! ## A054622.P9956394036853309156

`A006528(n)+A006011(n²)/2`
-/

namespace A054622.P9956394036853309156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006528 n : ℚ) + (A006011 (n ^ 2) : ℚ) / 2

end

end A054622.P9956394036853309156

namespace A054622

/-- `A006528(n)+A006011(n²)/2` -/
def P9956394036853309156.Spec : Prop :=
  ∀ n, P9956394036853309156.a n = (A054622 n : ℚ)

end A054622

/-! ## A054622.P6383700297273145245

`(A006528(n²)+n)/2`
-/

namespace A054622.P6383700297273145245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006528 (n ^ 2) + (n : ℤ) : ℚ) / 2

end

end A054622.P6383700297273145245

namespace A054622

/-- `(A006528(n²)+n)/2` -/
def P6383700297273145245.Spec : Prop :=
  ∀ n, P6383700297273145245.a n = (A054622 n : ℚ)

end A054622

/-! ## A054622.P2951797724771875172

`(A282613(n)+n²)/A003056(A001844(n))`
-/

namespace A054622.P2951797724771875172
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A282613 n + (n ^ 2 : ℤ) : ℚ) / (A003056 (A001844 n).toNat : ℚ)

end

end A054622.P2951797724771875172

namespace A054622

/-- `(A282613(n)+n²)/A003056(A001844(n))` -/
def P2951797724771875172.Spec : Prop :=
  ∀ n, P2951797724771875172.a n = (A054622 n : ℚ)

end A054622

/-!
# A054623: Number of ways to color vertices of a 9-gon using <= n colors, allowing only rotations.

The programs for A054623, the canonical program `A054623.P3073354306612539354` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054623 has offset 0).

The definition of A054623 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054623.P3073354306612539354

`n*(n^8+2*n²+6)/9`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054623

/-- `n*(n^8+2*n²+6)/9` -/
def P3073354306612539354.Spec : Prop :=
  ∀ n, P3073354306612539354.a n = (A054623 n : ℚ)

end A054623

/-! ## A054623.P5311621034589194687

`A208535(8+A000124(n+8))+n`
-/

namespace A054623.P5311621034589194687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (8 + A000124 (n + 8)).toNat + (n : ℤ)

end

end A054623.P5311621034589194687

namespace A054623

/-- `A208535(8+A000124(n+8))+n` -/
def P5311621034589194687.Spec : Prop :=
  ∀ n, P5311621034589194687.a n = A054623 n

end A054623

/-! ## A054623.P14679879052323330715

`A208535(A000217(n+8)+9)+n`
-/

namespace A054623.P14679879052323330715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (A000217 (n + 8) + 9).toNat + (n : ℤ)

end

end A054623.P14679879052323330715

namespace A054623

/-- `A208535(A000217(n+8)+9)+n` -/
def P14679879052323330715.Spec : Prop :=
  ∀ n, P14679879052323330715.a n = A054623 n

end A054623

/-! ## A054623.P15577652799285270995

`A208535(eq[9, A002260(n+1)]+1)+n`
-/

namespace A054623.P15577652799285270995
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1) + (n : ℤ)

end

end A054623.P15577652799285270995

namespace A054623

/-- `A208535(eq[9, A002260(n+1)]+1)+n` -/
def P15577652799285270995.Spec : Prop :=
  ∀ n, P15577652799285270995.a n = A054623 n

end A054623

/-!
# A054624: Number of ways to color vertices of a 10-gon using <= n colors, allowing only rotations.

The programs for A054624, the canonical program `A054624.P7536954132936507883` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054624 has offset 0).

The definition of A054624 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054624.P7536954132936507883

`n*(n+1)*(n^8-n^7+n^6-n^5+n^4+4)/10`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054624

/-- `n*(n+1)*(n^8-n^7+n^6-n^5+n^4+4)/10` -/
def P7536954132936507883.Spec : Prop :=
  ∀ n, P7536954132936507883.a n = (A054624 n : ℚ)

end A054624

/-! ## A054624.P9546955469469132172

`A208535(A001489(n+1)+A000124(n+10))`
-/

namespace A054624.P9546955469469132172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208535 (A001489 (n + 1) + A000124 (n + 10)).toNat

end

end A054624.P9546955469469132172

namespace A054624

/-- `A208535(A001489(n+1)+A000124(n+10))` -/
def P9546955469469132172.Spec : Prop :=
  ∀ n, P9546955469469132172.a n = A054624 n

end A054624

/-!
# A054625: Number of n-bead necklaces with 6 colors.

The programs for A054625, there is no canonical definition to state claims against.
-/

/-! ## A054625.P9037531537893444184

`A075195(eq[4, A025581(n)])`
-/

namespace A054625.P9037531537893444184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075195 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A054625.P9037531537893444184

/-!
# A054626: Number of n-bead necklaces with 7 colors.

The programs for A054626, there is no canonical definition to state claims against.
-/

/-! ## A054626.P16394387160542118025

`A075195(A055999(n+3))`
-/

namespace A054626.P16394387160542118025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075195 (A055999 (n + 3)).toNat

end

end A054626.P16394387160542118025

/-!
# A054627: Number of n-bead necklaces with 8 colors.

The programs for A054627, there is no canonical definition to state claims against.
-/

/-! ## A054627.P13778510600921500516

`A075195(eq[6, A025581(n)])`
-/

namespace A054627.P13778510600921500516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075195 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A054627.P13778510600921500516

/-!
# A054628: Number of n-bead necklaces with 9 colors.

The programs for A054628, there is no canonical definition to state claims against.
-/

/-! ## A054628.P10003405074622546160

`A075195(C(n+8, 2)+n)`
-/

namespace A054628.P10003405074622546160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075195 (Nat.choose (n + 8) 2 + n)

end

end A054628.P10003405074622546160

/-!
# A054629: Number of n-bead necklaces with 10 colors.

The programs for A054629, there is no canonical definition to state claims against.
-/

/-! ## A054629.P8349427241187872631

`A075195(eq[8, A025581(n)])`
-/

namespace A054629.P8349427241187872631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075195 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A054629.P8349427241187872631

/-!
# A054630: T(n,k) = Sum_{d|k} phi(d)*n^(k/d)/k, triangle read by rows, T(n,k) for n >= 1 and 1 <= k <= n.

The programs for A054630, there is no canonical definition to state claims against.
-/

/-! ## A054630.P18397160663053686063

`A054619(n+1)/A002260(n+1)`
-/

namespace A054630.P18397160663053686063
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054619 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A054630.P18397160663053686063

/-! ## A054630.P15497241989405318727

`A054619(n+1)/(A002262(n)+1)`
-/

namespace A054630.P15497241989405318727
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054619 (n + 1) : ℚ) / (A002262 n + 1 : ℚ)

end

end A054630.P15497241989405318727

/-! ## A054630.P12811925431966706729

`A054619(n+1)/sqrt(A133819(n+1))`
-/

namespace A054630.P12811925431966706729
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A054619 (n + 1) : ℝ) / Real.sqrt (A133819 (n + 1) : ℝ)

end

end A054630.P12811925431966706729

/-! ## A054630.P12584223503460901511

`A054619(n+1)/A004736(A038722(n+1))`
-/

namespace A054630.P12584223503460901511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054619 (n + 1) : ℚ) / (A004736 (A038722 (n + 1)).toNat : ℚ)

end

end A054630.P12584223503460901511

/-! ## A054630.P102161400368989230

`A075195(A245300(n)+1)`
-/

namespace A054630.P102161400368989230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075195 (A245300 n + 1).toNat

end

end A054630.P102161400368989230

/-! ## A054630.P14497477225349697156

`A054619(n+1)/A000005(A059268(n))`
-/

namespace A054630.P14497477225349697156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054619 (n + 1) : ℚ) / (A000005 (A059268 n).toNat : ℚ)

end

end A054630.P14497477225349697156

/-!
# A054631: Triangle read by rows: row n (n >= 1) contains the numbers T(n,k) = Sum_{d|n} phi(d)*k^(n/d)/n, for k=1..n.

The programs for A054631, there is no canonical definition to state claims against.
-/

/-! ## A054631.P4240039836593513160

`A054618(n+1)/∑[char[∑[n]]]`
-/

namespace A054631.P4240039836593513160
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054618 (n + 1) : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A054631.P4240039836593513160

/-! ## A054631.P10710641057065671692

`A075195(A245300(n)+A004736(n+1))`
-/

namespace A054631.P10710641057065671692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075195 (A245300 n + A004736 (n + 1)).toNat

end

end A054631.P10710641057065671692

/-!
# A054632: Partial sums of A007376.

The programs for A054632, there is no canonical definition to state claims against.
-/

/-! ## A054632.P2350141223513269240

`∑[A007376(n)]`
-/

namespace A054632.P2350141223513269240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007376 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054632.P2350141223513269240

/-! ## A054632.P4542715940507056884

`∑[A065649(n)%10]`
-/

namespace A054632.P4542715940507056884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065649 n) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054632.P4542715940507056884

/-! ## A054632.P15083641326957630408

`∑[A033307(abs(1-n))]-2`
-/

namespace A054632.P15083641326957630408
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033307 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A054632.P15083641326957630408

/-! ## A054632.P7895917468970911317

`A033307(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A054632.P7895917468970911317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A033307 (n - 1) + a (n - 1)

end

end A054632.P7895917468970911317

/-! ## A054632.P12641119600638959687

`A007376(n%(n+1))+a(n-1)` with `a(0)=0`
-/

namespace A054632.P12641119600638959687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A007376 (n % (n + 1)) + a (n - 1)

end

end A054632.P12641119600638959687

/-! ## A054632.P1398379462138967046

`∑[A261333(n)%10]-A261333(n)%10`
-/

namespace A054632.P1398379462138967046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A261333 n) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - Int.tmod (A261333 n) 10

end

end A054632.P1398379462138967046

/-! ## A054632.P14400937691137308963

`∑[A098727(n+1)-n]-A098727(n+1)`
-/

namespace A054632.P14400937691137308963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098727 (n + 1) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A098727 (n + 1)

end

end A054632.P14400937691137308963

/-! ## A054632.P7966550353884419691

`A007376(A025480(n+n))+a(n-1)` with `a(0)=0`
-/

namespace A054632.P7966550353884419691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A007376 (A025480 (n + n)).toNat + a (n - 1)

end

end A054632.P7966550353884419691

/-! ## A054632.P14730822572899968975

`∑[A108202(2*n)]`
-/

namespace A054632.P14730822572899968975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108202 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054632.P14730822572899968975

/-! ## A054632.P45742479991536704

`∑[A108712(2*n+1)]-A108712(2*n+1)`
-/

namespace A054632.P45742479991536704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108712 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A108712 (2 * n + 1)

end

end A054632.P45742479991536704

/-! ## A054632.P8406196655808839504

`∑[n-A098728((n-1)%(n+1))]`
-/

namespace A054632.P8406196655808839504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A098728 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054632.P8406196655808839504

/-! ## A054632.P16826319668948356625

`A098728(n)+∑[n-A098728(n)]`
-/

namespace A054632.P16826319668948356625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A098728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098728 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054632.P16826319668948356625

/-! ## A054632.P13503563727323140371

`∑[1-A098732(n+1)+n]`
-/

namespace A054632.P13503563727323140371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A098732 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054632.P13503563727323140371

/-!
# A054633: Partial sums of A030190.

The programs for A054633, there is no canonical definition to state claims against.
-/

/-! ## A054633.P2689830733300375480

`∑[A030190(n)]`
-/

namespace A054633.P2689830733300375480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030190 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P2689830733300375480

/-! ## A054633.P13943811965316183929

`∑[1-A030315(n)]`
-/

namespace A054633.P13943811965316183929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A030315 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P13943811965316183929

/-! ## A054633.P4723203078040859981

`fp[A030303(n+1)]`
-/

namespace A054633.P4723203078040859981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030303 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A054633.P4723203078040859981

/-! ## A054633.P11367807048796179122

`∑[char[comp[A003607(n)]]]`
-/

namespace A054633.P11367807048796179122
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003607 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P11367807048796179122

/-! ## A054633.P15010930494699236233

`∑[char[A030303(1+n)]]`
-/

namespace A054633.P15010930494699236233
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030303 (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P15010930494699236233

/-! ## A054633.P13007884189180916007

`A030302(n)+a(n-1)` with `a(0)=0`
-/

namespace A054633.P13007884189180916007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A030302 n + a (n - 1)

end

end A054633.P13007884189180916007

/-! ## A054633.P5127447786320878149

`∑[char[lt[0, A319954(n)]+1]]`
-/

namespace A054633.P5127447786320878149
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319954 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P5127447786320878149

/-! ## A054633.P15066988203915829552

`∑[A030302(n+1)]-A030302(n+1)`
-/

namespace A054633.P15066988203915829552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030302 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A030302 (n + 1)

end

end A054633.P15066988203915829552

/-! ## A054633.P9811525462356831673

`∑[A030315(A030303(n+1)*A030315(n))]`
-/

namespace A054633.P9811525462356831673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030315 (A030303 (n + 1) * A030315 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P9811525462356831673

/-! ## A054633.P3247097305681946981

`∑[char[A030304(n+1)]]`
-/

namespace A054633.P3247097305681946981
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030304 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P3247097305681946981

/-! ## A054633.P13789186478439395700

`∑[char[A341798(2*n+1)]]`
-/

namespace A054633.P13789186478439395700
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341798 (2 * n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054633.P13789186478439395700

/-!
# A054634: Champernowne sequence: write n in base 8 and juxtapose.

The programs for A054634, there is no canonical definition to state claims against.
-/

/-! ## A054634.P10699200407908975254

`Δ[A031035(n-1)+a(n-1)]` with `a(0)=8, a(1)=8`
-/

namespace A054634.P10699200407908975254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8, 8] fun n f1 =>
  A031035 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A054634.P10699200407908975254

/-! ## A054634.P17597560468887304310

`(A031035(A028310(n))+1+n)%(n+1)`
-/

namespace A054634.P17597560468887304310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A031035 (A028310 n).toNat + 1 + (n : ℤ)) (n + 1 : ℤ)

end

end A054634.P17597560468887304310

/-! ## A054634.P6377604504700861034

`A031035(A028310(n))-A000007(n)`
-/

namespace A054634.P6377604504700861034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A028310 n).toNat - A000007 n

end

end A054634.P6377604504700861034

/-! ## A054634.P18151796984605232095

`A031035(A028310(n))*A057427(n)`
-/

namespace A054634.P18151796984605232095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A028310 n).toNat * A057427 n

end

end A054634.P18151796984605232095

/-! ## A054634.P3987417579457352306

`A031035(A028310(n))+1-A054977(n)`
-/

namespace A054634.P3987417579457352306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A028310 n).toNat + (1 - A054977 n)

end

end A054634.P3987417579457352306

/-! ## A054634.P7350326930287527008

`A040000(n)+A031035(A028310(n))-2`
-/

namespace A054634.P7350326930287527008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + A031035 (A028310 n).toNat - 2

end

end A054634.P7350326930287527008

/-! ## A054634.P16260423216868276821

`A031035(A000007(n)+n)-A000007(n)`
-/

namespace A054634.P16260423216868276821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A000007 n + (n : ℤ)).toNat - A000007 n

end

end A054634.P16260423216868276821

/-! ## A054634.P1982316965704740055

`A031035(A000038(n)+n)-A000038(n)`
-/

namespace A054634.P1982316965704740055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A000038 n + (n : ℤ)).toNat - A000038 n

end

end A054634.P1982316965704740055

/-! ## A054634.P9471954208085145631

`A031035(gcd(n, A008486(n)))-A000007(n)`
-/

namespace A054634.P9471954208085145631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (Int.gcd (n : ℤ) (A008486 n)) - A000007 n

end

end A054634.P9471954208085145631

/-! ## A054634.P5055932067477007390

`A031035(xor(n, A000007(n)))-A000007(n)`
-/

namespace A054634.P5055932067477007390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (Int.xor (n : ℤ) (A000007 n)).toNat - A000007 n

end

end A054634.P5055932067477007390

/-! ## A054634.P18363892266115570706

`A031035(A065033(2*n))-A000007(n)`
-/

namespace A054634.P18363892266115570706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A065033 (2 * n)).toNat - A000007 n

end

end A054634.P18363892266115570706

/-! ## A054634.P8731168100031489414

`A031035(A123108(2*n))-A000007(n)`
-/

namespace A054634.P8731168100031489414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A123108 (2 * n)).toNat - A000007 n

end

end A054634.P8731168100031489414

/-! ## A054634.P268959958810828693

`A031035(A123108(2*n))*A057427(n)`
-/

namespace A054634.P268959958810828693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A123108 (2 * n)).toNat * A057427 n

end

end A054634.P268959958810828693

/-! ## A054634.P16426390762069781238

`lcm(A031035(A123108(2*n)), A062157(n))`
-/

namespace A054634.P16426390762069781238
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A031035 (A123108 (2 * n)).toNat) (A062157 n)

end

end A054634.P16426390762069781238

/-! ## A054634.P7053682802518670145

`and(A003817(n), A031035(A123108(2*n)))`
-/

namespace A054634.P7053682802518670145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003817 n) (A031035 (A123108 (2 * n)).toNat)

end

end A054634.P7053682802518670145

/-! ## A054634.P6551623096463900280

`A165476(2*n)²*A031035(A065033(2*n))`
-/

namespace A054634.P6551623096463900280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165476 (2 * n) ^ 2 * A031035 (A065033 (2 * n)).toNat

end

end A054634.P6551623096463900280

/-! ## A054634.P4051404929818396696

`A031035(A123108(2*n))-A008683(A008574(n))`
-/

namespace A054634.P4051404929818396696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A123108 (2 * n)).toNat - A008683 (A008574 n).toNat

end

end A054634.P4051404929818396696

/-! ## A054634.P17621015129064733809

`xor(A000007(3*n), A031035(A065033(2*n)))`
-/

namespace A054634.P17621015129064733809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 (3 * n)) (A031035 (A065033 (2 * n)).toNat)

end

end A054634.P17621015129064733809

/-! ## A054634.P6402907268824915071

`A005087(A000040(n+1))*A031035(A065033(2*n))`
-/

namespace A054634.P6402907268824915071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005087 (A000040 (n + 1)).toNat * A031035 (A065033 (2 * n)).toNat

end

end A054634.P6402907268824915071

/-! ## A054634.P7351938031105152278

`A031035(A233583(n+1))-A233583(n+1)+n`
-/

namespace A054634.P7351938031105152278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A233583 (n + 1)).toNat - A233583 (n + 1) + (n : ℤ)

end

end A054634.P7351938031105152278

/-!
# A054635: Champernowne sequence: write n in base 3 and juxtapose.

The programs for A054635, there is no canonical definition to state claims against.
-/

/-! ## A054635.P1860939509818976755

`a(A003137(n))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A054635.P1860939509818976755
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  a (A003137 n).toNat

end

end A054635.P1860939509818976755

/-! ## A054635.P7517058682380150280

`2-a(A030351(n))` with `a(0)=0, a(1)=1`
-/

namespace A054635.P7517058682380150280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  2 - a (A030351 n).toNat

end

end A054635.P7517058682380150280

/-! ## A054635.P9796210825934771448

`A003137(abs(2-n)+2)`
-/

namespace A054635.P9796210825934771448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (|2 - (n : ℤ)| + 2).toNat

end

end A054635.P9796210825934771448

/-! ## A054635.P9622780509207686593

`a(Δ[A054637(abs(1-n))])` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A054635.P9622780509207686593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054637 |1 - (n : ℤ)|.toNat

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  a (f1 (n + 1) - f1 n).toNat

end

end A054635.P9622780509207686593

/-! ## A054635.P1340870036652190512

`∑{d}[n, round(#/(n+1))*A003137(#)]`
-/

namespace A054635.P1340870036652190512
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway ((d : ℚ) / (n + 1 : ℚ)) * A003137 d

end

end A054635.P1340870036652190512

/-! ## A054635.P12332710295742701567

`A003137(A028310(n))-A000007(n)`
-/

namespace A054635.P12332710295742701567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A028310 n).toNat - A000007 n

end

end A054635.P12332710295742701567

/-! ## A054635.P13754974040884009837

`A003137(A028310(n))*A057427(n)`
-/

namespace A054635.P13754974040884009837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A028310 n).toNat * A057427 n

end

end A054635.P13754974040884009837

/-! ## A054635.P13382872440519470318

`A003137(A000007(n)+n)-A000007(n)`
-/

namespace A054635.P13382872440519470318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A000007 n + (n : ℤ)).toNat - A000007 n

end

end A054635.P13382872440519470318

/-! ## A054635.P6133437353333326522

`∑{d}[n, round(A003137(n)/A328890(#))]`
-/

namespace A054635.P6133437353333326522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway ((A003137 n : ℚ) / (A328890 d : ℚ))

end

end A054635.P6133437353333326522

/-!
# A054636: Partial sums of A054634.

The programs for A054636, there is no canonical definition to state claims against.
-/

/-! ## A054636.P5080859622122350761

`∑[A054634(n)]`
-/

namespace A054636.P5080859622122350761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054634 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054636.P5080859622122350761

/-! ## A054636.P13695940501651511570

`A031035(n)+a(n-1)` with `a(0)=0`
-/

namespace A054636.P13695940501651511570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A031035 n + a (n - 1)

end

end A054636.P13695940501651511570

/-! ## A054636.P8422143856467179560

`∑[A031035(A028310(n))]-1`
-/

namespace A054636.P8422143856467179560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054636.P8422143856467179560

/-! ## A054636.P1998277013298107349

`A054634(n)+a(A023443(n))` with `a(0)=0`
-/

namespace A054636.P1998277013298107349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A054634 n + a (A023443 n).toNat

end

end A054636.P1998277013298107349

/-! ## A054636.P13711004127332212979

`∑[A031035(A000007(n)+n)]-1`
-/

namespace A054636.P13711004127332212979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054636.P13711004127332212979

/-! ## A054636.P5709388512387962211

`∑[A031035(gcd(n, A008486(n)))]-1`
-/

namespace A054636.P5709388512387962211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (Int.gcd (n : ℤ) (A008486 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054636.P5709388512387962211

/-! ## A054636.P18007070491018562800

`∑[A031035(n+1)]-A031035(n+1)`
-/

namespace A054636.P18007070491018562800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A031035 (n + 1)

end

end A054636.P18007070491018562800

/-! ## A054636.P10835772995751209037

`∑[A031035(A028310(n))*A057427(n)]`
-/

namespace A054636.P10835772995751209037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031035 (A028310 n).toNat * A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054636.P10835772995751209037

/-!
# A054637: Partial sums of A054635.

The programs for A054637, there is no canonical definition to state claims against.
-/

/-! ## A054637.P4763585701922189172

`∑[A054635(n)]`
-/

namespace A054637.P4763585701922189172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054635 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054637.P4763585701922189172

/-! ## A054637.P11926240029346106807

`∑[abs(a(A003137(n)))]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A054637.P11926240029346106807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  f1 (A003137 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054637.P11926240029346106807

/-! ## A054637.P17835608832126510101

`∑[A003137(abs(2-n)+2)]`
-/

namespace A054637.P17835608832126510101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (|2 - (n : ℤ)| + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054637.P17835608832126510101

/-! ## A054637.P11500155366592254312

`a(n-1)+2-A030351(n)` with `a(0)=0`
-/

namespace A054637.P11500155366592254312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (2 - A030351 n)

end

end A054637.P11500155366592254312

/-! ## A054637.P4820384914319779896

`∑[A003137(A028310(n))]-1`
-/

namespace A054637.P4820384914319779896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054637.P4820384914319779896

/-! ## A054637.P1467620337980076391

`A054635(n)+a(A023443(n))` with `a(0)=0`
-/

namespace A054637.P1467620337980076391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A054635 n + a (A023443 n).toNat

end

end A054637.P1467620337980076391

/-! ## A054637.P14068645221440533600

`∑[A007089(a(A003137(n)))]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A054637.P14068645221440533600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  A007089 (f1 (A003137 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054637.P14068645221440533600

/-! ## A054637.P5206740828356766023

`∑[A007376(a(A003137(n)))]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A054637.P5206740828356766023
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  A007376 (f1 (A003137 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054637.P5206740828356766023

/-! ## A054637.P14537631859595485152

`∑[A003137(A000007(n)+n)]-1`
-/

namespace A054637.P14537631859595485152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054637.P14537631859595485152

/-! ## A054637.P15311208837877313269

`∑[a(A003137(n))%A000124(n)]` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A054637.P15311208837877313269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  Int.tmod (f1 (A003137 n).toNat) (A000124 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054637.P15311208837877313269

/-! ## A054637.P8107195392495412425

`∑[A003137(n+1)]-A003137(n+1)`
-/

namespace A054637.P8107195392495412425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A003137 (n + 1)

end

end A054637.P8107195392495412425

/-! ## A054637.P14190999462791023312

`∑[A003137(ceil(A004277(n)/2))]%(n+1)+n`
-/

namespace A054637.P14190999462791023312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003137 ⌈(A004277 n : ℚ) / 2⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (n + 1 : ℤ) + (n : ℤ)

end

end A054637.P14190999462791023312

/-!
# A054639: Queneau numbers: numbers n such that the Queneau-Daniel permutation {1, 2, 3, ..., n} -> {n, 1, n-1, 2, n-2, 3, ...} is of order n.

The programs for A054639, there is no canonical definition to state claims against.
-/

/-! ## A054639.P12617261827849296141

`(A216371(n+1)-1)/2`
-/

namespace A054639.P12617261827849296141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A216371 (n + 1) - 1 : ℚ) / 2

end

end A054639.P12617261827849296141

/-! ## A054639.P9269600400283792924

`floor(A216371(n+1)/2)`
-/

namespace A054639.P9269600400283792924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A216371 (n + 1) : ℚ) / 2⌋

end

end A054639.P9269600400283792924

/-! ## A054639.P2429402458390438728

`∪[A163782(n+1), A014109(n+1)]`
-/

namespace A054639.P2429402458390438728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163782 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A054639.P2429402458390438728

/-! ## A054639.P3194011019467186930

`A137606(2+n)-1`
-/

namespace A054639.P3194011019467186930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137606 (2 + n) - 1

end

end A054639.P3194011019467186930

/-! ## A054639.P13070520324787267870

`∑[abs(Δ[A137606(n+1)])]`
-/

namespace A054639.P13070520324787267870
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137606 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054639.P13070520324787267870

/-! ## A054639.P1349873370298988803

`(p?[A179538(n+1)]-1)/2`
-/

namespace A054639.P1349873370298988803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179538 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1 : ℚ) / 2

end

end A054639.P1349873370298988803

/-! ## A054639.P17287175143038200542

`(A007885(A009005(n+1))-1)/2`
-/

namespace A054639.P17287175143038200542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007885 (A009005 (n + 1)).toNat - 1 : ℚ) / 2

end

end A054639.P17287175143038200542

/-! ## A054639.P2985475008151961468

`record[A082654(2+n)]`
-/

namespace A054639.P2985475008151961468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082654 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054639.P2985475008151961468

/-! ## A054639.P513009323200691369

`eq[n, A003558(n)]`
-/

namespace A054639.P513009323200691369
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003558 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054639.P513009323200691369

/-! ## A054639.P9718082671145452016

`eq[n, A053447(n)]`
-/

namespace A054639.P9718082671145452016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053447 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054639.P9718082671145452016

/-! ## A054639.P12795405436190302715

`eq[1, A141110(n+1)]+1`
-/

namespace A054639.P12795405436190302715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141110 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A054639.P12795405436190302715

/-! ## A054639.P13307910931439058743

`lt[n, A003558(n+1)]+1`
-/

namespace A054639.P13307910931439058743
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003558 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A054639.P13307910931439058743

/-! ## A054639.P17724745006799153579

`lt[n, A053447(n+1)]+1`
-/

namespace A054639.P17724745006799153579
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053447 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A054639.P17724745006799153579

/-! ## A054639.P3369400862252606152

`eq[2*n, A055388(n+1)]`
-/

namespace A054639.P3369400862252606152
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055388 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054639.P3369400862252606152

/-! ## A054639.P3832161074740226249

`A003970(A137606(n+2))`
-/

namespace A054639.P3832161074740226249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003970 (A137606 (n + 2)).toNat

end

end A054639.P3832161074740226249

/-! ## A054639.P16471145664205076836

`eq[A006694(n), A177704(n)]`
-/

namespace A054639.P16471145664205076836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006694 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177704 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A054639.P16471145664205076836

/-! ## A054639.P8465653854777585876

`eq[A003569(n), A225058(n)]`
-/

namespace A054639.P8465653854777585876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003569 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225058 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A054639.P8465653854777585876

/-! ## A054639.P5291581122803359240

`eq[A026741(n), A302141(n)]`
-/

namespace A054639.P5291581122803359240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302141 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A054639.P5291581122803359240

/-! ## A054639.P12406314311029693683

`eq[A225058(n), A302141(n)]`
-/

namespace A054639.P12406314311029693683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225058 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302141 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A054639.P12406314311029693683

/-! ## A054639.P12088097277383749750

`eq[A283971(n), A302141(n)]`
-/

namespace A054639.P12088097277383749750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283971 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302141 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A054639.P12088097277383749750

/-!
# A054640: a(n) is the sum of the divisors of the n-th primorial: a(n) = A000203(A002110(n)).

The programs for A054640, the canonical program `A054640.P5644575553481038270` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054640 has offset 0).

The definition of A054640 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A002110(n))` (program `A054640.P5644575553481038270`, by `A054640.P5644575553481038270.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A054640.P16055093324299340109

`a(n-1)*A008864(n)` with `a(0)=1`
-/

namespace A054640.P16055093324299340109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A008864 n

end

end A054640.P16055093324299340109

namespace A054640

/-- `a(n-1)*A008864(n)` -/
def P16055093324299340109.Spec : Prop :=
  ∀ n, P16055093324299340109.a n = A054640 n

end A054640

/-! ## A054640.P5644575553481038270

`A000203(A002110(n))`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054640

/-- `A000203(A002110(n))` -/
def P5644575553481038270.Spec : Prop :=
  ∀ n, P5644575553481038270.a n = A054640 n

theorem P5644575553481038270.correct : P5644575553481038270.Spec := by
  intro n
  simp only [A054640]

end A054640

/-! ## A054640.P2850666436025532729

`∏[record[∑{p}[n, #]+1]]`
-/

namespace A054640.P2850666436025532729
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A054640.P2850666436025532729

namespace A054640

/-- `∏[record[∑{p}[n, #]+1]]` -/
def P2850666436025532729.Spec : Prop :=
  ∀ n, (P2850666436025532729.a n : ℤ) = A054640 n

end A054640

/-! ## A054640.P3204951651101288048

`∏[eq[n-1, ∑{p}[1-n, #]]]`
-/

namespace A054640.P3204951651101288048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n).natAbs, p

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A054640.P3204951651101288048

namespace A054640

/-- `∏[eq[n-1, ∑{p}[1-n, #]]]` -/
def P3204951651101288048.Spec : Prop :=
  ∀ n, (P3204951651101288048.a n : ℤ) = A054640 n

end A054640

/-! ## A054640.P6202996532746241166

`(1+record[∑{p}[n, #]])*a(n-1)` with `a(0)=1`
-/

namespace A054640.P6202996532746241166
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) * a (n - 1)

end

end A054640.P6202996532746241166

namespace A054640

/-- `(1+record[∑{p}[n, #]])*a(n-1)` -/
def P6202996532746241166.Spec : Prop :=
  ∀ n, (P6202996532746241166.a n : ℤ) = A054640 n

end A054640

/-! ## A054640.P15836506493163704851

`∑[A339360(n)]`
-/

namespace A054640.P15836506493163704851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339360 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054640.P15836506493163704851

namespace A054640

/-- `∑[A339360(n)]` -/
def P15836506493163704851.Spec : Prop :=
  ∀ n, P15836506493163704851.a n = A054640 n

end A054640

/-! ## A054640.P4091562919981852661

`∏[A299763(n+1)]`
-/

namespace A054640.P4091562919981852661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A054640.P4091562919981852661

namespace A054640

/-- `∏[A299763(n+1)]` -/
def P4091562919981852661.Spec : Prop :=
  ∀ n, P4091562919981852661.a n = A054640 n

end A054640

/-! ## A054640.P11809402660112957447

`∏[A028815(n)]/2`
-/

namespace A054640.P11809402660112957447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A054640.P11809402660112957447

namespace A054640

/-- `∏[A028815(n)]/2` -/
def P11809402660112957447.Spec : Prop :=
  ∀ n, P11809402660112957447.a n = (A054640 n : ℚ)

end A054640

/-! ## A054640.P6037907224351838393

`record[A337203(n+1)]`
-/

namespace A054640.P6037907224351838393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054640.P6037907224351838393

namespace A054640

/-- `record[A337203(n+1)]` -/
def P6037907224351838393.Spec : Prop :=
  ∀ n, P6037907224351838393.a n = A054640 n

end A054640

/-! ## A054640.P12248990085511003607

`∏[record[A074372(n+1)]]`
-/

namespace A054640.P12248990085511003607
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074372 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A054640.P12248990085511003607

namespace A054640

/-- `∏[record[A074372(n+1)]]` -/
def P12248990085511003607.Spec : Prop :=
  ∀ n, P12248990085511003607.a n = A054640 n

end A054640

/-!
# A054641: GCD of divisor-sum of primorials and primorials itself: a(n) = gcd(A002110(n), A000203(A002110(n))).

The programs for A054641, the canonical program `A054641.P4566716067980896768` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054641 has offset 1).

The definition of A054641 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 190 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054641.P4566716067980896768

`lcm(a(n-1), A023509(n+1))` with `a(0)=1, a(1)=6`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A054641

/-- `lcm(a(n-1), A023509(n+1))` -/
def P4566716067980896768.Spec : Prop :=
  ∀ n, (P4566716067980896768.a n : ℤ) = A054641 (n + 1)

theorem P4566716067980896768.correct : P4566716067980896768.Spec := by
  intro n
  simp only [A054641, Nat.add_sub_cancel]

end A054641

/-! ## A054641.P4650980124886868625

`A002110(n+1)/A236436(n+2)`
-/

namespace A054641.P4650980124886868625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (n + 1) : ℚ) / (A236436 (n + 2) : ℚ)

end

end A054641.P4650980124886868625

namespace A054641

/-- `A002110(n+1)/A236436(n+2)` -/
def P4650980124886868625.Spec : Prop :=
  ∀ n, P4650980124886868625.a n = (A054641 (n + 1) : ℚ)

end A054641

/-! ## A054641.P6548619757605074181

`A054640(n+1)/A236435(n+2)`
-/

namespace A054641.P6548619757605074181
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054640 (n + 1) : ℚ) / (A236435 (n + 2) : ℚ)

end

end A054641.P6548619757605074181

namespace A054641

/-- `A054640(n+1)/A236435(n+2)` -/
def P6548619757605074181.Spec : Prop :=
  ∀ n, P6548619757605074181.a n = (A054641 (n + 1) : ℚ)

end A054641

/-! ## A054641.P5146952160676475615

`gcd(A002110(n+1), A054640(n+1))`
-/

namespace A054641.P5146952160676475615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002110 (n + 1)) (A054640 (n + 1))

end

end A054641.P5146952160676475615

namespace A054641

/-- `gcd(A002110(n+1), A054640(n+1))` -/
def P5146952160676475615.Spec : Prop :=
  ∀ n, (P5146952160676475615.a n : ℤ) = A054641 (n + 1)

end A054641

/-! ## A054641.P4367100763701942329

`gcd(A074107(n+1), A074107(n+2))`
-/

namespace A054641.P4367100763701942329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A074107 (n + 1)) (A074107 (n + 2))

end

end A054641.P4367100763701942329

namespace A054641

/-- `gcd(A074107(n+1), A074107(n+2))` -/
def P4367100763701942329.Spec : Prop :=
  ∀ n, (P4367100763701942329.a n : ℤ) = A054641 (n + 1)

end A054641

/-!
# A054642: Distinct values of GCD of divisor sum of primorials and primorial itself: gcd(A002110(n), A000203(A002110(n))).

The programs for A054642, there is no canonical definition to state claims against.
-/

/-! ## A054642.P723509820716632416

`record[A054641(((n+1)/2^val(n+1, 2)+1)/2)]`
-/

namespace A054642.P723509820716632416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (SequenceMachineLib.roundAway (((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ) + 1) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P723509820716632416

/-! ## A054642.P18176966333318405638

`record[A054641(A019303(n))]`
-/

namespace A054642.P18176966333318405638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (A019303 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P18176966333318405638

/-! ## A054642.P14404867535797090544

`record[A054641(A003602(1+n))]`
-/

namespace A054642.P14404867535797090544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (A003602 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P14404867535797090544

/-! ## A054642.P14001089588275922039

`record[A054641(A027750(1+n))]`
-/

namespace A054642.P14001089588275922039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (A027750 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P14001089588275922039

/-! ## A054642.P7662362231540977145

`record[A054641(A162306(n+1))]`
-/

namespace A054642.P7662362231540977145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (A162306 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P7662362231540977145

/-! ## A054642.P11854428296367037722

`record[A054641(A332864(1+n))]`
-/

namespace A054642.P11854428296367037722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (A332864 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P11854428296367037722

/-! ## A054642.P17973667233552374416

`record[A054641(A334081(n+1))]`
-/

namespace A054642.P17973667233552374416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (A334081 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P17973667233552374416

/-! ## A054642.P7479955122189146866

`record[A054641(A325466(row(n))+n)]`
-/

namespace A054642.P7479955122189146866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054641 (A325466 (SequenceMachineLib.triRow n) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P7479955122189146866

/-! ## A054642.P4818390890905475216

`∏[A236388(n+1)]^A178334(n)`
-/

namespace A054642.P4818390890905475216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236388 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) ^ (A178334 n : ℤ)

end

end A054642.P4818390890905475216

/-! ## A054642.P12764204559678742553

`record[A054641(n+1)%A054641(n+2)]`
-/

namespace A054642.P12764204559678742553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A054641 (n + 1)) (A054641 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054642.P12764204559678742553

/-!
# A054643: Primes prime(n) such that prime(n) + prime(n+1) + prime(n+2) == 0 (mod 3).

The programs for A054643, there is no canonical definition to state claims against.
-/

/-! ## A054643.P17062052290370334804

`A000040(A075541(1+n))`
-/

namespace A054643.P17062052290370334804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A075541 (1 + n)).toNat

end

end A054643.P17062052290370334804

/-! ## A054643.P8618062609612991681

`A006093(A075541(n+1))+1`
-/

namespace A054643.P8618062609612991681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A075541 (n + 1)).toNat + 1

end

end A054643.P8618062609612991681

/-! ## A054643.P11420682716287375453

`A008578(1+A075541(n+1))`
-/

namespace A054643.P11420682716287375453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + A075541 (n + 1)).toNat

end

end A054643.P11420682716287375453

/-! ## A054643.P18232204783087613322

`A182986(A075541(1+n)+1)`
-/

namespace A054643.P18232204783087613322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (A075541 (1 + n) + 1).toNat

end

end A054643.P18232204783087613322

/-! ## A054643.P5757180983454256733

`A065091(A075541(n+1)-1)`
-/

namespace A054643.P5757180983454256733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A075541 (n + 1) - 1).toNat

end

end A054643.P5757180983454256733

/-! ## A054643.P3742598802331833007

`A158611(A075541(n+1)+2)`
-/

namespace A054643.P3742598802331833007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (A075541 (n + 1) + 2).toNat

end

end A054643.P3742598802331833007

/-! ## A054643.P15271511531449504390

`∑{d}[A075541(n+1), A007444(#)]`
-/

namespace A054643.P15271511531449504390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A007444 d

end

end A054643.P15271511531449504390

/-! ## A054643.P16655827014839776240

`A006005(gcd(n, n+1)*A075541(n+1))`
-/

namespace A054643.P16655827014839776240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 ((Nat.gcd n (n + 1) : ℤ) * A075541 (n + 1)).toNat

end

end A054643.P16655827014839776240

/-! ## A054643.P14003688479870506999

`A073846(2*A075541(n+1))`
-/

namespace A054643.P14003688479870506999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A075541 (n + 1)).toNat

end

end A054643.P14003688479870506999

/-!
# A054644: Number of labeled pure 2-complexes on n nodes with 3 2-simplexes.

The programs for A054644, the canonical program `A054644.P4714509299412680084` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054644 has offset 4).

The definition of A054644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054644.P4714509299412680084

`C(C(n+4, 3), 3)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054644

/-- `C(C(n+4, 3), 3)` -/
def P4714509299412680084.Spec : Prop :=
  ∀ n, (P4714509299412680084.a n : ℤ) = A054644 (n + 4)

theorem P4714509299412680084.correct : P4714509299412680084.Spec := by
  intro n
  simp only [A054644, Nat.add_sub_cancel]

end A054644

/-! ## A054644.P192596387990777406

`ogf((4+80x+120x^2+65x^3+10x^4+x^5)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`
-/

namespace A054644.P192596387990777406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 80, 120, 65, 10, 1] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] n

end

end A054644.P192596387990777406

namespace A054644

/-- `ogf((4+80x+120x^2+65x^3+10x^4+x^5)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P192596387990777406.Spec : Prop :=
  ∀ n, P192596387990777406.a n = A054644 (n + 4)

end A054644

/-! ## A054644.P17973567228351048287

`C(A062748(n)+1, 3)`
-/

namespace A054644.P17973567228351048287
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A062748 n + 1).toNat 3

end

end A054644.P17973567228351048287

namespace A054644

/-- `C(A062748(n)+1, 3)` -/
def P17973567228351048287.Spec : Prop :=
  ∀ n, (P17973567228351048287.a n : ℤ) = A054644 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17973567228351048287.correct : P17973567228351048287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054644] [A054644.P17973567228351048287.a, A054644.P4714509299412680084.a] [A062748, A062748.P14956383250975312494.a, A000292, A000292.P18322089543142633594.a]

end A054644

/-! ## A054644.P9211038167591626989

`C(A092286(n)+4, 3)`
-/

namespace A054644.P9211038167591626989
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A092286 n + 4).toNat 3

end

end A054644.P9211038167591626989

namespace A054644

/-- `C(A092286(n)+4, 3)` -/
def P9211038167591626989.Spec : Prop :=
  ∀ n, (P9211038167591626989.a n : ℤ) = A054644 (n + 4)

end A054644

/-! ## A054644.P4547035714630992569

`C(A000292(n+2), 3)`
-/

namespace A054644.P4547035714630992569
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000292 (n + 2)).toNat 3

end

end A054644.P4547035714630992569

namespace A054644

/-- `C(A000292(n+2), 3)` -/
def P4547035714630992569.Spec : Prop :=
  ∀ n, (P4547035714630992569.a n : ℤ) = A054644 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4547035714630992569.correct : P4547035714630992569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054644] [A054644.P4547035714630992569.a, A054644.P4714509299412680084.a] [A000292, A000292.P18322089543142633594.a]

end A054644

/-! ## A054644.P5781373195023702725

`C(Δ[A063258(n)-A062748(n)], 3)`
-/

namespace A054644.P5781373195023702725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063258 n - A062748 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (f1 (n + 1) - f1 n).toNat 3

end

end A054644.P5781373195023702725

namespace A054644

/-- `C(Δ[A063258(n)-A062748(n)], 3)` -/
def P5781373195023702725.Spec : Prop :=
  ∀ n, (P5781373195023702725.a n : ℤ) = A054644 (n + 4)

end A054644

/-! ## A054644.P12528132704093186972

`A140236(n+2)-A000292(n+2)²`
-/

namespace A054644.P12528132704093186972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140236 (n + 2) - A000292 (n + 2) ^ 2

end

end A054644.P12528132704093186972

namespace A054644

/-- `A140236(n+2)-A000292(n+2)²` -/
def P12528132704093186972.Spec : Prop :=
  ∀ n, P12528132704093186972.a n = A054644 (n + 4)

end A054644

/-! ## A054644.P6829847177345765163

`C(A007318(Δ[A264443(n)]), 3)`
-/

namespace A054644.P6829847177345765163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007318 (f1 (n + 1) - f1 n).toNat).toNat 3

end

end A054644.P6829847177345765163

namespace A054644

/-- `C(A007318(Δ[A264443(n)]), 3)` -/
def P6829847177345765163.Spec : Prop :=
  ∀ n, (P6829847177345765163.a n : ℤ) = A054644 (n + 4)

end A054644

/-!
# A054646: Smallest number to give 2^(2n) in a hailstone (or 3x + 1) sequence.

The programs for A054646, there is no canonical definition to state claims against.
-/

/-! ## A054646.P13697788723946698731

`A347668(comp[A091840(n+1)]+1)`
-/

namespace A054646.P13697788723946698731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091840 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347668 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A054646.P13697788723946698731

/-! ## A054646.P11347924535673355124

`record[A347668(A302785(2*n+1)+1)]`
-/

namespace A054646.P11347924535673355124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347668 (A302785 (2 * n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054646.P11347924535673355124

/-! ## A054646.P18258801516102126712

`A010120(A130773(n))`
-/

namespace A054646.P18258801516102126712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010120 (A130773 n).toNat

end

end A054646.P18258801516102126712

/-! ## A054646.P10742305791941848213

`A231610(A163300(n+1))`
-/

namespace A054646.P10742305791941848213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231610 (A163300 (n + 1)).toNat

end

end A054646.P10742305791941848213

/-! ## A054646.P241999677712955419

`A010120(2*n+1)-A209229(2*n+1)`
-/

namespace A054646.P241999677712955419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010120 (2 * n + 1) - A209229 (2 * n + 1)

end

end A054646.P241999677712955419

/-!
# A054650: Nearest integer to 2^(n-1)/n.

The programs for A054650, the canonical program `A054650.P7660162796065328419` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054650 has offset 1).

The definition of A054650 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054650.P7660162796065328419

`floor(2^n/(n+1)+1/2)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054650

/-- `floor(2^n/(n+1)+1/2)` -/
def P7660162796065328419.Spec : Prop :=
  ∀ n, P7660162796065328419.a n = A054650 (n + 1)

theorem P7660162796065328419.correct : P7660162796065328419.Spec := by
  intro n
  simp only [A054650, Nat.add_sub_cancel]

end A054650

/-! ## A054650.P3863475368236422818

`round(∏[(a(n-1)*n+2)/(n+1)])` with `a(0)=1, a(1)=1`
-/

namespace A054650.P3863475368236422818
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  (f1 (n - 1) * (n : ℚ) + 2) / (n + 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A054650.P3863475368236422818

namespace A054650

/-- `round(∏[(a(n-1)*n+2)/(n+1)])` -/
def P3863475368236422818.Spec : Prop :=
  ∀ n, P3863475368236422818.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P4931607536438568432

`A323547(n+1)+A006788(n+1)`
-/

namespace A054650.P4931607536438568432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323547 (n + 1) + A006788 (n + 1)

end

end A054650.P4931607536438568432

namespace A054650

/-- `A323547(n+1)+A006788(n+1)` -/
def P4931607536438568432.Spec : Prop :=
  ∀ n, P4931607536438568432.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P8502669206668947500

`ceil(A000799(n+1)/2)`
-/

namespace A054650.P8502669206668947500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000799 (n + 1) : ℚ) / 2⌉

end

end A054650.P8502669206668947500

namespace A054650

/-- `ceil(A000799(n+1)/2)` -/
def P8502669206668947500.Spec : Prop :=
  ∀ n, P8502669206668947500.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P4232484773729213159

`ceil(A082482(n+1)/2)`
-/

namespace A054650.P4232484773729213159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A082482 (n + 1) : ℚ) / 2⌉

end

end A054650.P4232484773729213159

namespace A054650

/-- `ceil(A082482(n+1)/2)` -/
def P4232484773729213159.Spec : Prop :=
  ∀ n, P4232484773729213159.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P18171780600586478527

`A000799(n+1)-A006788(n+1)`
-/

namespace A054650.P18171780600586478527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000799 (n + 1) - A006788 (n + 1)

end

end A054650.P18171780600586478527

namespace A054650

/-- `A000799(n+1)-A006788(n+1)` -/
def P18171780600586478527.Spec : Prop :=
  ∀ n, P18171780600586478527.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P13267706864988004117

`A053638(n+1)-A053637(n+1)`
-/

namespace A054650.P13267706864988004117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053638 (n + 1) - A053637 (n + 1)

end

end A054650.P13267706864988004117

namespace A054650

/-- `A053638(n+1)-A053637(n+1)` -/
def P13267706864988004117.Spec : Prop :=
  ∀ n, P13267706864988004117.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P311792954075437247

`A082482(n+1)+1-A053637(n+1)`
-/

namespace A054650.P311792954075437247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082482 (n + 1) + (1 - A053637 (n + 1))

end

end A054650.P311792954075437247

namespace A054650

/-- `A082482(n+1)+1-A053637(n+1)` -/
def P311792954075437247.Spec : Prop :=
  ∀ n, P311792954075437247.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P6167266512282209737

`ceil(A084174(n)/(n+1))`
-/

namespace A054650.P6167266512282209737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A084174 n : ℚ) / (n + 1 : ℚ)⌉

end

end A054650.P6167266512282209737

namespace A054650

/-- `ceil(A084174(n)/(n+1))` -/
def P6167266512282209737.Spec : Prop :=
  ∀ n, P6167266512282209737.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P285202486484072420

`round(A000295(n)/(n+1))+1`
-/

namespace A054650.P285202486484072420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000295 n : ℚ) / (n + 1 : ℚ)) + 1

end

end A054650.P285202486484072420

namespace A054650

/-- `round(A000295(n)/(n+1))+1` -/
def P285202486484072420.Spec : Prop :=
  ∀ n, P285202486484072420.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P11274290974260317084

`round(∑[A011782(n)-1]/(n+1))+1`
-/

namespace A054650.P11274290974260317084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 1 : ℚ)) + 1

end

end A054650.P11274290974260317084

namespace A054650

/-- `round(∑[A011782(n)-1]/(n+1))+1` -/
def P11274290974260317084.Spec : Prop :=
  ∀ n, P11274290974260317084.a n = A054650 (n + 1)

end A054650

/-! ## A054650.P13102844729633017887

`floor(∑[A000225(n)]/(2*(n+1)))+1`
-/

namespace A054650.P13102844729633017887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (2 * (n + 1) : ℚ)⌋ + 1

end

end A054650.P13102844729633017887

namespace A054650

/-- `floor(∑[A000225(n)]/(2*(n+1)))+1` -/
def P13102844729633017887.Spec : Prop :=
  ∀ n, P13102844729633017887.a n = A054650 (n + 1)

end A054650

/-!
# A054651: Triangle T(n,k) read by rows giving coefficients in expansion of n! * Sum_{i=0..n} C(x,i) in descending powers of x.

The programs for A054651, the canonical program `A054651.P9571504865850786529` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054651 has offset 0).

The definition of A054651 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2486 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054651.P9571504865850786529

`A190782(A002378(n)%A080036(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A054651

/-- `A190782(A002378(n)%A080036(n))` -/
def P9571504865850786529.Spec : Prop :=
  ∀ n, P9571504865850786529.a n = A054651 n

theorem P9571504865850786529.correct : P9571504865850786529.Spec := by
  intro n
  simp only [A054651]

end A054651

/-! ## A054651.P18288193743764391611

`A190782(A061579(n))`
-/

namespace A054651.P18288193743764391611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190782 (A061579 n).toNat

end

end A054651.P18288193743764391611

namespace A054651

/-- `A190782(A061579(n))` -/
def P18288193743764391611.Spec : Prop :=
  ∀ n, P18288193743764391611.a n = A054651 n

end A054651

/-!
# A054652: Number of acyclic orientations of the Hamming graph (K_2) x (K_n).

The programs for A054652, the canonical program `A054652.P17368560212762667573` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054652 has offset 0).

The definition of A054652 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054652.P9071772350357891133

`n!*∑{#}[n, n!/#!*C(n, #)]`
-/

namespace A054652.P9071772350357891133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ) * (Nat.choose n k : ℚ))

end

end A054652.P9071772350357891133

namespace A054652

/-- `n!*∑{#}[n, n!/#!*C(n, #)]` -/
def P9071772350357891133.Spec : Prop :=
  ∀ n, P9071772350357891133.a n = (A054652 n : ℚ)

end A054652

/-! ## A054652.P17368560212762667573

`n!*A002720(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A054652

/-- `n!*A002720(n)` -/
def P17368560212762667573.Spec : Prop :=
  ∀ n, P17368560212762667573.a n = A054652 n

theorem P17368560212762667573.correct : P17368560212762667573.Spec := by
  intro n
  simp only [A054652]

end A054652

/-! ## A054652.P17701351120273701364

`n!*∑{#}[n, C(n, #)²*#!]`
-/

namespace A054652.P17701351120273701364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n * (∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 * Nat.factorial k)

end

end A054652.P17701351120273701364

namespace A054652

/-- `n!*∑{#}[n, C(n, #)²*#!]` -/
def P17701351120273701364.Spec : Prop :=
  ∀ n, (P17701351120273701364.a n : ℤ) = A054652 n

end A054652

/-! ## A054652.P8987930398190635368

`n!*∑{#}[n, C(n, #)*n!/#!]`
-/

namespace A054652.P8987930398190635368
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * Nat.factorial n : ℚ) / (Nat.factorial k : ℚ))

end

end A054652.P8987930398190635368

namespace A054652

/-- `n!*∑{#}[n, C(n, #)*n!/#!]` -/
def P8987930398190635368.Spec : Prop :=
  ∀ n, P8987930398190635368.a n = (A054652 n : ℚ)

end A054652

/-! ## A054652.P1226371138995752311

`(A097662(n)+1)*n!`
-/

namespace A054652.P1226371138995752311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A097662 n + 1) * (Nat.factorial n : ℤ)

end

end A054652.P1226371138995752311

namespace A054652

/-- `(A097662(n)+1)*n!` -/
def P1226371138995752311.Spec : Prop :=
  ∀ n, P1226371138995752311.a n = A054652 n

/-- Found by the tactic `unfold_references`. -/
theorem P1226371138995752311.correct : P1226371138995752311.Spec := by
  intro n
  simp only [A054652, Nat.add_sub_cancel, A054652.P1226371138995752311.a, A054652.P17368560212762667573.a, A002720, A002720.P9188981106848597072.a, A097662, A097662.P16094723525980984548.a, A000262, A000262.P5795723230427946542.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054652

/-!
# A054654: Triangle of Stirling numbers of 1st kind, S(n, n-k), n >= 0, 0 <= k <= n.

The programs for A054654, the canonical program `A054654.P6959460276008964455` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054654 has offset 0).

The definition of A054654 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2618 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054654.P6959460276008964455

`(1-row(n))*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054654

/-- `(1-row(n))*T(n-1,k-1)+T(n-1,k)` -/
def P6959460276008964455.Spec : Prop :=
  ∀ n, P6959460276008964455.a n = A054654 n

theorem P6959460276008964455.correct : P6959460276008964455.Spec := by
  intro n
  simp only [A054654]

end A054654

/-! ## A054654.P850134799525068209

`T(n-1,k)-(row(n)-1)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A054654.P850134799525068209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n - ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUpLeft a n

end

end A054654.P850134799525068209

namespace A054654

/-- `T(n-1,k)-(row(n)-1)*T(n-1,k-1)` -/
def P850134799525068209.Spec : Prop :=
  ∀ n, P850134799525068209.a n = A054654 n

end A054654

/-! ## A054654.P9685772236290287049

`A154843(n)-A048994(n)`
-/

namespace A054654.P9685772236290287049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154843 n - A048994 n

end

end A054654.P9685772236290287049

namespace A054654

/-- `A154843(n)-A048994(n)` -/
def P9685772236290287049.Spec : Prop :=
  ∀ n, P9685772236290287049.a n = A054654 n

/-- Found by the tactic `unfold_references`. -/
theorem P9685772236290287049.correct : P9685772236290287049.Spec := by
  intro n
  simp only [A054654, Nat.add_sub_cancel, A054654.P9685772236290287049.a, A054654.P6959460276008964455.a, A048994, A048994.P2240706540147266846.a, A154843, A154843.P571972679650347175.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A054654

/-! ## A054654.P5271088875487324003

`A048994(∑[char[∑[n]]]²-(n+1))`
-/

namespace A054654.P5271088875487324003
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048994 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A054654.P5271088875487324003

namespace A054654

/-- `A048994(∑[char[∑[n]]]²-(n+1))` -/
def P5271088875487324003.Spec : Prop :=
  ∀ n, P5271088875487324003.a n = A054654 n

end A054654

/-! ## A054654.P2970741438320380291

`A048994(A038722(n+2))+A000007(n)`
-/

namespace A054654.P2970741438320380291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048994 (A038722 (n + 2)).toNat + A000007 n

end

end A054654.P2970741438320380291

namespace A054654

/-- `A048994(A038722(n+2))+A000007(n)` -/
def P2970741438320380291.Spec : Prop :=
  ∀ n, P2970741438320380291.a n = A054654 n

end A054654

/-! ## A054654.P12373119885050360361

`A158471(n)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A054654.P12373119885050360361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A158471 n + a (n - 1)

end

end A054654.P12373119885050360361

namespace A054654

/-- `A158471(n)+a(n-1)` -/
def P12373119885050360361.Spec : Prop :=
  ∀ n, P12373119885050360361.a n = A054654 n

end A054654

/-!
# A054656: Number of primes <= n which do not appear in any partitions of n into distinct primes.

The programs for A054656, there is no canonical definition to state claims against.
-/

/-! ## A054656.P16812372919515788641

`A292377(A112032(n+1)*A188298(n+1))`
-/

namespace A054656.P16812372919515788641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292377 (A112032 (n + 1) * A188298 (n + 1)).toNat

end

end A054656.P16812372919515788641

/-! ## A054656.P5860647452571868340

`A194291(A000079(n))%A005041(n)`
-/

namespace A054656.P5860647452571868340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A194291 (A000079 n).toNat) (A005041 n)

end

end A054656.P5860647452571868340

/-! ## A054656.P17593383760042695727

`A194291(A112032(2*n+1))%A005041(n)`
-/

namespace A054656.P17593383760042695727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A194291 (A112032 (2 * n + 1)).toNat) (A005041 n)

end

end A054656.P17593383760042695727

/-! ## A054656.P15367523796094486139

`A332898(lt[A332889(n+3), A332887(3*n+4)])`
-/

namespace A054656.P15367523796094486139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332889 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332887 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332898 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A054656.P15367523796094486139

/-!
# A054657: Number of leaves on the rooted tree of height n constructed by the following rule. Assign weight 1 to the single node at height 1. At each node of weight w at height k>0, branch to nodes at height k+1 as follows: one node of weight 1 and a node of weight d+1 if d divides w.

The programs for A054657, there is no canonical definition to state claims against.
-/

/-! ## A054657.P9222231593875053261

`A123108(A291019(n)+A000930(n))`
-/

namespace A054657.P9222231593875053261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A291019 n + A000930 n).toNat

end

end A054657.P9222231593875053261

/-! ## A054657.P7384879904364844573

`A091972(A340824(n+2))`
-/

namespace A054657.P7384879904364844573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091972 (A340824 (n + 2)).toNat

end

end A054657.P7384879904364844573

/-! ## A054657.P3173906671635797150

`A127757(A008776(n))-A002620(n)`
-/

namespace A054657.P3173906671635797150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127757 (A008776 n).toNat - A002620 n

end

end A054657.P3173906671635797150

/-!
# A054658: Primes beginning 1, 3, 7, 9 whose reversals are nonprimes.

The programs for A054658, there is no canonical definition to state claims against.
-/

/-! ## A054658.P6718985095166033988

`∩[A076056(n+1), A082768(n+1)]`
-/

namespace A054658.P6718985095166033988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076056 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A054658.P6718985095166033988

/-! ## A054658.P7642144218228471805

`∩[A045707(n+1), A151768(n+1)]`
-/

namespace A054658.P7642144218228471805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045707 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151768 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A054658.P7642144218228471805

/-! ## A054658.P11693855256273394992

`∩[A151768(n+1), A206287(n+1)]`
-/

namespace A054658.P11693855256273394992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206287 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A054658.P11693855256273394992

/-! ## A054658.P10104646143925939645

`∩[A151768(n+1), A306661(n+1)]`
-/

namespace A054658.P10104646143925939645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151768 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306661 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A054658.P10104646143925939645

/-!
# A054659: Increasing sequence with no repeating digits and no digits shared with previous term.

The programs for A054659, there is no canonical definition to state claims against.
-/

/-! ## A054659.P1144429176729826411

`eq[A217657(n), A326075(A207242(n+1))]`
-/

namespace A054659.P1144429176729826411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217657 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326075 (A207242 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A054659.P1144429176729826411

/-! ## A054659.P5079543658973288782

`lt[A356850(n+1), 14]`
-/

namespace A054659.P5079543658973288782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356850 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A054659.P5079543658973288782

/-! ## A054659.P3642016331715754499

`lt[A094339(round(acot(n)+n)), 13]`
-/

namespace A054659.P3642016331715754499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094339 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A054659.P3642016331715754499

/-! ## A054659.P2127852571559876973

`lt[A094339(round(sqrt(n²+1))), 13]`
-/

namespace A054659.P2127852571559876973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094339 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A054659.P2127852571559876973

/-! ## A054659.P1553088760508314032

`lt[A004184(A001996(n)), 11]`
-/

namespace A054659.P1553088760508314032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004184 (A001996 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A054659.P1553088760508314032

/-!
# A054660: Number of monic irreducible polynomials over GF(4) of degree n with fixed nonzero trace.

The programs for A054660, the canonical program `A054660.P3114102110537347178` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054660 has offset 1).

The definition of A054660 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A000048, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A054660.P3114102110537347178

`A000048(2*(n+1))`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054660

/-- `A000048(2*(n+1))` -/
def P3114102110537347178.Spec : Prop :=
  ∀ n, P3114102110537347178.a n = A054660 (n + 1)

theorem P3114102110537347178.correct : P3114102110537347178.Spec := by
  intro n
  simp only [A054660, Nat.add_sub_cancel]

end A054660

/-! ## A054660.P4147435100164379755

`A074033(n+1)+A074034(n+1)+2*A074035(n+1)`
-/

namespace A054660.P4147435100164379755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074033 (n + 1) + A074034 (n + 1) + 2 * A074035 (n + 1)

end

end A054660.P4147435100164379755

namespace A054660

/-- `A074033(n+1)+A074034(n+1)+2*A074035(n+1)` -/
def P4147435100164379755.Spec : Prop :=
  ∀ n, P4147435100164379755.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P18350916327137944981

`A074406(n+1)+A074407(n+1)+A074408(n+1)+A074409(n+1)`
-/

namespace A054660.P18350916327137944981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074406 (n + 1) + A074407 (n + 1) + A074408 (n + 1) + A074409 (n + 1)

end

end A054660.P18350916327137944981

namespace A054660

/-- `A074406(n+1)+A074407(n+1)+A074408(n+1)+A074409(n+1)` -/
def P18350916327137944981.Spec : Prop :=
  ∀ n, P18350916327137944981.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P17689983013710159044

`A300628(C(n+1, 2)+n)`
-/

namespace A054660.P17689983013710159044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300628 (Nat.choose (n + 1) 2 + n)

end

end A054660.P17689983013710159044

namespace A054660

/-- `A300628(C(n+1, 2)+n)` -/
def P17689983013710159044.Spec : Prop :=
  ∀ n, P17689983013710159044.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P18062642735800552024

`A056303(2*(n+1))`
-/

namespace A054660.P18062642735800552024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056303 (2 * (n + 1))

end

end A054660.P18062642735800552024

namespace A054660

/-- `A056303(2*(n+1))` -/
def P18062642735800552024.Spec : Prop :=
  ∀ n, P18062642735800552024.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P1822960729716914186

`A064355(2*(n+1))/2`
-/

namespace A054660.P1822960729716914186
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064355 (2 * (n + 1)) : ℚ) / 2

end

end A054660.P1822960729716914186

namespace A054660

/-- `A064355(2*(n+1))/2` -/
def P1822960729716914186.Spec : Prop :=
  ∀ n, P1822960729716914186.a n = (A054660 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1822960729716914186.correct : P1822960729716914186.Spec := by
  sequence_tactic Tactics.window7_closers_references [A054660] [A054660.P1822960729716914186.a, A054660.P3114102110537347178.a] [A000048, A000048.P377215747139853949.a, A064355, A064355.P2322137359444716457.a, A056303, A056303.P18308971732008802848.f1, A056303.P18308971732008802848.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A056295, A056295.P9438402425658344231.a, A000016, A000016.P8500875009608658723.a, A008965, A008965.P16924218572130557635.a]

end A054660

/-! ## A054660.P2682465399020837782

`∑{d}[2*n+3, A054174(#-1)]`
-/

namespace A054660.P2682465399020837782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054174 (d - 1)

end

end A054660.P2682465399020837782

namespace A054660

/-- `∑{d}[2*n+3, A054174(#-1)]` -/
def P2682465399020837782.Spec : Prop :=
  ∀ n, P2682465399020837782.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P15885158335594102731

`record[A000048(A014681(n))]`
-/

namespace A054660.P15885158335594102731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054660.P15885158335594102731

namespace A054660

/-- `record[A000048(A014681(n))]` -/
def P15885158335594102731.Spec : Prop :=
  ∀ n, P15885158335594102731.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P4665377253055488548

`record[A000048(A153733(n))]`
-/

namespace A054660.P4665377253055488548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 (A153733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054660.P4665377253055488548

namespace A054660

/-- `record[A000048(A153733(n))]` -/
def P4665377253055488548.Spec : Prop :=
  ∀ n, P4665377253055488548.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P7517273718972741790

`record[A000048(A237420(n))]`
-/

namespace A054660.P7517273718972741790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 (A237420 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054660.P7517273718972741790

namespace A054660

/-- `record[A000048(A237420(n))]` -/
def P7517273718972741790.Spec : Prop :=
  ∀ n, P7517273718972741790.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P5876949850661218674

`record[A000048(n*A102560(2*n))]`
-/

namespace A054660.P5876949850661218674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 ((n : ℤ) * A102560 (2 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054660.P5876949850661218674

namespace A054660

/-- `record[A000048(n*A102560(2*n))]` -/
def P5876949850661218674.Spec : Prop :=
  ∀ n, P5876949850661218674.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P11315797421207341675

`2*A054664(n+1)-A054661(n+1)`
-/

namespace A054660.P11315797421207341675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054664 (n + 1) - A054661 (n + 1)

end

end A054660.P11315797421207341675

namespace A054660

/-- `2*A054664(n+1)-A054661(n+1)` -/
def P11315797421207341675.Spec : Prop :=
  ∀ n, P11315797421207341675.a n = A054660 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11315797421207341675.correct : P11315797421207341675.Spec := by
  intro n
  simp only [A054660, Nat.add_sub_cancel, A054660.P11315797421207341675.a, A054660.P3114102110537347178.a, A000048, A000048.P377215747139853949.a, A054661, A054661.P5258497401606663667.a, A054664, A054664.P6000498737285423986.f1, A054664.P6000498737285423986.a, A056303, A056303.P18308971732008802848.f1, A056303.P18308971732008802848.a, A154955, A154955.P18412881232710977697.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A056295, A056295.P9438402425658344231.a, A000016, A000016.P8500875009608658723.a, A008965, A008965.P16924218572130557635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A054660

/-! ## A054660.P13541347915072551817

`A042982(2*(n+1))+A042981(2*(n+1))`
-/

namespace A054660.P13541347915072551817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042982 (2 * (n + 1)) + A042981 (2 * (n + 1))

end

end A054660.P13541347915072551817

namespace A054660

/-- `A042982(2*(n+1))+A042981(2*(n+1))` -/
def P13541347915072551817.Spec : Prop :=
  ∀ n, P13541347915072551817.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P5207350611956135890

`A045686(2*(n+1))+A045683(2*(n+1))`
-/

namespace A054660.P5207350611956135890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045686 (2 * (n + 1)) + A045683 (2 * (n + 1))

end

end A054660.P5207350611956135890

namespace A054660

/-- `A045686(2*(n+1))+A045683(2*(n+1))` -/
def P5207350611956135890.Spec : Prop :=
  ∀ n, P5207350611956135890.a n = A054660 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5207350611956135890.correct : P5207350611956135890.Spec := by
  intro n
  simp only [A054660, Nat.add_sub_cancel, A054660.P5207350611956135890.a, A054660.P3114102110537347178.a, A000048, A000048.P377215747139853949.a, A045683, A045683.P14787099194818843150.a, A045686, A045686.P11325912773679884789.a, A056303, A056303.P18308971732008802848.f1, A056303.P18308971732008802848.a, A056476, A056476.P12632563156965169968.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A056295, A056295.P9438402425658344231.a, A056481, A056481.P6036497099892352670.a, A000016, A000016.P8500875009608658723.a, A008965, A008965.P16924218572130557635.a, A028310, A028310.P18130301328277559831.a, A056463, A056463.P6786534809649954337.f1, A056463.P6786534809649954337.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A054660

/-! ## A054660.P16610027632559428784

`A074029(2*(n+1))+A042981(2*(n+1))`
-/

namespace A054660.P16610027632559428784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074029 (2 * (n + 1)) + A042981 (2 * (n + 1))

end

end A054660.P16610027632559428784

namespace A054660

/-- `A074029(2*(n+1))+A042981(2*(n+1))` -/
def P16610027632559428784.Spec : Prop :=
  ∀ n, P16610027632559428784.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P1573264495151073213

`A074030(2*(n+1))+A042982(2*(n+1))`
-/

namespace A054660.P1573264495151073213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074030 (2 * (n + 1)) + A042982 (2 * (n + 1))

end

end A054660.P1573264495151073213

namespace A054660

/-- `A074030(2*(n+1))+A042982(2*(n+1))` -/
def P1573264495151073213.Spec : Prop :=
  ∀ n, P1573264495151073213.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P13075309132476202694

`A074030(2*(n+1))+A074029(2*(n+1))`
-/

namespace A054660.P13075309132476202694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074030 (2 * (n + 1)) + A074029 (2 * (n + 1))

end

end A054660.P13075309132476202694

namespace A054660

/-- `A074030(2*(n+1))+A074029(2*(n+1))` -/
def P13075309132476202694.Spec : Prop :=
  ∀ n, P13075309132476202694.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P5970888816373577050

`A000016(2*(n+1))-A053734(2*(n+1))`
-/

namespace A054660.P5970888816373577050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000016 (2 * (n + 1)) - A053734 (2 * (n + 1))

end

end A054660.P5970888816373577050

namespace A054660

/-- `A000016(2*(n+1))-A053734(2*(n+1))` -/
def P5970888816373577050.Spec : Prop :=
  ∀ n, P5970888816373577050.a n = A054660 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5970888816373577050.correct : P5970888816373577050.Spec := by
  sequence_tactic Tactics.window7_closers_references [A054660] [A054660.P5970888816373577050.a, A054660.P3114102110537347178.a] [A000016, A000016.P8500875009608658723.a, A000048, A000048.P377215747139853949.a, A053734, A053734.P15416020590875462354.a, A011782, A011782.P7461078519819856082.a, A056303, A056303.P18308971732008802848.f1, A056303.P18308971732008802848.a, A327477, A327477.P17478202587199191785.f1, A327477.P17478202587199191785.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A056295, A056295.P9438402425658344231.a, A327471, A327471.P11969612927539878657.a, A000051, A000051.P14067217022188782580.a, A008965, A008965.P16924218572130557635.a, A133670, A133670.P8311094258728975697.f1, A133670.P8311094258728975697.a]

end A054660

/-! ## A054660.P10339160980475854322

`A059966(2*(n+1))-A051841(2*(n+1))`
-/

namespace A054660.P10339160980475854322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059966 (2 * (n + 1)) - A051841 (2 * (n + 1))

end

end A054660.P10339160980475854322

namespace A054660

/-- `A059966(2*(n+1))-A051841(2*(n+1))` -/
def P10339160980475854322.Spec : Prop :=
  ∀ n, P10339160980475854322.a n = A054660 (n + 1)

end A054660

/-! ## A054660.P10571343047364392707

`A000013(2*(n+1))-A115118(2*(n+1))`
-/

namespace A054660.P10571343047364392707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000013 (2 * (n + 1)) - A115118 (2 * (n + 1))

end

end A054660.P10571343047364392707

namespace A054660

/-- `A000013(2*(n+1))-A115118(2*(n+1))` -/
def P10571343047364392707.Spec : Prop :=
  ∀ n, P10571343047364392707.a n = A054660 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10571343047364392707.correct : P10571343047364392707.Spec := by
  intro n
  simp only [A054660, Nat.add_sub_cancel, A054660.P10571343047364392707.a, A054660.P3114102110537347178.a, A000013, A000013.P13330308426199228881.f1, A000013.P13330308426199228881.a, A000048, A000048.P377215747139853949.a, A115118, A115118.P6546194884082821130.a, A056303, A056303.P18308971732008802848.f1, A056303.P18308971732008802848.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A056295, A056295.P9438402425658344231.a, A000016, A000016.P8500875009608658723.a, A008965, A008965.P16924218572130557635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A054660

/-!
# A054661: Number of monic irreducible polynomials over GF(4) with zero trace.

The programs for A054661, the canonical program `A054661.P5258497401606663667` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054661 has offset 1).

The definition of A054661 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054661.P2009238170622857853

`A074031(n+1)+3*A074032(n+1)`
-/

namespace A054661.P2009238170622857853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074031 (n + 1) + 3 * A074032 (n + 1)

end

end A054661.P2009238170622857853

namespace A054661

/-- `A074031(n+1)+3*A074032(n+1)` -/
def P2009238170622857853.Spec : Prop :=
  ∀ n, P2009238170622857853.a n = A054661 (n + 1)

end A054661

/-! ## A054661.P4634746382510361434

`A074446(n+1)+3*A074447(n+1)`
-/

namespace A054661.P4634746382510361434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074446 (n + 1) + 3 * A074447 (n + 1)

end

end A054661.P4634746382510361434

namespace A054661

/-- `A074446(n+1)+3*A074447(n+1)` -/
def P4634746382510361434.Spec : Prop :=
  ∀ n, P4634746382510361434.a n = A054661 (n + 1)

end A054661

/-! ## A054661.P5258497401606663667

`2*A054664(n+1)-A054660(n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054661

/-- `2*A054664(n+1)-A054660(n+1)` -/
def P5258497401606663667.Spec : Prop :=
  ∀ n, P5258497401606663667.a n = A054661 (n + 1)

theorem P5258497401606663667.correct : P5258497401606663667.Spec := by
  intro n
  simp only [A054661, Nat.add_sub_cancel]

end A054661

/-! ## A054661.P8461788816398140488

`A054664(n+1)+A074447(n+1)-A074035(n+1)`
-/

namespace A054661.P8461788816398140488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054664 (n + 1) + (A074447 (n + 1) - A074035 (n + 1))

end

end A054661.P8461788816398140488

namespace A054661

/-- `A054664(n+1)+A074447(n+1)-A074035(n+1)` -/
def P8461788816398140488.Spec : Prop :=
  ∀ n, P8461788816398140488.a n = A054661 (n + 1)

end A054661

/-! ## A054661.P5377757660895054965

`A074031(n+1)+A008585(A074032(n+1))`
-/

namespace A054661.P5377757660895054965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074031 (n + 1) + A008585 (A074032 (n + 1)).toNat

end

end A054661.P5377757660895054965

namespace A054661

/-- `A074031(n+1)+A008585(A074032(n+1))` -/
def P5377757660895054965.Spec : Prop :=
  ∀ n, P5377757660895054965.a n = A054661 (n + 1)

end A054661

/-!
# A054662: Number of monic irreducible polynomials over GF(5) with fixed nonzero trace.

The programs for A054662, the canonical program `A054662.P6894399393543799590` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054662 has offset 1).

The definition of A054662 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054662.P6894399393543799590

`∑{d}[n+1, A008683(#)*A364211((n+1)/#)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A054662

/-- `∑{d}[n+1, A008683(#)*A364211((n+1)/#)]` -/
def P6894399393543799590.Spec : Prop :=
  ∀ n, P6894399393543799590.a n = A054662 (n + 1)

theorem P6894399393543799590.correct : P6894399393543799590.Spec := by
  intro n
  simp only [A054662, Nat.add_sub_cancel]

end A054662

/-! ## A054662.P6174055237585188382

`A110540(A167499(n+3))`
-/

namespace A054662.P6174055237585188382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110540 (A167499 (n + 3)).toNat

end

end A054662.P6174055237585188382

namespace A054662

/-- `A110540(A167499(n+3))` -/
def P6174055237585188382.Spec : Prop :=
  ∀ n, P6174055237585188382.a n = A054662 (n + 1)

end A054662

/-! ## A054662.P7630478962616987285

`record[A110540(A000217(n)+5)]`
-/

namespace A054662.P7630478962616987285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110540 (A000217 n + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054662.P7630478962616987285

namespace A054662

/-- `record[A110540(A000217(n)+5)]` -/
def P7630478962616987285.Spec : Prop :=
  ∀ n, P7630478962616987285.a n = A054662 (n + 1)

end A054662

/-! ## A054662.P11682076999092501824

`A131717(A054663(n+1))`
-/

namespace A054662.P11682076999092501824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131717 (A054663 (n + 1)).toNat

end

end A054662.P11682076999092501824

namespace A054662

/-- `A131717(A054663(n+1))` -/
def P11682076999092501824.Spec : Prop :=
  ∀ n, P11682076999092501824.a n = A054662 (n + 1)

end A054662

/-!
# A054663: Number of monic irreducible polynomials over GF(5) with zero trace.

The programs for A054663, there is no canonical definition to state claims against.
-/

/-! ## A054663.P4370584922868629444

`A054662(n+1)-A054656(A282917(n))`
-/

namespace A054663.P4370584922868629444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054662 (n + 1) - A054656 (A282917 n).toNat

end

end A054663.P4370584922868629444

/-! ## A054663.P13535535154396408864

`A066182(or(1, A054662(n+1)))`
-/

namespace A054663.P13535535154396408864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066182 (Int.lor 1 (A054662 (n + 1))).toNat

end

end A054663.P13535535154396408864

/-! ## A054663.P10483596430719785500

`A054662(A254960(n+1))-char[4]`
-/

namespace A054663.P10483596430719785500
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054662 (A254960 (n + 1)).toNat - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A054663.P10483596430719785500

/-! ## A054663.P13278613701419115425

`A054662(n+1)-A060862(A151054(n))`
-/

namespace A054663.P13278613701419115425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054662 (n + 1) - A060862 (A151054 n).toNat

end

end A054663.P13278613701419115425

/-!
# A054664: Number of 4-ary Lyndon words of length n with trace 0 mod 4.

The programs for A054664, the canonical program `A054664.P6000498737285423986` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054664 has offset 1).

The definition of A054664 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054664.P5520340525870376041

`A068596(n+1)+A074403(n+1)+A074404(n+1)+A074405(n+1)`
-/

namespace A054664.P5520340525870376041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068596 (n + 1) + A074403 (n + 1) + A074404 (n + 1) + A074405 (n + 1)

end

end A054664.P5520340525870376041

namespace A054664

/-- `A068596(n+1)+A074403(n+1)+A074404(n+1)+A074405(n+1)` -/
def P5520340525870376041.Spec : Prop :=
  ∀ n, P5520340525870376041.a n = A054664 (n + 1)

end A054664

/-! ## A054664.P10025638162569720235

`A074410(n+1)+A074411(n+1)+A074412(n+1)+A074413(n+1)`
-/

namespace A054664.P10025638162569720235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074410 (n + 1) + A074411 (n + 1) + A074412 (n + 1) + A074413 (n + 1)

end

end A054664.P10025638162569720235

namespace A054664

/-- `A074410(n+1)+A074411(n+1)+A074412(n+1)+A074413(n+1)` -/
def P10025638162569720235.Spec : Prop :=
  ∀ n, P10025638162569720235.a n = A054664 (n + 1)

end A054664

/-! ## A054664.P5365480499473971694

`(A054661(n+1)+A054660(n+1))/2`
-/

namespace A054664.P5365480499473971694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054661 (n + 1) + A054660 (n + 1) : ℚ) / 2

end

end A054664.P5365480499473971694

namespace A054664

/-- `(A054661(n+1)+A054660(n+1))/2` -/
def P5365480499473971694.Spec : Prop :=
  ∀ n, P5365480499473971694.a n = (A054664 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5365480499473971694.correct : P5365480499473971694.Spec := by
  intro n
  simp only [A054664, Nat.add_sub_cancel, A054664.P5365480499473971694.a, A054664.P6000498737285423986.f1, A054664.P6000498737285423986.a, A054660, A054660.P3114102110537347178.a, A054661, A054661.P5258497401606663667.a, A154955, A154955.P18412881232710977697.a, A000048, A000048.P377215747139853949.a, A056303, A056303.P18308971732008802848.f1, A056303.P18308971732008802848.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A056295, A056295.P9438402425658344231.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A054664

/-! ## A054664.P6000498737285423986

`∑{d}[n+1, A054660(#)*A154955((n+1)/#)]`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A054664

/-- `∑{d}[n+1, A054660(#)*A154955((n+1)/#)]` -/
def P6000498737285423986.Spec : Prop :=
  ∀ n, P6000498737285423986.a n = A054664 (n + 1)

theorem P6000498737285423986.correct : P6000498737285423986.Spec := by
  intro n
  simp only [A054664, Nat.add_sub_cancel]

end A054664

/-! ## A054664.P8286424130942290330

`(A054661(n+1)+record[A000048(A014681(n))])/2`
-/

namespace A054664.P8286424130942290330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 (A014681 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054661 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 2

end

end A054664.P8286424130942290330

namespace A054664

/-- `(A054661(n+1)+record[A000048(A014681(n))])/2` -/
def P8286424130942290330.Spec : Prop :=
  ∀ n, P8286424130942290330.a n = (A054664 (n + 1) : ℚ)

end A054664

/-! ## A054664.P8070875261534337947

`(A054661(n+1)+record[A000048(A153733(n))])/2`
-/

namespace A054664.P8070875261534337947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 (A153733 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054661 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 2

end

end A054664.P8070875261534337947

namespace A054664

/-- `(A054661(n+1)+record[A000048(A153733(n))])/2` -/
def P8070875261534337947.Spec : Prop :=
  ∀ n, P8070875261534337947.a n = (A054664 (n + 1) : ℚ)

end A054664

/-! ## A054664.P9848947573295674812

`(A054661(n+1)+record[A000048(A237420(n))])/2`
-/

namespace A054664.P9848947573295674812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000048 (A237420 n).toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054661 (n + 1) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 2

end

end A054664.P9848947573295674812

namespace A054664

/-- `(A054661(n+1)+record[A000048(A237420(n))])/2` -/
def P9848947573295674812.Spec : Prop :=
  ∀ n, P9848947573295674812.a n = (A054664 (n + 1) : ℚ)

end A054664

/-! ## A054664.P4574849799677679916

`A054660(n+1)-A000035(n)*A056303(n+1)`
-/

namespace A054664.P4574849799677679916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054660 (n + 1) - A000035 n * A056303 (n + 1)

end

end A054664.P4574849799677679916

namespace A054664

/-- `A054660(n+1)-A000035(n)*A056303(n+1)` -/
def P4574849799677679916.Spec : Prop :=
  ∀ n, P4574849799677679916.a n = A054664 (n + 1)

end A054664

/-!
# A054665: Number of 6-ary Lyndon words with trace 0 mod 6.

The programs for A054665, there is no canonical definition to state claims against.
-/

/-! ## A054665.P12733162549804451599

`∑{d}[n+1, A054700(#)*A154955((n+1)/#)]`
-/

namespace A054665.P12733162549804451599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054700 d * A154955 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054665.P12733162549804451599

/-! ## A054665.P16451519872196398771

`A028310(A054667(n+1)-A265017(n))`
-/

namespace A054665.P16451519872196398771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A054667 (n + 1) - A265017 n).toNat

end

end A054665.P16451519872196398771

/-! ## A054665.P7292798115762238264

`A054667(n+1)-A124762(A046211(n+1))`
-/

namespace A054665.P7292798115762238264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054667 (n + 1) - A124762 (A046211 (n + 1)).toNat

end

end A054665.P7292798115762238264

/-!
# A054666: Number of 6-ary Lyndon words with trace 1 mod 6.

The programs for A054666, there is no canonical definition to state claims against.
-/

/-! ## A054666.P16781117089312509034

`∑{d}[n+1, A054665(#)*A065333((n+1)/#)]`
-/

namespace A054666.P16781117089312509034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054665 d * A065333 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054666.P16781117089312509034

/-! ## A054666.P14808967857947160320

`∑{d}[n+1, A036987(#-1)*A054667((n+1)/#)]`
-/

namespace A054666.P14808967857947160320
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A036987 (d - 1) * A054667 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054666.P14808967857947160320

/-! ## A054666.P1081813369968801589

`A110540(A166136(n+4))`
-/

namespace A054666.P1081813369968801589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110540 (A166136 (n + 4)).toNat

end

end A054666.P1081813369968801589

/-!
# A054667: Number of 6-ary Lyndon words with trace 2 mod 6.

The programs for A054667, there is no canonical definition to state claims against.
-/

/-! ## A054667.P12084928195894110599

`∑{d}[n+1, A054666(#)*A154955((n+1)/#)]`
-/

namespace A054667.P12084928195894110599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054666 d * A154955 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A054667.P12084928195894110599

/-! ## A054667.P7833150536217517938

`A124762(A046211(n+1))+A054665(n+1)`
-/

namespace A054667.P7833150536217517938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124762 (A046211 (n + 1)).toNat + A054665 (n + 1)

end

end A054667.P7833150536217517938

/-!
# A054668: Number of distinct non-extendable sequences X={x(1),x(2),...,x(k)} where x(1)=1, the x(i)'s are distinct elements of {1,...,n} with |x(i)-x(i+1)|=1 or 2, for i=1,2,...,k.

The programs for A054668, the canonical program `A054668.P2809592471669321277` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054668 has offset 1).

The definition of A054668 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 378 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054668.P2809592471669321277

`2*a(n-1)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=16`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054668

/-- `2*a(n-1)-a(n-4)` -/
def P2809592471669321277.Spec : Prop :=
  ∀ n, P2809592471669321277.a n = A054668 (n + 1)

theorem P2809592471669321277.correct : P2809592471669321277.Spec := by
  intro n
  simp only [A054668, Nat.add_sub_cancel]

end A054668

/-! ## A054668.P9734766684608914672

`a(n-1)+a(n-2)+a(n-3)+2` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`
-/

namespace A054668.P9734766684608914672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4, 8] fun n a =>
  a (n - 1) + (a (n - 2) + a (n - 3)) + 2

end

end A054668.P9734766684608914672

namespace A054668

/-- `a(n-1)+a(n-2)+a(n-3)+2` -/
def P9734766684608914672.Spec : Prop :=
  ∀ n, (P9734766684608914672.a n : ℤ) = A054668 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9734766684608914672.correct : P9734766684608914672.Spec := by
  sequence_tactic Tactics.keepers_merged [A054668] [A054668.P9734766684608914672.a, A054668.P2809592471669321277.a] []

end A054668

/-! ## A054668.P10314298489110729340

`∑[A135491(row(C(n, 2)))]`
-/

namespace A054668.P10314298489110729340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135491 (SequenceMachineLib.triRow (Nat.choose n 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054668.P10314298489110729340

namespace A054668

/-- `∑[A135491(row(C(n, 2)))]` -/
def P10314298489110729340.Spec : Prop :=
  ∀ n, P10314298489110729340.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P3629982348130169654

`∑[A135491(abs(1-n))]-1`
-/

namespace A054668.P3629982348130169654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135491 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A054668.P3629982348130169654

namespace A054668

/-- `∑[A135491(abs(1-n))]-1` -/
def P3629982348130169654.Spec : Prop :=
  ∀ n, P3629982348130169654.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P17197375005271018940

`A135491(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A054668.P17197375005271018940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A135491 (n - 1) + a (n - 1)

end

end A054668.P17197375005271018940

namespace A054668

/-- `A135491(n-1)+a(n-1)` -/
def P17197375005271018940.Spec : Prop :=
  ∀ n, P17197375005271018940.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17197375005271018940.correct : P17197375005271018940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P17197375005271018940.a, A054668.P2809592471669321277.a] [A135491, A135491.P731866473722496995.a]

end A054668

/-! ## A054668.P7481627509680286301

`A354784(n+1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A054668.P7481627509680286301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A354784 (n + 1) + a (n - 1)

end

end A054668.P7481627509680286301

namespace A054668

/-- `A354784(n+1)+a(n-1)` -/
def P7481627509680286301.Spec : Prop :=
  ∀ n, P7481627509680286301.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7481627509680286301.correct : P7481627509680286301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P7481627509680286301.a, A054668.P2809592471669321277.a] [A354784, A354784.P12902616897900981970.a]

end A054668

/-! ## A054668.P5482340250236306756

`A000213(n+2)+1-ceil(atan(n+1))`
-/

namespace A054668.P5482340250236306756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (n + 2) + 1 - ⌈Real.arctan (n + 1 : ℝ)⌉

end

end A054668.P5482340250236306756

namespace A054668

/-- `A000213(n+2)+1-ceil(atan(n+1))` -/
def P5482340250236306756.Spec : Prop :=
  ∀ n, P5482340250236306756.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P17926965758262724134

`A288465(n)-A040000(n)`
-/

namespace A054668.P17926965758262724134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288465 n - A040000 n

end

end A054668.P17926965758262724134

namespace A054668

/-- `A288465(n)-A040000(n)` -/
def P17926965758262724134.Spec : Prop :=
  ∀ n, P17926965758262724134.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17926965758262724134.correct : P17926965758262724134.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P17926965758262724134.a, A054668.P2809592471669321277.a] [A040000, A040000.P13981935369101830614.a, A288465, A288465.P10766072589659846593.a]

end A054668

/-! ## A054668.P7387721607928093624

`record[A000213(n)-A057427(n)]`
-/

namespace A054668.P7387721607928093624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n - A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054668.P7387721607928093624

namespace A054668

/-- `record[A000213(n)-A057427(n)]` -/
def P7387721607928093624.Spec : Prop :=
  ∀ n, P7387721607928093624.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P9390162873826669156

`A057428(n)+A000213(n+2)`
-/

namespace A054668.P9390162873826669156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A000213 (n + 2)

end

end A054668.P9390162873826669156

namespace A054668

/-- `A057428(n)+A000213(n+2)` -/
def P9390162873826669156.Spec : Prop :=
  ∀ n, P9390162873826669156.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9390162873826669156.correct : P9390162873826669156.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P9390162873826669156.a, A054668.P2809592471669321277.a] [A000213, A000213.P15684087444544399495.a, A057428, A057428.P8574537373872850588.a]

end A054668

/-! ## A054668.P5885009375357887994

`A288465(n)-A036453(n+1)`
-/

namespace A054668.P5885009375357887994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288465 n - A036453 (n + 1)

end

end A054668.P5885009375357887994

namespace A054668

/-- `A288465(n)-A036453(n+1)` -/
def P5885009375357887994.Spec : Prop :=
  ∀ n, P5885009375357887994.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P2761834819995844125

`A000213(n+2)-A057427(n)`
-/

namespace A054668.P2761834819995844125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (n + 2) - A057427 n

end

end A054668.P2761834819995844125

namespace A054668

/-- `A000213(n+2)-A057427(n)` -/
def P2761834819995844125.Spec : Prop :=
  ∀ n, P2761834819995844125.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2761834819995844125.correct : P2761834819995844125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P2761834819995844125.a, A054668.P2809592471669321277.a] [A000213, A000213.P15684087444544399495.a, A057427, A057427.P17645173493419391152.a]

end A054668

/-! ## A054668.P7507032524705673738

`A000007(n)+2*A008937(n)`
-/

namespace A054668.P7507032524705673738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A008937 n

end

end A054668.P7507032524705673738

namespace A054668

/-- `A000007(n)+2*A008937(n)` -/
def P7507032524705673738.Spec : Prop :=
  ∀ n, P7507032524705673738.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7507032524705673738.correct : P7507032524705673738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P7507032524705673738.a, A054668.P2809592471669321277.a] [A000007, A000007.P6599383543502402472.a, A008937, A008937.P15076862289702076287.a]

end A054668

/-! ## A054668.P3234950502865475330

`record[A000007(n)+A000213(n)-1]`
-/

namespace A054668.P3234950502865475330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A000213 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054668.P3234950502865475330

namespace A054668

/-- `record[A000007(n)+A000213(n)-1]` -/
def P3234950502865475330.Spec : Prop :=
  ∀ n, P3234950502865475330.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P16582306605166626558

`A196700(n+1)+A000213(n)-1`
-/

namespace A054668.P16582306605166626558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196700 (n + 1) + (A000213 n - 1)

end

end A054668.P16582306605166626558

namespace A054668

/-- `A196700(n+1)+A000213(n)-1` -/
def P16582306605166626558.Spec : Prop :=
  ∀ n, P16582306605166626558.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16582306605166626558.correct : P16582306605166626558.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P16582306605166626558.a, A054668.P2809592471669321277.a] [A000213, A000213.P15684087444544399495.a, A196700, A196700.P11630074786642753787.a]

end A054668

/-! ## A054668.P2866904444198360226

`A000213(n+2)-(1-A000007(n))`
-/

namespace A054668.P2866904444198360226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (n + 2) - (1 - A000007 n)

end

end A054668.P2866904444198360226

namespace A054668

/-- `A000213(n+2)-(1-A000007(n))` -/
def P2866904444198360226.Spec : Prop :=
  ∀ n, P2866904444198360226.a n = A054668 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2866904444198360226.correct : P2866904444198360226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054668] [A054668.P2866904444198360226.a, A054668.P2809592471669321277.a] [A000007, A000007.P6599383543502402472.a, A000213, A000213.P15684087444544399495.a]

end A054668

/-! ## A054668.P9397612960539858325

`record[A000213(n)-A000040(n+1)%2]`
-/

namespace A054668.P9397612960539858325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n - Int.tmod (A000040 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054668.P9397612960539858325

namespace A054668

/-- `record[A000213(n)-A000040(n+1)%2]` -/
def P9397612960539858325.Spec : Prop :=
  ∀ n, P9397612960539858325.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P15310923993677345021

`A000213(n+2)-A040976(n+1)%2`
-/

namespace A054668.P15310923993677345021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 (n + 2) - Int.tmod (A040976 (n + 1)) 2

end

end A054668.P15310923993677345021

namespace A054668

/-- `A000213(n+2)-A040976(n+1)%2` -/
def P15310923993677345021.Spec : Prop :=
  ∀ n, P15310923993677345021.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P6947778466329388041

`record[A000213(n)-A000045(n²%(n+1))]`
-/

namespace A054668.P6947778466329388041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000213 n - A000045 (n ^ 2 % (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054668.P6947778466329388041

namespace A054668

/-- `record[A000213(n)-A000045(n²%(n+1))]` -/
def P6947778466329388041.Spec : Prop :=
  ∀ n, P6947778466329388041.a n = A054668 (n + 1)

end A054668

/-! ## A054668.P8277190229942810031

`A008937(n)+A008937(A028310(n))`
-/

namespace A054668.P8277190229942810031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008937 n + A008937 (A028310 n).toNat

end

end A054668.P8277190229942810031

namespace A054668

/-- `A008937(n)+A008937(A028310(n))` -/
def P8277190229942810031.Spec : Prop :=
  ∀ n, P8277190229942810031.a n = A054668 (n + 1)

end A054668

/-!
# A054671: Denominators of (reduced) coefficients of Laurent series for conformal mapping from exterior of unit disk onto exterior of Mandelbrot set.

The programs for A054671, there is no canonical definition to state claims against.
-/

/-! ## A054671.P13484762543743233366

`A317926(2*A299151(2*(n+2)))`
-/

namespace A054671.P13484762543743233366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317926 (2 * A299151 (2 * (n + 2))).toNat

end

end A054671.P13484762543743233366

/-! ## A054671.P7905476269062176106

`A318318(2*A299151(2*(n+2)))`
-/

namespace A054671.P7905476269062176106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318318 (2 * A299151 (2 * (n + 2))).toNat

end

end A054671.P7905476269062176106

/-!
# A054672: Nearest integer to n^tan(n).

The programs for A054672, the canonical program `A054672.P18401060244661828953` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054672 has offset 0).

The definition of A054672 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 300 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054672.P18401060244661828953

`round(n^tan(n))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054672

/-- `round(n^tan(n))` -/
def P18401060244661828953.Spec : Prop :=
  ∀ n, P18401060244661828953.a n = A054672 n

theorem P18401060244661828953.correct : P18401060244661828953.Spec := by
  intro n
  simp only [A054672]

end A054672

/-! ## A054672.P9572018952919591741

`round(n^(sin(n)/cos(n)))`
-/

namespace A054672.P9572018952919591741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) ^ (Real.sin (n : ℝ) / Real.cos (n : ℝ)))

end

end A054672.P9572018952919591741

namespace A054672

/-- `round(n^(sin(n)/cos(n)))` -/
def P9572018952919591741.Spec : Prop :=
  ∀ n, P9572018952919591741.a n = A054672 n

end A054672

/-! ## A054672.P12777546534938024052

`and(5, A115843(A130899(n+1)))`
-/

namespace A054672.P12777546534938024052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 5 (A115843 (A130899 (n + 1)).toNat)

end

end A054672.P12777546534938024052

namespace A054672

/-- `and(5, A115843(A130899(n+1)))` -/
def P12777546534938024052.Spec : Prop :=
  ∀ n, P12777546534938024052.a n = A054672 n

end A054672

/-! ## A054672.P17560085157461769070

`and(5, A110657(A077999(n)))`
-/

namespace A054672.P17560085157461769070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 5 (A110657 (A077999 n).toNat)

end

end A054672.P17560085157461769070

namespace A054672

/-- `and(5, A110657(A077999(n)))` -/
def P17560085157461769070.Spec : Prop :=
  ∀ n, P17560085157461769070.a n = A054672 n

end A054672

/-!
# A054673: Nearest integer to n^sin(n).

The programs for A054673, the canonical program `A054673.P1284292000117394101` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054673 has offset 0).

The definition of A054673 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A054673.P1284292000117394101

`round(n^sin(n))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054673

/-- `round(n^sin(n))` -/
def P1284292000117394101.Spec : Prop :=
  ∀ n, P1284292000117394101.a n = A054673 n

theorem P1284292000117394101.correct : P1284292000117394101.Spec := by
  intro n
  simp only [A054673]

end A054673

/-! ## A054673.P1608761709678584194

`round(n^(cos(n)*tan(n)))`
-/

namespace A054673.P1608761709678584194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) ^ (Real.cos (n : ℝ) * Real.tan (n : ℝ)))

end

end A054673.P1608761709678584194

namespace A054673

/-- `round(n^(cos(n)*tan(n)))` -/
def P1608761709678584194.Spec : Prop :=
  ∀ n, P1608761709678584194.a n = A054673 n

end A054673

/-! ## A054673.P4334293783825137720

`floor(n^sin(n)+1/2)`
-/

namespace A054673.P4334293783825137720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) ^ (Real.sin (n : ℝ)) + ((1 : ℚ) / 2 : ℝ)⌋

end

end A054673.P4334293783825137720

namespace A054673

/-- `floor(n^sin(n)+1/2)` -/
def P4334293783825137720.Spec : Prop :=
  ∀ n, P4334293783825137720.a n = A054673 n

end A054673

/-!
# A054674: Nearest integer to n^cos(n).

The programs for A054674, the canonical program `A054674.P963831414930043693` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054674 has offset 0).

The definition of A054674 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054674.P963831414930043693

`round(n^cos(n))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054674

/-- `round(n^cos(n))` -/
def P963831414930043693.Spec : Prop :=
  ∀ n, P963831414930043693.a n = A054674 n

theorem P963831414930043693.correct : P963831414930043693.Spec := by
  intro n
  simp only [A054674]

end A054674

/-! ## A054674.P8250879320843937943

`round(n^sin(acos(0)+n))`
-/

namespace A054674.P8250879320843937943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) ^ (Real.sin (Real.arccos (0 : ℝ) + (n : ℝ))))

end

end A054674.P8250879320843937943

namespace A054674

/-- `round(n^sin(acos(0)+n))` -/
def P8250879320843937943.Spec : Prop :=
  ∀ n, P8250879320843937943.a n = A054674 n

end A054674

/-! ## A054674.P12893816193486648205

`round(n^sin(asin(1)-n))`
-/

namespace A054674.P12893816193486648205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℝ) ^ (Real.sin (Real.arcsin (1 : ℝ) - (n : ℝ))))

end

end A054674.P12893816193486648205

namespace A054674

/-- `round(n^sin(asin(1)-n))` -/
def P12893816193486648205.Spec : Prop :=
  ∀ n, P12893816193486648205.a n = A054674 n

end A054674

/-!
# A054675: Nearest integer to tan(n)^n.

The programs for A054675, there is no canonical definition to state claims against.
-/

/-! ## A054675.P2442920758019036796

`round(tan(n)^n)`
-/

namespace A054675.P2442920758019036796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tan (n : ℝ) ^ n)

end

end A054675.P2442920758019036796

/-! ## A054675.P3917110183796664920

`round((sin(n)/cos(n))^n)`
-/

namespace A054675.P3917110183796664920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.sin (n : ℝ) / Real.cos (n : ℝ)) ^ n)

end

end A054675.P3917110183796664920

/-! ## A054675.P8715454635155862902

`round(cot(A028310(n))^A001489(n))`
-/

namespace A054675.P8715454635155862902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cot (A028310 n : ℝ) ^ (A001489 n : ℤ))

end

end A054675.P8715454635155862902

/-!
# A054676: Numerator of expected length of longest increasing subsequence of a permutation of length n.

The programs for A054676, there is no canonical definition to state claims against.
-/

/-! ## A054676.P18441262868328450900

`A003316(n+1)/A179930(A003316(n+1))`
-/

namespace A054676.P18441262868328450900
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003316 (n + 1) : ℚ) / (A179930 (A003316 (n + 1)).toNat : ℚ)

end

end A054676.P18441262868328450900

/-!
# A054677: Denominator of expected length of longest increasing subsequence of a permutation of length n.

The programs for A054677, there is no canonical definition to state claims against.
-/

/-! ## A054677.P12501473796862423400

`A000142(n+1)/A003316(n+1)*A054676(n+1)`
-/

namespace A054677.P12501473796862423400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) : ℚ) / (A003316 (n + 1) : ℚ) * (A054676 (n + 1) : ℚ)

end

end A054677.P12501473796862423400

/-! ## A054677.P2968173147547343254

`A376115(lcm(A000142(n), A130246(n+2)))`
-/

namespace A054677.P2968173147547343254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376115 (Int.lcm (A000142 n) (A130246 (n + 2)))

end

end A054677.P2968173147547343254

/-! ## A054677.P11341120641279813886

`A098361(A059456(n+1))%A110093(n+1)`
-/

namespace A054677.P11341120641279813886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A098361 (A059456 (n + 1)).toNat) (A110093 (n + 1))

end

end A054677.P11341120641279813886

/-!
# A054678: n consecutive primes differ by a multiple of 4 starting at a(n).

The programs for A054678, there is no canonical definition to state claims against.
-/

/-! ## A054678.P7035258230698299807

`A259360(A337599(n)+A077082(n+1))`
-/

namespace A054678.P7035258230698299807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259360 (A337599 n + A077082 (n + 1)).toNat

end

end A054678.P7035258230698299807

/-!
# A054679: First of n consecutive primes which differ by a multiple of 6.

The programs for A054679, there is no canonical definition to state claims against.
-/

/-! ## A054679.P4524538819772739471

`min(A057620(n+1), A057621(n+1))`
-/

namespace A054679.P4524538819772739471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A057620 (n + 1)) (A057621 (n + 1))

end

end A054679.P4524538819772739471

/-! ## A054679.P5173071547845092037

`A000040(A276414(n+1))`
-/

namespace A054679.P5173071547845092037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A276414 (n + 1)).toNat

end

end A054679.P5173071547845092037

/-! ## A054679.P15393375358000681411

`A008578(A276414(n+1)+1)`
-/

namespace A054679.P15393375358000681411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A276414 (n + 1) + 1).toNat

end

end A054679.P15393375358000681411

/-!
# A054681: Start of a run of consecutive primes of length n each ending with the same digit.

The programs for A054681, there is no canonical definition to state claims against.
-/

/-! ## A054681.P8940618586348440622

`A329594(∑[n]+1)`
-/

namespace A054681.P8940618586348440622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329594 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A054681.P8940618586348440622

/-! ## A054681.P1457030001680464660

`A359272(A167499(n+1))`
-/

namespace A054681.P1457030001680464660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359272 (A167499 (n + 1)).toNat

end

end A054681.P1457030001680464660

/-!
# A054682: a(n) = smallest prime p = prime(k) such that gcd( prime(k+1) - prime(k), prime(k+2) - prime(k+1) ) is a multiple of 2n.

The programs for A054682, there is no canonical definition to state claims against.
-/

/-! ## A054682.P8199966004745679087

`A070018(n+1)`
-/

namespace A054682.P8199966004745679087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070018 (n + 1)

end

end A054682.P8199966004745679087

/-!
# A054683: Numbers whose sum of digits is even.

The programs for A054683, the canonical program `A054683.P13281263660057652761` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054683 has offset 1).

The definition of A054683 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054683.P13386481785557639013

`∑{digits}[2*n, #]%2+2*n`
-/

namespace A054683.P13386481785557639013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum % 2 + 2 * n

end

end A054683.P13386481785557639013

namespace A054683

/-- `∑{digits}[2*n, #]%2+2*n` -/
def P13386481785557639013.Spec : Prop :=
  ∀ n, (P13386481785557639013.a n : ℤ) = A054683 (n + 1)

/-- Found by the tactic `unfold_simp`. -/
theorem P13386481785557639013.correct : P13386481785557639013.Spec := by
  intro n
  simp only [A054683, Nat.add_sub_cancel, A054683.P13386481785557639013.f1, A054683.P13386481785557639013.a, A054683.P13281263660057652761.f1, A054683.P13281263660057652761.a, SequenceMachineLib.memo_apply]
  try simp

end A054683

/-! ## A054683.P13281263660057652761

`and(1, ∑{digits}[2*n, #])+2*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054683

/-- `and(1, ∑{digits}[2*n, #])+2*n` -/
def P13281263660057652761.Spec : Prop :=
  ∀ n, (P13281263660057652761.a n : ℤ) = A054683 (n + 1)

theorem P13281263660057652761.correct : P13281263660057652761.Spec := by
  intro n
  simp only [A054683, Nat.add_sub_cancel]

end A054683

/-! ## A054683.P13609541183013361811

`and(-1, and(1, ∑{digits}[n, floor(#/5)])+n)+n`
-/

namespace A054683.P13609541183013361811
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-1) (Int.land 1 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => ⌊(x : ℚ) / 5⌋).sum + (n : ℤ)) + (n : ℤ)

end

end A054683.P13609541183013361811

namespace A054683

/-- `and(-1, and(1, ∑{digits}[n, floor(#/5)])+n)+n` -/
def P13609541183013361811.Spec : Prop :=
  ∀ n, P13609541183013361811.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P9973676904830449289

`comp[A054684(1+n)]`
-/

namespace A054683.P9973676904830449289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054684 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A054683.P9973676904830449289

namespace A054683

/-- `comp[A054684(1+n)]` -/
def P9973676904830449289.Spec : Prop :=
  ∀ n, (P9973676904830449289.a n : ℤ) = A054683 (n + 1)

end A054683

/-! ## A054683.P8210935726693287377

`xor(1, A054684(n+1))`
-/

namespace A054683.P8210935726693287377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A054684 (n + 1))

end

end A054683.P8210935726693287377

namespace A054683

/-- `xor(1, A054684(n+1))` -/
def P8210935726693287377.Spec : Prop :=
  ∀ n, P8210935726693287377.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P3372659660454444191

`eq[0, A308003(n)%2]`
-/

namespace A054683.P3372659660454444191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A308003 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054683.P3372659660454444191

namespace A054683

/-- `eq[0, A308003(n)%2]` -/
def P3372659660454444191.Spec : Prop :=
  ∀ n, (P3372659660454444191.a n : ℤ) = A054683 (n + 1)

end A054683

/-! ## A054683.P5163845166710340467

`eq[1, A059841(A171797(n))]`
-/

namespace A054683.P5163845166710340467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A171797 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054683.P5163845166710340467

namespace A054683

/-- `eq[1, A059841(A171797(n))]` -/
def P5163845166710340467.Spec : Prop :=
  ∀ n, (P5163845166710340467.a n : ℤ) = A054683 (n + 1)

end A054683

/-! ## A054683.P10052706977506768426

`lt[2, A040323(A308003(n))]`
-/

namespace A054683.P10052706977506768426
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040323 (A308003 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A054683.P10052706977506768426

namespace A054683

/-- `lt[2, A040323(A308003(n))]` -/
def P10052706977506768426.Spec : Prop :=
  ∀ n, (P10052706977506768426.a n : ℤ) = A054683 (n + 1)

end A054683

/-! ## A054683.P5276593907492304855

`A016813(n)-A054684(n+1)`
-/

namespace A054683.P5276593907492304855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n - A054684 (n + 1)

end

end A054683.P5276593907492304855

namespace A054683

/-- `A016813(n)-A054684(n+1)` -/
def P5276593907492304855.Spec : Prop :=
  ∀ n, P5276593907492304855.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P3942403170945468245

`A000035(A004092(n))+2*n`
-/

namespace A054683.P3942403170945468245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A004092 n).toNat + (2 * n : ℤ)

end

end A054683.P3942403170945468245

namespace A054683

/-- `A000035(A004092(n))+2*n` -/
def P3942403170945468245.Spec : Prop :=
  ∀ n, P3942403170945468245.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P11750911132020234452

`A002943(n)/A054684(n+1)`
-/

namespace A054683.P11750911132020234452
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002943 n : ℚ) / (A054684 (n + 1) : ℚ)

end

end A054683.P11750911132020234452

namespace A054683

/-- `A002943(n)/A054684(n+1)` -/
def P11750911132020234452.Spec : Prop :=
  ∀ n, P11750911132020234452.a n = (A054683 (n + 1) : ℚ)

end A054683

/-! ## A054683.P1792328389287559768

`∪[A179082(n+1), A179084(n+1)]`
-/

namespace A054683.P1792328389287559768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179082 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179084 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A054683.P1792328389287559768

namespace A054683

/-- `∪[A179082(n+1), A179084(n+1)]` -/
def P1792328389287559768.Spec : Prop :=
  ∀ n, (P1792328389287559768.a n : ℤ) = A054683 (n + 1)

end A054683

/-! ## A054683.P9487227954610945392

`A000035(A055012(2*n))+2*n`
-/

namespace A054683.P9487227954610945392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A055012 (2 * n)).toNat + (2 * n : ℤ)

end

end A054683.P9487227954610945392

namespace A054683

/-- `A000035(A055012(2*n))+2*n` -/
def P9487227954610945392.Spec : Prop :=
  ∀ n, P9487227954610945392.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P17525938903461767178

`A179081(2*n)+2*n`
-/

namespace A054683.P17525938903461767178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179081 (2 * n) + (2 * n : ℤ)

end

end A054683.P17525938903461767178

namespace A054683

/-- `A179081(2*n)+2*n` -/
def P17525938903461767178.Spec : Prop :=
  ∀ n, P17525938903461767178.a n = A054683 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17525938903461767178.correct : P17525938903461767178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A054683] [A054683.P17525938903461767178.a, A054683.P13281263660057652761.f1, A054683.P13281263660057652761.a] [A179081, A179081.P10977035512665174028.f1, A179081.P10977035512665174028.a]

end A054683

/-! ## A054683.P16131765827855527567

`A196564(2*n)%2+2*n`
-/

namespace A054683.P16131765827855527567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196564 (2 * n)) 2 + (2 * n : ℤ)

end

end A054683.P16131765827855527567

namespace A054683

/-- `A196564(2*n)%2+2*n` -/
def P16131765827855527567.Spec : Prop :=
  ∀ n, P16131765827855527567.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P18317522865866156350

`A004442(A054684(n+1))`
-/

namespace A054683.P18317522865866156350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A054684 (n + 1)).toNat

end

end A054683.P18317522865866156350

namespace A054683

/-- `A004442(A054684(n+1))` -/
def P18317522865866156350.Spec : Prop :=
  ∀ n, P18317522865866156350.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P14611752902007603069

`A000035(A003132(2*n))+2*n`
-/

namespace A054683.P14611752902007603069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A003132 (2 * n)).toNat + (2 * n : ℤ)

end

end A054683.P14611752902007603069

namespace A054683

/-- `A000035(A003132(2*n))+2*n` -/
def P14611752902007603069.Spec : Prop :=
  ∀ n, P14611752902007603069.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P10609981627081826356

`A000035(A007953(2*n))+2*n`
-/

namespace A054683.P10609981627081826356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A007953 (2 * n)).toNat + (2 * n : ℤ)

end

end A054683.P10609981627081826356

namespace A054683

/-- `A000035(A007953(2*n))+2*n` -/
def P10609981627081826356.Spec : Prop :=
  ∀ n, P10609981627081826356.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P11978893421502318542

`A000035(A028898(2*n))+2*n`
-/

namespace A054683.P11978893421502318542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A028898 (2 * n)).toNat + (2 * n : ℤ)

end

end A054683.P11978893421502318542

namespace A054683

/-- `A000035(A028898(2*n))+2*n` -/
def P11978893421502318542.Spec : Prop :=
  ∀ n, P11978893421502318542.a n = A054683 (n + 1)

end A054683

/-! ## A054683.P17261273413783189591

`A000035(A028900(2*n))+2*n`
-/

namespace A054683.P17261273413783189591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A028900 (2 * n)).toNat + (2 * n : ℤ)

end

end A054683.P17261273413783189591

namespace A054683

/-- `A000035(A028900(2*n))+2*n` -/
def P17261273413783189591.Spec : Prop :=
  ∀ n, P17261273413783189591.a n = A054683 (n + 1)

end A054683

/-!
# A054684: Numbers whose sum of digits is odd.

The programs for A054684, the canonical program `A054684.P15062249721907076264` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A054684 has offset 1).

The definition of A054684 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A054684.P15062249721907076264

`∑{digits}[2*n+1, #]%2+2*n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A054684

/-- `∑{digits}[2*n+1, #]%2+2*n` -/
def P15062249721907076264.Spec : Prop :=
  ∀ n, (P15062249721907076264.a n : ℤ) = A054684 (n + 1)

theorem P15062249721907076264.correct : P15062249721907076264.Spec := by
  intro n
  simp only [A054684, Nat.add_sub_cancel]

end A054684

/-! ## A054684.P16723130170239332536

`and(1, ∑{digits}[2*n+1, #])+2*n`
-/

namespace A054684.P16723130170239332536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum + 2 * n

end

end A054684.P16723130170239332536

namespace A054684

/-- `and(1, ∑{digits}[2*n+1, #])+2*n` -/
def P16723130170239332536.Spec : Prop :=
  ∀ n, (P16723130170239332536.a n : ℤ) = A054684 (n + 1)

/-- Found by the tactic `unfold_simp`. -/
theorem P16723130170239332536.correct : P16723130170239332536.Spec := by
  intro n
  simp only [A054684, Nat.add_sub_cancel, A054684.P16723130170239332536.f1, A054684.P16723130170239332536.a, A054684.P15062249721907076264.f1, A054684.P15062249721907076264.a, SequenceMachineLib.memo_apply]
  try simp

end A054684

/-! ## A054684.P6253666877421049412

`xor(1, A054683(n+1))`
-/

namespace A054684.P6253666877421049412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A054683 (n + 1))

end

end A054684.P6253666877421049412

namespace A054684

/-- `xor(1, A054683(n+1))` -/
def P6253666877421049412.Spec : Prop :=
  ∀ n, P6253666877421049412.a n = A054684 (n + 1)

end A054684

/-! ## A054684.P4133137580577913922

`eq[1, A308003(n)%2]`
-/

namespace A054684.P4133137580577913922
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A308003 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P4133137580577913922

namespace A054684

/-- `eq[1, A308003(n)%2]` -/
def P4133137580577913922.Spec : Prop :=
  ∀ n, (P4133137580577913922.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P5056505043349277801

`eq[1, and(1, A171797(n))]`
-/

namespace A054684.P5056505043349277801
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A171797 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P5056505043349277801

namespace A054684

/-- `eq[1, and(1, A171797(n))]` -/
def P5056505043349277801.Spec : Prop :=
  ∀ n, (P5056505043349277801.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P7493490852975060894

`eq[1, A001511(A171797(n))]`
-/

namespace A054684.P7493490852975060894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A171797 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P7493490852975060894

namespace A054684

/-- `eq[1, A001511(A171797(n))]` -/
def P7493490852975060894.Spec : Prop :=
  ∀ n, (P7493490852975060894.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P3030111335642099013

`A016813(n)-A054683(n+1)`
-/

namespace A054684.P3030111335642099013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 n - A054683 (n + 1)

end

end A054684.P3030111335642099013

namespace A054684

/-- `A016813(n)-A054683(n+1)` -/
def P3030111335642099013.Spec : Prop :=
  ∀ n, P3030111335642099013.a n = A054684 (n + 1)

end A054684

/-! ## A054684.P15045256400419130994

`∪[A179083(n+1), A179085(n+1)]`
-/

namespace A054684.P15045256400419130994
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179083 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179085 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A054684.P15045256400419130994

namespace A054684

/-- `∪[A179083(n+1), A179085(n+1)]` -/
def P15045256400419130994.Spec : Prop :=
  ∀ n, (P15045256400419130994.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P8238804765908961703

`comp[and(1, ∑{digits}[2*n, #])+2*n]`
-/

namespace A054684.P8238804765908961703
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum + 2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A054684.P8238804765908961703

namespace A054684

/-- `comp[and(1, ∑{digits}[2*n, #])+2*n]` -/
def P8238804765908961703.Spec : Prop :=
  ∀ n, (P8238804765908961703.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P8811771730188109559

`comp[A054683(1+n)]`
-/

namespace A054684.P8811771730188109559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054683 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A054684.P8811771730188109559

namespace A054684

/-- `comp[A054683(1+n)]` -/
def P8811771730188109559.Spec : Prop :=
  ∀ n, (P8811771730188109559.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P12456863030144247887

`A000035(A055012(2*n+1))+2*n`
-/

namespace A054684.P12456863030144247887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A055012 (2 * n + 1)).toNat + (2 * n : ℤ)

end

end A054684.P12456863030144247887

namespace A054684

/-- `A000035(A055012(2*n+1))+2*n` -/
def P12456863030144247887.Spec : Prop :=
  ∀ n, P12456863030144247887.a n = A054684 (n + 1)

end A054684

/-! ## A054684.P14704325196181158316

`lt[0, A179081(n)]`
-/

namespace A054684.P14704325196181158316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179081 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A054684.P14704325196181158316

namespace A054684

/-- `lt[0, A179081(n)]` -/
def P14704325196181158316.Spec : Prop :=
  ∀ n, (P14704325196181158316.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P3023266117325465941

`eq[1, A003132(n)%2]`
-/

namespace A054684.P3023266117325465941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003132 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P3023266117325465941

namespace A054684

/-- `eq[1, A003132(n)%2]` -/
def P3023266117325465941.Spec : Prop :=
  ∀ n, (P3023266117325465941.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P5224653569242134127

`lt[0, A196564(n)%2]`
-/

namespace A054684.P5224653569242134127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A196564 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A054684.P5224653569242134127

namespace A054684

/-- `lt[0, A196564(n)%2]` -/
def P5224653569242134127.Spec : Prop :=
  ∀ n, (P5224653569242134127.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P14882986816247691963

`eq[1, gcd(2, A007953(n))]`
-/

namespace A054684.P14882986816247691963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A007953 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A054684.P14882986816247691963

namespace A054684

/-- `eq[1, gcd(2, A007953(n))]` -/
def P14882986816247691963.Spec : Prop :=
  ∀ n, (P14882986816247691963.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P4653386351004061791

`Δ[n²]-A179081(2*n)`
-/

namespace A054684.P4653386351004061791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A179081 (2 * n)

end

end A054684.P4653386351004061791

namespace A054684

/-- `Δ[n²]-A179081(2*n)` -/
def P4653386351004061791.Spec : Prop :=
  ∀ n, P4653386351004061791.a n = A054684 (n + 1)

end A054684

/-! ## A054684.P827962163018050380

`eq[0, A126869(A007953(n))]`
-/

namespace A054684.P827962163018050380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126869 (A007953 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P827962163018050380

namespace A054684

/-- `eq[0, A126869(A007953(n))]` -/
def P827962163018050380.Spec : Prop :=
  ∀ n, (P827962163018050380.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P79791343221996776

`eq[1, A000035(A003132(n))]`
-/

namespace A054684.P79791343221996776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A003132 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P79791343221996776

namespace A054684

/-- `eq[1, A000035(A003132(n))]` -/
def P79791343221996776.Spec : Prop :=
  ∀ n, (P79791343221996776.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P4864594157157114343

`eq[2, A000034(A028900(n))]`
-/

namespace A054684.P4864594157157114343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A028900 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P4864594157157114343

namespace A054684

/-- `eq[2, A000034(A028900(n))]` -/
def P4864594157157114343.Spec : Prop :=
  ∀ n, (P4864594157157114343.a n : ℤ) = A054684 (n + 1)

end A054684

/-! ## A054684.P2736103430270493318

`eq[2, A040323(A118881(n))]`
-/

namespace A054684.P2736103430270493318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040323 (A118881 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A054684.P2736103430270493318

namespace A054684

/-- `eq[2, A040323(A118881(n))]` -/
def P2736103430270493318.Spec : Prop :=
  ∀ n, (P2736103430270493318.a n : ℤ) = A054684 (n + 1)

end A054684

/-!
# A054685: Number of partitions of n into distinct prime powers (1 not considered a power).

The programs for A054685, there is no canonical definition to state claims against.
-/

/-! ## A054685.P11372217172454393671

`A106244(n)-a(n-1)` with `a(0)=1`
-/

namespace A054685.P11372217172454393671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A106244 n - a (n - 1)

end

end A054685.P11372217172454393671

/-! ## A054685.P9282729519647036786

`A280152(n)+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A054685.P9282729519647036786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A280152 n + a (n - 2)

end

end A054685.P9282729519647036786

/-! ## A054685.P10795186527365649377

`abs(∑[A033999(n)*A106244(n)])`
-/

namespace A054685.P10795186527365649377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A106244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A054685.P10795186527365649377

/-! ## A054685.P7193270915961525719

`((-1)^n)^A000265(n+1)*∑[A033999(n)*A106244(n)]`
-/

namespace A054685.P7193270915961525719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A106244 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n : ℚ) ^ (A000265 (n + 1) : ℤ) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A054685.P7193270915961525719

/-! ## A054685.P14832922633761099897

`((-1)^n)^A028388(n+1)*∑[A033999(n)*A106244(n)]`
-/

namespace A054685.P14832922633761099897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A106244 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n : ℚ) ^ (A028388 (n + 1) : ℤ) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A054685.P14832922633761099897

/-! ## A054685.P15176203016115046437

`abs(∑[A057077(2*(n+1))*A106244(n)])`
-/

namespace A054685.P15176203016115046437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (2 * (n + 1)) * A106244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A054685.P15176203016115046437

/-!
# A054686: Multiset consisting of squares and triangular numbers.

The programs for A054686, there is no canonical definition to state claims against.
-/

/-! ## A054686.P18332454332760624747

`comp[A000196(n)+n+1+round(sqrt(2*(n+1)))]-n`
-/

namespace A054686.P18332454332760624747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 n + ((n + 1 : ℤ) + SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A054686.P18332454332760624747

/-! ## A054686.P946126442687351413

`fp[fp[∑[n]]+fp[n²]]`
-/

namespace A054686.P946126442687351413
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0 + SequenceMachineLib.nth (fun j => n < f4 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A054686.P946126442687351413

/-! ## A054686.P9235328791458012478

`fp[fp[∑[n]]+sqrt(n+1)]`
-/

namespace A054686.P9235328791458012478
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => n < f2 j) 0 : ℝ) + Real.sqrt (n + 1 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A054686.P9235328791458012478

/-! ## A054686.P13079680857837643486

`A004526(∪[∑[2*n], A058331(n)])`
-/

namespace A054686.P13079680857837643486
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058331 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n)

end

end A054686.P13079680857837643486

/-!
# A054687: a(n+1) = 1 + Sum_{k=0..n} binomial(n,k)*a(k)*a(n-k) for n >= 0 with a(0) = 1.

The programs for A054687, there is no canonical definition to state claims against.
-/

/-! ## A054687.P4207798513378362939

`∑[A195120(Δ[A055790(n)])]`
-/

namespace A054687.P4207798513378362939
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055790 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195120 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054687.P4207798513378362939

/-! ## A054687.P14419092287453124150

`∑[A284726(A074143(n+1))]`
-/

namespace A054687.P14419092287453124150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284726 (A074143 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A054687.P14419092287453124150

/-!
# A054688: Number of nonnegative integer n X n matrices with sum of elements equal to n; polynomial symmetric functions of matrix of order n.

The programs for A054688, there is no canonical definition to state claims against.
-/

/-! ## A054688.P2441097284543136277

`C(fp[round(sqrt(n+2))], n)`
-/

namespace A054688.P2441097284543136277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n + 2 : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0) n

end

end A054688.P2441097284543136277

/-! ## A054688.P9710246246403602484

`C(abs(1-∑[2*n]), n)`
-/

namespace A054688.P9710246246403602484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)|.toNat n

end

end A054688.P9710246246403602484

/-! ## A054688.P5274480171959217688

`gcd(n, (n+1)!)*A135861(n)`
-/

namespace A054688.P5274480171959217688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd n (Nat.factorial (n + 1)) : ℤ) * A135861 n

end

end A054688.P5274480171959217688

/-! ## A054688.P11032071198054984092

`A048093(abs(1-n)*(n+1)+n)+1`
-/

namespace A054688.P11032071198054984092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048093 (|1 - (n : ℤ)| * (n + 1 : ℤ) + (n : ℤ)).toNat + 1

end

end A054688.P11032071198054984092

/-! ## A054688.P15174455019960236891

`A055789(A004273(∑[n]))`
-/

namespace A054688.P15174455019960236891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055789 (A004273 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A054688.P15174455019960236891

/-!
# A054690: n consecutive primes differ by 4 or more starting at a(n), or n consecutive primes with no twin primes.

The programs for A054690, there is no canonical definition to state claims against.
-/

/-! ## A054690.P10625008978777729977

`A054691(∑[char[A328316(n)]])`
-/

namespace A054690.P10625008978777729977
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328316 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054691 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A054690.P10625008978777729977

/-! ## A054690.P3460394259452502580

`A036061(∑{e}[A319902(n+3)+1, #²]+n)`
-/

namespace A054690.P3460394259452502580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319902 (n + 3) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036061 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p ^ 2 + n)

end

end A054690.P3460394259452502580

/-!
# A054691: New records in A054690 (start of n consecutive non-twin primes).

The programs for A054691, there is no canonical definition to state claims against.
-/

/-! ## A054691.P11219254043103872238

`record[A054690(n+2)/n^(n%2)]`
-/

namespace A054691.P11219254043103872238
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054690 (n + 2) : ℚ) / (n ^ (n % 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054691.P11219254043103872238

/-! ## A054691.P9604617569275387277

`A054690(A242459(n+2))`
-/

namespace A054691.P9604617569275387277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054690 (A242459 (n + 2)).toNat

end

end A054691.P9604617569275387277

/-! ## A054691.P9825359756814574791

`record[A054690(A133310(n)+1)]`
-/

namespace A054691.P9825359756814574791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054690 (A133310 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054691.P9825359756814574791

/-! ## A054691.P12699092493893758727

`record[A054690(A134986(n+1))]`
-/

namespace A054691.P12699092493893758727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054690 (A134986 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054691.P12699092493893758727

/-! ## A054691.P13525412346715745778

`record[A054690(A152271(n)+1)]`
-/

namespace A054691.P13525412346715745778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054690 (A152271 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A054691.P13525412346715745778

/-!
# A054692: Endpoints for runs of consecutive primes mentioned in A054691.

The programs for A054692, there is no canonical definition to state claims against.
-/

/-! ## A054692.P12963420863247455468

`A242807(A242459(n+2))`
-/

namespace A054692.P12963420863247455468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242807 (A242459 (n + 2)).toNat

end

end A054692.P12963420863247455468

/-! ## A054692.P14720181510525831593

`A233866(A335209(n+2))`
-/

namespace A054692.P14720181510525831593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233866 (A335209 (n + 2)).toNat

end

end A054692.P14720181510525831593

/-!
# A054693: n consecutive primes differ by 6 or more starting at a(n).

The programs for A054693, there is no canonical definition to state claims against.
-/

/-! ## A054693.P881187287044009609

`A252281(xor(A001747(n+1), A002476(n+1)))`
-/

namespace A054693.P881187287044009609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252281 (Int.xor (A001747 (n + 1)) (A002476 (n + 1))).toNat

end

end A054693.P881187287044009609

/-!
# A054697: 3 consecutive primes differ by 2n or more starting at a(n).

The programs for A054697, there is no canonical definition to state claims against.
-/

/-! ## A054697.P8511882122081089591

`A151799(A120937(n+1))`
-/

namespace A054697.P8511882122081089591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A120937 (n + 1)).toNat

end

end A054697.P8511882122081089591

/-! ## A054697.P14861349399905860834

`p?[A000265(A151799(A120937(n)))]`
-/

namespace A054697.P14861349399905860834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A151799 (A120937 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A054697.P14861349399905860834

/-! ## A054697.P5250667636511593888

`A268674(or(1, A120937(n+1)))`
-/

namespace A054697.P5250667636511593888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268674 (Int.lor 1 (A120937 (n + 1))).toNat

end

end A054697.P5250667636511593888

/-! ## A054697.P4405006570990610065

`A065769(A120937(n+1))`
-/

namespace A054697.P4405006570990610065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (A120937 (n + 1)).toNat

end

end A054697.P4405006570990610065

/-! ## A054697.P9424113971404606720

`A064989(A120937(n+1))`
-/

namespace A054697.P9424113971404606720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A120937 (n + 1)).toNat

end

end A054697.P9424113971404606720

