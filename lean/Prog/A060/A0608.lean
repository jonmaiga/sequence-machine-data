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
import Seq.B000.C026
import Seq.B000.C027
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
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C052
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
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A060800: a(n) = p^2 + p + 1 where p runs through the primes.

The programs for A060800, the canonical program `A060800.P2009094709202359605` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060800 has offset 1).

The definition of A060800 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060800.P2009094709202359605

`A036690(n+1)+1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060800

/-- `A036690(n+1)+1` -/
def P2009094709202359605.Spec : Prop :=
  ∀ n, P2009094709202359605.a n = A060800 (n + 1)

theorem P2009094709202359605.correct : P2009094709202359605.Spec := by
  intro n
  simp only [A060800, Nat.add_sub_cancel]

end A060800

/-! ## A060800.P4151993193285782172

`1+A008864(n+1)*A000040(n+1)`
-/

namespace A060800.P4151993193285782172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A008864 (n + 1) * A000040 (n + 1)

end

end A060800.P4151993193285782172

namespace A060800

/-- `1+A008864(n+1)*A000040(n+1)` -/
def P4151993193285782172.Spec : Prop :=
  ∀ n, P4151993193285782172.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P17346409510302440484

`(A030078(n+1)-1)/A006093(n+1)`
-/

namespace A060800.P17346409510302440484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030078 (n + 1) - 1 : ℚ) / (A006093 (n + 1) : ℚ)

end

end A060800.P17346409510302440484

namespace A060800

/-- `(A030078(n+1)-1)/A006093(n+1)` -/
def P17346409510302440484.Spec : Prop :=
  ∀ n, P17346409510302440484.a n = (A060800 (n + 1) : ℚ)

end A060800

/-! ## A060800.P14165483823823435456

`A000203(A001248(n+1))`
-/

namespace A060800.P14165483823823435456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A001248 (n + 1)).toNat

end

end A060800.P14165483823823435456

namespace A060800

/-- `A000203(A001248(n+1))` -/
def P14165483823823435456.Spec : Prop :=
  ∀ n, P14165483823823435456.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P16119105606206610544

`A000203(A000040(n+1)²)`
-/

namespace A060800.P16119105606206610544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A000040 (n + 1) ^ 2).toNat

end

end A060800.P16119105606206610544

namespace A060800

/-- `A000203(A000040(n+1)²)` -/
def P16119105606206610544.Spec : Prop :=
  ∀ n, P16119105606206610544.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P13614072527506257704

`A319597(n+1)+2`
-/

namespace A060800.P13614072527506257704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319597 (n + 1) + 2

end

end A060800.P13614072527506257704

namespace A060800

/-- `A319597(n+1)+2` -/
def P13614072527506257704.Spec : Prop :=
  ∀ n, P13614072527506257704.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P8261992540183367502

`2*A034953(n+1)+1`
-/

namespace A060800.P8261992540183367502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A034953 (n + 1) + 1

end

end A060800.P8261992540183367502

namespace A060800

/-- `2*A034953(n+1)+1` -/
def P8261992540183367502.Spec : Prop :=
  ∀ n, P8261992540183367502.a n = A060800 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8261992540183367502.correct : P8261992540183367502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060800] [A060800.P8261992540183367502.a, A060800.P2009094709202359605.a] [A034953, A034953.P12568728140146877898.a, A036690, A036690.P4894927351784660474.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000217, A000217.P10269402890581615239.a]

end A060800

/-! ## A060800.P2805288712814595908

`A367573(n+1)/2+1`
-/

namespace A060800.P2805288712814595908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367573 (n + 1) : ℚ) / 2 + 1

end

end A060800.P2805288712814595908

namespace A060800

/-- `A367573(n+1)/2+1` -/
def P2805288712814595908.Spec : Prop :=
  ∀ n, P2805288712814595908.a n = (A060800 (n + 1) : ℚ)

end A060800

/-! ## A060800.P8990285118772123686

`A066872(n+1)+Δ[A007504(n)]`
-/

namespace A060800.P8990285118772123686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (n + 1) + (f1 (n + 1) - f1 n)

end

end A060800.P8990285118772123686

namespace A060800

/-- `A066872(n+1)+Δ[A007504(n)]` -/
def P8990285118772123686.Spec : Prop :=
  ∀ n, P8990285118772123686.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P1988041329373498018

`A110833(n+1)-Δ[A007504(n)]`
-/

namespace A060800.P1988041329373498018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110833 (n + 1) - (f1 (n + 1) - f1 n)

end

end A060800.P1988041329373498018

namespace A060800

/-- `A110833(n+1)-Δ[A007504(n)]` -/
def P1988041329373498018.Spec : Prop :=
  ∀ n, P1988041329373498018.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P2842896307693179483

`A005722(n+1)+A001748(n+1)`
-/

namespace A060800.P2842896307693179483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005722 (n + 1) + A001748 (n + 1)

end

end A060800.P2842896307693179483

namespace A060800

/-- `A005722(n+1)+A001748(n+1)` -/
def P2842896307693179483.Spec : Prop :=
  ∀ n, P2842896307693179483.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P1239522809017099553

`A008864(n+1)+A001248(n+1)`
-/

namespace A060800.P1239522809017099553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + A001248 (n + 1)

end

end A060800.P1239522809017099553

namespace A060800

/-- `A008864(n+1)+A001248(n+1)` -/
def P1239522809017099553.Spec : Prop :=
  ∀ n, P1239522809017099553.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P2444623760265844390

`A066872(n+1)+A000040(n+1)`
-/

namespace A060800.P2444623760265844390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066872 (n + 1) + A000040 (n + 1)

end

end A060800.P2444623760265844390

namespace A060800

/-- `A066872(n+1)+A000040(n+1)` -/
def P2444623760265844390.Spec : Prop :=
  ∀ n, P2444623760265844390.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P18333136293229970545

`A061725(n+1)+A006093(n+1)`
-/

namespace A060800.P18333136293229970545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061725 (n + 1) + A006093 (n + 1)

end

end A060800.P18333136293229970545

namespace A060800

/-- `A061725(n+1)+A006093(n+1)` -/
def P18333136293229970545.Spec : Prop :=
  ∀ n, P18333136293229970545.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P1574745395058377921

`A072055(n+1)+A036689(n+1)`
-/

namespace A060800.P1574745395058377921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1) + A036689 (n + 1)

end

end A060800.P1574745395058377921

namespace A060800

/-- `A072055(n+1)+A036689(n+1)` -/
def P1574745395058377921.Spec : Prop :=
  ∀ n, P1574745395058377921.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P9023481813339635497

`A084920(n+1)+A052147(n+1)`
-/

namespace A060800.P9023481813339635497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084920 (n + 1) + A052147 (n + 1)

end

end A060800.P9023481813339635497

namespace A060800

/-- `A084920(n+1)+A052147(n+1)` -/
def P9023481813339635497.Spec : Prop :=
  ∀ n, P9023481813339635497.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P16277479625333664759

`A092949(n+1)+A062235(n+1)`
-/

namespace A060800.P16277479625333664759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092949 (n + 1) + A062235 (n + 1)

end

end A060800.P16277479625333664759

namespace A060800

/-- `A092949(n+1)+A062235(n+1)` -/
def P16277479625333664759.Spec : Prop :=
  ∀ n, P16277479625333664759.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P2156267696931022109

`A113935(n+1)+A049001(n+1)`
-/

namespace A060800.P2156267696931022109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) + A049001 (n + 1)

end

end A060800.P2156267696931022109

namespace A060800

/-- `A113935(n+1)+A049001(n+1)` -/
def P2156267696931022109.Spec : Prop :=
  ∀ n, P2156267696931022109.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P9320724152506293278

`A119959(n+1)+A100484(n+1)`
-/

namespace A060800.P9320724152506293278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119959 (n + 1) + A100484 (n + 1)

end

end A060800.P9320724152506293278

namespace A060800

/-- `A119959(n+1)+A100484(n+1)` -/
def P9320724152506293278.Spec : Prop :=
  ∀ n, P9320724152506293278.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P12794468278958030460

`A271511(n+1)+A008837(n+1)`
-/

namespace A060800.P12794468278958030460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271511 (n + 1) + A008837 (n + 1)

end

end A060800.P12794468278958030460

namespace A060800

/-- `A271511(n+1)+A008837(n+1)` -/
def P12794468278958030460.Spec : Prop :=
  ∀ n, P12794468278958030460.a n = A060800 (n + 1)

end A060800

/-! ## A060800.P7225588729843192872

`record[∑{p}[n+2, #²+n+3]]`
-/

namespace A060800.P7225588729843192872
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), (p ^ 2 + (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060800.P7225588729843192872

namespace A060800

/-- `record[∑{p}[n+2, #²+n+3]]` -/
def P7225588729843192872.Spec : Prop :=
  ∀ n, (P7225588729843192872.a n : ℤ) = A060800 (n + 1)

end A060800

/-!
# A060801: Invert transform of odd numbers: a(n) = Sum_{k=1..n} (2*k+1)*a(n-k), a(0)=1.

The programs for A060801, the canonical program `A060801.P10041296958221191850` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060801 has offset 0).

The definition of A060801 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060801.P3625436191021174788

`ogf((1-2x+x^2)/(1-5x+2x^2))`
-/

namespace A060801.P3625436191021174788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -5, 2] n

end

end A060801.P3625436191021174788

namespace A060801

/-- `ogf((1-2x+x^2)/(1-5x+2x^2))` -/
def P3625436191021174788.Spec : Prop :=
  ∀ n, P3625436191021174788.a n = A060801 n

/-- Found by the tactic `generating_function`. -/
theorem P3625436191021174788.correct : P3625436191021174788.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060801, Nat.add_sub_cancel, A060801.P3625436191021174788.a, A060801.P10041296958221191850.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060801

/-! ## A060801.P10041296958221191850

`5*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=3, a(2)=14`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060801

/-- `5*a(n-1)-2*a(n-2)` -/
def P10041296958221191850.Spec : Prop :=
  ∀ n, P10041296958221191850.a n = A060801 n

theorem P10041296958221191850.correct : P10041296958221191850.Spec := by
  intro n
  simp only [A060801]

end A060801

/-! ## A060801.P2902806606856231317

`Δ[floor(A147722(n)/2)]`
-/

namespace A060801.P2902806606856231317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A147722 n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060801.P2902806606856231317

namespace A060801

/-- `Δ[floor(A147722(n)/2)]` -/
def P2902806606856231317.Spec : Prop :=
  ∀ n, P2902806606856231317.a n = A060801 n

end A060801

/-! ## A060801.P10894772019400422158

`∑{#}[n, C(n, #)*A101604(#)]`
-/

namespace A060801.P10894772019400422158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A101604 k

end

end A060801.P10894772019400422158

namespace A060801

/-- `∑{#}[n, C(n, #)*A101604(#)]` -/
def P10894772019400422158.Spec : Prop :=
  ∀ n, P10894772019400422158.a n = A060801 n

end A060801

/-! ## A060801.P30999895357237369

`Δ[A147722(n)]/A040000(n)`
-/

namespace A060801.P30999895357237369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147722 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A040000 n : ℚ)

end

end A060801.P30999895357237369

namespace A060801

/-- `Δ[A147722(n)]/A040000(n)` -/
def P30999895357237369.Spec : Prop :=
  ∀ n, P30999895357237369.a n = (A060801 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P30999895357237369.correct : P30999895357237369.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A060801] [A060801.P30999895357237369.f1, A060801.P30999895357237369.a, A060801.P10041296958221191850.a] [A040000, A040000.P13981935369101830614.a, A147722, A147722.P12009439855329277847.a]

end A060801

/-! ## A060801.P15252837845830569086

`(A204091(n)+A052913(n))/2`
-/

namespace A060801.P15252837845830569086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204091 n + A052913 n : ℚ) / 2

end

end A060801.P15252837845830569086

namespace A060801

/-- `(A204091(n)+A052913(n))/2` -/
def P15252837845830569086.Spec : Prop :=
  ∀ n, P15252837845830569086.a n = (A060801 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15252837845830569086.correct : P15252837845830569086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060801] [A060801.P15252837845830569086.a, A060801.P10041296958221191850.a] [A052913, A052913.P11197689299417475169.a, A204091, A204091.P3000982397375792201.a]

end A060801

/-! ## A060801.P13540107146524579289

`A107839(n)-floor(A052913(n)/2)`
-/

namespace A060801.P13540107146524579289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107839 n - ⌊(A052913 n : ℚ) / 2⌋

end

end A060801.P13540107146524579289

namespace A060801

/-- `A107839(n)-floor(A052913(n)/2)` -/
def P13540107146524579289.Spec : Prop :=
  ∀ n, P13540107146524579289.a n = A060801 n

end A060801

/-! ## A060801.P6488508918833372682

`Δ[A147722(n)]/A000032(C(2, n+2))`
-/

namespace A060801.P6488508918833372682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147722 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A000032 (Nat.choose 2 (n + 2)) : ℚ)

end

end A060801.P6488508918833372682

namespace A060801

/-- `Δ[A147722(n)]/A000032(C(2, n+2))` -/
def P6488508918833372682.Spec : Prop :=
  ∀ n, P6488508918833372682.a n = (A060801 n : ℚ)

end A060801

/-! ## A060801.P1880796316062236795

`Δ[A147722(n)]/A020639(A008574(n))`
-/

namespace A060801.P1880796316062236795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147722 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A008574 n).toNat : ℚ)

end

end A060801.P1880796316062236795

namespace A060801

/-- `Δ[A147722(n)]/A020639(A008574(n))` -/
def P1880796316062236795.Spec : Prop :=
  ∀ n, P1880796316062236795.a n = (A060801 n : ℚ)

end A060801

/-! ## A060801.P16515662607171425828

`Δ[A147722(n)]/A020639(A103517(n))`
-/

namespace A060801.P16515662607171425828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147722 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A020639 (A103517 n).toNat : ℚ)

end

end A060801.P16515662607171425828

namespace A060801

/-- `Δ[A147722(n)]/A020639(A103517(n))` -/
def P16515662607171425828.Spec : Prop :=
  ∀ n, P16515662607171425828.a n = (A060801 n : ℚ)

end A060801

/-!
# A060802: To weigh from 1 to n, make the heaviest weight as small as possible, under the condition of using fewest pieces of different, single weights; a(n) = weight of the heaviest weight.

The programs for A060802, there is no canonical definition to state claims against.
-/

/-! ## A060802.P679157105691782497

`A004197(A156953(n))+round(sqrt(2*n+1))`
-/

namespace A060802.P679157105691782497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004197 (A156953 n).toNat + SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ))

end

end A060802.P679157105691782497

/-! ## A060802.P14172523799957488106

`A193592(A156953(n))+A003056(n)`
-/

namespace A060802.P14172523799957488106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (A156953 n).toNat + A003056 n

end

end A060802.P14172523799957488106

/-! ## A060802.P11391076430276667733

`A193592(A156953(n))+A117707(n)`
-/

namespace A060802.P11391076430276667733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (A156953 n).toNat + A117707 n

end

end A060802.P11391076430276667733

/-! ## A060802.P16402765243984158611

`A123578(n+1)+A004197(A156953(n))`
-/

namespace A060802.P16402765243984158611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123578 (n + 1) + A004197 (A156953 n).toNat

end

end A060802.P16402765243984158611

/-! ## A060802.P8986600886122697027

`A002024(n+1)+A193592(A156953(n))-1`
-/

namespace A060802.P8986600886122697027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (n + 1) + (A193592 (A156953 n).toNat - 1)

end

end A060802.P8986600886122697027

/-!
# A060803: a(n) = Sum_{k=0..n} 2^(2^k).

The programs for A060803, there is no canonical definition to state claims against.
-/

/-! ## A060803.P7146862014829961891

`∑[record[T(n-1,k)²]]` with `a(0)=2`
-/

namespace A060803.P7146862014829961891
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  SequenceMachineLib.triUp f2 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060803.P7146862014829961891

/-! ## A060803.P9684410454228303941

`∑[record[T(n-1,k-1)²]]` with `a(0)=2`
-/

namespace A060803.P9684410454228303941
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  SequenceMachineLib.triUpLeft f2 n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060803.P9684410454228303941

/-! ## A060803.P4187980201613914953

`∑[2^2^n]`
-/

namespace A060803.P4187980201613914953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ 2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060803.P4187980201613914953

/-! ## A060803.P9335913318301957177

`∑{d}[2^n, 2^#]`
-/

namespace A060803.P9335913318301957177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), 2 ^ d

end

end A060803.P9335913318301957177

/-! ## A060803.P16535245175531272080

`∑[a(n-1)²]` with `a(0)=2`
-/

namespace A060803.P16535245175531272080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060803.P16535245175531272080

/-!
# A060805: Numerators of special continued fraction for 2*zeta(3).

The programs for A060805, the canonical program `A060805.P5753530390840412836` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060805 has offset 1).

The definition of A060805 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060805.P5753530390840412836

`ogf((2-x-x^2+2x^6-x^8)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060805

/-- `ogf((2-x-x^2+2x^6-x^8)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))` -/
def P5753530390840412836.Spec : Prop :=
  ∀ n, P5753530390840412836.a n = A060805 (n + 1)

theorem P5753530390840412836.correct : P5753530390840412836.Spec := by
  intro n
  simp only [A060805, Nat.add_sub_cancel]

end A060805

/-! ## A060805.P18377663644692913438

`a(n-2)+a(n-2)/floor(sqrt(a(n-2)))` with `a(0)=2, a(1)=1, a(2)=2, a(3)=1`
-/

namespace A060805.P18377663644692913438
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 1, 2, 1] fun n a =>
  a (n - 2) + a (n - 2) / (⌊Real.sqrt (a (n - 2) : ℝ)⌋ : ℚ)

end

end A060805.P18377663644692913438

namespace A060805

/-- `a(n-2)+a(n-2)/floor(sqrt(a(n-2)))` -/
def P18377663644692913438.Spec : Prop :=
  ∀ n, P18377663644692913438.a n = (A060805 (n + 1) : ℚ)

end A060805

/-! ## A060805.P11088975573590321438

`C(n, n²)+A008733(n)`
-/

namespace A060805.P11088975573590321438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose n (n ^ 2) : ℤ) + A008733 n

end

end A060805.P11088975573590321438

namespace A060805

/-- `C(n, n²)+A008733(n)` -/
def P11088975573590321438.Spec : Prop :=
  ∀ n, P11088975573590321438.a n = A060805 (n + 1)

end A060805

/-! ## A060805.P1394850094581464072

`A008642(A014681(abs(1-n)))`
-/

namespace A060805.P1394850094581464072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008642 (A014681 |1 - (n : ℤ)|.toNat).toNat

end

end A060805.P1394850094581464072

namespace A060805

/-- `A008642(A014681(abs(1-n)))` -/
def P1394850094581464072.Spec : Prop :=
  ∀ n, P1394850094581464072.a n = A060805 (n + 1)

end A060805

/-! ## A060805.P10819615520575261914

`A076921(A052938(abs(1-n)))`
-/

namespace A060805.P10819615520575261914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076921 (A052938 |1 - (n : ℤ)|.toNat).toNat

end

end A060805.P10819615520575261914

namespace A060805

/-- `A076921(A052938(abs(1-n)))` -/
def P10819615520575261914.Spec : Prop :=
  ∀ n, P10819615520575261914.a n = A060805 (n + 1)

end A060805

/-! ## A060805.P675234652328638651

`A019590(n+1)+A008733(n)`
-/

namespace A060805.P675234652328638651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 1) + A008733 n

end

end A060805.P675234652328638651

namespace A060805

/-- `A019590(n+1)+A008733(n)` -/
def P675234652328638651.Spec : Prop :=
  ∀ n, P675234652328638651.a n = A060805 (n + 1)

end A060805

/-! ## A060805.P5452029471055067965

`A019590(n+1)+∑{#}[floor((n+4)/2)-1, floor((#+1-n%2)/2)]`
-/

namespace A060805.P5452029471055067965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 4 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 1) + ∑ k ∈ Finset.range (f1 n + 1).toNat, ⌊((k + 1 : ℤ) - ((n % 2 : ℕ) : ℤ) : ℚ) / 2⌋

end

end A060805.P5452029471055067965

namespace A060805

/-- `A019590(n+1)+∑{#}[floor((n+4)/2)-1, floor((#+1-n%2)/2)]` -/
def P5452029471055067965.Spec : Prop :=
  ∀ n, P5452029471055067965.a n = A060805 (n + 1)

end A060805

/-! ## A060805.P587637329840360141

`A135668(a(n-2))` with `a(0)=2, a(1)=1, a(2)=2, a(3)=1`
-/

namespace A060805.P587637329840360141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 2, 1] fun n a =>
  A135668 (a (n - 2)).toNat

end

end A060805.P587637329840360141

namespace A060805

/-- `A135668(a(n-2))` -/
def P587637329840360141.Spec : Prop :=
  ∀ n, P587637329840360141.a n = A060805 (n + 1)

end A060805

/-! ## A060805.P14132010289623201660

`A000007(n)+A008733(n)+A000007(A008733(n))`
-/

namespace A060805.P14132010289623201660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A008733 n + A000007 (A008733 n).toNat)

end

end A060805.P14132010289623201660

namespace A060805

/-- `A000007(n)+A008733(n)+A000007(A008733(n))` -/
def P14132010289623201660.Spec : Prop :=
  ∀ n, P14132010289623201660.a n = A060805 (n + 1)

end A060805

/-! ## A060805.P5099440999359086254

`A002265((A028242(n)+1)²)+char[A272380(n)]`
-/

namespace A060805.P5099440999359086254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272380 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 ((A028242 n + 1) ^ 2).toNat + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A060805.P5099440999359086254

namespace A060805

/-- `A002265((A028242(n)+1)²)+char[A272380(n)]` -/
def P5099440999359086254.Spec : Prop :=
  ∀ n, P5099440999359086254.a n = A060805 (n + 1)

end A060805

/-!
# A060806: Denominators of special continued fraction for 2*zeta(3).

The programs for A060806, the canonical program `A060806.P14650607044815625078` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060806 has offset 1).

The definition of A060806 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060806.P15591187375463670094

`∑[3-2^and(2, n)]`
-/

namespace A060806.P15591187375463670094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (2 ^ Nat.land 2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060806.P15591187375463670094

namespace A060806

/-- `∑[3-2^and(2, n)]` -/
def P15591187375463670094.Spec : Prop :=
  ∀ n, P15591187375463670094.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P14650607044815625078

`∑[3-and(2, n)!²]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060806

/-- `∑[3-and(2, n)!²]` -/
def P14650607044815625078.Spec : Prop :=
  ∀ n, P14650607044815625078.a n = A060806 (n + 1)

theorem P14650607044815625078.correct : P14650607044815625078.Spec := by
  intro n
  simp only [A060806, Nat.add_sub_cancel]

end A060806

/-! ## A060806.P1329750764344580456

`∑[1-a(n-2)]` with `a(0)=2, a(1)=2`
-/

namespace A060806.P1329750764344580456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  1 - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060806.P1329750764344580456

namespace A060806

/-- `∑[1-a(n-2)]` -/
def P1329750764344580456.Spec : Prop :=
  ∀ n, P1329750764344580456.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P15600318975562231288

`∑[gcd(2, C(n, 2))²-2]`
-/

namespace A060806.P15600318975562231288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (Nat.choose n 2) ^ 2 : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060806.P15600318975562231288

namespace A060806

/-- `∑[gcd(2, C(n, 2))²-2]` -/
def P15600318975562231288.Spec : Prop :=
  ∀ n, P15600318975562231288.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P2916596837282635462

`∑[2-floor(ϕ*and(2, n))]`
-/

namespace A060806.P2916596837282635462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ⌊Real.goldenRatio * (Nat.land 2 n : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060806.P2916596837282635462

namespace A060806

/-- `∑[2-floor(ϕ*and(2, n))]` -/
def P2916596837282635462.Spec : Prop :=
  ∀ n, P2916596837282635462.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P14396526669346599584

`a(n-4)+2` with `a(0)=2, a(1)=4, a(2)=3, a(3)=2`
-/

namespace A060806.P14396526669346599584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 4, 3, 2] fun n a =>
  a (n - 4) + 2

end

end A060806.P14396526669346599584

namespace A060806

/-- `a(n-4)+2` -/
def P14396526669346599584.Spec : Prop :=
  ∀ n, (P14396526669346599584.a n : ℤ) = A060806 (n + 1)

end A060806

/-! ## A060806.P17395731305981996478

`3-(a(n-2)-n)` with `a(0)=2, a(1)=4`
-/

namespace A060806.P17395731305981996478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4] fun n a =>
  3 - (a (n - 2) - (n : ℤ))

end

end A060806.P17395731305981996478

namespace A060806

/-- `3-(a(n-2)-n)` -/
def P17395731305981996478.Spec : Prop :=
  ∀ n, P17395731305981996478.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P16944678872030653554

`∑[∑[ogf((2-x^2)/(1+x^2))]]`
-/

namespace A060806.P16944678872030653554
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1] [1, 0, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060806.P16944678872030653554

namespace A060806

/-- `∑[∑[ogf((2-x^2)/(1+x^2))]]` -/
def P16944678872030653554.Spec : Prop :=
  ∀ n, P16944678872030653554.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P15926763120439928405

`ogf((2-x^2)/(1-2x+2x^2-2x^3+x^4))`
-/

namespace A060806.P15926763120439928405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -1] [1, -2, 2, -2, 1] n

end

end A060806.P15926763120439928405

namespace A060806

/-- `ogf((2-x^2)/(1-2x+2x^2-2x^3+x^4))` -/
def P15926763120439928405.Spec : Prop :=
  ∀ n, P15926763120439928405.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P9738780825165133884

`∑[floor(1/(and(2, n+2)-ϕ))]`
-/

namespace A060806.P9738780825165133884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / ((Nat.land 2 (n + 2) : ℝ) - Real.goldenRatio)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060806.P9738780825165133884

namespace A060806

/-- `∑[floor(1/(and(2, n+2)-ϕ))]` -/
def P9738780825165133884.Spec : Prop :=
  ∀ n, P9738780825165133884.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P10842558258867337985

`∑[∑[∑[3*(-1)^∑[n]]]-1]`
-/

namespace A060806.P10842558258867337985
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (-1) ^ (∑ j ∈ Finset.range (n + 1), f4 j)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060806.P10842558258867337985

namespace A060806

/-- `∑[∑[∑[3*(-1)^∑[n]]]-1]` -/
def P10842558258867337985.Spec : Prop :=
  ∀ n, P10842558258867337985.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P16407407746521362722

`2-A215415(n)+n`
-/

namespace A060806.P16407407746521362722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A215415 n + (n : ℤ)

end

end A060806.P16407407746521362722

namespace A060806

/-- `2-A215415(n)+n` -/
def P16407407746521362722.Spec : Prop :=
  ∀ n, P16407407746521362722.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P9528218616963508153

`A016789(A004525(n))-n`
-/

namespace A060806.P9528218616963508153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016789 (A004525 n).toNat - (n : ℤ)

end

end A060806.P9528218616963508153

namespace A060806

/-- `A016789(A004525(n))-n` -/
def P9528218616963508153.Spec : Prop :=
  ∀ n, P9528218616963508153.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P12006374898289884890

`A263449(n)+1-A004525(n)`
-/

namespace A060806.P12006374898289884890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263449 n + (1 - A004525 n)

end

end A060806.P12006374898289884890

namespace A060806

/-- `A263449(n)+1-A004525(n)` -/
def P12006374898289884890.Spec : Prop :=
  ∀ n, P12006374898289884890.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P10609438605536601509

`A159966(n)+2-A004525(n)`
-/

namespace A060806.P10609438605536601509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159966 n + (2 - A004525 n)

end

end A060806.P10609438605536601509

namespace A060806

/-- `A159966(n)+2-A004525(n)` -/
def P10609438605536601509.Spec : Prop :=
  ∀ n, P10609438605536601509.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P13383607325096513850

`A138191(n+1)+A121496(n+1)`
-/

namespace A060806.P13383607325096513850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138191 (n + 1) + A121496 (n + 1)

end

end A060806.P13383607325096513850

namespace A060806

/-- `A138191(n+1)+A121496(n+1)` -/
def P13383607325096513850.Spec : Prop :=
  ∀ n, P13383607325096513850.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P3948423155934865989

`A047578(n+1)-A047273(n+1)`
-/

namespace A060806.P3948423155934865989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047578 (n + 1) - A047273 (n + 1)

end

end A060806.P3948423155934865989

namespace A060806

/-- `A047578(n+1)-A047273(n+1)` -/
def P3948423155934865989.Spec : Prop :=
  ∀ n, P3948423155934865989.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P17033255715157372468

`abs(∑[A134430(n+1)])`
-/

namespace A060806.P17033255715157372468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134430 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A060806.P17033255715157372468

namespace A060806

/-- `abs(∑[A134430(n+1)])` -/
def P17033255715157372468.Spec : Prop :=
  ∀ n, P17033255715157372468.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P1137874094073539588

`A110657(n+1)+A030451(A030451(n+1))`
-/

namespace A060806.P1137874094073539588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110657 (n + 1) + A030451 (A030451 (n + 1)).toNat

end

end A060806.P1137874094073539588

namespace A060806

/-- `A110657(n+1)+A030451(A030451(n+1))` -/
def P1137874094073539588.Spec : Prop :=
  ∀ n, P1137874094073539588.a n = A060806 (n + 1)

end A060806

/-! ## A060806.P11737295235970947633

`A028242(n+1)+A271324(n+1)-A271324(n)`
-/

namespace A060806.P11737295235970947633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (n + 1) + (A271324 (n + 1) - A271324 n)

end

end A060806.P11737295235970947633

namespace A060806

/-- `A028242(n+1)+A271324(n+1)-A271324(n)` -/
def P11737295235970947633.Spec : Prop :=
  ∀ n, P11737295235970947633.a n = A060806 (n + 1)

end A060806

/-!
# A060810: Numbers whose squares have their digits in strictly increasing order.

The programs for A060810, there is no canonical definition to state claims against.
-/

/-! ## A060810.P1673010077083388690

`sqrt(A122683(n+1))`
-/

namespace A060810.P1673010077083388690
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A122683 (n + 1) : ℝ)

end

end A060810.P1673010077083388690

/-! ## A060810.P7651057411453926210

`A122683(n+1)^(A060576(n)/2)`
-/

namespace A060810.P7651057411453926210
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A122683 (n + 1) : ℝ) ^ ((A060576 n : ℚ) / 2 : ℝ)

end

end A060810.P7651057411453926210

/-! ## A060810.P11765084600539952241

`∩[A028819(n+1), A050741(n+1)]`
-/

namespace A060810.P11765084600539952241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050741 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060810.P11765084600539952241

/-! ## A060810.P8483945866130556572

`∩[A028819(n+1), A052061(n+1)]`
-/

namespace A060810.P8483945866130556572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028819 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060810.P8483945866130556572

/-! ## A060810.P17713408863382586423

`∩[A050741(n+1), A234841(n+1)]`
-/

namespace A060810.P17713408863382586423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050741 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060810.P17713408863382586423

/-!
# A060811: Numbers whose square has a majority of one digit.

The programs for A060811, there is no canonical definition to state claims against.
-/

/-! ## A060811.P3837573103051341683

`sqrt(A182020(1+n))`
-/

namespace A060811.P3837573103051341683
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A182020 (1 + n) : ℝ)

end

end A060811.P3837573103051341683

/-! ## A060811.P4314278979605328756

`A182020(n+1)^(1/A040001(A005843(n)))`
-/

namespace A060811.P4314278979605328756
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A182020 (n + 1) : ℝ) ^ (1 / (A040001 (A005843 n).toNat : ℚ) : ℝ)

end

end A060811.P4314278979605328756

/-! ## A060811.P11492461712628643683

`A056926(A182020(n+1))`
-/

namespace A060811.P11492461712628643683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (A182020 (n + 1)).toNat

end

end A060811.P11492461712628643683

/-! ## A060811.P6363475263484584813

`A018851(A182020(n+1))`
-/

namespace A060811.P6363475263484584813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018851 (A182020 (n + 1)).toNat

end

end A060811.P6363475263484584813

/-! ## A060811.P14654704475117513010

`A000196(A182020(n+1))`
-/

namespace A060811.P14654704475117513010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000196 (A182020 (n + 1)).toNat

end

end A060811.P14654704475117513010

/-!
# A060812: Numbers whose square has a majority of one digit and does not end in 0.

The programs for A060812, there is no canonical definition to state claims against.
-/

/-! ## A060812.P2804994960459624896

`∩[A060811(n+1), A067251(n+1)]`
-/

namespace A060812.P2804994960459624896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060811 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067251 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060812.P2804994960459624896

/-! ## A060812.P17677203253603846827

`record[A004151(A060811(2+n))]`
-/

namespace A060812.P17677203253603846827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004151 (A060811 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060812.P17677203253603846827

/-! ## A060812.P18010171092273407326

`filter[A060811(1+n), A168184(#)]`
-/

namespace A060812.P18010171092273407326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060811 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168184 (f1 j).toNat = 1) n)

end

end A060812.P18010171092273407326

/-! ## A060812.P18134739926124353950

`∩[A060811(n+1), A277061(n+1)]`
-/

namespace A060812.P18134739926124353950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060811 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277061 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060812.P18134739926124353950

/-! ## A060812.P14926351318116096832

`A016070(n+4)%A007749(A331788(n+1))`
-/

namespace A060812.P14926351318116096832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016070 (n + 4)) (A007749 (A331788 (n + 1)).toNat)

end

end A060812.P14926351318116096832

/-!
# A060814: Numbers whose cubes contain more than half the same digit and do not end in 0.

The programs for A060814, there is no canonical definition to state claims against.
-/

/-! ## A060814.P8185867574551710834

`∑[A272904(n^3+1-n)]`
-/

namespace A060814.P8185867574551710834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272904 ((n ^ 3 : ℤ) + (1 - (n : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060814.P8185867574551710834

/-!
# A060815: Powers of 2 with each digit a power of 2 (only digits 0,1,2,4,8 are used).

The programs for A060815, there is no canonical definition to state claims against.
-/

/-! ## A060815.P6329311031365929853

`∏[2^(col(3*n)+1)]`
-/

namespace A060815.P6329311031365929853
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (SequenceMachineLib.triCol (3 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060815.P6329311031365929853

/-!
# A060816: a(0) = 1; a(n) = (5*3^(n-1) - 1)/2 for n > 0.

The programs for A060816, the canonical program `A060816.P7165518551279609164` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060816 has offset 0).

The definition of A060816 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060816.P11242606448633046351

`ogf((1-2x+2x^2)/(1-4x+3x^2))`
-/

namespace A060816.P11242606448633046351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2] [1, -4, 3] n

end

end A060816.P11242606448633046351

namespace A060816

/-- `ogf((1-2x+2x^2)/(1-4x+3x^2))` -/
def P11242606448633046351.Spec : Prop :=
  ∀ n, P11242606448633046351.a n = A060816 n

/-- Found by the tactic `generating_function`. -/
theorem P11242606448633046351.correct : P11242606448633046351.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060816, Nat.add_sub_cancel, A060816.P11242606448633046351.a, A060816.P7165518551279609164.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060816

/-! ## A060816.P7165518551279609164

`3*a(n-1)+1` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060816

/-- `3*a(n-1)+1` -/
def P7165518551279609164.Spec : Prop :=
  ∀ n, (P7165518551279609164.a n : ℤ) = A060816 n

theorem P7165518551279609164.correct : P7165518551279609164.Spec := by
  intro n
  simp only [A060816]

end A060816

/-! ## A060816.P16722675224292319740

`a(n-1)+A005030(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A060816.P16722675224292319740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + A005030 (n - 2)

end

end A060816.P16722675224292319740

namespace A060816

/-- `a(n-1)+A005030(n-2)` -/
def P16722675224292319740.Spec : Prop :=
  ∀ n, P16722675224292319740.a n = A060816 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16722675224292319740.correct : P16722675224292319740.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060816] [A060816.P16722675224292319740.a, A060816.P7165518551279609164.a] [A005030, A005030.P15967928547537346890.a]

end A060816

/-! ## A060816.P7306324610028373611

`A017209(a(n-2))` with `a(0)=1, a(1)=2, a(2)=7`
-/

namespace A060816.P7306324610028373611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7] fun n a =>
  A017209 (a (n - 2)).toNat

end

end A060816.P7306324610028373611

namespace A060816

/-- `A017209(a(n-2))` -/
def P7306324610028373611.Spec : Prop :=
  ∀ n, P7306324610028373611.a n = A060816 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7306324610028373611.correct : P7306324610028373611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060816] [A060816.P7306324610028373611.a, A060816.P7165518551279609164.a] [A017209, A017209.P14094936957545695605.a]

end A060816

/-! ## A060816.P17633329882580703371

`round(∑[5*3^(n-2)])`
-/

namespace A060816.P17633329882580703371
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  5 * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060816.P17633329882580703371

namespace A060816

/-- `round(∑[5*3^(n-2)])` -/
def P17633329882580703371.Spec : Prop :=
  ∀ n, P17633329882580703371.a n = A060816 n

end A060816

/-! ## A060816.P3708478662372644515

`lcm(3, a(n-1))+1` with `a(0)=1, a(1)=2`
-/

namespace A060816.P3708478662372644515
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  Nat.lcm 3 (a (n - 1)) + 1

end

end A060816.P3708478662372644515

namespace A060816

/-- `lcm(3, a(n-1))+1` -/
def P3708478662372644515.Spec : Prop :=
  ∀ n, (P3708478662372644515.a n : ℤ) = A060816 n

end A060816

/-! ## A060816.P8508398403712223836

`∑[3*a(n-1)]` with `a(0)=1, a(1)=1, a(2)=5`
-/

namespace A060816.P8508398403712223836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 5] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060816.P8508398403712223836

namespace A060816

/-- `∑[3*a(n-1)]` -/
def P8508398403712223836.Spec : Prop :=
  ∀ n, (P8508398403712223836.a n : ℤ) = A060816 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8508398403712223836.correct : P8508398403712223836.Spec := by
  sequence_tactic Tactics.keepers_merged [A060816] [A060816.P8508398403712223836.f1, A060816.P8508398403712223836.a, A060816.P7165518551279609164.a] []

end A060816

/-! ## A060816.P7600116819318880979

`or(2, 3*a(n-1)-1)` with `a(0)=1`
-/

namespace A060816.P7600116819318880979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor 2 (3 * a (n - 1) - 1)

end

end A060816.P7600116819318880979

namespace A060816

/-- `or(2, 3*a(n-1)-1)` -/
def P7600116819318880979.Spec : Prop :=
  ∀ n, P7600116819318880979.a n = A060816 n

end A060816

/-! ## A060816.P1580499292523733435

`4-3*(1-a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A060816.P1580499292523733435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 - 3 * (1 - a (n - 1))

end

end A060816.P1580499292523733435

namespace A060816

/-- `4-3*(1-a(n-1))` -/
def P1580499292523733435.Spec : Prop :=
  ∀ n, P1580499292523733435.a n = A060816 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1580499292523733435.correct : P1580499292523733435.Spec := by
  sequence_tactic Tactics.keepers_merged [A060816] [A060816.P1580499292523733435.a, A060816.P7165518551279609164.a] []

end A060816

/-! ## A060816.P16179120099550016675

`a(n-1)/(1-2/3)+1` with `a(0)=1, a(1)=2`
-/

namespace A060816.P16179120099550016675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) / (1 - (2 : ℚ) / 3) + 1

end

end A060816.P16179120099550016675

namespace A060816

/-- `a(n-1)/(1-2/3)+1` -/
def P16179120099550016675.Spec : Prop :=
  ∀ n, P16179120099550016675.a n = (A060816 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16179120099550016675.correct : P16179120099550016675.Spec := by
  sequence_tactic Tactics.offset_window_closers [A060816] [A060816.P16179120099550016675.a, A060816.P7165518551279609164.a] []

end A060816

/-! ## A060816.P6766932010842999619

`1-a(n-1)/(2/3-1)` with `a(0)=1, a(1)=2`
-/

namespace A060816.P6766932010842999619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  1 - a (n - 1) / ((2 : ℚ) / 3 - 1)

end

end A060816.P6766932010842999619

namespace A060816

/-- `1-a(n-1)/(2/3-1)` -/
def P6766932010842999619.Spec : Prop :=
  ∀ n, P6766932010842999619.a n = (A060816 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6766932010842999619.correct : P6766932010842999619.Spec := by
  sequence_tactic Tactics.offset_window_closers [A060816] [A060816.P6766932010842999619.a, A060816.P7165518551279609164.a] []

end A060816

/-! ## A060816.P1588115415765943370

`a(n-1)+a(n-1)+a(n-1)+1` with `a(0)=1, a(1)=2`
-/

namespace A060816.P1588115415765943370
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + 1))

end

end A060816.P1588115415765943370

namespace A060816

/-- `a(n-1)+a(n-1)+a(n-1)+1` -/
def P1588115415765943370.Spec : Prop :=
  ∀ n, (P1588115415765943370.a n : ℤ) = A060816 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1588115415765943370.correct : P1588115415765943370.Spec := by
  intro n
  simp only [A060816, Nat.add_sub_cancel, A060816.P1588115415765943370.a, A060816.P7165518551279609164.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A060816

/-! ## A060816.P2523260688426042681

`2-floor(1-a(n-1)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A060816.P2523260688426042681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 - (1 - a (n - 1) - a (n - 1) - a (n - 1))

end

end A060816.P2523260688426042681

namespace A060816

/-- `2-floor(1-a(n-1)-a(n-1)-a(n-1))` -/
def P2523260688426042681.Spec : Prop :=
  ∀ n, P2523260688426042681.a n = A060816 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2523260688426042681.correct : P2523260688426042681.Spec := by
  sequence_tactic Tactics.keepers_merged [A060816] [A060816.P2523260688426042681.a, A060816.P7165518551279609164.a] []

end A060816

/-! ## A060816.P17143261491647402055

`A120463(2*n)+1`
-/

namespace A060816.P17143261491647402055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120463 (2 * n) + 1

end

end A060816.P17143261491647402055

namespace A060816

/-- `A120463(2*n)+1` -/
def P17143261491647402055.Spec : Prop :=
  ∀ n, P17143261491647402055.a n = A060816 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17143261491647402055.correct : P17143261491647402055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060816] [A060816.P17143261491647402055.a, A060816.P7165518551279609164.a] [A120463, A120463.P10013612852783825773.a]

end A060816

/-! ## A060816.P13562918442139042411

`∑{#}[n, C(n, #)*A084214(#)]`
-/

namespace A060816.P13562918442139042411
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A084214 k

end

end A060816.P13562918442139042411

namespace A060816

/-- `∑{#}[n, C(n, #)*A084214(#)]` -/
def P13562918442139042411.Spec : Prop :=
  ∀ n, P13562918442139042411.a n = A060816 n

end A060816

/-! ## A060816.P7998165245320663016

`A198645(n-2)-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A060816.P7998165245320663016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A198645 (n - 2) - a (n - 1)

end

end A060816.P7998165245320663016

namespace A060816

/-- `A198645(n-2)-a(n-1)` -/
def P7998165245320663016.Spec : Prop :=
  ∀ n, P7998165245320663016.a n = A060816 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7998165245320663016.correct : P7998165245320663016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060816] [A060816.P7998165245320663016.a, A060816.P7165518551279609164.a] [A198645, A198645.P3842985802180507859.a]

end A060816

/-! ## A060816.P2505820526303553012

`A181655(A004273(n))`
-/

namespace A060816.P2505820526303553012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181655 (A004273 n).toNat

end

end A060816.P2505820526303553012

namespace A060816

/-- `A181655(A004273(n))` -/
def P2505820526303553012.Spec : Prop :=
  ∀ n, P2505820526303553012.a n = A060816 n

end A060816

/-! ## A060816.P18442789291052116429

`A133494(n)+A003462(n)`
-/

namespace A060816.P18442789291052116429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133494 n + A003462 n

end

end A060816.P18442789291052116429

namespace A060816

/-- `A133494(n)+A003462(n)` -/
def P18442789291052116429.Spec : Prop :=
  ∀ n, P18442789291052116429.a n = A060816 n

end A060816

/-! ## A060816.P2493921527206961054

`A261547(n)+A140429(n)`
-/

namespace A060816.P2493921527206961054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261547 n + A140429 n

end

end A060816.P2493921527206961054

namespace A060816

/-- `A261547(n)+A140429(n)` -/
def P2493921527206961054.Spec : Prop :=
  ∀ n, P2493921527206961054.a n = A060816 n

end A060816

/-! ## A060816.P17034188810725898793

`A083313(n)-A000392(n)`
-/

namespace A060816.P17034188810725898793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083313 n - A000392 n

end

end A060816.P17034188810725898793

namespace A060816

/-- `A083313(n)-A000392(n)` -/
def P17034188810725898793.Spec : Prop :=
  ∀ n, P17034188810725898793.a n = A060816 n

end A060816

/-!
# A060817: Size of the automorphism group of the alternating group A_n.

The programs for A060817, there is no canonical definition to state claims against.
-/

/-! ## A060817.P10721119973404596903

`and(-5, A060249(n+1))`
-/

namespace A060817.P10721119973404596903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-5) (A060249 (n + 1))

end

end A060817.P10721119973404596903

/-! ## A060817.P5346067153609459048

`gcd(A060249(n+1), A326938(A057340(n+1)))`
-/

namespace A060817.P5346067153609459048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A060249 (n + 1)) (A326938 (A057340 (n + 1)).toNat)

end

end A060817.P5346067153609459048

/-! ## A060817.P9938218818603681353

`A060249(n+1)-and(4, A355378(n))`
-/

namespace A060817.P9938218818603681353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060249 (n + 1) - Int.land 4 (A355378 n)

end

end A060817.P9938218818603681353

/-! ## A060817.P9117590329846176385

`A060249(n+1)%A071099(Δ[A007504(n)])`
-/

namespace A060817.P9117590329846176385
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060249 (n + 1)) (A071099 (f1 (n + 1) - f1 n).toNat)

end

end A060817.P9117590329846176385

/-! ## A060817.P13499458922122938356

`A060249(n+1)%Δ[A307661(n)]`
-/

namespace A060817.P13499458922122938356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307661 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060249 (n + 1)) (f1 (n + 1) - f1 n)

end

end A060817.P13499458922122938356

/-!
# A060818: a(n) = 2^(n - HammingWeight(n)) = 2^(n - BitCount(n)) = 2^(n - A000120(n)).

The programs for A060818, the canonical program `A060818.P15252789731358603356` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060818 has offset 0).

The definition of A060818 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060818.P15252789731358603356

`2^A011371(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060818

/-- `2^A011371(n)` -/
def P15252789731358603356.Spec : Prop :=
  ∀ n, P15252789731358603356.a n = (A060818 n : ℚ)

end A060818

/-! ## A060818.P15152462292876898180

`2^(n-A000120(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A060818.P15152462292876898180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - A000120 n : ℤ)

end

end A060818.P15152462292876898180

namespace A060818

/-- `2^(n-A000120(n))` -/
def P15152462292876898180.Spec : Prop :=
  ∀ n, P15152462292876898180.a n = (A060818 n : ℚ)

end A060818

/-! ## A060818.P16870427764637465050

`gcd(n!, 2^n)`
-/

namespace A060818.P16870427764637465050
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (Nat.factorial n) (2 ^ n)

end

end A060818.P16870427764637465050

namespace A060818

/-- `gcd(n!, 2^n)` -/
def P16870427764637465050.Spec : Prop :=
  ∀ n, (P16870427764637465050.a n : ℤ) = A060818 n

end A060818

/-! ## A060818.P15680886668473012709

`n!*A063079(n+1)/A334907(n)`
-/

namespace A060818.P15680886668473012709
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial n : ℤ) * A063079 (n + 1) : ℚ) / (A334907 n : ℚ)

end

end A060818.P15680886668473012709

namespace A060818

/-- `n!*A063079(n+1)/A334907(n)` -/
def P15680886668473012709.Spec : Prop :=
  ∀ n, P15680886668473012709.a n = (A060818 n : ℚ)

end A060818

/-! ## A060818.P3111056880840699250

`∏[gcd(2^row(n), n)]`
-/

namespace A060818.P3111056880840699250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (2 ^ SequenceMachineLib.triRow n) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060818.P3111056880840699250

namespace A060818

/-- `∏[gcd(2^row(n), n)]` -/
def P3111056880840699250.Spec : Prop :=
  ∀ n, (P3111056880840699250.a n : ℤ) = A060818 n

end A060818

/-! ## A060818.P6850477044139514623

`2^∑[∑{e}[and(n, -n), #]]`
-/

namespace A060818.P6850477044139514623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060818.P6850477044139514623

namespace A060818

/-- `2^∑[∑{e}[and(n, -n), #]]` -/
def P6850477044139514623.Spec : Prop :=
  ∀ n, (P6850477044139514623.a n : ℤ) = A060818 n

end A060818

/-! ## A060818.P12802639489585746877

`2^∑[∑{e}[or(n, -n), #]]`
-/

namespace A060818.P12802639489585746877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060818.P12802639489585746877

namespace A060818

/-- `2^∑[∑{e}[or(n, -n), #]]` -/
def P12802639489585746877.Spec : Prop :=
  ∀ n, (P12802639489585746877.a n : ℤ) = A060818 n

end A060818

/-! ## A060818.P8338624109958469500

`and(n, -n)*a(n-1)` with `a(0)=1`
-/

namespace A060818.P8338624109958469500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (n : ℤ) (-(n : ℤ)) * a (n - 1)

end

end A060818.P8338624109958469500

namespace A060818

/-- `and(n, -n)*a(n-1)` -/
def P8338624109958469500.Spec : Prop :=
  ∀ n, P8338624109958469500.a n = A060818 n

end A060818

/-! ## A060818.P10473354521797486422

`2^val(n, 2)*a(n-1)` with `a(0)=1`
-/

namespace A060818.P10473354521797486422
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ SequenceMachineLib.valuation n 2 * a (n - 1)

end

end A060818.P10473354521797486422

namespace A060818

/-- `2^val(n, 2)*a(n-1)` -/
def P10473354521797486422.Spec : Prop :=
  ∀ n, (P10473354521797486422.a n : ℤ) = A060818 n

end A060818

/-! ## A060818.P6205097882692494758

`abs(or(n, -n))*a(n-1)` with `a(0)=1`
-/

namespace A060818.P6205097882692494758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |Int.lor (n : ℤ) (-(n : ℤ))| * a (n - 1)

end

end A060818.P6205097882692494758

namespace A060818

/-- `abs(or(n, -n))*a(n-1)` -/
def P6205097882692494758.Spec : Prop :=
  ∀ n, P6205097882692494758.a n = A060818 n

end A060818

/-! ## A060818.P7141801457923387468

`-(or(n, -n)*a(n-1))` with `a(0)=1`
-/

namespace A060818.P7141801457923387468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -(Int.lor (n : ℤ) (-(n : ℤ)) * a (n - 1))

end

end A060818.P7141801457923387468

namespace A060818

/-- `-(or(n, -n)*a(n-1))` -/
def P7141801457923387468.Spec : Prop :=
  ∀ n, P7141801457923387468.a n = A060818 n

end A060818

/-! ## A060818.P12246971619363593478

`(n-and(n, n-1))*a(n-1)` with `a(0)=1`
-/

namespace A060818.P12246971619363593478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((n : ℤ) - Int.land (n : ℤ) ((n : ℤ) - 1)) * a (n - 1)

end

end A060818.P12246971619363593478

namespace A060818

/-- `(n-and(n, n-1))*a(n-1)` -/
def P12246971619363593478.Spec : Prop :=
  ∀ n, P12246971619363593478.a n = A060818 n

end A060818

/-! ## A060818.P1876807377032061583

`(or(n, n-1)-(n-1))*a(n-1)` with `a(0)=1`
-/

namespace A060818.P1876807377032061583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lor (n : ℤ) ((n : ℤ) - 1) - ((n : ℤ) - 1)) * a (n - 1)

end

end A060818.P1876807377032061583

namespace A060818

/-- `(or(n, n-1)-(n-1))*a(n-1)` -/
def P1876807377032061583.Spec : Prop :=
  ∀ n, P1876807377032061583.a n = A060818 n

end A060818

/-! ## A060818.P5007439585173214590

`A004731(or(1, n))`
-/

namespace A060818.P5007439585173214590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004731 (Nat.lor 1 n)

end

end A060818.P5007439585173214590

namespace A060818

/-- `A004731(or(1, n))` -/
def P5007439585173214590.Spec : Prop :=
  ∀ n, P5007439585173214590.a n = A060818 n

end A060818

/-! ## A060818.P996882452573398696

`A240988(or(1, n))`
-/

namespace A060818.P996882452573398696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240988 (Nat.lor 1 n)

end

end A060818.P996882452573398696

namespace A060818

/-- `A240988(or(1, n))` -/
def P996882452573398696.Spec : Prop :=
  ∀ n, P996882452573398696.a n = A060818 n

end A060818

/-! ## A060818.P9731507104229656399

`A380910(or(1, n))`
-/

namespace A060818.P9731507104229656399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380910 (Nat.lor 1 n)

end

end A060818.P9731507104229656399

namespace A060818

/-- `A380910(or(1, n))` -/
def P9731507104229656399.Spec : Prop :=
  ∀ n, P9731507104229656399.a n = A060818 n

end A060818

/-! ## A060818.P4805998922799663435

`A046161(floor(n/2))`
-/

namespace A060818.P4805998922799663435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046161 ⌊(n : ℚ) / 2⌋.toNat

end

end A060818.P4805998922799663435

namespace A060818

/-- `A046161(floor(n/2))` -/
def P4805998922799663435.Spec : Prop :=
  ∀ n, P4805998922799663435.a n = A060818 n

end A060818

/-! ## A060818.P671926040483130447

`A086117(n+1)/2`
-/

namespace A060818.P671926040483130447
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A086117 (n + 1) : ℚ) / 2

end

end A060818.P671926040483130447

namespace A060818

/-- `A086117(n+1)/2` -/
def P671926040483130447.Spec : Prop :=
  ∀ n, P671926040483130447.a n = (A060818 n : ℚ)

end A060818

/-! ## A060818.P10040121327462672879

`2^A397779(3*n)`
-/

namespace A060818.P10040121327462672879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A397779 (3 * n) : ℤ)

end

end A060818.P10040121327462672879

namespace A060818

/-- `2^A397779(3*n)` -/
def P10040121327462672879.Spec : Prop :=
  ∀ n, P10040121327462672879.a n = (A060818 n : ℚ)

end A060818

/-! ## A060818.P14471581825392337654

`A004730(or(1, n)-1)`
-/

namespace A060818.P14471581825392337654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004730 (Nat.lor 1 n - 1)

end

end A060818.P14471581825392337654

namespace A060818

/-- `A004730(or(1, n)-1)` -/
def P14471581825392337654.Spec : Prop :=
  ∀ n, P14471581825392337654.a n = A060818 n

end A060818

/-!
# A060819: a(n) = n / gcd(n,4).

The programs for A060819, the canonical program `A060819.P9786283173425360720` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060819 has offset 1).

The definition of A060819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060819.P17879602298379971292

`lcm(n+1, 4)/4`
-/

namespace A060819.P17879602298379971292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 1) 4 : ℚ) / 4

end

end A060819.P17879602298379971292

namespace A060819

/-- `lcm(n+1, 4)/4` -/
def P17879602298379971292.Spec : Prop :=
  ∀ n, P17879602298379971292.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P16786114506654225148

`(n+1)/gcd(n+1, 4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A060819.P16786114506654225148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Nat.gcd (n + 1) 4 : ℚ)

end

end A060819.P16786114506654225148

namespace A060819

/-- `(n+1)/gcd(n+1, 4)` -/
def P16786114506654225148.Spec : Prop :=
  ∀ n, P16786114506654225148.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P5426585438498134200

`ogf((1+x+3x^2+x^3+3x^4+x^5+x^6)/(1-2x^4+x^8))`
-/

namespace A060819.P5426585438498134200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 1, 3, 1, 1] [1, 0, 0, 0, -2, 0, 0, 0, 1] n

end

end A060819.P5426585438498134200

namespace A060819

/-- `ogf((1+x+3x^2+x^3+3x^4+x^5+x^6)/(1-2x^4+x^8))` -/
def P5426585438498134200.Spec : Prop :=
  ∀ n, P5426585438498134200.a n = A060819 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5426585438498134200.correct : P5426585438498134200.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060819, Nat.add_sub_cancel, A060819.P5426585438498134200.a, A060819.P9786283173425360720.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060819

/-! ## A060819.P9786283173425360720

`2*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=1, a(4)=5, a(5)=3, a(6)=7, a(7)=2`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060819

/-- `2*a(n-4)-a(n-8)` -/
def P9786283173425360720.Spec : Prop :=
  ∀ n, P9786283173425360720.a n = A060819 (n + 1)

theorem P9786283173425360720.correct : P9786283173425360720.Spec := by
  intro n
  simp only [A060819, Nat.add_sub_cancel]

end A060819

/-! ## A060819.P9665371042765169090

`A109045(n+1)/4`
-/

namespace A060819.P9665371042765169090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A109045 (n + 1) : ℚ) / 4

end

end A060819.P9665371042765169090

namespace A060819

/-- `A109045(n+1)/4` -/
def P9665371042765169090.Spec : Prop :=
  ∀ n, P9665371042765169090.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P2172564425308894203

`(n+1)/A109008(n+1)`
-/

namespace A060819.P2172564425308894203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A109008 (n + 1) : ℚ)

end

end A060819.P2172564425308894203

namespace A060819

/-- `(n+1)/A109008(n+1)` -/
def P2172564425308894203.Spec : Prop :=
  ∀ n, P2172564425308894203.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P6938887108464583781

`A167192(C(n+5, 2)+4)`
-/

namespace A060819.P6938887108464583781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167192 (Nat.choose (n + 5) 2 + 4)

end

end A060819.P6938887108464583781

namespace A060819

/-- `A167192(C(n+5, 2)+4)` -/
def P6938887108464583781.Spec : Prop :=
  ∀ n, P6938887108464583781.a n = A060819 (n + 1)

end A060819

/-! ## A060819.P6675912298816086202

`(n+1)/((n^3)%4+1)`
-/

namespace A060819.P6675912298816086202
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((n ^ 3 % 4 + 1 : ℕ) : ℚ)

end

end A060819.P6675912298816086202

namespace A060819

/-- `(n+1)/((n^3)%4+1)` -/
def P6675912298816086202.Spec : Prop :=
  ∀ n, P6675912298816086202.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P8721610784902283090

`(n+1)/∑[3/a(n-2)]` with `a(0)=1, a(1)=1, a(2)=-1`
-/

namespace A060819.P8721610784902283090
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 1, -1] fun n f1 =>
  3 / f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060819.P8721610784902283090

namespace A060819

/-- `(n+1)/∑[3/a(n-2)]` -/
def P8721610784902283090.Spec : Prop :=
  ∀ n, P8721610784902283090.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P1481471364130454038

`(n+1)/and(2*n+1, n+1-and(n-1, n-2))`
-/

namespace A060819.P1481471364130454038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (Int.land (2 * n + 1 : ℤ) ((n + 1 : ℤ) - Int.land ((n : ℤ) - 1) ((n : ℤ) - 2)) : ℚ)

end

end A060819.P1481471364130454038

namespace A060819

/-- `(n+1)/and(2*n+1, n+1-and(n-1, n-2))` -/
def P1481471364130454038.Spec : Prop :=
  ∀ n, P1481471364130454038.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P15350148103848046839

`abs(∑[A215205(n)])`
-/

namespace A060819.P15350148103848046839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215205 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A060819.P15350148103848046839

namespace A060819

/-- `abs(∑[A215205(n)])` -/
def P15350148103848046839.Spec : Prop :=
  ∀ n, P15350148103848046839.a n = A060819 (n + 1)

end A060819

/-! ## A060819.P6221242316450222462

`sqrt(A181318(n+1))`
-/

namespace A060819.P6221242316450222462
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A181318 (n + 1) : ℝ)

end

end A060819.P6221242316450222462

namespace A060819

/-- `sqrt(A181318(n+1))` -/
def P6221242316450222462.Spec : Prop :=
  ∀ n, P6221242316450222462.a n = (A060819 (n + 1) : ℝ)

end A060819

/-! ## A060819.P17271257782858629259

`gcd(∑[n], A129995(n))`
-/

namespace A060819.P17271257782858629259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A129995 n)

end

end A060819.P17271257782858629259

namespace A060819

/-- `gcd(∑[n], A129995(n))` -/
def P17271257782858629259.Spec : Prop :=
  ∀ n, (P17271257782858629259.a n : ℤ) = A060819 (n + 1)

end A060819

/-! ## A060819.P11643268988941469328

`A068219(n+1)/3`
-/

namespace A060819.P11643268988941469328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A068219 (n + 1) : ℚ) / 3

end

end A060819.P11643268988941469328

namespace A060819

/-- `A068219(n+1)/3` -/
def P11643268988941469328.Spec : Prop :=
  ∀ n, P11643268988941469328.a n = (A060819 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11643268988941469328.correct : P11643268988941469328.Spec := by
  intro n
  simp only [A060819, Nat.add_sub_cancel, A060819.P11643268988941469328.a, A060819.P9786283173425360720.a, A068219, A068219.P5528515115272368905.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060819

/-! ## A060819.P1767179654226332055

`gcd(n+1, A330082(n))`
-/

namespace A060819.P1767179654226332055
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A330082 n)

end

end A060819.P1767179654226332055

namespace A060819

/-- `gcd(n+1, A330082(n))` -/
def P1767179654226332055.Spec : Prop :=
  ∀ n, (P1767179654226332055.a n : ℤ) = A060819 (n + 1)

end A060819

/-! ## A060819.P3850647651713757525

`∑[n+1]/A176743(n)`
-/

namespace A060819.P3850647651713757525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A176743 n : ℚ)

end

end A060819.P3850647651713757525

namespace A060819

/-- `∑[n+1]/A176743(n)` -/
def P3850647651713757525.Spec : Prop :=
  ∀ n, P3850647651713757525.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P15624590441584831368

`(n+1)/(A109718(n)+1)`
-/

namespace A060819.P15624590441584831368
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A109718 n + 1 : ℚ)

end

end A060819.P15624590441584831368

namespace A060819

/-- `(n+1)/(A109718(n)+1)` -/
def P15624590441584831368.Spec : Prop :=
  ∀ n, P15624590441584831368.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P3609503499077087955

`(n+1)/2^A131743(n)`
-/

namespace A060819.P3609503499077087955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (2 : ℚ) ^ (A131743 n : ℤ)

end

end A060819.P3609503499077087955

namespace A060819

/-- `(n+1)/2^A131743(n)` -/
def P3609503499077087955.Spec : Prop :=
  ∀ n, P3609503499077087955.a n = (A060819 (n + 1) : ℚ)

end A060819

/-! ## A060819.P6020981802517570973

`(n+1)/sqrt(A010156(n+1))`
-/

namespace A060819.P6020981802517570973
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.sqrt (A010156 (n + 1) : ℝ)

end

end A060819.P6020981802517570973

namespace A060819

/-- `(n+1)/sqrt(A010156(n+1))` -/
def P6020981802517570973.Spec : Prop :=
  ∀ n, P6020981802517570973.a n = (A060819 (n + 1) : ℝ)

end A060819

/-! ## A060819.P11781696916764059428

`A026741(A026741(n+1))`
-/

namespace A060819.P11781696916764059428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A026741 (n + 1)).toNat

end

end A060819.P11781696916764059428

namespace A060819

/-- `A026741(A026741(n+1))` -/
def P11781696916764059428.Spec : Prop :=
  ∀ n, P11781696916764059428.a n = A060819 (n + 1)

end A060819

/-!
# A060820: a(n) = (2*n-1)^2 + (2*n)^2.

The programs for A060820, the canonical program `A060820.P10858429723471655281` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060820 has offset 1).

The definition of A060820 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*(n+1)-1)²+(2*(n+1))²` (program `A060820.P10858429723471655281`, by `A060820.P10858429723471655281.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060820.P259768984619608552

`ogf((5+10x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A060820.P259768984619608552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 10, 1] [1, -3, 3, -1] n

end

end A060820.P259768984619608552

namespace A060820

/-- `ogf((5+10x+x^2)/(1-3x+3x^2-x^3))` -/
def P259768984619608552.Spec : Prop :=
  ∀ n, P259768984619608552.a n = A060820 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P259768984619608552.correct : P259768984619608552.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060820, Nat.add_sub_cancel, A060820.P259768984619608552.a, A060820.P10858429723471655281.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060820

/-! ## A060820.P10858429723471655281

`(2*(n+1)-1)²+(2*(n+1))²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060820

/-- `(2*(n+1)-1)²+(2*(n+1))²` -/
def P10858429723471655281.Spec : Prop :=
  ∀ n, P10858429723471655281.a n = A060820 (n + 1)

theorem P10858429723471655281.correct : P10858429723471655281.Spec := by
  intro n
  simp only [A060820, Nat.add_sub_cancel]

end A060820

/-! ## A060820.P2196705398498784693

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=5, a(1)=25, a(2)=61`
-/

namespace A060820.P2196705398498784693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 25, 61] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A060820.P2196705398498784693

namespace A060820

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P2196705398498784693.Spec : Prop :=
  ∀ n, P2196705398498784693.a n = A060820 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P2196705398498784693.correct : P2196705398498784693.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A060820, Nat.add_sub_cancel, A060820.P2196705398498784693.a, A060820.P10858429723471655281.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A060820, Nat.add_sub_cancel, A060820.P2196705398498784693.a, A060820.P10858429723471655281.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060820

/-! ## A060820.P16062066000154986584

`Δ[Δ[C(Δ[n²], 4)]]`
-/

namespace A060820.P16062066000154986584
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060820.P16062066000154986584

namespace A060820

/-- `Δ[Δ[C(Δ[n²], 4)]]` -/
def P16062066000154986584.Spec : Prop :=
  ∀ n, P16062066000154986584.a n = A060820 (n + 1)

end A060820

/-! ## A060820.P8291106640488396614

`or(1, ∑[16*n+4])`
-/

namespace A060820.P8291106640488396614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * n + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060820.P8291106640488396614

namespace A060820

/-- `or(1, ∑[16*n+4])` -/
def P8291106640488396614.Spec : Prop :=
  ∀ n, (P8291106640488396614.a n : ℤ) = A060820 (n + 1)

end A060820

/-! ## A060820.P12347323280370460543

`∑[xor(4, 16*n)]+1`
-/

namespace A060820.P12347323280370460543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (16 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A060820.P12347323280370460543

namespace A060820

/-- `∑[xor(4, 16*n)]+1` -/
def P12347323280370460543.Spec : Prop :=
  ∀ n, (P12347323280370460543.a n : ℤ) = A060820 (n + 1)

end A060820

/-! ## A060820.P6836717451814909563

`∑[or(5, 16*n)]-n`
-/

namespace A060820.P6836717451814909563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 5 (16 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A060820.P6836717451814909563

namespace A060820

/-- `∑[or(5, 16*n)]-n` -/
def P6836717451814909563.Spec : Prop :=
  ∀ n, P6836717451814909563.a n = A060820 (n + 1)

end A060820

/-! ## A060820.P11813064986134134376

`record[ceil(xor(3, n)²/2)]`
-/

namespace A060820.P11813064986134134376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 3 n ^ 2 : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060820.P11813064986134134376

namespace A060820

/-- `record[ceil(xor(3, n)²/2)]` -/
def P11813064986134134376.Spec : Prop :=
  ∀ n, P11813064986134134376.a n = A060820 (n + 1)

end A060820

/-! ## A060820.P13058731589110570248

`∑[a(n-1)+16]` with `a(0)=5, a(1)=20`
-/

namespace A060820.P13058731589110570248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 20] fun n f1 =>
  f1 (n - 1) + 16

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060820.P13058731589110570248

namespace A060820

/-- `∑[a(n-1)+16]` -/
def P13058731589110570248.Spec : Prop :=
  ∀ n, (P13058731589110570248.a n : ℤ) = A060820 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13058731589110570248.correct : P13058731589110570248.Spec := by
  sequence_tactic Tactics.keepers_merged [A060820] [A060820.P13058731589110570248.f1, A060820.P13058731589110570248.a, A060820.P10858429723471655281.a] []

end A060820

/-! ## A060820.P18335798130188132190

`(record[xor(3, n)²]+1)/2`
-/

namespace A060820.P18335798130188132190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1 : ℚ) / 2

end

end A060820.P18335798130188132190

namespace A060820

/-- `(record[xor(3, n)²]+1)/2` -/
def P18335798130188132190.Spec : Prop :=
  ∀ n, P18335798130188132190.a n = (A060820 (n + 1) : ℚ)

end A060820

/-! ## A060820.P11511407513986994205

`∑[ogf((5+10x+x^2)/(1-2x+x^2))]`
-/

namespace A060820.P11511407513986994205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 10, 1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060820.P11511407513986994205

namespace A060820

/-- `∑[ogf((5+10x+x^2)/(1-2x+x^2))]` -/
def P11511407513986994205.Spec : Prop :=
  ∀ n, P11511407513986994205.a n = A060820 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11511407513986994205.correct : P11511407513986994205.Spec := by
  sequence_tactic Tactics.keepers_merged [A060820] [A060820.P11511407513986994205.f1, A060820.P11511407513986994205.a, A060820.P10858429723471655281.a] []

end A060820

/-! ## A060820.P10039498251901839914

`n*record[lcm(4, n+3)]+5`
-/

namespace A060820.P10039498251901839914
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 5

end

end A060820.P10039498251901839914

namespace A060820

/-- `n*record[lcm(4, n+3)]+5` -/
def P10039498251901839914.Spec : Prop :=
  ∀ n, (P10039498251901839914.a n : ℤ) = A060820 (n + 1)

end A060820

/-! ## A060820.P794837570668908913

`a(n-1)+16*n+4` with `a(0)=5`
-/

namespace A060820.P794837570668908913
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + 16 * n + 4

end

end A060820.P794837570668908913

namespace A060820

/-- `a(n-1)+16*n+4` -/
def P794837570668908913.Spec : Prop :=
  ∀ n, (P794837570668908913.a n : ℤ) = A060820 (n + 1)

/-- Found by the tactic `induction_first_order`. -/
theorem P794837570668908913.correct : P794837570668908913.Spec := by
  intro n
  induction n with
  | zero => simp [A060820, A060820.P794837570668908913.a, A060820.P10858429723471655281.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A060820, Nat.add_sub_cancel, A060820.P794837570668908913.a, A060820.P10858429723471655281.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A060820

/-! ## A060820.P3915813238560812131

`record[(n+2)*2*xor(1, n)+1]`
-/

namespace A060820.P3915813238560812131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (2 * Nat.xor 1 n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060820.P3915813238560812131

namespace A060820

/-- `record[(n+2)*2*xor(1, n)+1]` -/
def P3915813238560812131.Spec : Prop :=
  ∀ n, (P3915813238560812131.a n : ℤ) = A060820 (n + 1)

end A060820

/-! ## A060820.P2838546302898405915

`xor(1, (2*n+1)*4*(n+1))`
-/

namespace A060820.P2838546302898405915
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 ((2 * n + 1) * (4 * (n + 1)))

end

end A060820.P2838546302898405915

namespace A060820

/-- `xor(1, (2*n+1)*4*(n+1))` -/
def P2838546302898405915.Spec : Prop :=
  ∀ n, (P2838546302898405915.a n : ℤ) = A060820 (n + 1)

end A060820

/-! ## A060820.P10931793127773868196

`ceil((2*n+1)/acot(4*(n+1)))`
-/

namespace A060820.P10931793127773868196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * n + 1 : ℝ) / SequenceMachineLib.acot (4 * (n + 1) : ℝ)⌉

end

end A060820.P10931793127773868196

namespace A060820

/-- `ceil((2*n+1)/acot(4*(n+1)))` -/
def P10931793127773868196.Spec : Prop :=
  ∀ n, P10931793127773868196.a n = A060820 (n + 1)

end A060820

/-! ## A060820.P18280404984189320040

`round(4*(n+1)/acot(2*n+1))`
-/

namespace A060820.P18280404984189320040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((4 * (n + 1) : ℝ) / SequenceMachineLib.acot (2 * n + 1 : ℝ))

end

end A060820.P18280404984189320040

namespace A060820

/-- `round(4*(n+1)/acot(2*n+1))` -/
def P18280404984189320040.Spec : Prop :=
  ∀ n, P18280404984189320040.a n = A060820 (n + 1)

end A060820

/-! ## A060820.P6189696780146469114

`abs(2*n+1-C(4*(n+1), 2))`
-/

namespace A060820.P6189696780146469114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n + 1 : ℤ) - (Nat.choose (4 * (n + 1)) 2 : ℤ)|

end

end A060820.P6189696780146469114

namespace A060820

/-- `abs(2*n+1-C(4*(n+1), 2))` -/
def P6189696780146469114.Spec : Prop :=
  ∀ n, P6189696780146469114.a n = A060820 (n + 1)

end A060820

/-! ## A060820.P9317013050339706523

`record[5-(2*n-lcm(n-2, 2*n))]`
-/

namespace A060820.P9317013050339706523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ((2 * n : ℤ) - (Int.lcm ((n : ℤ) - 2) (2 * n : ℤ) : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060820.P9317013050339706523

namespace A060820

/-- `record[5-(2*n-lcm(n-2, 2*n))]` -/
def P9317013050339706523.Spec : Prop :=
  ∀ n, P9317013050339706523.a n = A060820 (n + 1)

end A060820

/-! ## A060820.P3841915933578843891

`floor(a(n-1)/(n/(n+1))²)+5` with `a(0)=5`
-/

namespace A060820.P3841915933578843891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌊(a (n - 1) : ℚ) / ((n : ℚ) / (n + 1 : ℚ)) ^ 2⌋ + 5

end

end A060820.P3841915933578843891

namespace A060820

/-- `floor(a(n-1)/(n/(n+1))²)+5` -/
def P3841915933578843891.Spec : Prop :=
  ∀ n, P3841915933578843891.a n = A060820 (n + 1)

end A060820

/-!
# A060821: Triangle read by rows. T(n, k) are the coefficients of the Hermite polynomial of order n, for 0 <= k <= n.

The programs for A060821, the canonical program `A060821.P1285247460479228335` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060821 has offset 0).

The definition of A060821 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5163 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060821.P1285247460479228335

`2*T(n-1,k-1)-(col(n)+1)*T(n-1,k+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060821

/-- `2*T(n-1,k-1)-(col(n)+1)*T(n-1,k+1)` -/
def P1285247460479228335.Spec : Prop :=
  ∀ n, P1285247460479228335.a n = A060821 n

theorem P1285247460479228335.correct : P1285247460479228335.Spec := by
  intro n
  simp only [A060821]

end A060821

/-! ## A060821.P18105993325885986654

`2*(T(n-1,k-1)+(1-row(n))*T(n-2,k))` with `a(0)=1`
-/

namespace A060821.P18105993325885986654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUpLeft a n + (1 - (SequenceMachineLib.triRow n : ℤ)) * SequenceMachineLib.triUp2 a n)

end

end A060821.P18105993325885986654

namespace A060821

/-- `2*(T(n-1,k-1)+(1-row(n))*T(n-2,k))` -/
def P18105993325885986654.Spec : Prop :=
  ∀ n, P18105993325885986654.a n = A060821 n

end A060821

/-! ## A060821.P8760824887593925846

`2*(T(n-1,k-1)-(row(n)-1)*T(n-2,k))` with `a(0)=1`
-/

namespace A060821.P8760824887593925846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (SequenceMachineLib.triUpLeft a n - ((SequenceMachineLib.triRow n : ℤ) - 1) * SequenceMachineLib.triUp2 a n)

end

end A060821.P8760824887593925846

namespace A060821

/-- `2*(T(n-1,k-1)-(row(n)-1)*T(n-2,k))` -/
def P8760824887593925846.Spec : Prop :=
  ∀ n, P8760824887593925846.a n = A060821 n

end A060821

/-! ## A060821.P9496405435092349282

`(1-col(n))*T(n-1,k+1)-2*(T(n-1,k+1)-T(n-1,k-1))` with `a(0)=1`
-/

namespace A060821.P9496405435092349282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUpRight a n - 2 * (SequenceMachineLib.triUpRight a n - SequenceMachineLib.triUpLeft a n)

end

end A060821.P9496405435092349282

namespace A060821

/-- `(1-col(n))*T(n-1,k+1)-2*(T(n-1,k+1)-T(n-1,k-1))` -/
def P9496405435092349282.Spec : Prop :=
  ∀ n, P9496405435092349282.a n = A060821 n

end A060821

/-! ## A060821.P14686981588061014072

`A059268(n)*A112227(n)`
-/

namespace A060821.P14686981588061014072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A112227 n

end

end A060821.P14686981588061014072

namespace A060821

/-- `A059268(n)*A112227(n)` -/
def P14686981588061014072.Spec : Prop :=
  ∀ n, P14686981588061014072.a n = A060821 n

end A060821

/-! ## A060821.P12172045704755902701

`A112227(n)*A130125(n)`
-/

namespace A060821.P12172045704755902701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112227 n * A130125 n

end

end A060821.P12172045704755902701

namespace A060821

/-- `A112227(n)*A130125(n)` -/
def P12172045704755902701.Spec : Prop :=
  ∀ n, P12172045704755902701.a n = A060821 n

end A060821

/-! ## A060821.P7154121013966425956

`A013609(n)*A067994(A025581(n))`
-/

namespace A060821.P7154121013966425956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013609 n * A067994 (A025581 n).toNat

end

end A060821.P7154121013966425956

namespace A060821

/-- `A013609(n)*A067994(A025581(n))` -/
def P7154121013966425956.Spec : Prop :=
  ∀ n, P7154121013966425956.a n = A060821 n

end A060821

/-! ## A060821.P7120223982637022672

`A000079(A002262(n))*A112227(n)`
-/

namespace A060821.P7120223982637022672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A002262 n).toNat * A112227 n

end

end A060821.P7120223982637022672

namespace A060821

/-- `A000079(A002262(n))*A112227(n)` -/
def P7120223982637022672.Spec : Prop :=
  ∀ n, P7120223982637022672.a n = A060821 n

end A060821

/-! ## A060821.P13799652202110809596

`A016116(A051162(n))*A066325(n)`
-/

namespace A060821.P13799652202110809596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A051162 n).toNat * A066325 n

end

end A060821.P13799652202110809596

namespace A060821

/-- `A016116(A051162(n))*A066325(n)` -/
def P13799652202110809596.Spec : Prop :=
  ∀ n, P13799652202110809596.a n = A060821 n

end A060821

/-! ## A060821.P7333530397493072666

`A112227(n)*A130321(A061579(n))`
-/

namespace A060821.P7333530397493072666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112227 n * A130321 (A061579 n).toNat

end

end A060821.P7333530397493072666

namespace A060821

/-- `A112227(n)*A130321(A061579(n))` -/
def P7333530397493072666.Spec : Prop :=
  ∀ n, P7333530397493072666.a n = A060821 n

end A060821

/-! ## A060821.P13591971073369152066

`A016116(A094727(n+1))*A066325(n)`
-/

namespace A060821.P13591971073369152066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (A094727 (n + 1)).toNat * A066325 n

end

end A060821.P13591971073369152066

namespace A060821

/-- `A016116(A094727(n+1))*A066325(n)` -/
def P13591971073369152066.Spec : Prop :=
  ∀ n, P13591971073369152066.a n = A060821 n

end A060821

/-! ## A060821.P116887667576785399

`A011782(A209279(n+1))*A066325(n)`
-/

namespace A060821.P116887667576785399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A209279 (n + 1)).toNat * A066325 n

end

end A060821.P116887667576785399

namespace A060821

/-- `A011782(A209279(n+1))*A066325(n)` -/
def P116887667576785399.Spec : Prop :=
  ∀ n, P116887667576785399.a n = A060821 n

end A060821

/-! ## A060821.P3974984254284600572

`A038207(A061579(n))*A067994(A025581(n))`
-/

namespace A060821.P3974984254284600572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038207 (A061579 n).toNat * A067994 (A025581 n).toNat

end

end A060821.P3974984254284600572

namespace A060821

/-- `A038207(A061579(n))*A067994(A025581(n))` -/
def P3974984254284600572.Spec : Prop :=
  ∀ n, P3974984254284600572.a n = A060821 n

end A060821

/-!
# A060822: a(n) = prime(n) + n^3 + n^2 + 4n - 1.

The programs for A060822, the canonical program `A060822.P18147965955283445031` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060822 has offset 1).

The definition of A060822 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000040(n+1)+(n+1)^3+(n+1)²+4*(n+1)-1` (program `A060822.P18147965955283445031`, by `A060822.P18147965955283445031.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060822.P18147965955283445031

`A000040(n+1)+(n+1)^3+(n+1)²+4*(n+1)-1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060822

/-- `A000040(n+1)+(n+1)^3+(n+1)²+4*(n+1)-1` -/
def P18147965955283445031.Spec : Prop :=
  ∀ n, P18147965955283445031.a n = A060822 (n + 1)

theorem P18147965955283445031.correct : P18147965955283445031.Spec := by
  intro n
  simp only [A060822, Nat.add_sub_cancel]

end A060822

/-! ## A060822.P1546400376983024367

`A166781(1+n)+A014688(n+1)`
-/

namespace A060822.P1546400376983024367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166781 (1 + n) + A014688 (n + 1)

end

end A060822.P1546400376983024367

namespace A060822

/-- `A166781(1+n)+A014688(n+1)` -/
def P1546400376983024367.Spec : Prop :=
  ∀ n, P1546400376983024367.a n = A060822 (n + 1)

end A060822

/-! ## A060822.P11802503559072820179

`A000040(n+1)+A007742(n+1)+A000578(n)`
-/

namespace A060822.P11802503559072820179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A007742 (n + 1) + A000578 n)

end

end A060822.P11802503559072820179

namespace A060822

/-- `A000040(n+1)+A007742(n+1)+A000578(n)` -/
def P11802503559072820179.Spec : Prop :=
  ∀ n, P11802503559072820179.a n = A060822 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11802503559072820179.correct : P11802503559072820179.Spec := by
  intro n
  simp only [A060822, Nat.add_sub_cancel, A060822.P11802503559072820179.a, A060822.P18147965955283445031.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000578, A000578.P12162961755414704816.a, A007742, A007742.P14173437786459717136.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060822

/-! ## A060822.P18087920723983860102

`A006093(n+1)+(n+1)*A027689(n+1)`
-/

namespace A060822.P18087920723983860102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (n + 1 : ℤ) * A027689 (n + 1)

end

end A060822.P18087920723983860102

namespace A060822

/-- `A006093(n+1)+(n+1)*A027689(n+1)` -/
def P18087920723983860102.Spec : Prop :=
  ∀ n, P18087920723983860102.a n = A060822 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18087920723983860102.correct : P18087920723983860102.Spec := by
  intro n
  simp only [A060822, Nat.add_sub_cancel, A060822.P18087920723983860102.a, A060822.P18147965955283445031.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, A027689, A027689.P1842390006618827741.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060822

/-! ## A060822.P14517912198678951931

`A270109(n+1)-2+A000040(n+1)+n`
-/

namespace A060822.P14517912198678951931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270109 (n + 1) - 2 + (A000040 (n + 1) + (n : ℤ))

end

end A060822.P14517912198678951931

namespace A060822

/-- `A270109(n+1)-2+A000040(n+1)+n` -/
def P14517912198678951931.Spec : Prop :=
  ∀ n, P14517912198678951931.a n = A060822 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14517912198678951931.correct : P14517912198678951931.Spec := by
  intro n
  simp only [A060822, Nat.add_sub_cancel, A060822.P14517912198678951931.a, A060822.P18147965955283445031.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A270109, A270109.P17257265850259097044.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060822

/-! ## A060822.P4934053495660095205

`A006093(n+1)+A005843(n+1)*A133263(n+1)`
-/

namespace A060822.P4934053495660095205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + A005843 (n + 1) * A133263 (n + 1)

end

end A060822.P4934053495660095205

namespace A060822

/-- `A006093(n+1)+A005843(n+1)*A133263(n+1)` -/
def P4934053495660095205.Spec : Prop :=
  ∀ n, P4934053495660095205.a n = A060822 (n + 1)

end A060822

/-! ## A060822.P17289548894441231840

`record[A000010(n+1)]+(n+1)*A027689(n+1)`
-/

namespace A060822.P17289548894441231840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + (n + 1 : ℤ) * A027689 (n + 1)

end

end A060822.P17289548894441231840

namespace A060822

/-- `record[A000010(n+1)]+(n+1)*A027689(n+1)` -/
def P17289548894441231840.Spec : Prop :=
  ∀ n, P17289548894441231840.a n = A060822 (n + 1)

end A060822

/-! ## A060822.P12082908215849446135

`record[A000010(n+1)]+2*(n+1)*A133263(n+1)`
-/

namespace A060822.P12082908215849446135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2 * ((n + 1 : ℤ) * A133263 (n + 1))

end

end A060822.P12082908215849446135

namespace A060822

/-- `record[A000010(n+1)]+2*(n+1)*A133263(n+1)` -/
def P12082908215849446135.Spec : Prop :=
  ∀ n, P12082908215849446135.a n = A060822 (n + 1)

end A060822

/-! ## A060822.P429722020146207438

`3*n+A188947(n+2)+p?[A081998(n)]`
-/

namespace A060822.P429722020146207438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n : ℤ) + (A188947 (n + 2) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A060822.P429722020146207438

namespace A060822

/-- `3*n+A188947(n+2)+p?[A081998(n)]` -/
def P429722020146207438.Spec : Prop :=
  ∀ n, P429722020146207438.a n = A060822 (n + 1)

end A060822

/-! ## A060822.P7125048741661260866

`A006093(n+1)+2*(n+1)*A052938(A028387(n))`
-/

namespace A060822.P7125048741661260866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + (2 * (n + 1) : ℤ) * A052938 (A028387 n).toNat

end

end A060822.P7125048741661260866

namespace A060822

/-- `A006093(n+1)+2*(n+1)*A052938(A028387(n))` -/
def P7125048741661260866.Spec : Prop :=
  ∀ n, P7125048741661260866.a n = A060822 (n + 1)

end A060822

/-!
# A060823: 4-wave sequence beginning with 2's with middles dropped.

The programs for A060823, the canonical program `A060823.P18178894444141649078` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060823 has offset 2).

The definition of A060823 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060823.P1858255061660687089

`ogf((2-2x-2x^2)/(1-2x-3x^2+x^3+x^4))`
-/

namespace A060823.P1858255061660687089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2, -2] [1, -2, -3, 1, 1] n

end

end A060823.P1858255061660687089

namespace A060823

/-- `ogf((2-2x-2x^2)/(1-2x-3x^2+x^3+x^4))` -/
def P1858255061660687089.Spec : Prop :=
  ∀ n, P1858255061660687089.a n = A060823 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P1858255061660687089.correct : P1858255061660687089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060823, Nat.add_sub_cancel, A060823.P1858255061660687089.a, A060823.P18178894444141649078.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060823

/-! ## A060823.P18178894444141649078

`2*a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` with `a(0)=2, a(1)=2, a(2)=8, a(3)=20`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060823

/-- `2*a(n-1)+3*a(n-2)-a(n-3)-a(n-4)` -/
def P18178894444141649078.Spec : Prop :=
  ∀ n, P18178894444141649078.a n = A060823 (n + 2)

theorem P18178894444141649078.correct : P18178894444141649078.Spec := by
  intro n
  simp only [A060823, Nat.add_sub_cancel]

end A060823

/-! ## A060823.P17162960982528624741

`A060824(2+3*n)`
-/

namespace A060823.P17162960982528624741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060824 (2 + 3 * n)

end

end A060823.P17162960982528624741

namespace A060823

/-- `A060824(2+3*n)` -/
def P17162960982528624741.Spec : Prop :=
  ∀ n, P17162960982528624741.a n = A060823 (n + 2)

end A060823

/-! ## A060823.P9462117165225253131

`2*A038197(3*n)`
-/

namespace A060823.P9462117165225253131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038197 (3 * n)

end

end A060823.P9462117165225253131

namespace A060823

/-- `2*A038197(3*n)` -/
def P9462117165225253131.Spec : Prop :=
  ∀ n, P9462117165225253131.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9462117165225253131.correct : P9462117165225253131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P9462117165225253131.a, A060823.P18178894444141649078.a] [A038197, A038197.P5038338600074708901.a]

end A060823

/-! ## A060823.P6226570370649246215

`2*A187506(3*n+2)`
-/

namespace A060823.P6226570370649246215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187506 (3 * n + 2)

end

end A060823.P6226570370649246215

namespace A060823

/-- `2*A187506(3*n+2)` -/
def P6226570370649246215.Spec : Prop :=
  ∀ n, P6226570370649246215.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6226570370649246215.correct : P6226570370649246215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P6226570370649246215.a, A060823.P18178894444141649078.a] [A187506, A187506.P7107496711078228938.a]

end A060823

/-! ## A060823.P4611120937660731385

`A091650(n+1)+(-1)^n`
-/

namespace A060823.P4611120937660731385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091650 (n + 1) + (-1) ^ n

end

end A060823.P4611120937660731385

namespace A060823

/-- `A091650(n+1)+(-1)^n` -/
def P4611120937660731385.Spec : Prop :=
  ∀ n, P4611120937660731385.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4611120937660731385.correct : P4611120937660731385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P4611120937660731385.a, A060823.P18178894444141649078.a] [A091650, A091650.P14871562926263687047.a]

end A060823

/-! ## A060823.P4629180014938330577

`2*A006357((n-1)%(n+1))`
-/

namespace A060823.P4629180014938330577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006357 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A060823.P4629180014938330577

namespace A060823

/-- `2*A006357((n-1)%(n+1))` -/
def P4629180014938330577.Spec : Prop :=
  ∀ n, P4629180014938330577.a n = A060823 (n + 2)

end A060823

/-! ## A060823.P12654532937332544381

`2*A052963(n)-a(n-1)` with `a(0)=2`
-/

namespace A060823.P12654532937332544381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * A052963 n - a (n - 1)

end

end A060823.P12654532937332544381

namespace A060823

/-- `2*A052963(n)-a(n-1)` -/
def P12654532937332544381.Spec : Prop :=
  ∀ n, P12654532937332544381.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12654532937332544381.correct : P12654532937332544381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P12654532937332544381.a, A060823.P18178894444141649078.a] [A052963, A052963.P1342644889911329563.a]

end A060823

/-! ## A060823.P7580615769437755940

`A147704(n)+Δ[A091024(n)]`
-/

namespace A060823.P7580615769437755940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147704 n + (f1 (n + 1) - f1 n)

end

end A060823.P7580615769437755940

namespace A060823

/-- `A147704(n)+Δ[A091024(n)]` -/
def P7580615769437755940.Spec : Prop :=
  ∀ n, P7580615769437755940.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7580615769437755940.correct : P7580615769437755940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P7580615769437755940.f1, A060823.P7580615769437755940.a, A060823.P18178894444141649078.a] [A091024, A091024.P10379744869245939923.a, A147704, A147704.P15131477209894475959.a]

end A060823

/-! ## A060823.P15951014564941319363

`2*A187503(A016789(n+1))`
-/

namespace A060823.P15951014564941319363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187503 (A016789 (n + 1)).toNat

end

end A060823.P15951014564941319363

namespace A060823

/-- `2*A187503(A016789(n+1))` -/
def P15951014564941319363.Spec : Prop :=
  ∀ n, P15951014564941319363.a n = A060823 (n + 2)

end A060823

/-! ## A060823.P17233827044027173328

`2*A187503(A180486(n+1))`
-/

namespace A060823.P17233827044027173328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187503 (A180486 (n + 1)).toNat

end

end A060823.P17233827044027173328

namespace A060823

/-- `2*A187503(A180486(n+1))` -/
def P17233827044027173328.Spec : Prop :=
  ∀ n, P17233827044027173328.a n = A060823 (n + 2)

end A060823

/-! ## A060823.P365964250603030366

`2*A187503(A112414(n)-2)`
-/

namespace A060823.P365964250603030366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187503 (A112414 n - 2).toNat

end

end A060823.P365964250603030366

namespace A060823

/-- `2*A187503(A112414(n)-2)` -/
def P365964250603030366.Spec : Prop :=
  ∀ n, P365964250603030366.a n = A060823 (n + 2)

end A060823

/-! ## A060823.P794041394649353305

`2*A006357(A004273(n)-n)`
-/

namespace A060823.P794041394649353305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006357 (A004273 n - (n : ℤ)).toNat

end

end A060823.P794041394649353305

namespace A060823

/-- `2*A006357(A004273(n)-n)` -/
def P794041394649353305.Spec : Prop :=
  ∀ n, P794041394649353305.a n = A060823 (n + 2)

end A060823

/-! ## A060823.P9356528487189126194

`2*(A052536(n)-A091024(n))`
-/

namespace A060823.P9356528487189126194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A052536 n - A091024 n)

end

end A060823.P9356528487189126194

namespace A060823

/-- `2*(A052536(n)-A091024(n))` -/
def P9356528487189126194.Spec : Prop :=
  ∀ n, P9356528487189126194.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9356528487189126194.correct : P9356528487189126194.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P9356528487189126194.a, A060823.P18178894444141649078.a] [A052536, A052536.P4388754108064257520.a, A091024, A091024.P10379744869245939923.a]

end A060823

/-! ## A060823.P11432250062260388129

`2*(∑[A052545(n)]-A091024(n))`
-/

namespace A060823.P11432250062260388129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052545 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j - A091024 n)

end

end A060823.P11432250062260388129

namespace A060823

/-- `2*(∑[A052545(n)]-A091024(n))` -/
def P11432250062260388129.Spec : Prop :=
  ∀ n, P11432250062260388129.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11432250062260388129.correct : P11432250062260388129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P11432250062260388129.f1, A060823.P11432250062260388129.a, A060823.P18178894444141649078.a] [A052545, A052545.P16687892535598241955.a, A091024, A091024.P10379744869245939923.a]

end A060823

/-! ## A060823.P231015789153390400

`2*(A091024(n+1)-A123941(n))`
-/

namespace A060823.P231015789153390400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A091024 (n + 1) - A123941 n)

end

end A060823.P231015789153390400

namespace A060823

/-- `2*(A091024(n+1)-A123941(n))` -/
def P231015789153390400.Spec : Prop :=
  ∀ n, P231015789153390400.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P231015789153390400.correct : P231015789153390400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P231015789153390400.a, A060823.P18178894444141649078.a] [A091024, A091024.P10379744869245939923.a, A123941, A123941.P14233956720767662706.a]

end A060823

/-! ## A060823.P16721958589736104624

`Δ[A187504(3*(n+1))]-A187503(3*n+1)`
-/

namespace A060823.P16721958589736104624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187504 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A187503 (3 * n + 1)

end

end A060823.P16721958589736104624

namespace A060823

/-- `Δ[A187504(3*(n+1))]-A187503(3*n+1)` -/
def P16721958589736104624.Spec : Prop :=
  ∀ n, P16721958589736104624.a n = A060823 (n + 2)

end A060823

/-! ## A060823.P12015206502258724775

`2*(A006357(n+1)-A018919(n))`
-/

namespace A060823.P12015206502258724775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A006357 (n + 1) - A018919 n)

end

end A060823.P12015206502258724775

namespace A060823

/-- `2*(A006357(n+1)-A018919(n))` -/
def P12015206502258724775.Spec : Prop :=
  ∀ n, P12015206502258724775.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12015206502258724775.correct : P12015206502258724775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P12015206502258724775.a, A060823.P18178894444141649078.a] [A006357, A006357.P14031608036293907670.a, A018919, A018919.P15004182511986428332.a]

end A060823

/-! ## A060823.P15541759320136215893

`2*(A006357(n+1)-A076264(n+1))`
-/

namespace A060823.P15541759320136215893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A006357 (n + 1) - A076264 (n + 1))

end

end A060823.P15541759320136215893

namespace A060823

/-- `2*(A006357(n+1)-A076264(n+1))` -/
def P15541759320136215893.Spec : Prop :=
  ∀ n, P15541759320136215893.a n = A060823 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15541759320136215893.correct : P15541759320136215893.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060823] [A060823.P15541759320136215893.a, A060823.P18178894444141649078.a] [A006357, A006357.P14031608036293907670.a, A076264, A076264.P7715427346347283912.a]

end A060823

/-! ## A060823.P8149674117943400068

`2*A050446(A167614(n+1))`
-/

namespace A060823.P8149674117943400068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A050446 (A167614 (n + 1)).toNat

end

end A060823.P8149674117943400068

namespace A060823

/-- `2*A050446(A167614(n+1))` -/
def P8149674117943400068.Spec : Prop :=
  ∀ n, P8149674117943400068.a n = A060823 (n + 2)

end A060823

/-!
# A060824: 4-wave sequence beginning with 2s.

The programs for A060824, the canonical program `A060824.P7427332295405569240` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060824 has offset 2).

The definition of A060824 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060824.P7427332295405569240

`ogf((2+2x^2-4x^3+4x^4-2x^5)/(1-x+x^2-3x^3+3x^4-3x^5+x^9-x^10+x^11))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060824

/-- `ogf((2+2x^2-4x^3+4x^4-2x^5)/(1-x+x^2-3x^3+3x^4-3x^5+x^9-x^10+x^11))` -/
def P7427332295405569240.Spec : Prop :=
  ∀ n, P7427332295405569240.a n = A060824 (n + 2)

theorem P7427332295405569240.correct : P7427332295405569240.Spec := by
  intro n
  simp only [A060824, Nat.add_sub_cancel]

end A060824

/-! ## A060824.P518569455763735786

`2*A038197(n)`
-/

namespace A060824.P518569455763735786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038197 n

end

end A060824.P518569455763735786

namespace A060824

/-- `2*A038197(n)` -/
def P518569455763735786.Spec : Prop :=
  ∀ n, P518569455763735786.a n = A060824 (n + 2)

end A060824

/-! ## A060824.P10192310963810581087

`2*A187506(2+n)`
-/

namespace A060824.P10192310963810581087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187506 (2 + n)

end

end A060824.P10192310963810581087

namespace A060824

/-- `2*A187506(2+n)` -/
def P10192310963810581087.Spec : Prop :=
  ∀ n, P10192310963810581087.a n = A060824 (n + 2)

end A060824

/-! ## A060824.P5699409482652923955

`2*A187503(5+n)`
-/

namespace A060824.P5699409482652923955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187503 (5 + n)

end

end A060824.P5699409482652923955

namespace A060824

/-- `2*A187503(5+n)` -/
def P5699409482652923955.Spec : Prop :=
  ∀ n, P5699409482652923955.a n = A060824 (n + 2)

end A060824

/-! ## A060824.P7805358011987934401

`A187506(2+n)+A038197(n)`
-/

namespace A060824.P7805358011987934401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187506 (2 + n) + A038197 n

end

end A060824.P7805358011987934401

namespace A060824

/-- `A187506(2+n)+A038197(n)` -/
def P7805358011987934401.Spec : Prop :=
  ∀ n, P7805358011987934401.a n = A060824 (n + 2)

end A060824

/-! ## A060824.P5099469068128385003

`A187506(n+2)+A187506(n+2)`
-/

namespace A060824.P5099469068128385003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187506 (n + 2) + A187506 (n + 2)

end

end A060824.P5099469068128385003

namespace A060824

/-- `A187506(n+2)+A187506(n+2)` -/
def P5099469068128385003.Spec : Prop :=
  ∀ n, P5099469068128385003.a n = A060824 (n + 2)

end A060824

/-! ## A060824.P11962720196391213729

`A038197(A028310(n))+A038197(n)`
-/

namespace A060824.P11962720196391213729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038197 (A028310 n).toNat + A038197 n

end

end A060824.P11962720196391213729

namespace A060824

/-- `A038197(A028310(n))+A038197(n)` -/
def P11962720196391213729.Spec : Prop :=
  ∀ n, P11962720196391213729.a n = A060824 (n + 2)

end A060824

/-! ## A060824.P1319751720760043165

`A038197(n)+A038197(A289207(n)+2)`
-/

namespace A060824.P1319751720760043165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038197 n + A038197 (A289207 n + 2).toNat

end

end A060824.P1319751720760043165

namespace A060824

/-- `A038197(n)+A038197(A289207(n)+2)` -/
def P1319751720760043165.Spec : Prop :=
  ∀ n, P1319751720760043165.a n = A060824 (n + 2)

end A060824

/-! ## A060824.P13118483932556900350

`A038197(A004277(n)-n)+A038197(n)`
-/

namespace A060824.P13118483932556900350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038197 (A004277 n - (n : ℤ)).toNat + A038197 n

end

end A060824.P13118483932556900350

namespace A060824

/-- `A038197(A004277(n)-n)+A038197(n)` -/
def P13118483932556900350.Spec : Prop :=
  ∀ n, P13118483932556900350.a n = A060824 (n + 2)

end A060824

/-!
# A060826: a(n) is the largest number such that 3^a(n) [also 6^a(n)] divides A025487(n) (least prime signatures).

The programs for A060826, there is no canonical definition to state claims against.
-/

/-! ## A060826.P2093664896161868475

`A007949(A025487(n+1))`
-/

namespace A060826.P2093664896161868475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007949 (A025487 (n + 1)).toNat

end

end A060826.P2093664896161868475

/-! ## A060826.P16040003034644811412

`A122841(A025487(n+1))`
-/

namespace A060826.P16040003034644811412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122841 (A025487 (n + 1)).toNat

end

end A060826.P16040003034644811412

/-! ## A060826.P5781358535893008862

`val(A025487(1+n), 3)`
-/

namespace A060826.P5781358535893008862
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A025487 (1 + n)).toNat 3

end

end A060826.P5781358535893008862

/-! ## A060826.P16795183532131576346

`val(A233819(1+n), 5)`
-/

namespace A060826.P16795183532131576346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A233819 (1 + n)).toNat 5

end

end A060826.P16795183532131576346

/-! ## A060826.P13215274826946470112

`val(A330681(n+1), 5)`
-/

namespace A060826.P13215274826946470112
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A330681 (n + 1)).toNat 5

end

end A060826.P13215274826946470112

/-! ## A060826.P16405570158675573396

`val(A181817(n+1)/A181816(n+1), 3)`
-/

namespace A060826.P16405570158675573396
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((A181817 (n + 1) : ℚ) / (A181816 (n + 1) : ℚ))).toNat 3

end

end A060826.P16405570158675573396

/-! ## A060826.P8082377164250241446

`val(record[A329899(n+1)], 3)`
-/

namespace A060826.P8082377164250241446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329899 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat 3

end

end A060826.P8082377164250241446

/-! ## A060826.P96178138549931764

`val(record[A051466(n+2)], 3)`
-/

namespace A060826.P96178138549931764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051466 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat 3

end

end A060826.P96178138549931764

/-! ## A060826.P12894957208140598754

`val(gcd(A181817(n+1), A324577(n+1)), 3)`
-/

namespace A060826.P12894957208140598754
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Int.gcd (A181817 (n + 1)) (A324577 (n + 1))) 3

end

end A060826.P12894957208140598754

/-! ## A060826.P4649971912243108761

`val(A329899(A330683(n+1))/A181815(n+1), 2)`
-/

namespace A060826.P4649971912243108761
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway ((A329899 (A330683 (n + 1)).toNat : ℚ) / (A181815 (n + 1) : ℚ))).toNat 2

end

end A060826.P4649971912243108761

/-! ## A060826.P4988949279029672048

`A007814(A025487(n+1)/A181815(n+1))`
-/

namespace A060826.P4988949279029672048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (SequenceMachineLib.roundAway ((A025487 (n + 1) : ℚ) / (A181815 (n + 1) : ℚ))).toNat

end

end A060826.P4988949279029672048

/-! ## A060826.P4084164259753934972

`A087436(A181815(n+1))`
-/

namespace A060826.P4084164259753934972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087436 (A181815 (n + 1)).toNat

end

end A060826.P4084164259753934972

/-!
# A060827: 3-wave sequence beginning with 2's.

The programs for A060827, the canonical program `A060827.P15751382796492742172` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060827 has offset 0).

The definition of A060827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060827.P11214337574122753590

`ogf((2+2x-2x^2)/(1-2x^2-x^4+x^6))`
-/

namespace A060827.P11214337574122753590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, -2] [1, 0, -2, 0, -1, 0, 1] n

end

end A060827.P11214337574122753590

namespace A060827

/-- `ogf((2+2x-2x^2)/(1-2x^2-x^4+x^6))` -/
def P11214337574122753590.Spec : Prop :=
  ∀ n, P11214337574122753590.a n = A060827 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11214337574122753590.correct : P11214337574122753590.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060827, Nat.add_sub_cancel, A060827.P11214337574122753590.a, A060827.P15751382796492742172.a, A038196, A038196.P11643554112437182655.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, 2, -2] [1, 0, -2, 0, -1, 0, 1] [1] [1, 0, -2, 0, -1, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060827

/-! ## A060827.P15751382796492742172

`2*A038196(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060827

/-- `2*A038196(n)` -/
def P15751382796492742172.Spec : Prop :=
  ∀ n, P15751382796492742172.a n = A060827 n

theorem P15751382796492742172.correct : P15751382796492742172.Spec := by
  intro n
  simp only [A060827]

end A060827

/-! ## A060827.P8698637346042481814

`a(xor(1, n-3))+a(n-1)` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A060827.P8698637346042481814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 2] fun n a =>
  a (Int.xor 1 ((n : ℤ) - 3)).toNat + a (n - 1)

end

end A060827.P8698637346042481814

namespace A060827

/-- `a(xor(1, n-3))+a(n-1)` -/
def P8698637346042481814.Spec : Prop :=
  ∀ n, (P8698637346042481814.a n : ℤ) = A060827 n

end A060827

/-! ## A060827.P10657867566241359877

`a(n-1)+a(n-a(gcd(2, n)+1))` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A060827.P10657867566241359877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 2, 2] fun n a =>
  a (n - 1) + a (n - a (Nat.gcd 2 n + 1))

end

end A060827.P10657867566241359877

namespace A060827

/-- `a(n-1)+a(n-a(gcd(2, n)+1))` -/
def P10657867566241359877.Spec : Prop :=
  ∀ n, (P10657867566241359877.a n : ℤ) = A060827 n

end A060827

/-! ## A060827.P8593289062795628744

`2*A187070(n+2)`
-/

namespace A060827.P8593289062795628744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187070 (n + 2)

end

end A060827.P8593289062795628744

namespace A060827

/-- `2*A187070(n+2)` -/
def P8593289062795628744.Spec : Prop :=
  ∀ n, P8593289062795628744.a n = A060827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8593289062795628744.correct : P8593289062795628744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060827] [A060827.P8593289062795628744.a, A060827.P15751382796492742172.a] [A038196, A038196.P11643554112437182655.a, A187070, A187070.P4477383099436312150.a]

end A060827

/-! ## A060827.P667117845068051572

`2*A187068(n+4)`
-/

namespace A060827.P667117845068051572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A187068 (n + 4)

end

end A060827.P667117845068051572

namespace A060827

/-- `2*A187068(n+4)` -/
def P667117845068051572.Spec : Prop :=
  ∀ n, P667117845068051572.a n = A060827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P667117845068051572.correct : P667117845068051572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060827] [A060827.P667117845068051572.a, A060827.P15751382796492742172.a] [A038196, A038196.P11643554112437182655.a, A187068, A187068.P6219689814955623179.a]

end A060827

/-! ## A060827.P8945912300916647352

`A187070(n+2)+A038196(n)`
-/

namespace A060827.P8945912300916647352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187070 (n + 2) + A038196 n

end

end A060827.P8945912300916647352

namespace A060827

/-- `A187070(n+2)+A038196(n)` -/
def P8945912300916647352.Spec : Prop :=
  ∀ n, P8945912300916647352.a n = A060827 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8945912300916647352.correct : P8945912300916647352.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060827] [A060827.P8945912300916647352.a, A060827.P15751382796492742172.a] [A038196, A038196.P11643554112437182655.a, A187070, A187070.P4477383099436312150.a]

end A060827

/-! ## A060827.P5736161494274591737

`A038196(A004277(n)-n)+A038196(n)`
-/

namespace A060827.P5736161494274591737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038196 (A004277 n - (n : ℤ)).toNat + A038196 n

end

end A060827.P5736161494274591737

namespace A060827

/-- `A038196(A004277(n)-n)+A038196(n)` -/
def P5736161494274591737.Spec : Prop :=
  ∀ n, P5736161494274591737.a n = A060827 n

end A060827

/-!
# A060828: Size of the Sylow 3-subgroup of the symmetric group S_n.

The programs for A060828, the canonical program `A060828.P1035162782423646240` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060828 has offset 0).

The definition of A060828 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 426 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060828.P1035162782423646240

`∏[gcd(n, ∏[gcd(3, n+1)])]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060828

/-- `∏[gcd(n, ∏[gcd(3, n+1)])]` -/
def P1035162782423646240.Spec : Prop :=
  ∀ n, (P1035162782423646240.a n : ℤ) = A060828 n

theorem P1035162782423646240.correct : P1035162782423646240.Spec := by
  intro n
  simp only [A060828]

end A060828

/-! ## A060828.P5601146298184172272

`3^val(n, 3)*a(n-1)` with `a(0)=1`
-/

namespace A060828.P5601146298184172272
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 ^ SequenceMachineLib.valuation n 3 * a (n - 1)

end

end A060828.P5601146298184172272

namespace A060828

/-- `3^val(n, 3)*a(n-1)` -/
def P5601146298184172272.Spec : Prop :=
  ∀ n, (P5601146298184172272.a n : ℤ) = A060828 n

end A060828

/-! ## A060828.P281141060638054441

`3^∑[val(abs(1-n)+1, 3)]`
-/

namespace A060828.P281141060638054441
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (|1 - (n : ℤ)| + 1).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060828.P281141060638054441

namespace A060828

/-- `3^∑[val(abs(1-n)+1, 3)]` -/
def P281141060638054441.Spec : Prop :=
  ∀ n, (P281141060638054441.a n : ℤ) = A060828 n

end A060828

/-! ## A060828.P16016286199658182325

`∏[3^val(abs(1-n)+1, 3)]`
-/

namespace A060828.P16016286199658182325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.valuation (|1 - (n : ℤ)| + 1).toNat 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060828.P16016286199658182325

namespace A060828

/-- `∏[3^val(abs(1-n)+1, 3)]` -/
def P16016286199658182325.Spec : Prop :=
  ∀ n, (P16016286199658182325.a n : ℤ) = A060828 n

end A060828

/-! ## A060828.P13406298124435065257

`3^A054861(n)`
-/

namespace A060828.P13406298124435065257
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A054861 n : ℤ)

end

end A060828.P13406298124435065257

namespace A060828

/-- `3^A054861(n)` -/
def P13406298124435065257.Spec : Prop :=
  ∀ n, P13406298124435065257.a n = (A060828 n : ℚ)

end A060828

/-! ## A060828.P17161744929627396511

`sqrt(3)^A344853(n)`
-/

namespace A060828.P17161744929627396511
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 : ℝ) ^ (A344853 n : ℤ)

end

end A060828.P17161744929627396511

namespace A060828

/-- `sqrt(3)^A344853(n)` -/
def P17161744929627396511.Spec : Prop :=
  ∀ n, P17161744929627396511.a n = (A060828 n : ℝ)

end A060828

/-! ## A060828.P5796669172361671274

`3^(A004128(n)-n)`
-/

namespace A060828.P5796669172361671274
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A004128 n - (n : ℤ) : ℤ)

end

end A060828.P5796669172361671274

namespace A060828

/-- `3^(A004128(n)-n)` -/
def P5796669172361671274.Spec : Prop :=
  ∀ n, P5796669172361671274.a n = (A060828 n : ℚ)

end A060828

/-! ## A060828.P740779627549304533

`3^(n-A089792(n))`
-/

namespace A060828.P740779627549304533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - A089792 n : ℤ)

end

end A060828.P740779627549304533

namespace A060828

/-- `3^(n-A089792(n))` -/
def P740779627549304533.Spec : Prop :=
  ∀ n, P740779627549304533.a n = (A060828 n : ℚ)

end A060828

/-! ## A060828.P15446958891637977619

`a(n-1)*A038500(n)` with `a(0)=1`
-/

namespace A060828.P15446958891637977619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A038500 n

end

end A060828.P15446958891637977619

namespace A060828

/-- `a(n-1)*A038500(n)` -/
def P15446958891637977619.Spec : Prop :=
  ∀ n, P15446958891637977619.a n = A060828 n

end A060828

/-! ## A060828.P9158788919760640383

`3^(A120514(n+1)-(n+1))`
-/

namespace A060828.P9158788919760640383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A120514 (n + 1) - (n + 1 : ℤ) : ℤ)

end

end A060828.P9158788919760640383

namespace A060828

/-- `3^(A120514(n+1)-(n+1))` -/
def P9158788919760640383.Spec : Prop :=
  ∀ n, P9158788919760640383.a n = (A060828 n : ℚ)

end A060828

/-! ## A060828.P2679866129070342584

`A000244(A054861(n))`
-/

namespace A060828.P2679866129070342584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A054861 n).toNat

end

end A060828.P2679866129070342584

namespace A060828

/-- `A000244(A054861(n))` -/
def P2679866129070342584.Spec : Prop :=
  ∀ n, P2679866129070342584.a n = A060828 n

end A060828

/-! ## A060828.P15008550789124456328

`A017913(A344853(n))`
-/

namespace A060828.P15008550789124456328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017913 (A344853 n).toNat

end

end A060828.P15008550789124456328

namespace A060828

/-- `A017913(A344853(n))` -/
def P15008550789124456328.Spec : Prop :=
  ∀ n, P15008550789124456328.a n = A060828 n

end A060828

/-! ## A060828.P14029023862305369181

`∏[A060901(A008576(n))]`
-/

namespace A060828.P14029023862305369181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060901 (A008576 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060828.P14029023862305369181

namespace A060828

/-- `∏[A060901(A008576(n))]` -/
def P14029023862305369181.Spec : Prop :=
  ∀ n, P14029023862305369181.a n = A060828 n

end A060828

/-! ## A060828.P11522298278530758381

`A038754(2*A054861(n))`
-/

namespace A060828.P11522298278530758381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (2 * A054861 n).toNat

end

end A060828.P11522298278530758381

namespace A060828

/-- `A038754(2*A054861(n))` -/
def P11522298278530758381.Spec : Prop :=
  ∀ n, P11522298278530758381.a n = A060828 n

end A060828

/-! ## A060828.P13899632583668507222

`A108411(n-A053735(n))`
-/

namespace A060828.P13899632583668507222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 ((n : ℤ) - A053735 n).toNat

end

end A060828.P13899632583668507222

namespace A060828

/-- `A108411(n-A053735(n))` -/
def P13899632583668507222.Spec : Prop :=
  ∀ n, P13899632583668507222.a n = A060828 n

end A060828

/-! ## A060828.P7843380859890584847

`A254006(n-A053735(n))`
-/

namespace A060828.P7843380859890584847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254006 ((n : ℤ) - A053735 n).toNat

end

end A060828.P7843380859890584847

namespace A060828

/-- `A254006(n-A053735(n))` -/
def P7843380859890584847.Spec : Prop :=
  ∀ n, P7843380859890584847.a n = A060828 n

end A060828

/-! ## A060828.P11067284645248895757

`∏[3^val(n+1, 3)]/3^val(n+1, 3)`
-/

namespace A060828.P11067284645248895757
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ SequenceMachineLib.valuation (n + 1) 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℚ)

end

end A060828.P11067284645248895757

namespace A060828

/-- `∏[3^val(n+1, 3)]/3^val(n+1, 3)` -/
def P11067284645248895757.Spec : Prop :=
  ∀ n, P11067284645248895757.a n = (A060828 n : ℚ)

end A060828

/-! ## A060828.P13466402583707309353

`sqrt(3^A344853(n))`
-/

namespace A060828.P13466402583707309353
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((3 : ℚ) ^ (A344853 n : ℤ) : ℝ)

end

end A060828.P13466402583707309353

namespace A060828

/-- `sqrt(3^A344853(n))` -/
def P13466402583707309353.Spec : Prop :=
  ∀ n, P13466402583707309353.a n = (A060828 n : ℝ)

end A060828

/-! ## A060828.P15805914357905204176

`gcd(n*a(n-1), (n+3)*a(n-1)²)` with `a(0)=1`
-/

namespace A060828.P15805914357905204176
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (n * a (n - 1)) ((n + 3) * a (n - 1) ^ 2)

end

end A060828.P15805914357905204176

namespace A060828

/-- `gcd(n*a(n-1), (n+3)*a(n-1)²)` -/
def P15805914357905204176.Spec : Prop :=
  ∀ n, (P15805914357905204176.a n : ℤ) = A060828 n

end A060828

/-! ## A060828.P4463828206611966460

`gcd(A056449(n), A212309(n))`
-/

namespace A060828.P4463828206611966460
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056449 n) (A212309 n)

end

end A060828.P4463828206611966460

namespace A060828

/-- `gcd(A056449(n), A212309(n))` -/
def P4463828206611966460.Spec : Prop :=
  ∀ n, (P4463828206611966460.a n : ℤ) = A060828 n

end A060828

/-!
# A060831: a(n) = Sum_{k=1..n} (number of odd divisors of k) (cf. A001227).

The programs for A060831, the canonical program `A060831.P8526254986242244020` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060831 has offset 0).

The definition of A060831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060831.P8526254986242244020

`a(n-1)+A001227(n)` with `a(0)=0`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A060831

/-- `a(n-1)+A001227(n)` -/
def P8526254986242244020.Spec : Prop :=
  ∀ n, P8526254986242244020.a n = A060831 n

theorem P8526254986242244020.correct : P8526254986242244020.Spec := by
  intro n
  simp only [A060831]

end A060831

/-! ## A060831.P14211265746027279818

`A006218(n)-A006218(floor(n/2))`
-/

namespace A060831.P14211265746027279818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n - A006218 ⌊(n : ℚ) / 2⌋.toNat

end

end A060831.P14211265746027279818

namespace A060831

/-- `A006218(n)-A006218(floor(n/2))` -/
def P14211265746027279818.Spec : Prop :=
  ∀ n, P14211265746027279818.a n = A060831 n

end A060831

/-! ## A060831.P12089058565213819974

`∑{#}[ceil(n/2)-1, A000005(n-#)]`
-/

namespace A060831.P12089058565213819974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A000005 (n - k)

end

end A060831.P12089058565213819974

namespace A060831

/-- `∑{#}[ceil(n/2)-1, A000005(n-#)]` -/
def P12089058565213819974.Spec : Prop :=
  ∀ n, P12089058565213819974.a n = A060831 n

end A060831

/-! ## A060831.P17498268331541799355

`∑[∑{d}[n, #%2]]`
-/

namespace A060831.P17498268331541799355
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060831.P17498268331541799355

namespace A060831

/-- `∑[∑{d}[n, #%2]]` -/
def P17498268331541799355.Spec : Prop :=
  ∀ n, (P17498268331541799355.a n : ℤ) = A060831 n

end A060831

/-! ## A060831.P16607321821773057242

`∑[∑{d}[n, and(1, #)]]`
-/

namespace A060831.P16607321821773057242
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), Nat.land 1 d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060831.P16607321821773057242

namespace A060831

/-- `∑[∑{d}[n, and(1, #)]]` -/
def P16607321821773057242.Spec : Prop :=
  ∀ n, (P16607321821773057242.a n : ℤ) = A060831 n

end A060831

/-! ## A060831.P16017125603573236774

`∑[∑{d}[n, 2-gcd(2, #)]]`
-/

namespace A060831.P16017125603573236774
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (2 - (Nat.gcd 2 d : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060831.P16017125603573236774

namespace A060831

/-- `∑[∑{d}[n, 2-gcd(2, #)]]` -/
def P16017125603573236774.Spec : Prop :=
  ∀ n, P16017125603573236774.a n = A060831 n

end A060831

/-! ## A060831.P196288920005142340

`∑{d}[n, and(1, #)]+a(n-1)` with `a(0)=0`
-/

namespace A060831.P196288920005142340
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.land 1 d + a (n - 1)

end

end A060831.P196288920005142340

namespace A060831

/-- `∑{d}[n, and(1, #)]+a(n-1)` -/
def P196288920005142340.Spec : Prop :=
  ∀ n, (P196288920005142340.a n : ℤ) = A060831 n

end A060831

/-! ## A060831.P273590204452517501

`A248517(n)+n`
-/

namespace A060831.P273590204452517501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248517 n + (n : ℤ)

end

end A060831.P273590204452517501

namespace A060831

/-- `A248517(n)+n` -/
def P273590204452517501.Spec : Prop :=
  ∀ n, P273590204452517501.a n = A060831 n

/-- Found by the tactic `unfold_references`. -/
theorem P273590204452517501.correct : P273590204452517501.Spec := by
  intro n
  simp only [A060831, Nat.add_sub_cancel, A060831.P273590204452517501.a, A060831.P8526254986242244020.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A248517, A248517.P14904334009551317657.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060831

/-! ## A060831.P5211849974467617227

`∑[A069283(n)]+n`
-/

namespace A060831.P5211849974467617227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069283 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A060831.P5211849974467617227

namespace A060831

/-- `∑[A069283(n)]+n` -/
def P5211849974467617227.Spec : Prop :=
  ∀ n, P5211849974467617227.a n = A060831 n

end A060831

/-! ## A060831.P8243110982169031361

`∑[∑{d}[n, A000035(#)]]`
-/

namespace A060831.P8243110982169031361
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A000035 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060831.P8243110982169031361

namespace A060831

/-- `∑[∑{d}[n, A000035(#)]]` -/
def P8243110982169031361.Spec : Prop :=
  ∀ n, P8243110982169031361.a n = A060831 n

end A060831

/-! ## A060831.P10789966201383759326

`∑[abs(∑{d}[n, A230074(#)])]`
-/

namespace A060831.P10789966201383759326
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ d ∈ Nat.divisors (f2 n), A230074 d|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060831.P10789966201383759326

namespace A060831

/-- `∑[abs(∑{d}[n, A230074(#)])]` -/
def P10789966201383759326.Spec : Prop :=
  ∀ n, P10789966201383759326.a n = A060831 n

end A060831

/-! ## A060831.P17606837095193081206

`∪[A056548(n), A056549(n)]`
-/

namespace A060831.P17606837095193081206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056548 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056549 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060831.P17606837095193081206

namespace A060831

/-- `∪[A056548(n), A056549(n)]` -/
def P17606837095193081206.Spec : Prop :=
  ∀ n, (P17606837095193081206.a n : ℤ) = A060831 n

end A060831

/-! ## A060831.P11812068011628172383

`A338733(n)-A002024(n+1)`
-/

namespace A060831.P11812068011628172383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338733 n - A002024 (n + 1)

end

end A060831.P11812068011628172383

namespace A060831

/-- `A338733(n)-A002024(n+1)` -/
def P11812068011628172383.Spec : Prop :=
  ∀ n, P11812068011628172383.a n = A060831 n

end A060831

/-! ## A060831.P7883552292063831391

`A006463(n+1)-A347737(n)`
-/

namespace A060831.P7883552292063831391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006463 (n + 1) - A347737 n

end

end A060831.P7883552292063831391

namespace A060831

/-- `A006463(n+1)-A347737(n)` -/
def P7883552292063831391.Spec : Prop :=
  ∀ n, P7883552292063831391.a n = A060831 n

/-- Found by the tactic `unfold_references`. -/
theorem P7883552292063831391.correct : P7883552292063831391.Spec := by
  intro n
  simp only [A060831, Nat.add_sub_cancel, A060831.P7883552292063831391.a, A060831.P8526254986242244020.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A006463, A006463.P5521778455435145153.f1, A006463.P5521778455435145153.a, A347737, A347737.P5866675298143105702.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060831

/-! ## A060831.P4428541842675544086

`(A059851(n)+A006218(n))/2`
-/

namespace A060831.P4428541842675544086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059851 n + A006218 n : ℚ) / 2

end

end A060831.P4428541842675544086

namespace A060831

/-- `(A059851(n)+A006218(n))/2` -/
def P4428541842675544086.Spec : Prop :=
  ∀ n, P4428541842675544086.a n = (A060831 n : ℚ)

end A060831

/-! ## A060831.P11934387979088292229

`A113241(n)+n-A006218(n)`
-/

namespace A060831.P11934387979088292229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113241 n + ((n : ℤ) - A006218 n)

end

end A060831.P11934387979088292229

namespace A060831

/-- `A113241(n)+n-A006218(n)` -/
def P11934387979088292229.Spec : Prop :=
  ∀ n, P11934387979088292229.a n = A060831 n

end A060831

/-! ## A060831.P288153803944745242

`A005843(n)-(n-A248517(n))`
-/

namespace A060831.P288153803944745242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n - ((n : ℤ) - A248517 n)

end

end A060831.P288153803944745242

namespace A060831

/-- `A005843(n)-(n-A248517(n))` -/
def P288153803944745242.Spec : Prop :=
  ∀ n, P288153803944745242.a n = A060831 n

/-- Found by the tactic `unfold_references`. -/
theorem P288153803944745242.correct : P288153803944745242.Spec := by
  intro n
  simp only [A060831, Nat.add_sub_cancel, A060831.P288153803944745242.a, A060831.P8526254986242244020.a, A001227, A001227.P17291574635237243988.f1, A001227.P17291574635237243988.a, A005843, A005843.P3167286115683555970.a, A248517, A248517.P14904334009551317657.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060831

/-! ## A060831.P11601823569356541578

`∑[1-(A000007(n)-A069283(n))]`
-/

namespace A060831.P11601823569356541578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (A000007 n - A069283 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060831.P11601823569356541578

namespace A060831

/-- `∑[1-(A000007(n)-A069283(n))]` -/
def P11601823569356541578.Spec : Prop :=
  ∀ n, P11601823569356541578.a n = A060831 n

end A060831

/-! ## A060831.P10466993170657004568

`A000005(A000265(n))+a(n-1)` with `a(0)=0`
-/

namespace A060831.P10466993170657004568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A000005 (A000265 n).toNat + a (n - 1)

end

end A060831.P10466993170657004568

namespace A060831

/-- `A000005(A000265(n))+a(n-1)` -/
def P10466993170657004568.Spec : Prop :=
  ∀ n, P10466993170657004568.a n = A060831 n

end A060831

/-! ## A060831.P7225951297851570582

`∑[A001227(n+1)]-A001227(n+1)`
-/

namespace A060831.P7225951297851570582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001227 (n + 1)

end

end A060831.P7225951297851570582

namespace A060831

/-- `∑[A001227(n+1)]-A001227(n+1)` -/
def P7225951297851570582.Spec : Prop :=
  ∀ n, P7225951297851570582.a n = A060831 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7225951297851570582.correct : P7225951297851570582.Spec := by
  sequence_tactic Tactics.keepers_merged [A060831] [A060831.P7225951297851570582.f1, A060831.P7225951297851570582.a, A060831.P8526254986242244020.a] []

end A060831

/-!
# A060832: a(n) = Sum_{k>0} floor(n/k!).

The programs for A060832, the canonical program `A060832.P6221694055297476933` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060832 has offset 0).

The definition of A060832 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A055881, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A060832.P6221694055297476933

`a(n-1)+A055881(n)` with `a(0)=0`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060832

/-- `a(n-1)+A055881(n)` -/
def P6221694055297476933.Spec : Prop :=
  ∀ n, P6221694055297476933.a n = A060832 n

theorem P6221694055297476933.correct : P6221694055297476933.Spec := by
  intro n
  simp only [A060832]

end A060832

/-! ## A060832.P16137770374531998991

`∑[∑{d}[n, A012245(#)]]`
-/

namespace A060832.P16137770374531998991
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A012245 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060832.P16137770374531998991

namespace A060832

/-- `∑[∑{d}[n, A012245(#)]]` -/
def P16137770374531998991.Spec : Prop :=
  ∀ n, P16137770374531998991.a n = A060832 n

end A060832

/-! ## A060832.P15286099962724857681

`∑[∑{d}[n, A316341(#)]]`
-/

namespace A060832.P15286099962724857681
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), A316341 d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060832.P15286099962724857681

namespace A060832

/-- `∑[∑{d}[n, A316341(#)]]` -/
def P15286099962724857681.Spec : Prop :=
  ∀ n, P15286099962724857681.a n = A060832 n

end A060832

/-! ## A060832.P426645895027208846

`∑[∑{d}[n, floor(2/A275735(#))]]`
-/

namespace A060832.P426645895027208846
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), ⌊2 / (A275735 d : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060832.P426645895027208846

namespace A060832

/-- `∑[∑{d}[n, floor(2/A275735(#))]]` -/
def P426645895027208846.Spec : Prop :=
  ∀ n, P426645895027208846.a n = A060832 n

end A060832

/-! ## A060832.P17429716422789600174

`a(n-1)+A230403(n)+1` with `a(0)=0`
-/

namespace A060832.P17429716422789600174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + (A230403 n + 1)

end

end A060832.P17429716422789600174

namespace A060832

/-- `a(n-1)+A230403(n)+1` -/
def P17429716422789600174.Spec : Prop :=
  ∀ n, P17429716422789600174.a n = A060832 n

/-- Found by the tactic `unfold_references`. -/
theorem P17429716422789600174.correct : P17429716422789600174.Spec := by
  intro n
  simp only [A060832, Nat.add_sub_cancel, A060832.P17429716422789600174.a, A060832.P6221694055297476933.a, A055881, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A230403, A230403.P10181876793047725075.a, A012245, A012245.P17842935697722237236.f2, A012245.P17842935697722237236.f1, A012245.P17842935697722237236.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060832

/-! ## A060832.P8388957765959707956

`∑[A055881(n+1)]-A055881(n+1)`
-/

namespace A060832.P8388957765959707956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A055881 (n + 1)

end

end A060832.P8388957765959707956

namespace A060832

/-- `∑[A055881(n+1)]-A055881(n+1)` -/
def P8388957765959707956.Spec : Prop :=
  ∀ n, P8388957765959707956.a n = A060832 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8388957765959707956.correct : P8388957765959707956.Spec := by
  sequence_tactic Tactics.keepers_merged [A060832] [A060832.P8388957765959707956.f1, A060832.P8388957765959707956.a, A060832.P6221694055297476933.a] []

end A060832

/-! ## A060832.P1665065547370634923

`∑[A230403(n+1)]-A230403(n+1)+n`
-/

namespace A060832.P1665065547370634923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230403 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A230403 (n + 1) + (n : ℤ)

end

end A060832.P1665065547370634923

namespace A060832

/-- `∑[A230403(n+1)]-A230403(n+1)+n` -/
def P1665065547370634923.Spec : Prop :=
  ∀ n, P1665065547370634923.a n = A060832 n

end A060832

/-! ## A060832.P14580035375664185116

`eq[1, A385685(n)]`
-/

namespace A060832.P14580035375664185116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385685 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060832.P14580035375664185116

namespace A060832

/-- `eq[1, A385685(n)]` -/
def P14580035375664185116.Spec : Prop :=
  ∀ n, (P14580035375664185116.a n : ℤ) = A060832 n

end A060832

/-! ## A060832.P7174940633057785886

`eq[1, A286281(2*n+1)]`
-/

namespace A060832.P7174940633057785886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286281 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060832.P7174940633057785886

namespace A060832

/-- `eq[1, A286281(2*n+1)]` -/
def P7174940633057785886.Spec : Prop :=
  ∀ n, (P7174940633057785886.a n : ℤ) = A060832 n

end A060832

/-! ## A060832.P10814632851746260581

`∑[A055396(A275733(n))]`
-/

namespace A060832.P10814632851746260581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A275733 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060832.P10814632851746260581

namespace A060832

/-- `∑[A055396(A275733(n))]` -/
def P10814632851746260581.Spec : Prop :=
  ∀ n, P10814632851746260581.a n = A060832 n

end A060832

/-!
# A060833: Separate the natural numbers into disjoint sets A, B with 1 in A, such that the sum of any 2 distinct elements of the same set never equals 2^k + 2. Sequence gives elements of set A.

The programs for A060833, the canonical program `A060833.P4612277402793640164` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060833 has offset 1).

The definition of A060833 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060833.P8746621959136729960

`eq[n, or(n, -xor(n, -n))]+1`
-/

namespace A060833.P8746621959136729960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-Int.xor (n : ℤ) (-(n : ℤ)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060833.P8746621959136729960

namespace A060833

/-- `eq[n, or(n, -xor(n, -n))]+1` -/
def P8746621959136729960.Spec : Prop :=
  ∀ n, (P8746621959136729960.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P13643851727484333887

`1+comp[and(n, 1+n)+1+n]`
-/

namespace A060833.P13643851727484333887
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (1 + n) + 1 + n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A060833.P13643851727484333887

namespace A060833

/-- `1+comp[and(n, 1+n)+1+n]` -/
def P13643851727484333887.Spec : Prop :=
  ∀ n, (P13643851727484333887.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P11367080618542669527

`comp[3*n+2-or(n, n+1)]+1`
-/

namespace A060833.P11367080618542669527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n + 2 : ℤ) - (Nat.lor n (n + 1) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060833.P11367080618542669527

namespace A060833

/-- `comp[3*n+2-or(n, n+1)]+1` -/
def P11367080618542669527.Spec : Prop :=
  ∀ n, (P11367080618542669527.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P16211444920005568524

`comp[A269361(n+1)]+1`
-/

namespace A060833.P16211444920005568524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269361 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060833.P16211444920005568524

namespace A060833

/-- `comp[A269361(n+1)]+1` -/
def P16211444920005568524.Spec : Prop :=
  ∀ n, (P16211444920005568524.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P6551398632834692860

`A106836(n)+a(n-1)` with `a(0)=1`
-/

namespace A060833.P6551398632834692860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A106836 n + a (n - 1)

end

end A060833.P6551398632834692860

namespace A060833

/-- `A106836(n)+a(n-1)` -/
def P6551398632834692860.Spec : Prop :=
  ∀ n, P6551398632834692860.a n = A060833 (n + 1)

end A060833

/-! ## A060833.P4612277402793640164

`eq[0, A073089(2*n+1)]+1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060833

/-- `eq[0, A073089(2*n+1)]+1` -/
def P4612277402793640164.Spec : Prop :=
  ∀ n, (P4612277402793640164.a n : ℤ) = A060833 (n + 1)

theorem P4612277402793640164.correct : P4612277402793640164.Spec := by
  intro n
  simp only [A060833, Nat.add_sub_cancel]

end A060833

/-! ## A060833.P2468292115212886664

`A091067(n+1)+1-A106836(n+1)`
-/

namespace A060833.P2468292115212886664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091067 (n + 1) + (1 - A106836 (n + 1))

end

end A060833.P2468292115212886664

namespace A060833

/-- `A091067(n+1)+1-A106836(n+1)` -/
def P2468292115212886664.Spec : Prop :=
  ∀ n, P2468292115212886664.a n = A060833 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2468292115212886664.correct : P2468292115212886664.Spec := by
  intro n
  simp only [A060833, Nat.add_sub_cancel, A060833.P2468292115212886664.a, A060833.P4612277402793640164.f1, A060833.P4612277402793640164.f2, A060833.P4612277402793640164.a, A073089, A073089.P6746371190418764077.a, A091067, A091067.P11627584915333469325.a, A106836, A106836.P17238804329404313382.a, A382732, A382732.P8564990345405423015.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060833

/-! ## A060833.P274828052736915905

`eq[2, A000034(A103391(n+1))]+1`
-/

namespace A060833.P274828052736915905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A103391 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060833.P274828052736915905

namespace A060833

/-- `eq[2, A000034(A103391(n+1))]+1` -/
def P274828052736915905.Spec : Prop :=
  ∀ n, (P274828052736915905.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P15432467512938773447

`record[A322015(n)+1]`
-/

namespace A060833.P15432467512938773447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322015 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060833.P15432467512938773447

namespace A060833

/-- `record[A322015(n)+1]` -/
def P15432467512938773447.Spec : Prop :=
  ∀ n, P15432467512938773447.a n = A060833 (n + 1)

end A060833

/-! ## A060833.P16362260367413003560

`eq[1, A089013(n)]+1`
-/

namespace A060833.P16362260367413003560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089013 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060833.P16362260367413003560

namespace A060833

/-- `eq[1, A089013(n)]+1` -/
def P16362260367413003560.Spec : Prop :=
  ∀ n, (P16362260367413003560.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P10305044449032862316

`lt[A112347(n), 1]+1`
-/

namespace A060833.P10305044449032862316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112347 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A060833.P10305044449032862316

namespace A060833

/-- `lt[A112347(n), 1]+1` -/
def P10305044449032862316.Spec : Prop :=
  ∀ n, (P10305044449032862316.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P9665784297197784452

`fp[A255070(n)+1]+1`
-/

namespace A060833.P9665784297197784452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255070 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A060833.P9665784297197784452

namespace A060833

/-- `fp[A255070(n)+1]+1` -/
def P9665784297197784452.Spec : Prop :=
  ∀ n, (P9665784297197784452.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P11206864143461664056

`record[n*A038189(n)+1]`
-/

namespace A060833.P11206864143461664056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A038189 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060833.P11206864143461664056

namespace A060833

/-- `record[n*A038189(n)+1]` -/
def P11206864143461664056.Spec : Prop :=
  ∀ n, P11206864143461664056.a n = A060833 (n + 1)

end A060833

/-! ## A060833.P6208349992440549828

`record[1-n*A121238(n)]`
-/

namespace A060833.P6208349992440549828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ) * A121238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060833.P6208349992440549828

namespace A060833

/-- `record[1-n*A121238(n)]` -/
def P6208349992440549828.Spec : Prop :=
  ∀ n, P6208349992440549828.a n = A060833 (n + 1)

end A060833

/-! ## A060833.P6677219865626291588

`record[(n+1)*A014707(n)+1]`
-/

namespace A060833.P6677219865626291588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A014707 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060833.P6677219865626291588

namespace A060833

/-- `record[(n+1)*A014707(n)+1]` -/
def P6677219865626291588.Spec : Prop :=
  ∀ n, P6677219865626291588.a n = A060833 (n + 1)

end A060833

/-! ## A060833.P18059228263797669946

`record[(n+1)*A000035(A025480(n))]+1`
-/

namespace A060833.P18059228263797669946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A000035 (A025480 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A060833.P18059228263797669946

namespace A060833

/-- `record[(n+1)*A000035(A025480(n))]+1` -/
def P18059228263797669946.Spec : Prop :=
  ∀ n, P18059228263797669946.a n = A060833 (n + 1)

end A060833

/-! ## A060833.P86034883722446045

`comp[A339597(n)]+1`
-/

namespace A060833.P86034883722446045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339597 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060833.P86034883722446045

namespace A060833

/-- `comp[A339597(n)]+1` -/
def P86034883722446045.Spec : Prop :=
  ∀ n, (P86034883722446045.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P7690185320700638023

`eq[0, A322016(2*n)]+1`
-/

namespace A060833.P7690185320700638023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322016 (2 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060833.P7690185320700638023

namespace A060833

/-- `eq[0, A322016(2*n)]+1` -/
def P7690185320700638023.Spec : Prop :=
  ∀ n, (P7690185320700638023.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P14286982256144433969

`comp[A396674(n)]+1`
-/

namespace A060833.P14286982256144433969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396674 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060833.P14286982256144433969

namespace A060833

/-- `comp[A396674(n)]+1` -/
def P14286982256144433969.Spec : Prop :=
  ∀ n, (P14286982256144433969.a n : ℤ) = A060833 (n + 1)

end A060833

/-! ## A060833.P12584188455245174792

`eq[4, A007400(4*n+2)]+1`
-/

namespace A060833.P12584188455245174792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007400 (4 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060833.P12584188455245174792

namespace A060833

/-- `eq[4, A007400(4*n+2)]+1` -/
def P12584188455245174792.Spec : Prop :=
  ∀ n, (P12584188455245174792.a n : ℤ) = A060833 (n + 1)

end A060833

/-!
# A060834: a(n) = 6*n^2 + 6*n + 31.

The programs for A060834, the canonical program `A060834.P16478362893019520902` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060834 has offset 0).

The definition of A060834 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*n²+6*n+31` (program `A060834.P16478362893019520902`, by `A060834.P16478362893019520902.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060834.P14338427420643268838

`ogf((31-50x+31x^2)/(1-3x+3x^2-x^3))`
-/

namespace A060834.P14338427420643268838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [31, -50, 31] [1, -3, 3, -1] n

end

end A060834.P14338427420643268838

namespace A060834

/-- `ogf((31-50x+31x^2)/(1-3x+3x^2-x^3))` -/
def P14338427420643268838.Spec : Prop :=
  ∀ n, P14338427420643268838.a n = A060834 n

/-- Found by the tactic `generating_function`. -/
theorem P14338427420643268838.correct : P14338427420643268838.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060834, Nat.add_sub_cancel, A060834.P14338427420643268838.a, A060834.P16478362893019520902.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060834

/-! ## A060834.P16478362893019520902

`6*n²+6*n+31`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060834

/-- `6*n²+6*n+31` -/
def P16478362893019520902.Spec : Prop :=
  ∀ n, (P16478362893019520902.a n : ℤ) = A060834 n

theorem P16478362893019520902.correct : P16478362893019520902.Spec := by
  intro n
  simp only [A060834]

end A060834

/-! ## A060834.P2821618542907106803

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=31, a(1)=43, a(2)=67`
-/

namespace A060834.P2821618542907106803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [31, 43, 67] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A060834.P2821618542907106803

namespace A060834

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P2821618542907106803.Spec : Prop :=
  ∀ n, P2821618542907106803.a n = A060834 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2821618542907106803.correct : P2821618542907106803.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A060834, Nat.add_sub_cancel, A060834.P2821618542907106803.a, A060834.P16478362893019520902.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A060834, Nat.add_sub_cancel, A060834.P2821618542907106803.a, A060834.P16478362893019520902.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060834

/-! ## A060834.P9486464951593500652

`or(3, ∑[12*n]+29)`
-/

namespace A060834.P9486464951593500652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (∑ j ∈ Finset.range (n + 1), f1 j + 29)

end

end A060834.P9486464951593500652

namespace A060834

/-- `or(3, ∑[12*n]+29)` -/
def P9486464951593500652.Spec : Prop :=
  ∀ n, (P9486464951593500652.a n : ℤ) = A060834 n

end A060834

/-! ## A060834.P5155791474808561338

`12*C(n+1, 2)+31`
-/

namespace A060834.P5155791474808561338
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * Nat.choose (n + 1) 2 + 31

end

end A060834.P5155791474808561338

namespace A060834

/-- `12*C(n+1, 2)+31` -/
def P5155791474808561338.Spec : Prop :=
  ∀ n, (P5155791474808561338.a n : ℤ) = A060834 n

/-- Found by the tactic `unfold_references`. -/
theorem P5155791474808561338.correct : P5155791474808561338.Spec := by
  intro n
  simp only [A060834, Nat.add_sub_cancel, A060834.P5155791474808561338.a, A060834.P16478362893019520902.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060834

/-! ## A060834.P9029760828476587308

`∑[a(n-1)+12]` with `a(0)=31, a(1)=12`
-/

namespace A060834.P9029760828476587308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [31, 12] fun n f1 =>
  f1 (n - 1) + 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060834.P9029760828476587308

namespace A060834

/-- `∑[a(n-1)+12]` -/
def P9029760828476587308.Spec : Prop :=
  ∀ n, (P9029760828476587308.a n : ℤ) = A060834 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9029760828476587308.correct : P9029760828476587308.Spec := by
  sequence_tactic Tactics.keepers_merged [A060834] [A060834.P9029760828476587308.f1, A060834.P9029760828476587308.a, A060834.P16478362893019520902.a] []

end A060834

/-! ## A060834.P8592088617203578346

`6*lcm(n, n+1)+31`
-/

namespace A060834.P8592088617203578346
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * Nat.lcm n (n + 1) + 31

end

end A060834.P8592088617203578346

namespace A060834

/-- `6*lcm(n, n+1)+31` -/
def P8592088617203578346.Spec : Prop :=
  ∀ n, (P8592088617203578346.a n : ℤ) = A060834 n

end A060834

/-! ## A060834.P14320633410680708727

`a(n-1)+12*n` with `a(0)=31`
-/

namespace A060834.P14320633410680708727
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [31] fun n a =>
  a (n - 1) + 12 * n

end

end A060834.P14320633410680708727

namespace A060834

/-- `a(n-1)+12*n` -/
def P14320633410680708727.Spec : Prop :=
  ∀ n, (P14320633410680708727.a n : ℤ) = A060834 n

/-- Found by the tactic `induction_first_order`. -/
theorem P14320633410680708727.correct : P14320633410680708727.Spec := by
  intro n
  induction n with
  | zero => simp [A060834, A060834.P14320633410680708727.a, A060834.P16478362893019520902.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A060834, Nat.add_sub_cancel, A060834.P14320633410680708727.a, A060834.P16478362893019520902.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A060834

/-! ## A060834.P6302824522377604013

`∑{#}[5, (n-#+3)²+2]`
-/

namespace A060834.P6302824522377604013
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (((n : ℤ) - (k : ℤ) + 3) ^ 2 + 2)

end

end A060834.P6302824522377604013

namespace A060834

/-- `∑{#}[5, (n-#+3)²+2]` -/
def P6302824522377604013.Spec : Prop :=
  ∀ n, P6302824522377604013.a n = A060834 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6302824522377604013.correct : P6302824522377604013.Spec := by
  sequence_tactic Tactics.keepers_merged [A060834] [A060834.P6302824522377604013.f1, A060834.P6302824522377604013.a, A060834.P16478362893019520902.a] []

end A060834

/-! ## A060834.P10484169733911398485

`Δ[n*(A056220(n)+30)]`
-/

namespace A060834.P10484169733911398485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A056220 n + 30)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060834.P10484169733911398485

namespace A060834

/-- `Δ[n*(A056220(n)+30)]` -/
def P10484169733911398485.Spec : Prop :=
  ∀ n, P10484169733911398485.a n = A060834 n

/-- Found by the tactic `unfold_references`. -/
theorem P10484169733911398485.correct : P10484169733911398485.Spec := by
  intro n
  simp only [A060834, Nat.add_sub_cancel, A060834.P10484169733911398485.f1, A060834.P10484169733911398485.a, A060834.P16478362893019520902.a, A056220, A056220.P5045014962229294692.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060834

/-! ## A060834.P18410184686356458749

`xor(1, 6*(A027689(n)+1))`
-/

namespace A060834.P18410184686356458749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (6 * (A027689 n + 1))

end

end A060834.P18410184686356458749

namespace A060834

/-- `xor(1, 6*(A027689(n)+1))` -/
def P18410184686356458749.Spec : Prop :=
  ∀ n, P18410184686356458749.a n = A060834 n

end A060834

/-! ## A060834.P10305795645546095373

`xor(1, 6*(A027688(n)+2))`
-/

namespace A060834.P10305795645546095373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (6 * (A027688 n + 2))

end

end A060834.P10305795645546095373

namespace A060834

/-- `xor(1, 6*(A027688(n)+2))` -/
def P10305795645546095373.Spec : Prop :=
  ∀ n, P10305795645546095373.a n = A060834 n

end A060834

/-! ## A060834.P9467810403636557499

`Δ[A007588(n)+30*n+13]`
-/

namespace A060834.P9467810403636557499
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007588 n + (30 * n + 13 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060834.P9467810403636557499

namespace A060834

/-- `Δ[A007588(n)+30*n+13]` -/
def P9467810403636557499.Spec : Prop :=
  ∀ n, P9467810403636557499.a n = A060834 n

/-- Found by the tactic `unfold_references`. -/
theorem P9467810403636557499.correct : P9467810403636557499.Spec := by
  intro n
  simp only [A060834, Nat.add_sub_cancel, A060834.P9467810403636557499.f1, A060834.P9467810403636557499.a, A060834.P16478362893019520902.a, A007588, A007588.P13302891266756921093.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060834

/-! ## A060834.P926313538081766139

`Δ[A128468(n)+A007588(n)]`
-/

namespace A060834.P926313538081766139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128468 n + A007588 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A060834.P926313538081766139

namespace A060834

/-- `Δ[A128468(n)+A007588(n)]` -/
def P926313538081766139.Spec : Prop :=
  ∀ n, P926313538081766139.a n = A060834 n

/-- Found by the tactic `unfold_references`. -/
theorem P926313538081766139.correct : P926313538081766139.Spec := by
  intro n
  simp only [A060834, Nat.add_sub_cancel, A060834.P926313538081766139.f1, A060834.P926313538081766139.a, A060834.P16478362893019520902.a, A007588, A007588.P13302891266756921093.a, A128468, A128468.P7859043567182606606.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060834

/-! ## A060834.P2610225269594974249

`A017605(∑[n]+2)`
-/

namespace A060834.P2610225269594974249
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017605 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A060834.P2610225269594974249

namespace A060834

/-- `A017605(∑[n]+2)` -/
def P2610225269594974249.Spec : Prop :=
  ∀ n, P2610225269594974249.a n = A060834 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2610225269594974249.correct : P2610225269594974249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060834] [A060834.P2610225269594974249.f1, A060834.P2610225269594974249.a, A060834.P16478362893019520902.a] [A017605, A017605.P12903970419572684084.a]

end A060834

/-! ## A060834.P4553355649980034698

`A016921(A027690(n))`
-/

namespace A060834.P4553355649980034698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 (A027690 n).toNat

end

end A060834.P4553355649980034698

namespace A060834

/-- `A016921(A027690(n))` -/
def P4553355649980034698.Spec : Prop :=
  ∀ n, P4553355649980034698.a n = A060834 n

end A060834

/-! ## A060834.P2011857183313366212

`A092242(A027691(n))`
-/

namespace A060834.P2011857183313366212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092242 (A027691 n).toNat

end

end A060834.P2011857183313366212

namespace A060834

/-- `A092242(A027691(n))` -/
def P2011857183313366212.Spec : Prop :=
  ∀ n, P2011857183313366212.a n = A060834 n

end A060834

/-! ## A060834.P7463851306660750937

`A100764(A027693(n))`
-/

namespace A060834.P7463851306660750937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100764 (A027693 n).toNat

end

end A060834.P7463851306660750937

namespace A060834

/-- `A100764(A027693(n))` -/
def P7463851306660750937.Spec : Prop :=
  ∀ n, P7463851306660750937.a n = A060834 n

end A060834

/-! ## A060834.P9881198948912472926

`A166639(A027689(n))`
-/

namespace A060834.P9881198948912472926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166639 (A027689 n).toNat

end

end A060834.P9881198948912472926

namespace A060834

/-- `A166639(A027689(n))` -/
def P9881198948912472926.Spec : Prop :=
  ∀ n, P9881198948912472926.a n = A060834 n

end A060834

/-!
# A060835: Least number of the form x^2 + y^3 (x, y positive) in n ways.

The programs for A060835, there is no canonical definition to state claims against.
-/

/-! ## A060835.P16547332044927801268

`A122054(1+n)`
-/

namespace A060835.P16547332044927801268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122054 (1 + n)

end

end A060835.P16547332044927801268

/-! ## A060835.P3427684906782877445

`abs(Δ[-∑[A122054(n)]])`
-/

namespace A060835.P3427684906782877445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122054 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A060835.P3427684906782877445

/-!
# A060836: Number of permutations of n letters where exactly 5 change position.

The programs for A060836, the canonical program `A060836.P14089847554248189083` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060836 has offset 1).

The definition of A060836 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060836.P14089847554248189083

`44*C(n+1, 5)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060836

/-- `44*C(n+1, 5)` -/
def P14089847554248189083.Spec : Prop :=
  ∀ n, (P14089847554248189083.a n : ℤ) = A060836 (n + 1)

theorem P14089847554248189083.correct : P14089847554248189083.Spec := by
  intro n
  simp only [A060836, Nat.add_sub_cancel]

end A060836

/-! ## A060836.P3978117210821296655

`ogf(44x^4/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A060836.P3978117210821296655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 44] [1, -6, 15, -20, 15, -6, 1] n

end

end A060836.P3978117210821296655

namespace A060836

/-- `ogf(44x^4/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P3978117210821296655.Spec : Prop :=
  ∀ n, P3978117210821296655.a n = A060836 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3978117210821296655.correct : P3978117210821296655.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060836, Nat.add_sub_cancel, A060836.P3978117210821296655.a, A060836.P14089847554248189083.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060836

/-! ## A060836.P11118066656221599337

`a(n-1)*(n+1)/(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=44`
-/

namespace A060836.P11118066656221599337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0, 0, 0, 44] fun n a =>
  a (n - 1) * (n + 1 : ℚ) / ((n : ℤ) - 4 : ℚ)

end

end A060836.P11118066656221599337

namespace A060836

/-- `a(n-1)*(n+1)/(n-4)` -/
def P11118066656221599337.Spec : Prop :=
  ∀ n, P11118066656221599337.a n = (A060836 (n + 1) : ℚ)

end A060836

/-! ## A060836.P1372109689565708262

`44*A000389(n+1)`
-/

namespace A060836.P1372109689565708262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  44 * A000389 (n + 1)

end

end A060836.P1372109689565708262

namespace A060836

/-- `44*A000389(n+1)` -/
def P1372109689565708262.Spec : Prop :=
  ∀ n, P1372109689565708262.a n = A060836 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1372109689565708262.correct : P1372109689565708262.Spec := by
  intro n
  simp only [A060836, Nat.add_sub_cancel, A060836.P1372109689565708262.a, A060836.P14089847554248189083.a, A000389, A000389.P15450220129395289428.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060836

/-! ## A060836.P7840397679098167263

`44*∑[C(n, 4)]`
-/

namespace A060836.P7840397679098167263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  44 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060836.P7840397679098167263

namespace A060836

/-- `44*∑[C(n, 4)]` -/
def P7840397679098167263.Spec : Prop :=
  ∀ n, (P7840397679098167263.a n : ℤ) = A060836 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7840397679098167263.correct : P7840397679098167263.Spec := by
  sequence_tactic Tactics.offset_window_closers [A060836] [A060836.P7840397679098167263.f1, A060836.P7840397679098167263.a, A060836.P14089847554248189083.a] []

end A060836

/-! ## A060836.P9675916822139938273

`11*(n+1)*n*(n-1)*(n-2)*(n-3)/30`
-/

namespace A060836.P9675916822139938273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 * (n + 1) * n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) : ℚ) / 30

end

end A060836.P9675916822139938273

namespace A060836

/-- `11*(n+1)*n*(n-1)*(n-2)*(n-3)/30` -/
def P9675916822139938273.Spec : Prop :=
  ∀ n, P9675916822139938273.a n = (A060836 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9675916822139938273.correct : P9675916822139938273.Spec := by
  intro n
  simp only [A060836, Nat.add_sub_cancel, A060836.P9675916822139938273.a, A060836.P14089847554248189083.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060836

/-! ## A060836.P1924403268491584279

`11*A210569(n)`
-/

namespace A060836.P1924403268491584279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  11 * A210569 n

end

end A060836.P1924403268491584279

namespace A060836

/-- `11*A210569(n)` -/
def P1924403268491584279.Spec : Prop :=
  ∀ n, P1924403268491584279.a n = A060836 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1924403268491584279.correct : P1924403268491584279.Spec := by
  intro n
  simp only [A060836, Nat.add_sub_cancel, A060836.P1924403268491584279.a, A060836.P14089847554248189083.a, A210569, A210569.P2904850707922656817.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060836

/-! ## A060836.P739012919841889143

`∑[4*11*A000332(n)]`
-/

namespace A060836.P739012919841889143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (11 * A000332 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060836.P739012919841889143

namespace A060836

/-- `∑[4*11*A000332(n)]` -/
def P739012919841889143.Spec : Prop :=
  ∀ n, P739012919841889143.a n = A060836 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P739012919841889143.correct : P739012919841889143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060836] [A060836.P739012919841889143.f1, A060836.P739012919841889143.a, A060836.P14089847554248189083.a] [A000332, A000332.P5946310388023661265.a]

end A060836

/-!
# A060838: Rank of elliptic curve x^3 + y^3 = n.

The programs for A060838, there is no canonical definition to state claims against.
-/

/-! ## A060838.P12470500269299285115

`A060950((4*(n+1))²)`
-/

namespace A060838.P12470500269299285115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060950 ((4 * (n + 1)) ^ 2)

end

end A060838.P12470500269299285115

/-! ## A060838.P14887225100048640469

`A194591(A091242(3*n+1)%A000043(2*(n+2)))`
-/

namespace A060838.P14887225100048640469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194591 (Int.tmod (A091242 (3 * n + 1)) (A000043 (2 * (n + 2)))).toNat

end

end A060838.P14887225100048640469

/-! ## A060838.P1830074488885682374

`A083894(A039599(2*n+1)+n+1)`
-/

namespace A060838.P1830074488885682374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083894 (A039599 (2 * n + 1) + (n + 1 : ℤ)).toNat

end

end A060838.P1830074488885682374

/-! ## A060838.P17808708395052352534

`A357905(A357873(3*(n+1))+A232539(n))`
-/

namespace A060838.P17808708395052352534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357905 (A357873 (3 * (n + 1)) + A232539 n).toNat

end

end A060838.P17808708395052352534

/-! ## A060838.P8724411845889648952

`A225654(and(A026536(3*n+4), A330070(2*(n+2))))`
-/

namespace A060838.P8724411845889648952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225654 (Int.land (A026536 (3 * n + 4)) (A330070 (2 * (n + 2)))).toNat

end

end A060838.P8724411845889648952

/-!
# A060839: Number of solutions to x^3 == 1 (mod n).

The programs for A060839, the canonical program `A060839.P2238475579533239736` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060839 has offset 1).

The definition of A060839 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060839.P2238475579533239736

`3^A357905(1+n)`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A060839

/-- `3^A357905(1+n)` -/
def P2238475579533239736.Spec : Prop :=
  ∀ n, P2238475579533239736.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P16918988849197205592

`∑{d}[1+n, A160498(#)]`
-/

namespace A060839.P16918988849197205592
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A160498 d

end

end A060839.P16918988849197205592

namespace A060839

/-- `∑{d}[1+n, A160498(#)]` -/
def P16918988849197205592.Spec : Prop :=
  ∀ n, P16918988849197205592.a n = A060839 (n + 1)

end A060839

/-! ## A060839.P693411255535376478

`A000265(A319100(1+n))`
-/

namespace A060839.P693411255535376478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A319100 (1 + n)).toNat

end

end A060839.P693411255535376478

namespace A060839

/-- `A000265(A319100(1+n))` -/
def P693411255535376478.Spec : Prop :=
  ∀ n, P693411255535376478.a n = A060839 (n + 1)

end A060839

/-! ## A060839.P415648942900394088

`A030101(2*A319100(n+1))`
-/

namespace A060839.P415648942900394088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (2 * A319100 (n + 1)).toNat

end

end A060839.P415648942900394088

namespace A060839

/-- `A030101(2*A319100(n+1))` -/
def P415648942900394088.Spec : Prop :=
  ∀ n, P415648942900394088.a n = A060839 (n + 1)

end A060839

/-! ## A060839.P12599619545968161277

`A248101(2*A319100(n+1))`
-/

namespace A060839.P12599619545968161277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248101 (2 * A319100 (n + 1)).toNat

end

end A060839.P12599619545968161277

namespace A060839

/-- `A248101(2*A319100(n+1))` -/
def P12599619545968161277.Spec : Prop :=
  ∀ n, P12599619545968161277.a n = A060839 (n + 1)

end A060839

/-! ## A060839.P11440710970635825099

`A276234(4*A319100(n+1))`
-/

namespace A060839.P11440710970635825099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276234 (4 * A319100 (n + 1)).toNat

end

end A060839.P11440710970635825099

namespace A060839

/-- `A276234(4*A319100(n+1))` -/
def P11440710970635825099.Spec : Prop :=
  ∀ n, P11440710970635825099.a n = A060839 (n + 1)

end A060839

/-! ## A060839.P8572145144776552416

`gcd(A016950(n), A319100(n+1))`
-/

namespace A060839.P8572145144776552416
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A016950 n) (A319100 (n + 1))

end

end A060839.P8572145144776552416

namespace A060839

/-- `gcd(A016950(n), A319100(n+1))` -/
def P8572145144776552416.Spec : Prop :=
  ∀ n, (P8572145144776552416.a n : ℤ) = A060839 (n + 1)

end A060839

/-! ## A060839.P5381932830189057443

`Δ[A005728(n)]/A087692(n+1)`
-/

namespace A060839.P5381932830189057443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A087692 (n + 1) : ℚ)

end

end A060839.P5381932830189057443

namespace A060839

/-- `Δ[A005728(n)]/A087692(n+1)` -/
def P5381932830189057443.Spec : Prop :=
  ∀ n, P5381932830189057443.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P6013536043803512835

`A000010(n+1)/A087692(n+1)`
-/

namespace A060839.P6013536043803512835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A087692 (n + 1) : ℚ)

end

end A060839.P6013536043803512835

namespace A060839

/-- `A000010(n+1)/A087692(n+1)` -/
def P6013536043803512835.Spec : Prop :=
  ∀ n, P6013536043803512835.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P6284737324584590319

`A046073(n+1)/A293483(n+1)`
-/

namespace A060839.P6284737324584590319
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046073 (n + 1) : ℚ) / (A293483 (n + 1) : ℚ)

end

end A060839.P6284737324584590319

namespace A060839

/-- `A046073(n+1)/A293483(n+1)` -/
def P6284737324584590319.Spec : Prop :=
  ∀ n, P6284737324584590319.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P9196574553527573086

`A319100(n+1)/A060594(n+1)`
-/

namespace A060839.P9196574553527573086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319100 (n + 1) : ℚ) / (A060594 (n + 1) : ℚ)

end

end A060839.P9196574553527573086

namespace A060839

/-- `A319100(n+1)/A060594(n+1)` -/
def P9196574553527573086.Spec : Prop :=
  ∀ n, P9196574553527573086.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P8430610785593130141

`A319100(n+1)/(A155828(n+1)+1)`
-/

namespace A060839.P8430610785593130141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319100 (n + 1) : ℚ) / (A155828 (n + 1) + 1 : ℚ)

end

end A060839.P8430610785593130141

namespace A060839

/-- `A319100(n+1)/(A155828(n+1)+1)` -/
def P8430610785593130141.Spec : Prop :=
  ∀ n, P8430610785593130141.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P14052198176816195468

`A319100(n+1)/A322362(2^val(A319100(n+1), 2))`
-/

namespace A060839.P14052198176816195468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A319100 (n + 1) : ℚ) / (A322362 (2 ^ SequenceMachineLib.valuation (A319100 (n + 1)).toNat 2) : ℚ)

end

end A060839.P14052198176816195468

namespace A060839

/-- `A319100(n+1)/A322362(2^val(A319100(n+1), 2))` -/
def P14052198176816195468.Spec : Prop :=
  ∀ n, P14052198176816195468.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P2818167893451420145

`A046073(n+1)*A060594(n+1)/A087692(n+1)`
-/

namespace A060839.P2818167893451420145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046073 (n + 1) * A060594 (n + 1) : ℚ) / (A087692 (n + 1) : ℚ)

end

end A060839.P2818167893451420145

namespace A060839

/-- `A046073(n+1)*A060594(n+1)/A087692(n+1)` -/
def P2818167893451420145.Spec : Prop :=
  ∀ n, P2818167893451420145.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P14437990094764724566

`A115069(n+1)/A087692(n+1)*A115070(n+1)`
-/

namespace A060839.P14437990094764724566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115069 (n + 1) : ℚ) / (A087692 (n + 1) : ℚ) * (A115070 (n + 1) : ℚ)

end

end A060839.P14437990094764724566

namespace A060839

/-- `A115069(n+1)/A087692(n+1)*A115070(n+1)` -/
def P14437990094764724566.Spec : Prop :=
  ∀ n, P14437990094764724566.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P1349902481570279622

`A046073(n+1)/A000010(n+1)*A319100(n+1)`
-/

namespace A060839.P1349902481570279622
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046073 (n + 1) : ℚ) / (A000010 (n + 1) : ℚ) * (A319100 (n + 1) : ℚ)

end

end A060839.P1349902481570279622

namespace A060839

/-- `A046073(n+1)/A000010(n+1)*A319100(n+1)` -/
def P1349902481570279622.Spec : Prop :=
  ∀ n, P1349902481570279622.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P1697623441173445822

`A073103(n+1)/A087692(n+1)*A250207(n+1)`
-/

namespace A060839.P1697623441173445822
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073103 (n + 1) : ℚ) / (A087692 (n + 1) : ℚ) * (A250207 (n + 1) : ℚ)

end

end A060839.P1697623441173445822

namespace A060839

/-- `A073103(n+1)/A087692(n+1)*A250207(n+1)` -/
def P1697623441173445822.Spec : Prop :=
  ∀ n, P1697623441173445822.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P1180910570006089310

`A247257(n+1)/A087692(n+1)*A293485(n+1)`
-/

namespace A060839.P1180910570006089310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247257 (n + 1) : ℚ) / (A087692 (n + 1) : ℚ) * (A293485 (n + 1) : ℚ)

end

end A060839.P1180910570006089310

namespace A060839

/-- `A247257(n+1)/A087692(n+1)*A293485(n+1)` -/
def P1180910570006089310.Spec : Prop :=
  ∀ n, P1180910570006089310.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P3370347035893686779

`A293482(n+1)/A087692(n+1)*A319099(n+1)`
-/

namespace A060839.P3370347035893686779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293482 (n + 1) : ℚ) / (A087692 (n + 1) : ℚ) * (A319099 (n + 1) : ℚ)

end

end A060839.P3370347035893686779

namespace A060839

/-- `A293482(n+1)/A087692(n+1)*A319099(n+1)` -/
def P3370347035893686779.Spec : Prop :=
  ∀ n, P3370347035893686779.a n = (A060839 (n + 1) : ℚ)

end A060839

/-! ## A060839.P4043909144570973462

`lcm(A053575(n+1), A293483(n+1))/A293483(n+1)`
-/

namespace A060839.P4043909144570973462
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A053575 (n + 1)) (A293483 (n + 1)) : ℚ) / (A293483 (n + 1) : ℚ)

end

end A060839.P4043909144570973462

namespace A060839

/-- `lcm(A053575(n+1), A293483(n+1))/A293483(n+1)` -/
def P4043909144570973462.Spec : Prop :=
  ∀ n, P4043909144570973462.a n = (A060839 (n + 1) : ℚ)

end A060839

/-!
# A060840: Number of irreducible representations of symmetric group S_n whose degree is not divisible by 3.

The programs for A060840, there is no canonical definition to state claims against.
-/

/-! ## A060840.P2011592368350512449

`A000041(1+n)-A061569(n+1)`
-/

namespace A060840.P2011592368350512449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (1 + n) - A061569 (n + 1)

end

end A060840.P2011592368350512449

/-! ## A060840.P17301854016006627549

`∑[A187219(n+1)]-A061569(n+1)`
-/

namespace A060840.P17301854016006627549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A061569 (n + 1)

end

end A060840.P17301854016006627549

/-! ## A060840.P17144605954100038181

`A059867(n+1)+A060368(n+1)-A061569(n+1)`
-/

namespace A060840.P17144605954100038181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059867 (n + 1) + (A060368 (n + 1) - A061569 (n + 1))

end

end A060840.P17144605954100038181

/-! ## A060840.P465452491631812335

`Δ[A000070(n)]-A061569(n+1)`
-/

namespace A060840.P465452491631812335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A061569 (n + 1)

end

end A060840.P465452491631812335

/-! ## A060840.P1790304709998331934

`record[A035363(n)]-A061569(n+1)`
-/

namespace A060840.P1790304709998331934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A061569 (n + 1)

end

end A060840.P1790304709998331934

/-! ## A060840.P6573265140558892807

`A035363(A005843(n+1))-A061569(n+1)`
-/

namespace A060840.P6573265140558892807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (A005843 (n + 1)).toNat - A061569 (n + 1)

end

end A060840.P6573265140558892807

/-! ## A060840.P11669401604426862873

`record[A114099(n)]-A061569(n+1)`
-/

namespace A060840.P11669401604426862873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A061569 (n + 1)

end

end A060840.P11669401604426862873

/-! ## A060840.P3542635856689703171

`A091355(A000124(n))-A061569(n+1)`
-/

namespace A060840.P3542635856689703171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091355 (A000124 n).toNat - A061569 (n + 1)

end

end A060840.P3542635856689703171

/-! ## A060840.P7179112237299800981

`A238343(∑[n+1])-A061569(n+1)`
-/

namespace A060840.P7179112237299800981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238343 (∑ j ∈ Finset.range (n + 1), f1 j) - A061569 (n + 1)

end

end A060840.P7179112237299800981

/-!
# A060841: Numerator of 1/det(M) where M is the n X n matrix with M[i,j] = 1/lcm(i,j).

The programs for A060841, there is no canonical definition to state claims against.
-/

/-! ## A060841.P13016090694076920832

`∏[A053191(n+1)]/∏[A127473(n+1)]`
-/

namespace A060841.P13016090694076920832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127473 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / ((∏ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ)

end

end A060841.P13016090694076920832

/-! ## A060841.P9753229270443949897

`∏[A187296(A000124(n))/A000010(n+1)]`
-/

namespace A060841.P9753229270443949897
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A187296 (A000124 n).toNat : ℚ) / (A000010 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060841.P9753229270443949897

/-! ## A060841.P11497200880892045030

`a(n-1)/Δ[A005728(n)]*A000005(2^n)²` with `a(0)=1, a(1)=4`
-/

namespace A060841.P11497200880892045030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4] fun n a =>
  a (n - 1) / (f1 (n + 1) - f1 n : ℚ) * (A000005 (2 ^ n) ^ 2 : ℚ)

end

end A060841.P11497200880892045030

/-! ## A060841.P16907277722378749822

`∏[(n+1)²/A000010(A187829(n+1))]`
-/

namespace A060841.P16907277722378749822
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / (A000010 (A187829 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060841.P16907277722378749822

/-! ## A060841.P1996834714501921023

`∏[A000583(A187829(n+1))/A053191(n+1)]`
-/

namespace A060841.P1996834714501921023
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000583 (A187829 (n + 1)).toNat : ℚ) / (A053191 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A060841.P1996834714501921023

/-!
# A060842: a(n) = (binomial(2*p,p)-2)/p^2 where p = prime(n).

The programs for A060842, the canonical program `A060842.P4772576142690345548` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060842 has offset 1).

The definition of A060842 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060842.P4772576142690345548

`A177454(n+1)/A000040(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060842

/-- `A177454(n+1)/A000040(n+1)` -/
def P4772576142690345548.Spec : Prop :=
  ∀ n, P4772576142690345548.a n = (A060842 (n + 1) : ℚ)

end A060842

/-! ## A060842.P17268240458366296932

`record[∏{p}[n, A268619(#)]]`
-/

namespace A060842.P17268240458366296932
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A268619 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060842.P17268240458366296932

namespace A060842

/-- `record[∏{p}[n, A268619(#)]]` -/
def P17268240458366296932.Spec : Prop :=
  ∀ n, P17268240458366296932.a n = A060842 (n + 1)

end A060842

/-! ## A060842.P13113140672938263921

`A268619(p?[comp[n²]])`
-/

namespace A060842.P13113140672938263921
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268619 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A060842.P13113140672938263921

namespace A060842

/-- `A268619(p?[comp[n²]])` -/
def P13113140672938263921.Spec : Prop :=
  ∀ n, P13113140672938263921.a n = A060842 (n + 1)

end A060842

/-! ## A060842.P11588904177482458288

`A024500(A000040(n+1))`
-/

namespace A060842.P11588904177482458288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024500 (A000040 (n + 1)).toNat

end

end A060842.P11588904177482458288

namespace A060842

/-- `A024500(A000040(n+1))` -/
def P11588904177482458288.Spec : Prop :=
  ∀ n, P11588904177482458288.a n = A060842 (n + 1)

end A060842

/-!
# A060844: Primes of the form 6*k^2 + 6*k + 31.

The programs for A060844, there is no canonical definition to state claims against.
-/

/-! ## A060844.P3195454263308160447

`A168028(n+30)`
-/

namespace A060844.P3195454263308160447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168028 (n + 30)

end

end A060844.P3195454263308160447

/-! ## A060844.P9027314629045198156

`∩[A139883(n+1), A060834(n)]`
-/

namespace A060844.P9027314629045198156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139883 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060834 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060844.P9027314629045198156

/-! ## A060844.P3661776018402073761

`p?[∑[12*n]+31]`
-/

namespace A060844.P3661776018402073761
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 31

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A060844.P3661776018402073761

/-! ## A060844.P1113071861533766025

`abs(p?[2*(n+1)*3*n+31]-n)+n`
-/

namespace A060844.P1113071861533766025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) * (3 * n) + 31

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - (n : ℤ)| + (n : ℤ)

end

end A060844.P1113071861533766025

/-! ## A060844.P15341397039250003287

`∩[A068229(n+1), A060834(n)]`
-/

namespace A060844.P15341397039250003287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068229 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060834 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060844.P15341397039250003287

/-! ## A060844.P11190069015021225338

`∩[A385223(n+1), A060834(n)]`
-/

namespace A060844.P11190069015021225338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385223 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060834 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A060844.P11190069015021225338

/-! ## A060844.P10680942592132824993

`filter[A060834(n), A010051(#)]`
-/

namespace A060844.P10680942592132824993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A060844.P10680942592132824993

/-! ## A060844.P14851888436636297378

`filter[A060834(n), A066829(#)]`
-/

namespace A060844.P14851888436636297378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066829 (f1 j).toNat = 1) n)

end

end A060844.P14851888436636297378

/-! ## A060844.P8871433993752383819

`filter[A060834(n), A069513(#)]`
-/

namespace A060844.P8871433993752383819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A069513 (f1 j).toNat = 1) n)

end

end A060844.P8871433993752383819

/-! ## A060844.P15638604256511546619

`filter[A060834(n), A324290(#)]`
-/

namespace A060844.P15638604256511546619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060834 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324290 (f1 j).toNat = 1) n)

end

end A060844.P15638604256511546619

/-!
# A060845: Largest prime < a nontrivial power of a prime.

The programs for A060845, there is no canonical definition to state claims against.
-/

/-! ## A060845.P6881529359232964670

`A060846(n+1)-A060849(n+1)`
-/

namespace A060845.P6881529359232964670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - A060849 (n + 1)

end

end A060845.P6881529359232964670

/-! ## A060845.P12079772752485638357

`A246547(n+1)-A060847(n+1)`
-/

namespace A060845.P12079772752485638357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) - A060847 (n + 1)

end

end A060845.P12079772752485638357

/-! ## A060845.P7735820344192675940

`A025475(n+2)-A060847(n+1)`
-/

namespace A060845.P7735820344192675940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 2) - A060847 (n + 1)

end

end A060845.P7735820344192675940

/-! ## A060845.P4079487710756545349

`A060848(n+1)+A246547(n+1)-A060849(n+1)`
-/

namespace A060845.P4079487710756545349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (n + 1) + (A246547 (n + 1) - A060849 (n + 1))

end

end A060845.P4079487710756545349

/-! ## A060845.P9544134182348074903

`A025476(n+1)*A053211(n+1)-A060847(n+1)`
-/

namespace A060845.P9544134182348074903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025476 (n + 1) * A053211 (n + 1) - A060847 (n + 1)

end

end A060845.P9544134182348074903

/-! ## A060845.P16315917388791919690

`p?[A008578(A024621(n+1)-n)]`
-/

namespace A060845.P16315917388791919690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A024621 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A060845.P16315917388791919690

/-! ## A060845.P6723653595877278432

`A008578(A024621(n+2)-(n+1))`
-/

namespace A060845.P6723653595877278432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A024621 (n + 2) - (n + 1 : ℤ)).toNat

end

end A060845.P6723653595877278432

/-! ## A060845.P8689796096384192575

`A000040(A024621(n+2)-(n+2))`
-/

namespace A060845.P8689796096384192575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 2 : ℤ)).toNat

end

end A060845.P8689796096384192575

/-! ## A060845.P2657758643168184438

`A006005(A024621(n+2)-(n+2))`
-/

namespace A060845.P2657758643168184438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A024621 (n + 2) - (n + 2 : ℤ)).toNat

end

end A060845.P2657758643168184438

/-! ## A060845.P3659736747250978660

`A000961(A024620(A024621(n+2)-(n+2)))`
-/

namespace A060845.P3659736747250978660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000961 (A024620 (A024621 (n + 2) - (n + 2 : ℤ)).toNat).toNat

end

end A060845.P3659736747250978660

/-! ## A060845.P15052832493937304212

`A246655(A027883(A024621(n+2)-(n+2)))`
-/

namespace A060845.P15052832493937304212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246655 (A027883 (A024621 (n + 2) - (n + 2 : ℤ)).toNat).toNat

end

end A060845.P15052832493937304212

/-! ## A060845.P7632824051869793856

`A151799(A060846(n+1))`
-/

namespace A060845.P7632824051869793856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151799 (A060846 (n + 1)).toNat

end

end A060845.P7632824051869793856

/-! ## A060845.P136542069283536149

`A085818(A085971(A000720(A025475(n+2))))`
-/

namespace A060845.P136542069283536149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085818 (A085971 (A000720 (A025475 (n + 2)).toNat).toNat).toNat

end

end A060845.P136542069283536149

/-!
# A060846: Smallest prime > the n-th nontrivial power of a prime.

The programs for A060846, there is no canonical definition to state claims against.
-/

/-! ## A060846.P8688865180382785300

`A007918(A025475(n+2))`
-/

namespace A060846.P8688865180382785300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007918 (A025475 (n + 2)).toNat

end

end A060846.P8688865180382785300

/-! ## A060846.P10711061456461366252

`A246547(n+1)+A060848(n+1)`
-/

namespace A060846.P10711061456461366252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) + A060848 (n + 1)

end

end A060846.P10711061456461366252

/-! ## A060846.P15678375658461503982

`A060848(n+1)+∪[A073045(n+1), A246549(n+1)]`
-/

namespace A060846.P15678375658461503982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073045 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246549 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (n + 1) + (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A060846.P15678375658461503982

/-! ## A060846.P9848729945239237634

`A060848(n+1)+A025475(n+2)`
-/

namespace A060846.P9848729945239237634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (n + 1) + A025475 (n + 2)

end

end A060846.P9848729945239237634

/-! ## A060846.P15652644708142599223

`A060848(n+1)+A249435(n+2)+1`
-/

namespace A060846.P15652644708142599223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (n + 1) + (A249435 (n + 2) + 1)

end

end A060846.P15652644708142599223

/-! ## A060846.P16285536420271427751

`A060848(n+1)+∩[A073540(n+1), A134611(n+1)]`
-/

namespace A060846.P16285536420271427751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134611 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (n + 1) + (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A060846.P16285536420271427751

/-! ## A060846.P11276139480747401548

`A060849(n+1)+A060845(n+1)`
-/

namespace A060846.P11276139480747401548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060849 (n + 1) + A060845 (n + 1)

end

end A060846.P11276139480747401548

/-! ## A060846.P4455871212337471146

`A060845(n+1)+A060848(n+1)+A060847(n+1)`
-/

namespace A060846.P4455871212337471146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060845 (n + 1) + (A060848 (n + 1) + A060847 (n + 1))

end

end A060846.P4455871212337471146

/-! ## A060846.P16918711829460732735

`A060848(n+1)+∩[A073540(n+1), A076292(n+1)]`
-/

namespace A060846.P16918711829460732735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076292 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (n + 1) + (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A060846.P16918711829460732735

/-! ## A060846.P16411266118291910005

`A008578(A024621(n+2)-n)`
-/

namespace A060846.P16411266118291910005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A024621 (n + 2) - (n : ℤ)).toNat

end

end A060846.P16411266118291910005

/-! ## A060846.P7335085219398351959

`A000040(A024621(n+2)-(n+1))`
-/

namespace A060846.P7335085219398351959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat

end

end A060846.P7335085219398351959

/-! ## A060846.P3030763826723483203

`A151800(A060845(n+1))`
-/

namespace A060846.P3030763826723483203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A060845 (n + 1)).toNat

end

end A060846.P3030763826723483203

/-!
# A060847: Difference between a nontrivial prime power (A246547) and the previous prime.

The programs for A060847, there is no canonical definition to state claims against.
-/

/-! ## A060847.P5011144972943955359

`A246547(n+1)-A151799(A246547(n+1))`
-/

namespace A060847.P5011144972943955359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) - A151799 (A246547 (n + 1)).toNat

end

end A060847.P5011144972943955359

/-! ## A060847.P17064827086173643919

`A049711(A246547(n+1))`
-/

namespace A060847.P17064827086173643919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049711 (A246547 (n + 1)).toNat

end

end A060847.P17064827086173643919

/-! ## A060847.P11808785732317066730

`A060849(n+1)-A060848(n+1)`
-/

namespace A060847.P11808785732317066730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060849 (n + 1) - A060848 (n + 1)

end

end A060847.P11808785732317066730

/-! ## A060847.P16874095719507791480

`A246547(n+1)-A060845(n+1)`
-/

namespace A060847.P16874095719507791480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) - A060845 (n + 1)

end

end A060847.P16874095719507791480

/-! ## A060847.P15753669298759311901

`A025475(n+2)-A060845(n+1)`
-/

namespace A060847.P15753669298759311901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025475 (n + 2) - A060845 (n + 1)

end

end A060847.P15753669298759311901

/-! ## A060847.P13931718093600746499

`A249435(n+2)+1-A060845(n+1)`
-/

namespace A060847.P13931718093600746499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249435 (n + 2) + 1 - A060845 (n + 1)

end

end A060847.P13931718093600746499

/-! ## A060847.P955846886044211797

`∑[A053707(n+1)]+1-A060845(n+1)`
-/

namespace A060847.P955846886044211797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 - A060845 (n + 1)

end

end A060847.P955846886044211797

/-! ## A060847.P11076542059460229938

`A053198(n+1)+A053211(n+1)-A060845(n+1)`
-/

namespace A060847.P11076542059460229938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053198 (n + 1) + (A053211 (n + 1) - A060845 (n + 1))

end

end A060847.P11076542059460229938

/-! ## A060847.P16741774871241629643

`A025475(n+2)%(A060845(n+1)%A067194(n+1))`
-/

namespace A060847.P16741774871241629643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A025475 (n + 2)) (Int.tmod (A060845 (n + 1)) (A067194 (n + 1)))

end

end A060847.P16741774871241629643

/-! ## A060847.P13009811955434910485

`∩[A073540(n+1), A249125(n+1)]-A060845(n+1)`
-/

namespace A060847.P13009811955434910485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249125 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - A060845 (n + 1)

end

end A060847.P13009811955434910485

/-! ## A060847.P15366881376941011588

`A134612(n+1)-A151799(A134612(n+1))`
-/

namespace A060847.P15366881376941011588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134612 (n + 1) - A151799 (A134612 (n + 1)).toNat

end

end A060847.P15366881376941011588

/-!
# A060848: Difference between a nontrivial prime power (A025475) and the next prime.

The programs for A060848, there is no canonical definition to state claims against.
-/

/-! ## A060848.P4021556206651421265

`A060849(n+1)-A060847(n+1)`
-/

namespace A060848.P4021556206651421265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060849 (n + 1) - A060847 (n + 1)

end

end A060848.P4021556206651421265

/-! ## A060848.P11033766956804847797

`A060846(n+1)-A246547(n+1)`
-/

namespace A060848.P11033766956804847797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - A246547 (n + 1)

end

end A060848.P11033766956804847797

/-! ## A060848.P8526224669894364213

`A060846(1+n)%A053211(n+1)`
-/

namespace A060848.P8526224669894364213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060846 (1 + n)) (A053211 (n + 1))

end

end A060848.P8526224669894364213

/-! ## A060848.P2647931032129865615

`A060846(n+1)-(∑[A053707(n+1)]+1)`
-/

namespace A060848.P2647931032129865615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A060848.P2647931032129865615

/-! ## A060848.P17328943206006103141

`A060846(n+1)-A025475(n+2)`
-/

namespace A060848.P17328943206006103141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - A025475 (n + 2)

end

end A060848.P17328943206006103141

/-! ## A060848.P9550094731144138169

`A060846(n+1)-(A249435(n+2)+1)`
-/

namespace A060848.P9550094731144138169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - (A249435 (n + 2) + 1)

end

end A060848.P9550094731144138169

/-! ## A060848.P6064644903799392305

`A060846(n+1)-∩[A073540(n+1), A134611(n+1)]`
-/

namespace A060848.P6064644903799392305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134611 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A060848.P6064644903799392305

/-! ## A060848.P7387453357708148361

`A060846(n+1)-∩[A080062(n+1), A249125(n+1)]`
-/

namespace A060848.P7387453357708148361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080062 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249125 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ)

end

end A060848.P7387453357708148361

/-! ## A060848.P15202176194150772774

`A060845(n+1)+A060849(n+1)-A246547(n+1)`
-/

namespace A060848.P15202176194150772774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060845 (n + 1) + (A060849 (n + 1) - A246547 (n + 1))

end

end A060848.P15202176194150772774

/-! ## A060848.P14549527407688155845

`A060849(n+1)-(A025475(n+2)-A060845(n+1))`
-/

namespace A060848.P14549527407688155845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060849 (n + 1) - (A025475 (n + 2) - A060845 (n + 1))

end

end A060848.P14549527407688155845

/-! ## A060848.P16576008341674654834

`A000040(A024621(n+2)-(n+1))-A134612(n+1)`
-/

namespace A060848.P16576008341674654834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat - A134612 (n + 1)

end

end A060848.P16576008341674654834

/-! ## A060848.P8469674403546681908

`A000040(A024621(n+2)-(n+1))-A025475(n+2)`
-/

namespace A060848.P8469674403546681908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat - A025475 (n + 2)

end

end A060848.P8469674403546681908

/-! ## A060848.P10518574361230199887

`A000040(A024621(n+2)-(n+1))-(A249435(n+2)+1)`
-/

namespace A060848.P10518574361230199887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat - (A249435 (n + 2) + 1)

end

end A060848.P10518574361230199887

/-! ## A060848.P16606009846323865763

`A000040(A024621(n+2)-(n+1))-(∑[A053707(n+1)]+1)`
-/

namespace A060848.P16606009846323865763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat - (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A060848.P16606009846323865763

/-! ## A060848.P14850390872269823363

`A000040(A024621(n+2)-(n+1))-(A053211(n+1)+A053198(n+1))`
-/

namespace A060848.P14850390872269823363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat - (A053211 (n + 1) + A053198 (n + 1))

end

end A060848.P14850390872269823363

/-! ## A060848.P16047529183162897571

`A151800(A060845(n+1))-A134612(n+1)`
-/

namespace A060848.P16047529183162897571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A060845 (n + 1)).toNat - A134612 (n + 1)

end

end A060848.P16047529183162897571

/-! ## A060848.P627039102815832081

`A151800(A060845(n+1))-A246547(n+1)`
-/

namespace A060848.P627039102815832081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A060845 (n + 1)).toNat - A246547 (n + 1)

end

end A060848.P627039102815832081

/-! ## A060848.P18395618242599109769

`A151800(A134612(n+1))-A246547(n+1)`
-/

namespace A060848.P18395618242599109769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A134612 (n + 1)).toNat - A246547 (n + 1)

end

end A060848.P18395618242599109769

/-! ## A060848.P3609273344485409046

`A151800(A060845(n+1))%A053211(n+1)`
-/

namespace A060848.P3609273344485409046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A151800 (A060845 (n + 1)).toNat) (A053211 (n + 1))

end

end A060848.P3609273344485409046

/-! ## A060848.P5174501781133678148

`A151800(A246547(n+1))%A053211(n+1)`
-/

namespace A060848.P5174501781133678148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A151800 (A246547 (n + 1)).toNat) (A053211 (n + 1))

end

end A060848.P5174501781133678148

/-!
# A060849: Difference between 2 consecutive primes between which a nontrivial power of prime is found.

The programs for A060849, there is no canonical definition to state claims against.
-/

/-! ## A060849.P10002607832607802555

`A013633(A246547(n+1))`
-/

namespace A060849.P10002607832607802555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013633 (A246547 (n + 1)).toNat

end

end A060849.P10002607832607802555

/-! ## A060849.P9729109847241972976

`A060848(1+n)+A060847(n+1)`
-/

namespace A060849.P9729109847241972976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (1 + n) + A060847 (n + 1)

end

end A060849.P9729109847241972976

/-! ## A060849.P4524393352557941038

`A060846(n+1)-A060845(n+1)`
-/

namespace A060849.P4524393352557941038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060846 (n + 1) - A060845 (n + 1)

end

end A060849.P4524393352557941038

/-! ## A060849.P4390421604119795054

`A060846(A006370(2*n)+1)%A060845(n+1)`
-/

namespace A060849.P4390421604119795054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060846 (A006370 (2 * n) + 1).toNat) (A060845 (n + 1))

end

end A060849.P4390421604119795054

/-! ## A060849.P3590109609648954860

`A060848(n+1)+A246547(n+1)-A060845(n+1)`
-/

namespace A060849.P3590109609648954860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060848 (n + 1) + (A246547 (n + 1) - A060845 (n + 1))

end

end A060849.P3590109609648954860

/-! ## A060849.P2140616794226843470

`A000040(A024621(n+2)-(n+1))-A060845(n+1)`
-/

namespace A060849.P2140616794226843470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat - A060845 (n + 1)

end

end A060849.P2140616794226843470

/-! ## A060849.P5467855021591950049

`A008578(A024621(n+2)-n)-A000040(A024621(n+2)-(n+2))`
-/

namespace A060849.P5467855021591950049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A024621 (n + 2) - (n : ℤ)).toNat - A000040 (A024621 (n + 2) - (n + 2 : ℤ)).toNat

end

end A060849.P5467855021591950049

/-! ## A060849.P8712312978430862141

`A246547(n+1)+A060848(n+1)-A000040(A024621(n+2)-(n+2))`
-/

namespace A060849.P8712312978430862141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) + A060848 (n + 1) - A000040 (A024621 (n + 2) - (n + 2 : ℤ)).toNat

end

end A060849.P8712312978430862141

/-! ## A060849.P10566856154570081412

`A246547(n+1)+A060848(n+1)-A006005(A024621(n+2)-(n+2))`
-/

namespace A060849.P10566856154570081412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246547 (n + 1) + A060848 (n + 1) - A006005 (A024621 (n + 2) - (n + 2 : ℤ)).toNat

end

end A060849.P10566856154570081412

/-! ## A060849.P16316023036234162077

`A000040(A024621(n+2)-(n+1))-A000040(A024621(n+2)-(n+2))`
-/

namespace A060849.P16316023036234162077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A024621 (n + 2) - (n + 1 : ℤ)).toNat - A000040 (A024621 (n + 2) - (n + 2 : ℤ)).toNat

end

end A060849.P16316023036234162077

/-! ## A060849.P2365554492726028941

`A166597(A060845(n+1))`
-/

namespace A060849.P2365554492726028941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166597 (A060845 (n + 1)).toNat

end

end A060849.P2365554492726028941

/-! ## A060849.P13806848872319091489

`A151800(A134612(n+1))-A060845(n+1)`
-/

namespace A060849.P13806848872319091489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A134612 (n + 1)).toNat - A060845 (n + 1)

end

end A060849.P13806848872319091489

/-! ## A060849.P743283415728128646

`A151800(A246547(n+1))-A060845(n+1)`
-/

namespace A060849.P743283415728128646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A246547 (n + 1)).toNat - A060845 (n + 1)

end

end A060849.P743283415728128646

/-! ## A060849.P8265850637155244248

`A151800(A060845(n+1)+1)-A060845(n+1)`
-/

namespace A060849.P8265850637155244248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A060845 (n + 1) + 1).toNat - A060845 (n + 1)

end

end A060849.P8265850637155244248

/-!
# A060850: Array of the coefficients A(n,k) in the expansion of Product_{i>=1} 1/(1-x^i)^n = Sum_{k>=0} A(n,k)*x^k, n >= 1, k >= 0.

The programs for A060850, there is no canonical definition to state claims against.
-/

/-! ## A060850.P13156832028941975654

`A144064(comp[∑[n-1]])`
-/

namespace A060850.P13156832028941975654
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144064 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A060850.P13156832028941975654

/-! ## A060850.P7028470427145272482

`∏{e}[A020639(n+1), A144064(#*A007401(n+1))]`
-/

namespace A060850.P7028470427145272482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A144064 ((Nat.factorization (f1 n).natAbs p : ℤ) * A007401 (n + 1)).toNat

end

end A060850.P7028470427145272482

/-! ## A060850.P11201337993102983480

`∏{e}[A020639(n+1), A144064(A007401(n+1)/#)]`
-/

namespace A060850.P11201337993102983480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A144064 (SequenceMachineLib.roundAway ((A007401 (n + 1) : ℚ) / (Nat.factorization (f1 n).natAbs p : ℚ))).toNat

end

end A060850.P11201337993102983480

/-!
# A060851: a(n) = (2n-1) * 3^(2n-1).

The programs for A060851, the canonical program `A060851.P13873616358178783921` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060851 has offset 1).

The definition of A060851 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A060851.anchor (n : ℕ) : (A060851 (n + 1) : ℚ) = ((2 * (n + 1) : ℤ) - 1 : ℚ) * (3 : ℚ) ^ ((2 * (n + 1) : ℤ) - 1 : ℤ)` in `Proof.A060.A060851`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060851.P11928765948091670665

`ogf((3+27x)/(1-18x+81x^2))`
-/

namespace A060851.P11928765948091670665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 27] [1, -18, 81] n

end

end A060851.P11928765948091670665

namespace A060851

/-- `ogf((3+27x)/(1-18x+81x^2))` -/
def P11928765948091670665.Spec : Prop :=
  ∀ n, P11928765948091670665.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P13873616358178783921

`(2*(n+1)-1)*3^(2*(n+1)-1)`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060851

/-- `(2*(n+1)-1)*3^(2*(n+1)-1)` -/
def P13873616358178783921.Spec : Prop :=
  ∀ n, P13873616358178783921.a n = (A060851 (n + 1) : ℚ)

end A060851

/-! ## A060851.P13775120069726352589

`filter[n*3^n, gcd(4, #)]`
-/

namespace A060851.P13775120069726352589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * 3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Nat.gcd 4 (f1 j) = 1) n)

end

end A060851.P13775120069726352589

namespace A060851

/-- `filter[n*3^n, gcd(4, #)]` -/
def P13775120069726352589.Spec : Prop :=
  ∀ n, (P13775120069726352589.a n : ℤ) = A060851 (n + 1)

end A060851

/-! ## A060851.P5652765265311289970

`record[(n+1)*3^xor(1, n)]`
-/

namespace A060851.P5652765265311289970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * 3 ^ Nat.xor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060851.P5652765265311289970

namespace A060851

/-- `record[(n+1)*3^xor(1, n)]` -/
def P5652765265311289970.Spec : Prop :=
  ∀ n, (P5652765265311289970.a n : ℤ) = A060851 (n + 1)

end A060851

/-! ## A060851.P5434324486035719000

`record[3^xor(1, n)*or(1, n)]`
-/

namespace A060851.P5434324486035719000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ Nat.xor 1 n * Nat.lor 1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060851.P5434324486035719000

namespace A060851

/-- `record[3^xor(1, n)*or(1, n)]` -/
def P5434324486035719000.Spec : Prop :=
  ∀ n, (P5434324486035719000.a n : ℤ) = A060851 (n + 1)

end A060851

/-! ## A060851.P9383400987407276275

`3*9^n*xor(1, 2*n)`
-/

namespace A060851.P9383400987407276275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * 9 ^ n * Nat.xor 1 (2 * n)

end

end A060851.P9383400987407276275

namespace A060851

/-- `3*9^n*xor(1, 2*n)` -/
def P9383400987407276275.Spec : Prop :=
  ∀ n, (P9383400987407276275.a n : ℤ) = A060851 (n + 1)

end A060851

/-! ## A060851.P2354973316969016884

`record[3*(n+1)*(-3)^n]`
-/

namespace A060851.P2354973316969016884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (n + 1) : ℤ) * (-3) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060851.P2354973316969016884

namespace A060851

/-- `record[3*(n+1)*(-3)^n]` -/
def P2354973316969016884.Spec : Prop :=
  ∀ n, P2354973316969016884.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P14982643470380551087

`lcm(3, (2*n+1)*3^(2*n+1))`
-/

namespace A060851.P14982643470380551087
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 ((2 * n + 1) * 3 ^ (2 * n + 1))

end

end A060851.P14982643470380551087

namespace A060851

/-- `lcm(3, (2*n+1)*3^(2*n+1))` -/
def P14982643470380551087.Spec : Prop :=
  ∀ n, (P14982643470380551087.a n : ℤ) = A060851 (n + 1)

end A060851

/-! ## A060851.P18443341152199282689

`or(1, (2*n+1)*3^(2*n+1))`
-/

namespace A060851.P18443341152199282689
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 ((2 * n + 1) * 3 ^ (2 * n + 1))

end

end A060851.P18443341152199282689

namespace A060851

/-- `or(1, (2*n+1)*3^(2*n+1))` -/
def P18443341152199282689.Spec : Prop :=
  ∀ n, (P18443341152199282689.a n : ℤ) = A060851 (n + 1)

end A060851

/-! ## A060851.P17052812941356541293

`(2*n+1)*record[-(3*a(n-1))]` with `a(0)=3`
-/

namespace A060851.P17052812941356541293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f1 =>
  -(3 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060851.P17052812941356541293

namespace A060851

/-- `(2*n+1)*record[-(3*a(n-1))]` -/
def P17052812941356541293.Spec : Prop :=
  ∀ n, P17052812941356541293.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P9907879243927609795

`3^(2*n+1)/cot(atan(2*n+1))`
-/

namespace A060851.P9907879243927609795
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (3 ^ (2 * n + 1) : ℝ) / Real.cot (Real.arctan (2 * n + 1 : ℝ))

end

end A060851.P9907879243927609795

namespace A060851

/-- `3^(2*n+1)/cot(atan(2*n+1))` -/
def P9907879243927609795.Spec : Prop :=
  ∀ n, P9907879243927609795.a n = (A060851 (n + 1) : ℝ)

end A060851

/-! ## A060851.P2815673410252454624

`A036290(Δ[n²])`
-/

namespace A060851.P2815673410252454624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036290 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A060851.P2815673410252454624

namespace A060851

/-- `A036290(Δ[n²])` -/
def P2815673410252454624.Spec : Prop :=
  ∀ n, P2815673410252454624.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P13173464645604584454

`abs(A157327(Δ[n²]))`
-/

namespace A060851.P13173464645604584454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A157327 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A060851.P13173464645604584454

namespace A060851

/-- `abs(A157327(Δ[n²]))` -/
def P13173464645604584454.Spec : Prop :=
  ∀ n, P13173464645604584454.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P12769011444162377634

`A060352(Δ[n²])+1`
-/

namespace A060851.P12769011444162377634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060352 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A060851.P12769011444162377634

namespace A060851

/-- `A060352(Δ[n²])+1` -/
def P12769011444162377634.Spec : Prop :=
  ∀ n, P12769011444162377634.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P12833869176397346260

`A050914(Δ[n²])-1`
-/

namespace A060851.P12833869176397346260
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050914 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 1

end

end A060851.P12833869176397346260

namespace A060851

/-- `A050914(Δ[n²])-1` -/
def P12833869176397346260.Spec : Prop :=
  ∀ n, P12833869176397346260.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P4936894287297252929

`A236967(2*n+1)/4`
-/

namespace A060851.P4936894287297252929
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236967 (2 * n + 1) : ℚ) / 4

end

end A060851.P4936894287297252929

namespace A060851

/-- `A236967(2*n+1)/4` -/
def P4936894287297252929.Spec : Prop :=
  ∀ n, P4936894287297252929.a n = (A060851 (n + 1) : ℚ)

end A060851

/-! ## A060851.P9850939818196882585

`3*A269270(n+1)/4`
-/

namespace A060851.P9850939818196882585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A269270 (n + 1) : ℚ) / 4

end

end A060851.P9850939818196882585

namespace A060851

/-- `3*A269270(n+1)/4` -/
def P9850939818196882585.Spec : Prop :=
  ∀ n, P9850939818196882585.a n = (A060851 (n + 1) : ℚ)

end A060851

/-! ## A060851.P5206398068945477614

`A394342(2*n+1)+2*n`
-/

namespace A060851.P5206398068945477614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394342 (2 * n + 1) + (2 * n : ℤ)

end

end A060851.P5206398068945477614

namespace A060851

/-- `A394342(2*n+1)+2*n` -/
def P5206398068945477614.Spec : Prop :=
  ∀ n, P5206398068945477614.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P11436884790470172431

`A230540(n+1)-A102518(n+1)`
-/

namespace A060851.P11436884790470172431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230540 (n + 1) - A102518 (n + 1)

end

end A060851.P11436884790470172431

namespace A060851

/-- `A230540(n+1)-A102518(n+1)` -/
def P11436884790470172431.Spec : Prop :=
  ∀ n, P11436884790470172431.a n = A060851 (n + 1)

end A060851

/-! ## A060851.P17055360802815362640

`A230540(n+1)-A000244(2*n+1)`
-/

namespace A060851.P17055360802815362640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230540 (n + 1) - A000244 (2 * n + 1)

end

end A060851.P17055360802815362640

namespace A060851

/-- `A230540(n+1)-A000244(2*n+1)` -/
def P17055360802815362640.Spec : Prop :=
  ∀ n, P17055360802815362640.a n = A060851 (n + 1)

end A060851

/-!
# A060852: Sum of number of pips on dice in shape of Platonic solids.

The programs for A060852, there is no canonical definition to state claims against.
-/

/-! ## A060852.P4607241371441635654

`C(or(1, 2^n)+4, 2)`
-/

namespace A060852.P4607241371441635654
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.lor 1 (2 ^ n) + 4) 2

end

end A060852.P4607241371441635654

/-!
# A060854: Array T(m,n) read by antidiagonals: T(m,n) (m >= 1, n >= 1) = number of ways to arrange the numbers 1,2,...,m*n in an m X n matrix so that each row and each column is increasing.

The programs for A060854, the canonical program `A060854.P4186796300289775074` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060854 has offset 1).

The definition of A060854 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 143 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060854.P4186796300289775074

`A177939(n+1)/A009963(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060854

/-- `A177939(n+1)/A009963(n)` -/
def P4186796300289775074.Spec : Prop :=
  ∀ n, P4186796300289775074.a n = (A060854 (n + 1) : ℚ)

end A060854

/-! ## A060854.P1021788763838746943

`A046792(n+1)/A156584(n)`
-/

namespace A060854.P1021788763838746943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046792 (n + 1) : ℚ) / (A156584 n : ℚ)

end

end A060854.P1021788763838746943

namespace A060854

/-- `A046792(n+1)/A156584(n)` -/
def P1021788763838746943.Spec : Prop :=
  ∀ n, P1021788763838746943.a n = (A060854 (n + 1) : ℚ)

end A060854

/-! ## A060854.P4832082528652199059

`A290252(A089633(n)+1)`
-/

namespace A060854.P4832082528652199059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290252 (A089633 n + 1).toNat

end

end A060854.P4832082528652199059

namespace A060854

/-- `A290252(A089633(n)+1)` -/
def P4832082528652199059.Spec : Prop :=
  ∀ n, P4832082528652199059.a n = A060854 (n + 1)

end A060854

/-! ## A060854.P14400393351973022410

`A290252(A130328(n))`
-/

namespace A060854.P14400393351973022410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290252 (A130328 n).toNat

end

end A060854.P14400393351973022410

namespace A060854

/-- `A290252(A130328(n))` -/
def P14400393351973022410.Spec : Prop :=
  ∀ n, P14400393351973022410.a n = A060854 (n + 1)

end A060854

/-! ## A060854.P17323459486651702339

`A004065(A115216(n))`
-/

namespace A060854.P17323459486651702339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004065 (A115216 n).toNat

end

end A060854.P17323459486651702339

namespace A060854

/-- `A004065(A115216(n))` -/
def P17323459486651702339.Spec : Prop :=
  ∀ n, P17323459486651702339.a n = A060854 (n + 1)

end A060854

/-! ## A060854.P8089462234666545830

`A321716(C(max(col(n)+1, row(n)-col(n)+1)+1, 2)+min(col(n)+1, row(n)-col(n)+1))`
-/

namespace A060854.P8089462234666545830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321716 ((Nat.choose (max (SequenceMachineLib.triCol n + 1 : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) + 1).toNat 2 : ℤ) + min (SequenceMachineLib.triCol n + 1 : ℤ) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)).toNat

end

end A060854.P8089462234666545830

namespace A060854

/-- `A321716(C(max(col(n)+1, row(n)-col(n)+1)+1, 2)+min(col(n)+1, row(n)-col(n)+1))` -/
def P8089462234666545830.Spec : Prop :=
  ∀ n, P8089462234666545830.a n = A060854 (n + 1)

end A060854

/-! ## A060854.P6626720624789081887

`A114717(A036561(n))`
-/

namespace A060854.P6626720624789081887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114717 (A036561 n).toNat

end

end A060854.P6626720624789081887

namespace A060854

/-- `A114717(A036561(n))` -/
def P6626720624789081887.Spec : Prop :=
  ∀ n, P6626720624789081887.a n = A060854 (n + 1)

end A060854

/-!
# A060855: Multi-dimensional Catalan numbers: diagonal T(n,n+1) of A060854.

The programs for A060855, there is no canonical definition to state claims against.
-/

/-! ## A060855.P630432569843686616

`A060854(2*(n+1)²)`
-/

namespace A060855.P630432569843686616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060854 (2 * (n + 1) ^ 2)

end

end A060855.P630432569843686616

/-! ## A060855.P16318808044695309987

`A321716(∑[n+3]+1)`
-/

namespace A060855.P16318808044695309987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321716 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A060855.P16318808044695309987

/-! ## A060855.P1891035413381957425

`A290252(A171499(n))`
-/

namespace A060855.P1891035413381957425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290252 (A171499 n).toNat

end

end A060855.P1891035413381957425

/-!
# A060856: Multi-dimensional Catalan numbers: diagonal T(n,n+2) of A060854.

The programs for A060856, the canonical program `A060856.P9769881644998200801` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060856 has offset 1).

The definition of A060856 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060856.P9769881644998200801

`A039622(n+2)/(n+2)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A060856

/-- `A039622(n+2)/(n+2)` -/
def P9769881644998200801.Spec : Prop :=
  ∀ n, P9769881644998200801.a n = (A060856 (n + 1) : ℚ)

end A060856

/-! ## A060856.P950479927721680096

`A060854(∑[4*(n+1)])`
-/

namespace A060856.P950479927721680096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060854 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060856.P950479927721680096

namespace A060856

/-- `A060854(∑[4*(n+1)])` -/
def P950479927721680096.Spec : Prop :=
  ∀ n, P950479927721680096.a n = A060856 (n + 1)

end A060856

/-! ## A060856.P17655945463983908042

`A321716(A141214(n+1))`
-/

namespace A060856.P17655945463983908042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321716 (A141214 (n + 1)).toNat

end

end A060856.P17655945463983908042

namespace A060856

/-- `A321716(A141214(n+1))` -/
def P17655945463983908042.Spec : Prop :=
  ∀ n, P17655945463983908042.a n = A060856 (n + 1)

end A060856

/-!
# A060857: Describe all the numbers already used (sorted into increasing order - not splitting numbers up into their digits).

The programs for A060857, there is no canonical definition to state claims against.
-/

/-! ## A060857.P12062604902708096871

`A177360(A038548(4^n))`
-/

namespace A060857.P12062604902708096871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177360 (A038548 (4 ^ n)).toNat

end

end A060857.P12062604902708096871

/-!
# A060859: Powerful numbers of the form k^2 - 1.

The programs for A060859, there is no canonical definition to state claims against.
-/

/-! ## A060859.P272007387847597746

`A060860(n+1)²-1`
-/

namespace A060859.P272007387847597746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060860 (n + 1) ^ 2 - 1

end

end A060859.P272007387847597746

/-! ## A060859.P13147502600911946798

`A082562(A060860(n+1))`
-/

namespace A060859.P13147502600911946798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082562 (A060860 (n + 1)).toNat

end

end A060859.P13147502600911946798

/-!
# A060860: Numbers k such that k^2-1 and k^2 are consecutive powerful numbers.

The programs for A060860, there is no canonical definition to state claims against.
-/

/-! ## A060860.P15839885528601936092

`sqrt(A060859(n+1)+1)`
-/

namespace A060860.P15839885528601936092
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A060859 (n + 1) + 1 : ℝ)

end

end A060860.P15839885528601936092

/-! ## A060860.P1694812236472600206

`ceil(sqrt(A060859(n+1)))`
-/

namespace A060860.P1694812236472600206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A060859 (n + 1) : ℝ)⌉

end

end A060860.P1694812236472600206

/-!
# A060861: Least number of the form x^2 + y^3 (x, y nonnegative) in exactly n ways.

The programs for A060861, there is no canonical definition to state claims against.
-/

/-! ## A060861.P11551898096998112026

`A189318(n+4)%A096861(∏[n+3]*ratio[n+3])`
-/

namespace A060861.P11551898096998112026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A189318 (n + 4)) (A096861 (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) * ((f2 (n + 1) : ℚ) / (f2 n : ℚ)))).toNat)

end

end A060861.P11551898096998112026

/-!
# A060862: a(n) = 0 if n is deficient, 1 if n is abundant, 2 if n is perfect.

The programs for A060862, the canonical program `A060862.P12546102000371265621` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060862 has offset 1).

The definition of A060862 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060862.P12546102000371265621

`ceil(acot(∑{d}[n+1, #]-2*(n+1)))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060862

/-- `ceil(acot(∑{d}[n+1, #]-2*(n+1)))` -/
def P12546102000371265621.Spec : Prop :=
  ∀ n, P12546102000371265621.a n = A060862 (n + 1)

theorem P12546102000371265621.correct : P12546102000371265621.Spec := by
  intro n
  simp only [A060862, Nat.add_sub_cancel]

end A060862

/-! ## A060862.P9447437308360127983

`ceil(acot(A033880(n+1)))`
-/

namespace A060862.P9447437308360127983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (A033880 (n + 1) : ℝ)⌉

end

end A060862.P9447437308360127983

namespace A060862

/-- `ceil(acot(A033880(n+1)))` -/
def P9447437308360127983.Spec : Prop :=
  ∀ n, P9447437308360127983.a n = A060862 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9447437308360127983.correct : P9447437308360127983.Spec := by
  intro n
  simp only [A060862, Nat.add_sub_cancel, A060862.P9447437308360127983.a, A060862.P12546102000371265621.f1, A060862.P12546102000371265621.a, A033880, A033880.P6005875780263802708.a, A001065, A001065.P4097147489331274860.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060862

/-! ## A060862.P8543149018130872147

`ceil(acot(A082551(n+1)))`
-/

namespace A060862.P8543149018130872147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (A082551 (n + 1) : ℝ)⌉

end

end A060862.P8543149018130872147

namespace A060862

/-- `ceil(acot(A082551(n+1)))` -/
def P8543149018130872147.Spec : Prop :=
  ∀ n, P8543149018130872147.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P4823397784519227712

`ceil(acot(A000203(n+1)-2*(n+1)))`
-/

namespace A060862.P4823397784519227712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈SequenceMachineLib.acot (A000203 (n + 1) - (2 * (n + 1) : ℤ) : ℝ)⌉

end

end A060862.P4823397784519227712

namespace A060862

/-- `ceil(acot(A000203(n+1)-2*(n+1)))` -/
def P4823397784519227712.Spec : Prop :=
  ∀ n, P4823397784519227712.a n = A060862 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4823397784519227712.correct : P4823397784519227712.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060862] [A060862.P4823397784519227712.a, A060862.P12546102000371265621.f1, A060862.P12546102000371265621.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A060862

/-! ## A060862.P14368940811007333170

`(A294935(n+1)+1)*A294936(n+1)`
-/

namespace A060862.P14368940811007333170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A294935 (n + 1) + 1) * A294936 (n + 1)

end

end A060862.P14368940811007333170

namespace A060862

/-- `(A294935(n+1)+1)*A294936(n+1)` -/
def P14368940811007333170.Spec : Prop :=
  ∀ n, P14368940811007333170.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P408106897154626519

`(A341612(n+1)+1)*A294936(n+1)`
-/

namespace A060862.P408106897154626519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A341612 (n + 1) + 1) * A294936 (n + 1)

end

end A060862.P408106897154626519

namespace A060862

/-- `(A341612(n+1)+1)*A294936(n+1)` -/
def P408106897154626519.Spec : Prop :=
  ∀ n, P408106897154626519.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P11438290239237118759

`(2-A082551(n+1))*A294936(n+1)`
-/

namespace A060862.P11438290239237118759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A082551 (n + 1)) * A294936 (n + 1)

end

end A060862.P11438290239237118759

namespace A060862

/-- `(2-A082551(n+1))*A294936(n+1)` -/
def P11438290239237118759.Spec : Prop :=
  ∀ n, P11438290239237118759.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P5820707514570201611

`2*A294936(n+1)-A294937(n+1)`
-/

namespace A060862.P5820707514570201611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A294936 (n + 1) - A294937 (n + 1)

end

end A060862.P5820707514570201611

namespace A060862

/-- `2*A294936(n+1)-A294937(n+1)` -/
def P5820707514570201611.Spec : Prop :=
  ∀ n, P5820707514570201611.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P679723464727068269

`2-(A294934(n+1)+A082551(n+1)²)`
-/

namespace A060862.P679723464727068269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (A294934 (n + 1) + A082551 (n + 1) ^ 2)

end

end A060862.P679723464727068269

namespace A060862

/-- `2-(A294934(n+1)+A082551(n+1)²)` -/
def P679723464727068269.Spec : Prop :=
  ∀ n, P679723464727068269.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P15949203188276431269

`A294935(n+1)+A294936(n+1)-A294934(n+1)`
-/

namespace A060862.P15949203188276431269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294935 (n + 1) + (A294936 (n + 1) - A294934 (n + 1))

end

end A060862.P15949203188276431269

namespace A060862

/-- `A294935(n+1)+A294936(n+1)-A294934(n+1)` -/
def P15949203188276431269.Spec : Prop :=
  ∀ n, P15949203188276431269.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P17672809259578994023

`C(A001221(n+1), C(n+1, A001065(n+1)))`
-/

namespace A060862.P17672809259578994023
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001221 (n + 1)).toNat (Nat.choose (n + 1) (A001065 (n + 1)).toNat)

end

end A060862.P17672809259578994023

namespace A060862

/-- `C(A001221(n+1), C(n+1, A001065(n+1)))` -/
def P17672809259578994023.Spec : Prop :=
  ∀ n, (P17672809259578994023.a n : ℤ) = A060862 (n + 1)

end A060862

/-! ## A060862.P17838644159273826817

`A136441(n)*A294936(n+1)`
-/

namespace A060862.P17838644159273826817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136441 n * A294936 (n + 1)

end

end A060862.P17838644159273826817

namespace A060862

/-- `A136441(n)*A294936(n+1)` -/
def P17838644159273826817.Spec : Prop :=
  ∀ n, P17838644159273826817.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P13329340100221988998

`A136441(n)*A336835(n+1)`
-/

namespace A060862.P13329340100221988998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136441 n * A336835 (n + 1)

end

end A060862.P13329340100221988998

namespace A060862

/-- `A136441(n)*A336835(n+1)` -/
def P13329340100221988998.Spec : Prop :=
  ∀ n, P13329340100221988998.a n = A060862 (n + 1)

end A060862

/-! ## A060862.P13057978870970611456

`A136441(n)*A378539(n+1)`
-/

namespace A060862.P13057978870970611456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136441 n * A378539 (n + 1)

end

end A060862.P13057978870970611456

namespace A060862

/-- `A136441(n)*A378539(n+1)` -/
def P13057978870970611456.Spec : Prop :=
  ∀ n, P13057978870970611456.a n = A060862 (n + 1)

end A060862

/-!
# A060863: Positive numbers n which are the average of a run of consecutive primes.

The programs for A060863, there is no canonical definition to state claims against.
-/

/-! ## A060863.P14193274157607663367

`comp[A060864(1+n)-1]+1`
-/

namespace A060863.P14193274157607663367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060864 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060863.P14193274157607663367

/-! ## A060863.P10970802384949778733

`lt[4, a(A122821(n))²]` with `a(0)=2`
-/

namespace A060863.P10970802384949778733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (A122821 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A060863.P10970802384949778733

/-! ## A060863.P8047739864463670699

`lt[0, A122821(1+n)]+1`
-/

namespace A060863.P8047739864463670699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122821 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A060863.P8047739864463670699

/-! ## A060863.P8229348761271588602

`eq[0, A002262(a(A122821(n)))]` with `a(0)=2`
-/

namespace A060863.P8229348761271588602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A002262 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060863.P8229348761271588602

/-! ## A060863.P15783655902576565176

`lt[2, A000032(a(A122821(n)))]` with `a(0)=0`
-/

namespace A060863.P15783655902576565176
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000032 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060863.P15783655902576565176

/-! ## A060863.P10487028649532258316

`eq[1, A000010(a(A122821(n)))]` with `a(0)=3`
-/

namespace A060863.P10487028649532258316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000010 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060863.P10487028649532258316

/-! ## A060863.P11688727005465519418

`lt[2, A000040(a(A122821(n)))]` with `a(0)=1`
-/

namespace A060863.P11688727005465519418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A000040 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A060863.P11688727005465519418

/-! ## A060863.P12955942876317579191

`eq[1, A000045(a(A122821(n)))]` with `a(0)=3`
-/

namespace A060863.P12955942876317579191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000045 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060863.P12955942876317579191

/-! ## A060863.P5145294027609615241

`eq[2, A000005(a(A122821(n)))]` with `a(0)=4`
-/

namespace A060863.P5145294027609615241
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A000005 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060863.P5145294027609615241

/-! ## A060863.P7514248654463715350

`∪[A115984(n+1), A119615(n)]`
-/

namespace A060863.P7514248654463715350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115984 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119615 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A060863.P7514248654463715350

/-!
# A060864: Positive integers that are not an average of consecutive primes.

The programs for A060864, there is no canonical definition to state claims against.
-/

/-! ## A060864.P17867899984808591704

`comp[A060863(1+n)-1]+1`
-/

namespace A060864.P17867899984808591704
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060863 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A060864.P17867899984808591704

/-! ## A060864.P7261989826080716259

`eq[4, a(A122821(n))²]` with `a(0)=2`
-/

namespace A060864.P7261989826080716259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  f2 (A122821 n).toNat ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A060864.P7261989826080716259

/-! ## A060864.P17090941089974642950

`eq[0, A122821(n+1)]+1`
-/

namespace A060864.P17090941089974642950
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122821 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060864.P17090941089974642950

/-! ## A060864.P4536200632428778800

`lt[A122821(1+n), 1]+1`
-/

namespace A060864.P4536200632428778800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122821 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A060864.P4536200632428778800

/-! ## A060864.P8497744168405231991

`eq[2, A000032(a(A122821(n)))]` with `a(0)=0`
-/

namespace A060864.P8497744168405231991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000032 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060864.P8497744168405231991

/-! ## A060864.P3094835696840607558

`eq[2, A000040(a(A122821(n)))]` with `a(0)=1`
-/

namespace A060864.P3094835696840607558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  A000040 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060864.P3094835696840607558

/-! ## A060864.P6403536634603332328

`eq[2, A000010(a(A122821(n)))]` with `a(0)=3`
-/

namespace A060864.P6403536634603332328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000010 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060864.P6403536634603332328

/-! ## A060864.P2313370451459269253

`eq[2, A000045(a(A122821(n)))]` with `a(0)=3`
-/

namespace A060864.P2313370451459269253
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3] fun n f2 =>
  A000045 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060864.P2313370451459269253

/-! ## A060864.P13208505670037073105

`eq[2, A007318(a(A122821(n)))]` with `a(0)=4`
-/

namespace A060864.P13208505670037073105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A007318 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060864.P13208505670037073105

/-! ## A060864.P5657921600321021835

`eq[5, A000041(a(A122821(n)))]` with `a(0)=4`
-/

namespace A060864.P5657921600321021835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  A000041 (f2 (A122821 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060864.P5657921600321021835

/-!
# A060865: a(n) is the exact power of 2 that divides the n-th Fibonacci number (A000045).

The programs for A060865, the canonical program `A060865.P5933490346264711898` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060865 has offset 1).

The definition of A060865 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060865.P13612894752651293736

`2^val(A000045(n+1), 2)`
-/

namespace A060865.P13612894752651293736
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.valuation (A000045 (n + 1)).toNat 2

end

end A060865.P13612894752651293736

namespace A060865

/-- `2^val(A000045(n+1), 2)` -/
def P13612894752651293736.Spec : Prop :=
  ∀ n, (P13612894752651293736.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P13984487581749619898

`A000045(n+1)/A174883(n+1)`
-/

namespace A060865.P13984487581749619898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 (n + 1) : ℚ) / (A174883 (n + 1) : ℚ)

end

end A060865.P13984487581749619898

namespace A060865

/-- `A000045(n+1)/A174883(n+1)` -/
def P13984487581749619898.Spec : Prop :=
  ∀ n, P13984487581749619898.a n = (A060865 (n + 1) : ℚ)

end A060865

/-! ## A060865.P5933490346264711898

`A006519(A000045(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A060865

/-- `A006519(A000045(n+1))` -/
def P5933490346264711898.Spec : Prop :=
  ∀ n, P5933490346264711898.a n = A060865 (n + 1)

theorem P5933490346264711898.correct : P5933490346264711898.Spec := by
  intro n
  simp only [A060865, Nat.add_sub_cancel]

end A060865

/-! ## A060865.P58992250225901016

`2^(C(n, 2)%3*val(∑[∑[4*n]+2], 2))`
-/

namespace A060865.P58992250225901016
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (Nat.choose n 2 % 3 * SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j) 2)

end

end A060865.P58992250225901016

namespace A060865

/-- `2^(C(n, 2)%3*val(∑[∑[4*n]+2], 2))` -/
def P58992250225901016.Spec : Prop :=
  ∀ n, (P58992250225901016.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P15831977479917932121

`2^Δ[A385608(n)]`
-/

namespace A060865.P15831977479917932121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385608 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (f1 (n + 1) - f1 n : ℤ)

end

end A060865.P15831977479917932121

namespace A060865

/-- `2^Δ[A385608(n)]` -/
def P15831977479917932121.Spec : Prop :=
  ∀ n, P15831977479917932121.a n = (A060865 (n + 1) : ℚ)

end A060865

/-! ## A060865.P292572419270415468

`2^A337923(n+1)`
-/

namespace A060865.P292572419270415468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A337923 (n + 1) : ℤ)

end

end A060865.P292572419270415468

namespace A060865

/-- `2^A337923(n+1)` -/
def P292572419270415468.Spec : Prop :=
  ∀ n, P292572419270415468.a n = (A060865 (n + 1) : ℚ)

end A060865

/-! ## A060865.P10079360829998860462

`A000079(A337923(n+1))`
-/

namespace A060865.P10079360829998860462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (A337923 (n + 1)).toNat

end

end A060865.P10079360829998860462

namespace A060865

/-- `A000079(A337923(n+1))` -/
def P10079360829998860462.Spec : Prop :=
  ∀ n, P10079360829998860462.a n = A060865 (n + 1)

end A060865

/-! ## A060865.P101101054994730838

`A016116(2*A337923(n+1))`
-/

namespace A060865.P101101054994730838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 * A337923 (n + 1)).toNat

end

end A060865.P101101054994730838

namespace A060865

/-- `A016116(2*A337923(n+1))` -/
def P101101054994730838.Spec : Prop :=
  ∀ n, P101101054994730838.a n = A060865 (n + 1)

end A060865

/-! ## A060865.P18002364376065357432

`gcd(A010892(n), A074723(n+1))`
-/

namespace A060865.P18002364376065357432
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010892 n) (A074723 (n + 1))

end

end A060865.P18002364376065357432

namespace A060865

/-- `gcd(A010892(n), A074723(n+1))` -/
def P18002364376065357432.Spec : Prop :=
  ∀ n, (P18002364376065357432.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P18136739461621212598

`gcd(A059152(n), A247193(n+1))`
-/

namespace A060865.P18136739461621212598
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059152 n) (A247193 (n + 1))

end

end A060865.P18136739461621212598

namespace A060865

/-- `gcd(A059152(n), A247193(n+1))` -/
def P18136739461621212598.Spec : Prop :=
  ∀ n, (P18136739461621212598.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P2104731787176391094

`A081320(n+1)/A060901(n+1)`
-/

namespace A060865.P2104731787176391094
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081320 (n + 1) : ℚ) / (A060901 (n + 1) : ℚ)

end

end A060865.P2104731787176391094

namespace A060865

/-- `A081320(n+1)/A060901(n+1)` -/
def P2104731787176391094.Spec : Prop :=
  ∀ n, P2104731787176391094.a n = (A060865 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2104731787176391094.correct : P2104731787176391094.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060865] [A060865.P2104731787176391094.a, A060865.P5933490346264711898.a] [A000045, A000045.P11838749114346432762.a, A006519, A006519.P10435570611646570274.a, A060901, A060901.P2200091392654414110.a, A081320, A081320.P2919973011229880739.a, A038500, A038500.P18314557775098268376.a, A065331, A065331.P8774004989157438008.a, A171977, A171977.P14092944863121073856.a, A038712, A038712.P3404197303190209645.a]

end A060865

/-! ## A060865.P17481661359561459411

`A080940(A310269(n+1))`
-/

namespace A060865.P17481661359561459411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (A310269 (n + 1)).toNat

end

end A060865.P17481661359561459411

namespace A060865

/-- `A080940(A310269(n+1))` -/
def P17481661359561459411.Spec : Prop :=
  ∀ n, P17481661359561459411.a n = A060865 (n + 1)

end A060865

/-! ## A060865.P14575488325471452644

`gcd(A030001(n), A247193(n+1))`
-/

namespace A060865.P14575488325471452644
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A030001 n) (A247193 (n + 1))

end

end A060865.P14575488325471452644

namespace A060865

/-- `gcd(A030001(n), A247193(n+1))` -/
def P14575488325471452644.Spec : Prop :=
  ∀ n, (P14575488325471452644.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P2775148109485197817

`gcd(A029930(n), A078035(n))`
-/

namespace A060865.P2775148109485197817
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A029930 n) (A078035 n)

end

end A060865.P2775148109485197817

namespace A060865

/-- `gcd(A029930(n), A078035(n))` -/
def P2775148109485197817.Spec : Prop :=
  ∀ n, (P2775148109485197817.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P12263669172668425314

`gcd(A059159(n+1), A078024(n))`
-/

namespace A060865.P12263669172668425314
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059159 (n + 1)) (A078024 n)

end

end A060865.P12263669172668425314

namespace A060865

/-- `gcd(A059159(n+1), A078024(n))` -/
def P12263669172668425314.Spec : Prop :=
  ∀ n, (P12263669172668425314.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P17848002069512283025

`gcd(A034583(n), A111572(n))`
-/

namespace A060865.P17848002069512283025
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A034583 n) (A111572 n)

end

end A060865.P17848002069512283025

namespace A060865

/-- `gcd(A034583(n), A111572(n))` -/
def P17848002069512283025.Spec : Prop :=
  ∀ n, (P17848002069512283025.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P3225666633273176996

`gcd(A137399(n), A264800(n+1))`
-/

namespace A060865.P3225666633273176996
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A137399 n) (A264800 (n + 1))

end

end A060865.P3225666633273176996

namespace A060865

/-- `gcd(A137399(n), A264800(n+1))` -/
def P3225666633273176996.Spec : Prop :=
  ∀ n, (P3225666633273176996.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P16933513872181178464

`gcd(A062383(n), A064497(n+1))`
-/

namespace A060865.P16933513872181178464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062383 n) (A064497 (n + 1))

end

end A060865.P16933513872181178464

namespace A060865

/-- `gcd(A062383(n), A064497(n+1))` -/
def P16933513872181178464.Spec : Prop :=
  ∀ n, (P16933513872181178464.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P15922655619889170252

`gcd(A078004(n), A174354(n))`
-/

namespace A060865.P15922655619889170252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A078004 n) (A174354 n)

end

end A060865.P15922655619889170252

namespace A060865

/-- `gcd(A078004(n), A174354(n))` -/
def P15922655619889170252.Spec : Prop :=
  ∀ n, (P15922655619889170252.a n : ℤ) = A060865 (n + 1)

end A060865

/-! ## A060865.P5701208073852602761

`gcd(A000748(n), A059163(n))`
-/

namespace A060865.P5701208073852602761
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000748 n) (A059163 n)

end

end A060865.P5701208073852602761

namespace A060865

/-- `gcd(A000748(n), A059163(n))` -/
def P5701208073852602761.Spec : Prop :=
  ∀ n, (P5701208073852602761.a n : ℤ) = A060865 (n + 1)

end A060865

/-!
# A060866: Sum of (d+d') over all unordered pairs (d,d') with d*d' = n.

The programs for A060866, the canonical program `A060866.P6702575079618569107` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060866 has offset 1).

The definition of A060866 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060866.P659814427736945458

`∑{#}[floor(sqrt(n+1))-1, (n+1+(#+1)²)*(1-ceil((n+1)/(#+1))+floor((n+1)/(#+1)))/(#+1)]`
-/

namespace A060866.P659814427736945458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.sqrt (n + 1) : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n + 1 + (k + 1) ^ 2 : ℤ) * (1 - ⌈(n + 1 : ℚ) / (k + 1 : ℚ)⌉ + ⌊(n + 1 : ℚ) / (k + 1 : ℚ)⌋) : ℚ) / (k + 1 : ℚ)

end

end A060866.P659814427736945458

namespace A060866

/-- `∑{#}[floor(sqrt(n+1))-1, (n+1+(#+1)²)*(1-ceil((n+1)/(#+1))+floor((n+1)/(#+1)))/(#+1)]` -/
def P659814427736945458.Spec : Prop :=
  ∀ n, P659814427736945458.a n = (A060866 (n + 1) : ℚ)

end A060866

/-! ## A060866.P6702575079618569107

`A000203(n+1)+A037213(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060866

/-- `A000203(n+1)+A037213(n+1)` -/
def P6702575079618569107.Spec : Prop :=
  ∀ n, P6702575079618569107.a n = A060866 (n + 1)

theorem P6702575079618569107.correct : P6702575079618569107.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel]

end A060866

/-! ## A060866.P1449673044707838750

`A066839(n+1)+A070038(n+1)`
-/

namespace A060866.P1449673044707838750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066839 (n + 1) + A070038 (n + 1)

end

end A060866.P1449673044707838750

namespace A060866

/-- `A066839(n+1)+A070038(n+1)` -/
def P1449673044707838750.Spec : Prop :=
  ∀ n, P1449673044707838750.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1449673044707838750.correct : P1449673044707838750.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P1449673044707838750.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A066839, A066839.P8681928931411064379.a, A070038, A070038.P10485026428736281518.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A070039, A070039.P4114878800283860445.a, A079667, A079667.P14511190976572101937.a, A038548, A038548.P12593795823109361725.a, A357259, A357259.P10940546597892317752.f1, A357259.P10940546597892317752.a, A000005, A000005.P16091521709108585461.a, A056924, A056924.P8846060015044098494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P3494721292368127584

`A037213(n+1)+∑{d}[n+1, #]`
-/

namespace A060866.P3494721292368127584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) + ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)

end

end A060866.P3494721292368127584

namespace A060866

/-- `A037213(n+1)+∑{d}[n+1, #]` -/
def P3494721292368127584.Spec : Prop :=
  ∀ n, P3494721292368127584.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3494721292368127584.correct : P3494721292368127584.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P3494721292368127584.f1, A060866.P3494721292368127584.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P10340548607827613218

`A037213(n+1)+Δ[A160664(n)]`
-/

namespace A060866.P10340548607827613218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) + (f1 (n + 1) - f1 n)

end

end A060866.P10340548607827613218

namespace A060866

/-- `A037213(n+1)+Δ[A160664(n)]` -/
def P10340548607827613218.Spec : Prop :=
  ∀ n, P10340548607827613218.a n = A060866 (n + 1)

end A060866

/-! ## A060866.P8018724500905965455

`A349005(n+1)-A038548(n+1)`
-/

namespace A060866.P8018724500905965455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349005 (n + 1) - A038548 (n + 1)

end

end A060866.P8018724500905965455

namespace A060866

/-- `A349005(n+1)-A038548(n+1)` -/
def P8018724500905965455.Spec : Prop :=
  ∀ n, P8018724500905965455.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8018724500905965455.correct : P8018724500905965455.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P8018724500905965455.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A038548, A038548.P12593795823109361725.a, A349005, A349005.P15599194683630198262.a, A000005, A000005.P16091521709108585461.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A056924, A056924.P8846060015044098494.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P16676732344968851496

`A074400(n+1)-A337177(n+1)`
-/

namespace A060866.P16676732344968851496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074400 (n + 1) - A337177 (n + 1)

end

end A060866.P16676732344968851496

namespace A060866

/-- `A074400(n+1)-A337177(n+1)` -/
def P16676732344968851496.Spec : Prop :=
  ∀ n, P16676732344968851496.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16676732344968851496.correct : P16676732344968851496.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P16676732344968851496.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A074400, A074400.P16312391460013478761.a, A337177, A337177.P8469730324832837897.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P8497980507577475128

`A079667(n+1)+2*A066839(n+1)`
-/

namespace A060866.P8497980507577475128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079667 (n + 1) + 2 * A066839 (n + 1)

end

end A060866.P8497980507577475128

namespace A060866

/-- `A079667(n+1)+2*A066839(n+1)` -/
def P8497980507577475128.Spec : Prop :=
  ∀ n, P8497980507577475128.a n = A060866 (n + 1)

end A060866

/-! ## A060866.P5716268943538062074

`2*A070038(n+1)-A079667(n+1)`
-/

namespace A060866.P5716268943538062074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A070038 (n + 1) - A079667 (n + 1)

end

end A060866.P5716268943538062074

namespace A060866

/-- `2*A070038(n+1)-A079667(n+1)` -/
def P5716268943538062074.Spec : Prop :=
  ∀ n, P5716268943538062074.a n = A060866 (n + 1)

end A060866

/-! ## A060866.P9667756286911027450

`2*A000203(n+1)-A337177(n+1)`
-/

namespace A060866.P9667756286911027450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000203 (n + 1) - A337177 (n + 1)

end

end A060866.P9667756286911027450

namespace A060866

/-- `2*A000203(n+1)-A337177(n+1)` -/
def P9667756286911027450.Spec : Prop :=
  ∀ n, P9667756286911027450.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9667756286911027450.correct : P9667756286911027450.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P9667756286911027450.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A337177, A337177.P8469730324832837897.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P14168674973347098524

`2*A318461(n+1)-A318460(n+1)`
-/

namespace A060866.P14168674973347098524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A318461 (n + 1) - A318460 (n + 1)

end

end A060866.P14168674973347098524

namespace A060866

/-- `2*A318461(n+1)-A318460(n+1)` -/
def P14168674973347098524.Spec : Prop :=
  ∀ n, P14168674973347098524.a n = A060866 (n + 1)

end A060866

/-! ## A060866.P13593820173042858439

`∑{d}[n+1, A178450(#)*A337360((n+1)/#)]`
-/

namespace A060866.P13593820173042858439
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A178450 d * A337360 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060866.P13593820173042858439

namespace A060866

/-- `∑{d}[n+1, A178450(#)*A337360((n+1)/#)]` -/
def P13593820173042858439.Spec : Prop :=
  ∀ n, P13593820173042858439.a n = A060866 (n + 1)

end A060866

/-! ## A060866.P14399891653353037778

`A000203(n+1)+Δ[A000217(A000196(n))]`
-/

namespace A060866.P14399891653353037778
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A000196 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (f1 (n + 1) - f1 n)

end

end A060866.P14399891653353037778

namespace A060866

/-- `A000203(n+1)+Δ[A000217(A000196(n))]` -/
def P14399891653353037778.Spec : Prop :=
  ∀ n, P14399891653353037778.a n = A060866 (n + 1)

end A060866

/-! ## A060866.P6852718306895740874

`A037213(n+1)+A117004(n+1)+A079667(n+1)`
-/

namespace A060866.P6852718306895740874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) + (A117004 (n + 1) + A079667 (n + 1))

end

end A060866.P6852718306895740874

namespace A060866

/-- `A037213(n+1)+A117004(n+1)+A079667(n+1)` -/
def P6852718306895740874.Spec : Prop :=
  ∀ n, P6852718306895740874.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6852718306895740874.correct : P6852718306895740874.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P6852718306895740874.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A079667, A079667.P14511190976572101937.a, A117004, A117004.P4665019715661931704.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A038548, A038548.P12593795823109361725.a, A357259, A357259.P10940546597892317752.f1, A357259.P10940546597892317752.a, A000005, A000005.P16091521709108585461.a, A056924, A056924.P8846060015044098494.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P9027306574520523959

`A037213(n+1)+A337177(n+1)+A037213(n+1)`
-/

namespace A060866.P9027306574520523959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) + (A337177 (n + 1) + A037213 (n + 1))

end

end A060866.P9027306574520523959

namespace A060866

/-- `A037213(n+1)+A337177(n+1)+A037213(n+1)` -/
def P9027306574520523959.Spec : Prop :=
  ∀ n, P9027306574520523959.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9027306574520523959.correct : P9027306574520523959.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P9027306574520523959.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A337177, A337177.P8469730324832837897.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P12754012169099624953

`A037213(n+1)+A345320(n+1)+A069290(n+1)`
-/

namespace A060866.P12754012169099624953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) + (A345320 (n + 1) + A069290 (n + 1))

end

end A060866.P12754012169099624953

namespace A060866

/-- `A037213(n+1)+A345320(n+1)+A069290(n+1)` -/
def P12754012169099624953.Spec : Prop :=
  ∀ n, P12754012169099624953.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12754012169099624953.correct : P12754012169099624953.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P12754012169099624953.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A069290, A069290.P6266587800206818294.a, A345320, A345320.P2768063189840868714.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P15805529121296778156

`A037213(n+1)+A318463(n+1)+A318461(n+1)`
-/

namespace A060866.P15805529121296778156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) + (A318463 (n + 1) + A318461 (n + 1))

end

end A060866.P15805529121296778156

namespace A060866

/-- `A037213(n+1)+A318463(n+1)+A318461(n+1)` -/
def P15805529121296778156.Spec : Prop :=
  ∀ n, P15805529121296778156.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15805529121296778156.correct : P15805529121296778156.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P15805529121296778156.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A318461, A318461.P3813051560236741660.a, A318463, A318463.P15419518407747005956.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A318462, A318462.P2728153486648592589.a, A318460, A318460.P6789895126681198325.f1, A318460.P6789895126681198325.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P16355907964263492084

`A007503(n+1)+A037213(n+1)-A000005(n+1)`
-/

namespace A060866.P16355907964263492084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (n + 1) + (A037213 (n + 1) - A000005 (n + 1))

end

end A060866.P16355907964263492084

namespace A060866

/-- `A007503(n+1)+A037213(n+1)-A000005(n+1)` -/
def P16355907964263492084.Spec : Prop :=
  ∀ n, P16355907964263492084.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16355907964263492084.correct : P16355907964263492084.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P16355907964263492084.a, A060866.P6702575079618569107.a, A000005, A000005.P16091521709108585461.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A007503, A007503.P13484425310514315912.a, A037213, A037213.P7544062464691828526.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, A000007, A000007.P6599383543502402472.a, A048158, A048158.P1757030368331788429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P15924060843932367000

`A000203(n+1)+A066839(n+1)-A070039(n+1)`
-/

namespace A060866.P15924060843932367000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1) + (A066839 (n + 1) - A070039 (n + 1))

end

end A060866.P15924060843932367000

namespace A060866

/-- `A000203(n+1)+A066839(n+1)-A070039(n+1)` -/
def P15924060843932367000.Spec : Prop :=
  ∀ n, P15924060843932367000.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15924060843932367000.correct : P15924060843932367000.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P15924060843932367000.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A066839, A066839.P8681928931411064379.a, A070039, A070039.P4114878800283860445.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, A070038, A070038.P10485026428736281518.a, A079667, A079667.P14511190976572101937.a, A038548, A038548.P12593795823109361725.a, A357259, A357259.P10940546597892317752.f1, A357259.P10940546597892317752.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-! ## A060866.P9727603502328346619

`A318462(n+1)+A000203(n+1)-A318460(n+1)`
-/

namespace A060866.P9727603502328346619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318462 (n + 1) + A000203 (n + 1) - A318460 (n + 1)

end

end A060866.P9727603502328346619

namespace A060866

/-- `A318462(n+1)+A000203(n+1)-A318460(n+1)` -/
def P9727603502328346619.Spec : Prop :=
  ∀ n, P9727603502328346619.a n = A060866 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9727603502328346619.correct : P9727603502328346619.Spec := by
  intro n
  simp only [A060866, Nat.add_sub_cancel, A060866.P9727603502328346619.a, A060866.P6702575079618569107.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A037213, A037213.P7544062464691828526.a, A318460, A318460.P6789895126681198325.f1, A318460.P6789895126681198325.a, A318462, A318462.P2728153486648592589.a, A000196, A000196.P15434771586934192083.a, A010052, A010052.P917763524850441347.f1, A010052.P917763524850441347.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060866

/-!
# A060867: a(n) = (2^n - 1)^2.

The programs for A060867, the canonical program `A060867.P13595053921376631971` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060867 has offset 1).

The definition of A060867 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^(n+1)-1)²` (program `A060867.P13595053921376631971`, by `A060867.P13595053921376631971.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060867.P13595053921376631971

`(2^(n+1)-1)²`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060867

/-- `(2^(n+1)-1)²` -/
def P13595053921376631971.Spec : Prop :=
  ∀ n, P13595053921376631971.a n = A060867 (n + 1)

theorem P13595053921376631971.correct : P13595053921376631971.Spec := by
  intro n
  simp only [A060867, Nat.add_sub_cancel]

end A060867

/-! ## A060867.P2366636149111503139

`ogf((1+2x)/(1-7x+14x^2-8x^3))`
-/

namespace A060867.P2366636149111503139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -7, 14, -8] n

end

end A060867.P2366636149111503139

namespace A060867

/-- `ogf((1+2x)/(1-7x+14x^2-8x^3))` -/
def P2366636149111503139.Spec : Prop :=
  ∀ n, P2366636149111503139.a n = A060867 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2366636149111503139.correct : P2366636149111503139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060867, Nat.add_sub_cancel, A060867.P2366636149111503139.a, A060867.P13595053921376631971.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A060867

/-! ## A060867.P498166481111640339

`7*a(n-1)-14*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=9, a(2)=49`
-/

namespace A060867.P498166481111640339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9, 49] fun n a =>
  7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)

end

end A060867.P498166481111640339

namespace A060867

/-- `7*a(n-1)-14*a(n-2)+8*a(n-3)` -/
def P498166481111640339.Spec : Prop :=
  ∀ n, P498166481111640339.a n = A060867 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P498166481111640339.correct : P498166481111640339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A060867, Nat.add_sub_cancel, A060867.P498166481111640339.a, A060867.P13595053921376631971.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A060867, Nat.add_sub_cancel, A060867.P498166481111640339.a, A060867.P13595053921376631971.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060867

/-! ## A060867.P17976138744310159629

`or(1, ∑[2^n]²)`
-/

namespace A060867.P17976138744310159629
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2)

end

end A060867.P17976138744310159629

namespace A060867

/-- `or(1, ∑[2^n]²)` -/
def P17976138744310159629.Spec : Prop :=
  ∀ n, (P17976138744310159629.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P1616844101421754462

`∑[2^gcd(n, n)]²`
-/

namespace A060867.P1616844101421754462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ Nat.gcd n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060867.P1616844101421754462

namespace A060867

/-- `∑[2^gcd(n, n)]²` -/
def P1616844101421754462.Spec : Prop :=
  ∀ n, (P1616844101421754462.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P15266692816364711162

`∑[2^and(n, n)]²`
-/

namespace A060867.P15266692816364711162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ Nat.land n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060867.P15266692816364711162

namespace A060867

/-- `∑[2^and(n, n)]²` -/
def P15266692816364711162.Spec : Prop :=
  ∀ n, (P15266692816364711162.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P8862838619921910825

`row(2*4^n)²`
-/

namespace A060867.P8862838619921910825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (2 * 4 ^ n) ^ 2

end

end A060867.P8862838619921910825

namespace A060867

/-- `row(2*4^n)²` -/
def P8862838619921910825.Spec : Prop :=
  ∀ n, (P8862838619921910825.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P10527255203742893752

`∑[record[2^col(n)]]²`
-/

namespace A060867.P10527255203742893752
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triCol n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060867.P10527255203742893752

namespace A060867

/-- `∑[record[2^col(n)]]²` -/
def P10527255203742893752.Spec : Prop :=
  ∀ n, (P10527255203742893752.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P12752194280202883038

`or(1, ∑[2^n])^2`
-/

namespace A060867.P12752194280202883038
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060867.P12752194280202883038

namespace A060867

/-- `or(1, ∑[2^n])^2` -/
def P12752194280202883038.Spec : Prop :=
  ∀ n, (P12752194280202883038.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P13809818330884325488

`∑[2^n]^acos(cos(2))`
-/

namespace A060867.P13809818330884325488
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ (Real.arccos (Real.cos (2 : ℝ)))

end

end A060867.P13809818330884325488

namespace A060867

/-- `∑[2^n]^acos(cos(2))` -/
def P13809818330884325488.Spec : Prop :=
  ∀ n, P13809818330884325488.a n = (A060867 (n + 1) : ℝ)

end A060867

/-! ## A060867.P2843082175384494426

`∑[ogf((1+2x)/(1-6x+8x^2))]`
-/

namespace A060867.P2843082175384494426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060867.P2843082175384494426

namespace A060867

/-- `∑[ogf((1+2x)/(1-6x+8x^2))]` -/
def P2843082175384494426.Spec : Prop :=
  ∀ n, P2843082175384494426.a n = A060867 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P2843082175384494426.correct : P2843082175384494426.Spec := by
  sequence_tactic Tactics.keepers_merged [A060867] [A060867.P2843082175384494426.f1, A060867.P2843082175384494426.a, A060867.P13595053921376631971.a] []

end A060867

/-! ## A060867.P9905562619330005428

`8*C(2^n, 2)+1`
-/

namespace A060867.P9905562619330005428
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * Nat.choose (2 ^ n) 2 + 1

end

end A060867.P9905562619330005428

namespace A060867

/-- `8*C(2^n, 2)+1` -/
def P9905562619330005428.Spec : Prop :=
  ∀ n, (P9905562619330005428.a n : ℤ) = A060867 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9905562619330005428.correct : P9905562619330005428.Spec := by
  intro n
  simp only [A060867, Nat.add_sub_cancel, A060867.P9905562619330005428.a, A060867.P13595053921376631971.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060867

/-! ## A060867.P13351494956569391759

`∑[2*a(n-1)]²` with `a(0)=1`
-/

namespace A060867.P13351494956569391759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060867.P13351494956569391759

namespace A060867

/-- `∑[2*a(n-1)]²` -/
def P13351494956569391759.Spec : Prop :=
  ∀ n, (P13351494956569391759.a n : ℤ) = A060867 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13351494956569391759.correct : P13351494956569391759.Spec := by
  sequence_tactic Tactics.keepers_merged [A060867] [A060867.P13351494956569391759.f1, A060867.P13351494956569391759.a, A060867.P13595053921376631971.a] []

end A060867

/-! ## A060867.P10170744748463668446

`∑[2^n]^ceil(cosh(sin(n)))`
-/

namespace A060867.P10170744748463668446
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (⌈Real.cosh (Real.sin (n : ℝ))⌉ : ℤ)

end

end A060867.P10170744748463668446

namespace A060867

/-- `∑[2^n]^ceil(cosh(sin(n)))` -/
def P10170744748463668446.Spec : Prop :=
  ∀ n, P10170744748463668446.a n = (A060867 (n + 1) : ℚ)

end A060867

/-! ## A060867.P11840585932389848187

`∑[2*a(n-1)]^2` with `a(0)=1`
-/

namespace A060867.P11840585932389848187
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060867.P11840585932389848187

namespace A060867

/-- `∑[2*a(n-1)]^2` -/
def P11840585932389848187.Spec : Prop :=
  ∀ n, (P11840585932389848187.a n : ℤ) = A060867 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11840585932389848187.correct : P11840585932389848187.Spec := by
  sequence_tactic Tactics.keepers_merged [A060867] [A060867.P11840585932389848187.f1, A060867.P11840585932389848187.a, A060867.P13595053921376631971.a] []

end A060867

/-! ## A060867.P6549053969675758333

`(a(n-1)-4^n)²` with `a(0)=1`
-/

namespace A060867.P6549053969675758333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) - (4 ^ n : ℤ)) ^ 2

end

end A060867.P6549053969675758333

namespace A060867

/-- `(a(n-1)-4^n)²` -/
def P6549053969675758333.Spec : Prop :=
  ∀ n, P6549053969675758333.a n = A060867 (n + 1)

end A060867

/-! ## A060867.P6984807407767529035

`record[(1-2^abs(1-n))²]`
-/

namespace A060867.P6984807407767529035
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 - (2 : ℚ) ^ (|1 - (n : ℤ)| : ℤ)) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060867.P6984807407767529035

namespace A060867

/-- `record[(1-2^abs(1-n))²]` -/
def P6984807407767529035.Spec : Prop :=
  ∀ n, P6984807407767529035.a n = (A060867 (n + 1) : ℚ)

end A060867

/-! ## A060867.P10890955284382896134

`∑[2^n]^(2%(n+2))`
-/

namespace A060867.P10890955284382896134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ (2 % (n + 2))

end

end A060867.P10890955284382896134

namespace A060867

/-- `∑[2^n]^(2%(n+2))` -/
def P10890955284382896134.Spec : Prop :=
  ∀ n, (P10890955284382896134.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P6778520666564548502

`∑[2^n]^gcd(2, 2*n)`
-/

namespace A060867.P6778520666564548502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ Nat.gcd 2 (2 * n)

end

end A060867.P6778520666564548502

namespace A060867

/-- `∑[2^n]^gcd(2, 2*n)` -/
def P6778520666564548502.Spec : Prop :=
  ∀ n, (P6778520666564548502.a n : ℤ) = A060867 (n + 1)

end A060867

/-! ## A060867.P13343164469843767200

`∑[2^n]^ceil(atan(n+1))`
-/

namespace A060867.P13343164469843767200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (⌈Real.arctan (n + 1 : ℝ)⌉ : ℤ)

end

end A060867.P13343164469843767200

namespace A060867

/-- `∑[2^n]^ceil(atan(n+1))` -/
def P13343164469843767200.Spec : Prop :=
  ∀ n, P13343164469843767200.a n = (A060867 (n + 1) : ℚ)

end A060867

/-!
# A060868: Number of n X n matrices over GF(3) with rank 1.

The programs for A060868, the canonical program `A060868.P17800424504526116892` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060868 has offset 1).

The definition of A060868 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060868.P17800424504526116892

`ogf((2+6x)/(1-13x+39x^2-27x^3))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060868

/-- `ogf((2+6x)/(1-13x+39x^2-27x^3))` -/
def P17800424504526116892.Spec : Prop :=
  ∀ n, P17800424504526116892.a n = A060868 (n + 1)

theorem P17800424504526116892.correct : P17800424504526116892.Spec := by
  intro n
  simp only [A060868, Nat.add_sub_cancel]

end A060868

/-! ## A060868.P14257375473298343653

`(3^(n+1)-1)²/2`
-/

namespace A060868.P14257375473298343653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((3 ^ (n + 1) : ℤ) - 1) ^ 2 : ℚ) / 2

end

end A060868.P14257375473298343653

namespace A060868

/-- `(3^(n+1)-1)²/2` -/
def P14257375473298343653.Spec : Prop :=
  ∀ n, P14257375473298343653.a n = (A060868 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14257375473298343653.correct : P14257375473298343653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060868, Nat.add_sub_cancel, A060868.P14257375473298343653.a, A060868.P17800424504526116892.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060868

/-! ## A060868.P979338387468461763

`2*∑[3*a(n-1)]²` with `a(0)=1`
-/

namespace A060868.P979338387468461763
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060868.P979338387468461763

namespace A060868

/-- `2*∑[3*a(n-1)]²` -/
def P979338387468461763.Spec : Prop :=
  ∀ n, (P979338387468461763.a n : ℤ) = A060868 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P979338387468461763.correct : P979338387468461763.Spec := by
  sequence_tactic Tactics.keepers_merged [A060868] [A060868.P979338387468461763.f1, A060868.P979338387468461763.a, A060868.P17800424504526116892.a] []

end A060868

/-! ## A060868.P16839926581560131428

`2*∑[xor(1, -(3^n+1))]²`
-/

namespace A060868.P16839926581560131428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(3 ^ n + 1 : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060868.P16839926581560131428

namespace A060868

/-- `2*∑[xor(1, -(3^n+1))]²` -/
def P16839926581560131428.Spec : Prop :=
  ∀ n, P16839926581560131428.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P17624671871072646448

`∑[3^n]²*2%(n+2)²`
-/

namespace A060868.P17624671871072646448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 * (2 % (n + 2) ^ 2)

end

end A060868.P17624671871072646448

namespace A060868

/-- `∑[3^n]²*2%(n+2)²` -/
def P17624671871072646448.Spec : Prop :=
  ∀ n, (P17624671871072646448.a n : ℤ) = A060868 (n + 1)

end A060868

/-! ## A060868.P17916453480453206518

`∑[lcm(Δ[3^n]-1, Δ[3^n])]`
-/

namespace A060868.P17916453480453206518
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((f2 (n + 1) : ℤ) - (f2 n : ℤ) - 1) ((f3 (n + 1) : ℤ) - (f3 n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060868.P17916453480453206518

namespace A060868

/-- `∑[lcm(Δ[3^n]-1, Δ[3^n])]` -/
def P17916453480453206518.Spec : Prop :=
  ∀ n, (P17916453480453206518.a n : ℤ) = A060868 (n + 1)

end A060868

/-! ## A060868.P14161098111383597186

`∑[3*a(n-1)]*∑[3^n]` with `a(0)=2`
-/

namespace A060868.P14161098111383597186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  3 * f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A060868.P14161098111383597186

namespace A060868

/-- `∑[3*a(n-1)]*∑[3^n]` -/
def P14161098111383597186.Spec : Prop :=
  ∀ n, (P14161098111383597186.a n : ℤ) = A060868 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P14161098111383597186.correct : P14161098111383597186.Spec := by
  sequence_tactic Tactics.keepers_merged [A060868] [A060868.P14161098111383597186.f1, A060868.P14161098111383597186.f2, A060868.P14161098111383597186.a, A060868.P17800424504526116892.a] []

end A060868

/-! ## A060868.P10535916130982717098

`3*9^n+3*a(n-1)-1` with `a(0)=2`
-/

namespace A060868.P10535916130982717098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  (3 * 9 ^ n : ℤ) + (3 * a (n - 1) - 1)

end

end A060868.P10535916130982717098

namespace A060868

/-- `3*9^n+3*a(n-1)-1` -/
def P10535916130982717098.Spec : Prop :=
  ∀ n, P10535916130982717098.a n = A060868 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P10535916130982717098.correct : P10535916130982717098.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060868, Nat.add_sub_cancel, A060868.P10535916130982717098.a, A060868.P17800424504526116892.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A060868

/-! ## A060868.P11374305331155285395

`∑[2*(xor(1, 2*3^n+1)-1)*3^n]`
-/

namespace A060868.P11374305331155285395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((Nat.xor 1 (2 * 3 ^ n + 1) : ℤ) - 1) * (3 ^ n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060868.P11374305331155285395

namespace A060868

/-- `∑[2*(xor(1, 2*3^n+1)-1)*3^n]` -/
def P11374305331155285395.Spec : Prop :=
  ∀ n, P11374305331155285395.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P7608840061870868336

`∑[2*A010035(n)]`
-/

namespace A060868.P7608840061870868336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A010035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060868.P7608840061870868336

namespace A060868

/-- `∑[2*A010035(n)]` -/
def P7608840061870868336.Spec : Prop :=
  ∀ n, P7608840061870868336.a n = A060868 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P7608840061870868336.correct : P7608840061870868336.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060868, Nat.add_sub_cancel, A060868.P7608840061870868336.f1, A060868.P7608840061870868336.a, A060868.P17800424504526116892.a, A010035, A010035.P14596443823200811789.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, 6] [1, -13, 39, -27] [1] [1, -13, 39, -27] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060868

/-! ## A060868.P11182583004215847232

`2*A238976(n+2)`
-/

namespace A060868.P11182583004215847232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A238976 (n + 2)

end

end A060868.P11182583004215847232

namespace A060868

/-- `2*A238976(n+2)` -/
def P11182583004215847232.Spec : Prop :=
  ∀ n, P11182583004215847232.a n = A060868 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11182583004215847232.correct : P11182583004215847232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060868, Nat.add_sub_cancel, A060868.P11182583004215847232.a, A060868.P17800424504526116892.a, A238976, A238976.P9331913633270408167.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, 6] [1, -13, 39, -27] [1] [1, -13, 39, -27] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060868

/-! ## A060868.P15295254439043785072

`2*∑[A000244(n)]²`
-/

namespace A060868.P15295254439043785072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060868.P15295254439043785072

namespace A060868

/-- `2*∑[A000244(n)]²` -/
def P15295254439043785072.Spec : Prop :=
  ∀ n, P15295254439043785072.a n = A060868 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15295254439043785072.correct : P15295254439043785072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060868] [A060868.P15295254439043785072.f1, A060868.P15295254439043785072.a, A060868.P17800424504526116892.a] [A000244, A000244.P17162167222172810417.a]

end A060868

/-! ## A060868.P9204187064670722805

`2*A116414(∑[n])²`
-/

namespace A060868.P9204187064670722805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A116414 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060868.P9204187064670722805

namespace A060868

/-- `2*A116414(∑[n])²` -/
def P9204187064670722805.Spec : Prop :=
  ∀ n, P9204187064670722805.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P4998806076211696359

`2*A193843(∑[n])²`
-/

namespace A060868.P4998806076211696359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193843 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060868.P4998806076211696359

namespace A060868

/-- `2*A193843(∑[n])²` -/
def P4998806076211696359.Spec : Prop :=
  ∀ n, P4998806076211696359.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P2568860516541942706

`2*A193849(∑[n])²`
-/

namespace A060868.P2568860516541942706
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193849 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060868.P2568860516541942706

namespace A060868

/-- `2*A193849(∑[n])²` -/
def P2568860516541942706.Spec : Prop :=
  ∀ n, P2568860516541942706.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P544734939931642543

`2*A193853(∑[n])²`
-/

namespace A060868.P544734939931642543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A193853 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060868.P544734939931642543

namespace A060868

/-- `2*A193853(∑[n])²` -/
def P544734939931642543.Spec : Prop :=
  ∀ n, P544734939931642543.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P11942942500346165177

`record[2*A140313(n)²]`
-/

namespace A060868.P11942942500346165177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A140313 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A060868.P11942942500346165177

namespace A060868

/-- `record[2*A140313(n)²]` -/
def P11942942500346165177.Spec : Prop :=
  ∀ n, P11942942500346165177.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P18234793428514892776

`2*A003462(n+1)²`
-/

namespace A060868.P18234793428514892776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003462 (n + 1) ^ 2

end

end A060868.P18234793428514892776

namespace A060868

/-- `2*A003462(n+1)²` -/
def P18234793428514892776.Spec : Prop :=
  ∀ n, P18234793428514892776.a n = A060868 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18234793428514892776.correct : P18234793428514892776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060868] [A060868.P18234793428514892776.a, A060868.P17800424504526116892.a] [A003462, A003462.P13985754852886705544.a]

end A060868

/-! ## A060868.P10409211389791644152

`2*A076040(n+1)²`
-/

namespace A060868.P10409211389791644152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A076040 (n + 1) ^ 2

end

end A060868.P10409211389791644152

namespace A060868

/-- `2*A076040(n+1)²` -/
def P10409211389791644152.Spec : Prop :=
  ∀ n, P10409211389791644152.a n = A060868 (n + 1)

end A060868

/-! ## A060868.P5479032678430029703

`2*A261547(n+1)²`
-/

namespace A060868.P5479032678430029703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A261547 (n + 1) ^ 2

end

end A060868.P5479032678430029703

namespace A060868

/-- `2*A261547(n+1)²` -/
def P5479032678430029703.Spec : Prop :=
  ∀ n, P5479032678430029703.a n = A060868 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5479032678430029703.correct : P5479032678430029703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060868] [A060868.P5479032678430029703.a, A060868.P17800424504526116892.a] [A261547, A261547.P10609432847933636692.a]

end A060868

/-!
# A060869: Number of n X n matrices over GF(4) with rank 1.

The programs for A060869, the canonical program `A060869.P9001858246294683952` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060869 has offset 1).

The definition of A060869 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060869.P9001858246294683952

`ogf((3+12x)/(1-21x+84x^2-64x^3))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060869

/-- `ogf((3+12x)/(1-21x+84x^2-64x^3))` -/
def P9001858246294683952.Spec : Prop :=
  ∀ n, P9001858246294683952.a n = A060869 (n + 1)

theorem P9001858246294683952.correct : P9001858246294683952.Spec := by
  intro n
  simp only [A060869, Nat.add_sub_cancel]

end A060869

/-! ## A060869.P15412509340061460252

`(4^(n+1)-1)²/3`
-/

namespace A060869.P15412509340061460252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((4 ^ (n + 1) : ℤ) - 1) ^ 2 : ℚ) / 3

end

end A060869.P15412509340061460252

namespace A060869

/-- `(4^(n+1)-1)²/3` -/
def P15412509340061460252.Spec : Prop :=
  ∀ n, P15412509340061460252.a n = (A060869 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15412509340061460252.correct : P15412509340061460252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060869, Nat.add_sub_cancel, A060869.P15412509340061460252.a, A060869.P9001858246294683952.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060869

/-! ## A060869.P11483208653883126469

`3*∑[4*a(n-1)]²` with `a(0)=1`
-/

namespace A060869.P11483208653883126469
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060869.P11483208653883126469

namespace A060869

/-- `3*∑[4*a(n-1)]²` -/
def P11483208653883126469.Spec : Prop :=
  ∀ n, (P11483208653883126469.a n : ℤ) = A060869 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11483208653883126469.correct : P11483208653883126469.Spec := by
  sequence_tactic Tactics.keepers_merged [A060869] [A060869.P11483208653883126469.f1, A060869.P11483208653883126469.a, A060869.P9001858246294683952.a] []

end A060869

/-! ## A060869.P15538858356866814924

`∑[4*a(n-1)]*∑[4^n]` with `a(0)=3`
-/

namespace A060869.P15538858356866814924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  4 * f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A060869.P15538858356866814924

namespace A060869

/-- `∑[4*a(n-1)]*∑[4^n]` -/
def P15538858356866814924.Spec : Prop :=
  ∀ n, (P15538858356866814924.a n : ℤ) = A060869 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15538858356866814924.correct : P15538858356866814924.Spec := by
  sequence_tactic Tactics.keepers_merged [A060869] [A060869.P15538858356866814924.f1, A060869.P15538858356866814924.f2, A060869.P15538858356866814924.a, A060869.P9001858246294683952.a] []

end A060869

/-! ## A060869.P996415679548860697

`4*A345963(n)-1`
-/

namespace A060869.P996415679548860697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A345963 n - 1

end

end A060869.P996415679548860697

namespace A060869

/-- `4*A345963(n)-1` -/
def P996415679548860697.Spec : Prop :=
  ∀ n, P996415679548860697.a n = A060869 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P996415679548860697.correct : P996415679548860697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060869, Nat.add_sub_cancel, A060869.P996415679548860697.a, A060869.P9001858246294683952.a, A345963, A345963.P4851418404866805004.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [3, 12] [1, -21, 84, -64] [1] [1, -21, 84, -64] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -2, 16] [1, -21, 84, -64] [1] [1, -21, 84, -64] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A060869

/-! ## A060869.P6579006566649867257

`3*∑[A000302(n)]²`
-/

namespace A060869.P6579006566649867257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060869.P6579006566649867257

namespace A060869

/-- `3*∑[A000302(n)]²` -/
def P6579006566649867257.Spec : Prop :=
  ∀ n, P6579006566649867257.a n = A060869 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6579006566649867257.correct : P6579006566649867257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060869] [A060869.P6579006566649867257.f1, A060869.P6579006566649867257.a, A060869.P9001858246294683952.a] [A000302, A000302.P5166485833484575275.a]

end A060869

/-! ## A060869.P15479137841239016525

`3*A099730(∑[n])²`
-/

namespace A060869.P15479137841239016525
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A099730 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060869.P15479137841239016525

namespace A060869

/-- `3*A099730(∑[n])²` -/
def P15479137841239016525.Spec : Prop :=
  ∀ n, P15479137841239016525.a n = A060869 (n + 1)

end A060869

/-! ## A060869.P1665067266834211517

`3*A130329(∑[n])²`
-/

namespace A060869.P1665067266834211517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A130329 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060869.P1665067266834211517

namespace A060869

/-- `3*A130329(∑[n])²` -/
def P1665067266834211517.Spec : Prop :=
  ∀ n, P1665067266834211517.a n = A060869 (n + 1)

end A060869

/-! ## A060869.P14282409498936321808

`3*A002450(n+1)²`
-/

namespace A060869.P14282409498936321808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A002450 (n + 1) ^ 2

end

end A060869.P14282409498936321808

namespace A060869

/-- `3*A002450(n+1)²` -/
def P14282409498936321808.Spec : Prop :=
  ∀ n, P14282409498936321808.a n = A060869 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14282409498936321808.correct : P14282409498936321808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060869] [A060869.P14282409498936321808.a, A060869.P9001858246294683952.a] [A002450, A002450.P11965591501849022414.a]

end A060869

/-! ## A060869.P12545816860306640356

`3*A084241(n+1)²`
-/

namespace A060869.P12545816860306640356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A084241 (n + 1) ^ 2

end

end A060869.P12545816860306640356

namespace A060869

/-- `3*A084241(n+1)²` -/
def P12545816860306640356.Spec : Prop :=
  ∀ n, P12545816860306640356.a n = A060869 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12545816860306640356.correct : P12545816860306640356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060869] [A060869.P12545816860306640356.a, A060869.P9001858246294683952.a] [A084241, A084241.P13245971717086203206.a]

end A060869

/-!
# A060870: Number of n X n matrices over GF(5) with rank 1.

The programs for A060870, the canonical program `A060870.P6730211835616436484` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060870 has offset 1).

The definition of A060870 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060870.P6730211835616436484

`ogf((4+20x)/(1-31x+155x^2-125x^3))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060870

/-- `ogf((4+20x)/(1-31x+155x^2-125x^3))` -/
def P6730211835616436484.Spec : Prop :=
  ∀ n, P6730211835616436484.a n = A060870 (n + 1)

theorem P6730211835616436484.correct : P6730211835616436484.Spec := by
  intro n
  simp only [A060870, Nat.add_sub_cancel]

end A060870

/-! ## A060870.P1862646003810962289

`(5^(n+1)-1)²/4`
-/

namespace A060870.P1862646003810962289
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((5 ^ (n + 1) : ℤ) - 1) ^ 2 : ℚ) / 4

end

end A060870.P1862646003810962289

namespace A060870

/-- `(5^(n+1)-1)²/4` -/
def P1862646003810962289.Spec : Prop :=
  ∀ n, P1862646003810962289.a n = (A060870 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1862646003810962289.correct : P1862646003810962289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060870, Nat.add_sub_cancel, A060870.P1862646003810962289.a, A060870.P6730211835616436484.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060870

/-! ## A060870.P2737929171449186474

`∑[lcm(2, 5^n)]²`
-/

namespace A060870.P2737929171449186474
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (5 ^ n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060870.P2737929171449186474

namespace A060870

/-- `∑[lcm(2, 5^n)]²` -/
def P2737929171449186474.Spec : Prop :=
  ∀ n, (P2737929171449186474.a n : ℤ) = A060870 (n + 1)

end A060870

/-! ## A060870.P18345093416094917619

`∑[record[5*T(n-1,k)]]²` with `a(0)=2`
-/

namespace A060870.P18345093416094917619
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f2 =>
  5 * SequenceMachineLib.triUp f2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060870.P18345093416094917619

namespace A060870

/-- `∑[record[5*T(n-1,k)]]²` -/
def P18345093416094917619.Spec : Prop :=
  ∀ n, (P18345093416094917619.a n : ℤ) = A060870 (n + 1)

end A060870

/-! ## A060870.P17718545893053282685

`∑[5*a(n-1)]²` with `a(0)=2`
-/

namespace A060870.P17718545893053282685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060870.P17718545893053282685

namespace A060870

/-- `∑[5*a(n-1)]²` -/
def P17718545893053282685.Spec : Prop :=
  ∀ n, (P17718545893053282685.a n : ℤ) = A060870 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17718545893053282685.correct : P17718545893053282685.Spec := by
  sequence_tactic Tactics.keepers_merged [A060870] [A060870.P17718545893053282685.f1, A060870.P17718545893053282685.a, A060870.P6730211835616436484.a] []

end A060870

/-! ## A060870.P11002725450772921027

`∑[5*a(n-1)]^2` with `a(0)=2`
-/

namespace A060870.P11002725450772921027
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060870.P11002725450772921027

namespace A060870

/-- `∑[5*a(n-1)]^2` -/
def P11002725450772921027.Spec : Prop :=
  ∀ n, (P11002725450772921027.a n : ℤ) = A060870 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P11002725450772921027.correct : P11002725450772921027.Spec := by
  sequence_tactic Tactics.keepers_merged [A060870] [A060870.P11002725450772921027.f1, A060870.P11002725450772921027.a, A060870.P6730211835616436484.a] []

end A060870

/-! ## A060870.P14437322460372233558

`(2+5*sqrt(a(n-1)))²` with `a(0)=4`
-/

namespace A060870.P14437322460372233558
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [4] fun n a =>
  (2 + 5 * Real.sqrt (a (n - 1))) ^ 2

end

end A060870.P14437322460372233558

namespace A060870

/-- `(2+5*sqrt(a(n-1)))²` -/
def P14437322460372233558.Spec : Prop :=
  ∀ n, P14437322460372233558.a n = (A060870 (n + 1) : ℝ)

end A060870

/-! ## A060870.P6875353137811729445

`∑[-xor(2*5^n, -4)]²`
-/

namespace A060870.P6875353137811729445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (2 * 5 ^ n : ℤ) (-4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060870.P6875353137811729445

namespace A060870

/-- `∑[-xor(2*5^n, -4)]²` -/
def P6875353137811729445.Spec : Prop :=
  ∀ n, P6875353137811729445.a n = A060870 (n + 1)

end A060870

/-! ## A060870.P13357567528344474326

`Δ[5*a(n-1)+2*n]²` with `a(0)=0`
-/

namespace A060870.P13357567528344474326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  5 * f1 (n - 1) + 2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2

end

end A060870.P13357567528344474326

namespace A060870

/-- `Δ[5*a(n-1)+2*n]²` -/
def P13357567528344474326.Spec : Prop :=
  ∀ n, P13357567528344474326.a n = A060870 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13357567528344474326.correct : P13357567528344474326.Spec := by
  sequence_tactic Tactics.keepers_merged [A060870] [A060870.P13357567528344474326.f1, A060870.P13357567528344474326.a, A060870.P6730211835616436484.a] []

end A060870

/-! ## A060870.P950501360238704809

`∑[a(n-1)²/a(n-2)]²` with `a(0)=2, a(1)=10`
-/

namespace A060870.P950501360238704809
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 10] fun n f1 =>
  f1 (n - 1) ^ 2 / f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060870.P950501360238704809

namespace A060870

/-- `∑[a(n-1)²/a(n-2)]²` -/
def P950501360238704809.Spec : Prop :=
  ∀ n, P950501360238704809.a n = (A060870 (n + 1) : ℚ)

end A060870

/-!
# A060871: Number of n X n matrices over GF(7) with rank 1.

The programs for A060871, the canonical program `A060871.P3435619475301818285` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060871 has offset 1).

The definition of A060871 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060871.P3435619475301818285

`ogf((6+42x)/(1-57x+399x^2-343x^3))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060871

/-- `ogf((6+42x)/(1-57x+399x^2-343x^3))` -/
def P3435619475301818285.Spec : Prop :=
  ∀ n, P3435619475301818285.a n = A060871 (n + 1)

theorem P3435619475301818285.correct : P3435619475301818285.Spec := by
  intro n
  simp only [A060871, Nat.add_sub_cancel]

end A060871

/-! ## A060871.P9504740080644067805

`(7^(n+1)-1)²/6`
-/

namespace A060871.P9504740080644067805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((7 ^ (n + 1) : ℤ) - 1) ^ 2 : ℚ) / 6

end

end A060871.P9504740080644067805

namespace A060871

/-- `(7^(n+1)-1)²/6` -/
def P9504740080644067805.Spec : Prop :=
  ∀ n, P9504740080644067805.a n = (A060871 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9504740080644067805.correct : P9504740080644067805.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060871, Nat.add_sub_cancel, A060871.P9504740080644067805.a, A060871.P3435619475301818285.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060871

/-! ## A060871.P899852197021012231

`∑[C(4*7^n, 2)]`
-/

namespace A060871.P899852197021012231
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 * 7 ^ n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060871.P899852197021012231

namespace A060871

/-- `∑[C(4*7^n, 2)]` -/
def P899852197021012231.Spec : Prop :=
  ∀ n, (P899852197021012231.a n : ℤ) = A060871 (n + 1)

end A060871

/-! ## A060871.P16383769981581851625

`6*∑[7*a(n-1)]²` with `a(0)=1`
-/

namespace A060871.P16383769981581851625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  7 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060871.P16383769981581851625

namespace A060871

/-- `6*∑[7*a(n-1)]²` -/
def P16383769981581851625.Spec : Prop :=
  ∀ n, (P16383769981581851625.a n : ℤ) = A060871 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P16383769981581851625.correct : P16383769981581851625.Spec := by
  sequence_tactic Tactics.keepers_merged [A060871] [A060871.P16383769981581851625.f1, A060871.P16383769981581851625.a, A060871.P3435619475301818285.a] []

end A060871

/-! ## A060871.P13425958680207401593

`6*∑[A000420(n)]²`
-/

namespace A060871.P13425958680207401593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A060871.P13425958680207401593

namespace A060871

/-- `6*∑[A000420(n)]²` -/
def P13425958680207401593.Spec : Prop :=
  ∀ n, P13425958680207401593.a n = A060871 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13425958680207401593.correct : P13425958680207401593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060871] [A060871.P13425958680207401593.f1, A060871.P13425958680207401593.a, A060871.P3435619475301818285.a] [A000420, A000420.P3695589171832359676.a]

end A060871

/-! ## A060871.P7634666236029107250

`6*A023000(n+1)²`
-/

namespace A060871.P7634666236029107250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A023000 (n + 1) ^ 2

end

end A060871.P7634666236029107250

namespace A060871

/-- `6*A023000(n+1)²` -/
def P7634666236029107250.Spec : Prop :=
  ∀ n, P7634666236029107250.a n = A060871 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7634666236029107250.correct : P7634666236029107250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060871] [A060871.P7634666236029107250.a, A060871.P3435619475301818285.a] [A023000, A023000.P211291010459174643.a]

end A060871

/-! ## A060871.P3076534723152849402

`6*(1+∑[A024075(n)]+n)²`
-/

namespace A060871.P3076534723152849402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024075 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * (1 + (∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ))) ^ 2

end

end A060871.P3076534723152849402

namespace A060871

/-- `6*(1+∑[A024075(n)]+n)²` -/
def P3076534723152849402.Spec : Prop :=
  ∀ n, P3076534723152849402.a n = A060871 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3076534723152849402.correct : P3076534723152849402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060871] [A060871.P3076534723152849402.f1, A060871.P3076534723152849402.a, A060871.P3435619475301818285.a] [A024075, A024075.P909197775632093808.a]

end A060871

/-! ## A060871.P17504395430507796267

`∑[A109808(n+1)*A198686(n)]`
-/

namespace A060871.P17504395430507796267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109808 (n + 1) * A198686 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060871.P17504395430507796267

namespace A060871

/-- `∑[A109808(n+1)*A198686(n)]` -/
def P17504395430507796267.Spec : Prop :=
  ∀ n, P17504395430507796267.a n = A060871 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17504395430507796267.correct : P17504395430507796267.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060871] [A060871.P17504395430507796267.f1, A060871.P17504395430507796267.a, A060871.P3435619475301818285.a] [A109808, A109808.P10761423487218282710.a, A198686, A198686.P16801955039865335109.a]

end A060871

/-!
# A060872: Sum of d*d' over all unordered pairs (d,d') with d*d' = n.

The programs for A060872, the canonical program `A060872.P4140804828554997717` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060872 has offset 1).

The definition of A060872 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060872.P4140804828554997717

`(n+1)*A038548(n+1)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A060872

/-- `(n+1)*A038548(n+1)` -/
def P4140804828554997717.Spec : Prop :=
  ∀ n, P4140804828554997717.a n = A060872 (n + 1)

theorem P4140804828554997717.correct : P4140804828554997717.Spec := by
  intro n
  simp only [A060872, Nat.add_sub_cancel]

end A060872

/-! ## A060872.P14366566601198515175

`(n+1)*ceil(A000005(n+1)/2)`
-/

namespace A060872.P14366566601198515175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ⌈(A000005 (n + 1) : ℚ) / 2⌉

end

end A060872.P14366566601198515175

namespace A060872

/-- `(n+1)*ceil(A000005(n+1)/2)` -/
def P14366566601198515175.Spec : Prop :=
  ∀ n, P14366566601198515175.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P1243805931339970711

`(1+n)*ceil(∏{e}[n+1, #+1]/2)`
-/

namespace A060872.P1243805931339970711
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * ⌈((∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1) : ℕ) : ℚ) / 2⌉

end

end A060872.P1243805931339970711

namespace A060872

/-- `(1+n)*ceil(∏{e}[n+1, #+1]/2)` -/
def P1243805931339970711.Spec : Prop :=
  ∀ n, P1243805931339970711.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P3643939295104234039

`(n+1)*round(∑{d}[n+1, gcd(n, #)]/2)`
-/

namespace A060872.P3643939295104234039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * SequenceMachineLib.roundAway (((∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d : ℕ) : ℚ) / 2)

end

end A060872.P3643939295104234039

namespace A060872

/-- `(n+1)*round(∑{d}[n+1, gcd(n, #)]/2)` -/
def P3643939295104234039.Spec : Prop :=
  ∀ n, P3643939295104234039.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P4642857443235090370

`(n+1)*ceil((∑{d}[n+1, n²%#]+1)/2)`
-/

namespace A060872.P4642857443235090370
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ⌈((∑ d ∈ Nat.divisors (f1 n), n ^ 2 % d + 1 : ℕ) : ℚ) / 2⌉

end

end A060872.P4642857443235090370

namespace A060872

/-- `(n+1)*ceil((∑{d}[n+1, n²%#]+1)/2)` -/
def P4642857443235090370.Spec : Prop :=
  ∀ n, P4642857443235090370.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P4506907279418841811

`(n+1)*(A072670(n)+1)`
-/

namespace A060872.P4506907279418841811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A072670 n + 1)

end

end A060872.P4506907279418841811

namespace A060872

/-- `(n+1)*(A072670(n)+1)` -/
def P4506907279418841811.Spec : Prop :=
  ∀ n, P4506907279418841811.a n = A060872 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4506907279418841811.correct : P4506907279418841811.Spec := by
  intro n
  simp only [A060872, Nat.add_sub_cancel, A060872.P4506907279418841811.a, A060872.P4140804828554997717.a, A038548, A038548.P12593795823109361725.a, A072670, A072670.P17694124448625562099.a, A000005, A000005.P16091521709108585461.a, A056924, A056924.P8846060015044098494.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060872

/-! ## A060872.P15871526373628945083

`(n+1)*sqrt(A330571(n+1))`
-/

namespace A060872.P15871526373628945083
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) * Real.sqrt (A330571 (n + 1) : ℝ)

end

end A060872.P15871526373628945083

namespace A060872

/-- `(n+1)*sqrt(A330571(n+1))` -/
def P15871526373628945083.Spec : Prop :=
  ∀ n, P15871526373628945083.a n = (A060872 (n + 1) : ℝ)

end A060872

/-! ## A060872.P12938290408686296242

`(n+1)*Δ[A132106(n)/2]`
-/

namespace A060872.P12938290408686296242
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A132106 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * (f1 (n + 1) - f1 n)

end

end A060872.P12938290408686296242

namespace A060872

/-- `(n+1)*Δ[A132106(n)/2]` -/
def P12938290408686296242.Spec : Prop :=
  ∀ n, P12938290408686296242.a n = (A060872 (n + 1) : ℚ)

end A060872

/-! ## A060872.P6673453415758119524

`(n+1)/2*A161841(n+1)`
-/

namespace A060872.P6673453415758119524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A161841 (n + 1) : ℚ)

end

end A060872.P6673453415758119524

namespace A060872

/-- `(n+1)/2*A161841(n+1)` -/
def P6673453415758119524.Spec : Prop :=
  ∀ n, P6673453415758119524.a n = (A060872 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6673453415758119524.correct : P6673453415758119524.Spec := by
  intro n
  simp only [A060872, Nat.add_sub_cancel, A060872.P6673453415758119524.a, A060872.P4140804828554997717.a, A038548, A038548.P12593795823109361725.a, A161841, A161841.P10874343468678800026.a, A000005, A000005.P16091521709108585461.a, A056924, A056924.P8846060015044098494.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a, A051731, A051731.P11318043630102858095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060872

/-! ## A060872.P2806589988154758335

`(n+1)*ceil(Δ[A006218(n)/2])`
-/

namespace A060872.P2806589988154758335
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006218 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ⌈f1 (n + 1) - f1 n⌉

end

end A060872.P2806589988154758335

namespace A060872

/-- `(n+1)*ceil(Δ[A006218(n)/2])` -/
def P2806589988154758335.Spec : Prop :=
  ∀ n, P2806589988154758335.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P14217520428168888274

`(n+1)*A065033(∏{e}[n+1, #+1])`
-/

namespace A060872.P14217520428168888274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A065033 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A060872.P14217520428168888274

namespace A060872

/-- `(n+1)*A065033(∏{e}[n+1, #+1])` -/
def P14217520428168888274.Spec : Prop :=
  ∀ n, P14217520428168888274.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P13111288893181390209

`(n+1)*A008619(A032741(n+1))`
-/

namespace A060872.P13111288893181390209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A008619 (A032741 (n + 1)).toNat

end

end A060872.P13111288893181390209

namespace A060872

/-- `(n+1)*A008619(A032741(n+1))` -/
def P13111288893181390209.Spec : Prop :=
  ∀ n, P13111288893181390209.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P16224782998852333507

`(n+1)*A065033(A000005(n+1))`
-/

namespace A060872.P16224782998852333507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A065033 (A000005 (n + 1)).toNat

end

end A060872.P16224782998852333507

namespace A060872

/-- `(n+1)*A065033(A000005(n+1))` -/
def P16224782998852333507.Spec : Prop :=
  ∀ n, P16224782998852333507.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P14864406380601894325

`(n+1)*A026922(A062011(n+1))`
-/

namespace A060872.P14864406380601894325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A026922 (A062011 (n + 1)).toNat

end

end A060872.P14864406380601894325

namespace A060872

/-- `(n+1)*A026922(A062011(n+1))` -/
def P14864406380601894325.Spec : Prop :=
  ∀ n, P14864406380601894325.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P6038252445965346601

`(n+1)*A034877(A066446(n+1))`
-/

namespace A060872.P6038252445965346601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A034877 (A066446 (n + 1)).toNat

end

end A060872.P6038252445965346601

namespace A060872

/-- `(n+1)*A034877(A066446(n+1))` -/
def P6038252445965346601.Spec : Prop :=
  ∀ n, P6038252445965346601.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P2511388591635184420

`(n+1)*A008621(A114003(n+1))`
-/

namespace A060872.P2511388591635184420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A008621 (A114003 (n + 1)).toNat

end

end A060872.P2511388591635184420

namespace A060872

/-- `(n+1)*A008621(A114003(n+1))` -/
def P2511388591635184420.Spec : Prop :=
  ∀ n, P2511388591635184420.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P18328161085638639803

`(n+1)*A080513(A070824(n+1))`
-/

namespace A060872.P18328161085638639803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A080513 (A070824 (n + 1)).toNat

end

end A060872.P18328161085638639803

namespace A060872

/-- `(n+1)*A080513(A070824(n+1))` -/
def P18328161085638639803.Spec : Prop :=
  ∀ n, P18328161085638639803.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P13023599213129628254

`(n+1)*A004526(A334954(n+1))`
-/

namespace A060872.P13023599213129628254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A004526 (A334954 (n + 1)).toNat

end

end A060872.P13023599213129628254

namespace A060872

/-- `(n+1)*A004526(A334954(n+1))` -/
def P13023599213129628254.Spec : Prop :=
  ∀ n, P13023599213129628254.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P12927760539614281928

`(n+1)*A004526(A000005(n+1)+1)`
-/

namespace A060872.P12927760539614281928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A004526 (A000005 (n + 1) + 1).toNat

end

end A060872.P12927760539614281928

namespace A060872

/-- `(n+1)*A004526(A000005(n+1)+1)` -/
def P12927760539614281928.Spec : Prop :=
  ∀ n, P12927760539614281928.a n = A060872 (n + 1)

end A060872

/-! ## A060872.P5376907890024868802

`∑{d}[n+1, A000010(#)*A318676((n+1)/#)]`
-/

namespace A060872.P5376907890024868802
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A318676 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A060872.P5376907890024868802

namespace A060872

/-- `∑{d}[n+1, A000010(#)*A318676((n+1)/#)]` -/
def P5376907890024868802.Spec : Prop :=
  ∀ n, P5376907890024868802.a n = A060872 (n + 1)

end A060872

/-!
# A060873: Intrinsic 3-palindromes: n is an intrinsic k-palindrome if it is a k-digit palindrome in some base.

The programs for A060873, there is no canonical definition to state claims against.
-/

/-! ## A060873.P15051398395008772037

`lt[A307409(A298422(n+1)), A135549(n)]`
-/

namespace A060873.P15051398395008772037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307409 (A298422 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135549 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A060873.P15051398395008772037

/-!
# A060877: Intrinsic 7-palindromes: n is an intrinsic k-palindrome if it is a k-digit palindrome in some base.

The programs for A060877, there is no canonical definition to state claims against.
-/

/-! ## A060877.P16846774208548425058

`xor(7, eq[8, A175920(n)])`
-/

namespace A060877.P16846774208548425058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175920 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 7 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A060877.P16846774208548425058

/-! ## A060877.P3226093764421522686

`xor(4, eq[20, A175919(n)])`
-/

namespace A060877.P3226093764421522686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175919 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 4 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A060877.P3226093764421522686

/-! ## A060877.P7140362844688557986

`eq[63, A055945(n)]+1`
-/

namespace A060877.P7140362844688557986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  63

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055945 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060877.P7140362844688557986

/-! ## A060877.P2079562501522942681

`eq[or(1, n), A217557(n)]`
-/

namespace A060877.P2079562501522942681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217557 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060877.P2079562501522942681

/-!
# A060878: Intrinsic 8-palindromes: n is an intrinsic k-palindrome if it is a k-digit palindrome in some base.

The programs for A060878, there is no canonical definition to state claims against.
-/

/-! ## A060878.P3352698596784334319

`A260211(n+53)`
-/

namespace A060878.P3352698596784334319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260211 (n + 53)

end

end A060878.P3352698596784334319

/-! ## A060878.P12225841161750891776

`eq[or(1, n), A160638(n)]`
-/

namespace A060878.P12225841161750891776
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160638 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060878.P12225841161750891776

/-! ## A060878.P11954709242907327553

`eq[and(1, n+1), A217557(n)]`
-/

namespace A060878.P11954709242907327553
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217557 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A060878.P11954709242907327553

/-! ## A060878.P10225486840053140583

`eq[76, xor(56, A175920(n))+6]+1`
-/

namespace A060878.P10225486840053140583
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  76

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 56 (A175920 n) + 6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A060878.P10225486840053140583

/-!
# A060879: Intrinsic 9-palindromes: n is an intrinsic k-palindrome if it is a k-digit palindrome in some base.

The programs for A060879, there is no canonical definition to state claims against.
-/

/-! ## A060879.P18026697237409757755

`A030101(16*A048700(n+16))`
-/

namespace A060879.P18026697237409757755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (16 * A048700 (n + 16)).toNat

end

end A060879.P18026697237409757755

/-! ## A060879.P2539883855691440928

`A003602(16*A048700(n+16)-8)`
-/

namespace A060879.P2539883855691440928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (16 * A048700 (n + 16) - 8).toNat

end

end A060879.P2539883855691440928

/-! ## A060879.P15966966848515995839

`A000265(8*16*A048700(n+16))`
-/

namespace A060879.P15966966848515995839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (8 * (16 * A048700 (n + 16))).toNat

end

end A060879.P15966966848515995839

/-! ## A060879.P5552568353310986157

`A004525(16*A048700(n+16))/8`
-/

namespace A060879.P5552568353310986157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004525 (16 * A048700 (n + 16)).toNat : ℚ) / 8

end

end A060879.P5552568353310986157

/-!
# A060880: Compositorial numbers (A036691) - 1.

The programs for A060880, there is no canonical definition to state claims against.
-/

/-! ## A060880.P15834823320259558207

`∏[lt[∑{p}[n, #], n]]-1`
-/

namespace A060880.P15834823320259558207
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), p

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A060880.P15834823320259558207

/-! ## A060880.P1606844718059286096

`∏[comp[record[∑{p}[n, #]]]]-1`
-/

namespace A060880.P1606844718059286096
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f4 n), p

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A060880.P1606844718059286096

/-! ## A060880.P955368197217599460

`∏[record[gcd(n+1, ∑{e}[1+n, #]!%2)]]-1`
-/

namespace A060880.P955368197217599460
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (Nat.factorial (∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p) % 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A060880.P955368197217599460

/-! ## A060880.P12332516960893847550

`∏[comp[round(∑{p}[n+1, (n+1)^(#-n)])]]-1`
-/

namespace A060880.P12332516960893847550
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ p ∈ Nat.primeFactors (f3 n), (n + 1 : ℚ) ^ ((p : ℤ) - (n : ℤ) : ℤ))

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A060880.P12332516960893847550

/-! ## A060880.P2938183763447521925

`∏[comp[floor(2*n*∏{p}[n+1, #/(2*n)])]]-1`
-/

namespace A060880.P2938183763447521925
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) * (∏ p ∈ Nat.primeFactors (f3 n), (p : ℚ) / (2 * n : ℚ))⌋

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A060880.P2938183763447521925

/-! ## A060880.P13590319967217611628

`A036691(n)-1`
-/

namespace A060880.P13590319967217611628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036691 n - 1

end

end A060880.P13590319967217611628

/-! ## A060880.P9662538577164610405

`A049650(n)-2`
-/

namespace A060880.P9662538577164610405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049650 n - 2

end

end A060880.P9662538577164610405

/-! ## A060880.P15977724725905421965

`∑[record[Δ[A049614(n)]]]`
-/

namespace A060880.P15977724725905421965
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049614 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A060880.P15977724725905421965

/-! ## A060880.P13324598891210303722

`∏[Δ[A051349(n)]]-1`
-/

namespace A060880.P13324598891210303722
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051349 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - 1

end

end A060880.P13324598891210303722

/-! ## A060880.P9438107782459915991

`∏[A018252(n+1)]-1`
-/

namespace A060880.P9438107782459915991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - 1

end

end A060880.P9438107782459915991

/-!
# A060881: a(n) = primorial(n) + prime(n + 1), where primorial(n) = A002110(n).

The programs for A060881, the canonical program `A060881.P16432498397085267069` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060881 has offset 0).

The definition of A060881 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A060881.P16432498397085267069

`A002110(n)+A000040(n+1)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A060881

/-- `A002110(n)+A000040(n+1)` -/
def P16432498397085267069.Spec : Prop :=
  ∀ n, P16432498397085267069.a n = A060881 n

theorem P16432498397085267069.correct : P16432498397085267069.Spec := by
  intro n
  simp only [A060881]

end A060881

/-! ## A060881.P14925788660880635003

`A002110(n)+eq[1, ∑{e}[n, #]]`
-/

namespace A060881.P14925788660880635003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n + (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)

end

end A060881.P14925788660880635003

namespace A060881

/-- `A002110(n)+eq[1, ∑{e}[n, #]]` -/
def P14925788660880635003.Spec : Prop :=
  ∀ n, P14925788660880635003.a n = A060881 n

end A060881

/-! ## A060881.P15495139894878468038

`A000040(n+1)+∏[eq[n, ∏{d}[n, #]]]`
-/

namespace A060881.P15495139894878468038
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A060881.P15495139894878468038

namespace A060881

/-- `A000040(n+1)+∏[eq[n, ∏{d}[n, #]]]` -/
def P15495139894878468038.Spec : Prop :=
  ∀ n, P15495139894878468038.a n = A060881 n

end A060881

/-! ## A060881.P15095915951163901425

`A008578(n+2)+∏[eq[n, ∏{d}[n, #]]]`
-/

namespace A060881.P15095915951163901425
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) + ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A060881.P15095915951163901425

namespace A060881

/-- `A008578(n+2)+∏[eq[n, ∏{d}[n, #]]]` -/
def P15095915951163901425.Spec : Prop :=
  ∀ n, P15095915951163901425.a n = A060881 n

end A060881

/-! ## A060881.P1252307186568787238

`A158611(n+3)+∏[eq[n, ∏{d}[n, #]]]`
-/

namespace A060881.P1252307186568787238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 3) + ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A060881.P1252307186568787238

namespace A060881

/-- `A158611(n+3)+∏[eq[n, ∏{d}[n, #]]]` -/
def P1252307186568787238.Spec : Prop :=
  ∀ n, P1252307186568787238.a n = A060881 n

end A060881

/-! ## A060881.P17485410005536465931

`∏[eq[n, ∏{d}[n, #]]]+A006093(n+1)+1`
-/

namespace A060881.P17485410005536465931
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A006093 (n + 1) + 1)

end

end A060881.P17485410005536465931

namespace A060881

/-- `∏[eq[n, ∏{d}[n, #]]]+A006093(n+1)+1` -/
def P17485410005536465931.Spec : Prop :=
  ∀ n, P17485410005536465931.a n = A060881 n

end A060881

/-! ## A060881.P15376050123230460271

`∏[eq[n, ∏{d}[n, #]]]+A040976(n+1)+2`
-/

namespace A060881.P15376050123230460271
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A040976 (n + 1) + 2)

end

end A060881.P15376050123230460271

namespace A060881

/-- `∏[eq[n, ∏{d}[n, #]]]+A040976(n+1)+2` -/
def P15376050123230460271.Spec : Prop :=
  ∀ n, P15376050123230460271.a n = A060881 n

end A060881

/-! ## A060881.P10970082196255115382

`∏[eq[n, ∏{d}[n, #]]]+A001748(n+1)/3`
-/

namespace A060881.P10970082196255115382
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) + (A001748 (n + 1) : ℚ) / 3

end

end A060881.P10970082196255115382

namespace A060881

/-- `∏[eq[n, ∏{d}[n, #]]]+A001748(n+1)/3` -/
def P10970082196255115382.Spec : Prop :=
  ∀ n, P10970082196255115382.a n = (A060881 n : ℚ)

end A060881

/-! ## A060881.P3251078088292393768

`∏[lt[∏{d}[n, #], n+1]]+A008864(n+1)-1`
-/

namespace A060881.P3251078088292393768
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), d

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A008864 (n + 1) - 1)

end

end A060881.P3251078088292393768

namespace A060881

/-- `∏[lt[∏{d}[n, #], n+1]]+A008864(n+1)-1` -/
def P3251078088292393768.Spec : Prop :=
  ∀ n, P3251078088292393768.a n = A060881 n

end A060881

/-! ## A060881.P6999894452656286222

`∏[lt[∏{d}[n, #], n+1]]+A014688(n+1)-(n+1)`
-/

namespace A060881.P6999894452656286222
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), d

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (A014688 (n + 1) - (n + 1 : ℤ))

end

end A060881.P6999894452656286222

namespace A060881

/-- `∏[lt[∏{d}[n, #], n+1]]+A014688(n+1)-(n+1)` -/
def P6999894452656286222.Spec : Prop :=
  ∀ n, P6999894452656286222.a n = A060881 n

end A060881

/-!
# A060882: a(n) = n-th primorial (A002110) minus next prime.

The programs for A060882, there is no canonical definition to state claims against.
-/

/-! ## A060882.P13057197616070748035

`A002110(n)-eq[1, ∑{e}[n, #]]`
-/

namespace A060882.P13057197616070748035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 n - (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ)

end

end A060882.P13057197616070748035

/-! ## A060882.P2013863691535621928

`∏[eq[n, ∏{d}[n, #]]]-A000040(n+1)`
-/

namespace A060882.P2013863691535621928
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A000040 (n + 1)

end

end A060882.P2013863691535621928

/-! ## A060882.P2014432352405983644

`∏[eq[n, ∏{d}[n, #]]]-A008578(n+2)`
-/

namespace A060882.P2014432352405983644
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A008578 (n + 2)

end

end A060882.P2014432352405983644

/-! ## A060882.P6889646259437841143

`∏[eq[n, ∏{d}[n, #]]]-A158611(n+3)`
-/

namespace A060882.P6889646259437841143
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A158611 (n + 3)

end

end A060882.P6889646259437841143

/-! ## A060882.P7345265538719002307

`∏[eq[n, ∏{d}[n, #]]]-(A006093(n+1)+1)`
-/

namespace A060882.P7345265538719002307
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (A006093 (n + 1) + 1)

end

end A060882.P7345265538719002307

/-! ## A060882.P11872875562198975080

`∏[eq[n, ∏{d}[n, #]]]+1-A008864(n+1)`
-/

namespace A060882.P11872875562198975080
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) - A008864 (n + 1)

end

end A060882.P11872875562198975080

/-! ## A060882.P6562367225445492345

`∏[eq[n, ∏{d}[n, #]]]-(A040976(n+1)+2)`
-/

namespace A060882.P6562367225445492345
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (A040976 (n + 1) + 2)

end

end A060882.P6562367225445492345

/-! ## A060882.P8330418735892147851

`∏[eq[n, ∏{d}[n, #]]]-A001748(n+1)/3`
-/

namespace A060882.P8330418735892147851
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - (A001748 (n + 1) : ℚ) / 3

end

end A060882.P8330418735892147851

/-! ## A060882.P11752231085678392465

`∏[eq[n, ∏{d}[n, #]]]-(A014692(n+1)+n)`
-/

namespace A060882.P11752231085678392465
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f4 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (A014692 (n + 1) + (n : ℤ))

end

end A060882.P11752231085678392465

/-! ## A060882.P2686722987738777516

`∏[lt[∏{d}[n, #], n+1]]-(A014688(n+1)-(n+1))`
-/

namespace A060882.P2686722987738777516
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f3 n), d

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f4 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (A014688 (n + 1) - (n + 1 : ℤ))

end

end A060882.P2686722987738777516

/-!
# A060883: a(n) = n^6 + n^3 + 1.

The programs for A060883, the canonical program `A060883.P9775535391316657163` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060883 has offset 0).

The definition of A060883 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^6+n^3+1` (program `A060883.P9775535391316657163`, by `A060883.P9775535391316657163.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060883.P9775535391316657163

`n^6+n^3+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060883

/-- `n^6+n^3+1` -/
def P9775535391316657163.Spec : Prop :=
  ∀ n, (P9775535391316657163.a n : ℤ) = A060883 n

theorem P9775535391316657163.correct : P9775535391316657163.Spec := by
  intro n
  simp only [A060883]

end A060883

/-! ## A060883.P18437765167554712625

`ogf((1-4x+73x^2+274x^3+325x^4+50x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A060883.P18437765167554712625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 73, 274, 325, 50, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A060883.P18437765167554712625

namespace A060883

/-- `ogf((1-4x+73x^2+274x^3+325x^4+50x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P18437765167554712625.Spec : Prop :=
  ∀ n, P18437765167554712625.a n = A060883 n

/-- Found by the tactic `generating_function`. -/
theorem P18437765167554712625.correct : P18437765167554712625.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060883, Nat.add_sub_cancel, A060883.P18437765167554712625.a, A060883.P9775535391316657163.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060883

/-! ## A060883.P929241990129580394

`∑{#}[2, n^(3*#)]`
-/

namespace A060883.P929241990129580394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n ^ (3 * k)

end

end A060883.P929241990129580394

namespace A060883

/-- `∑{#}[2, n^(3*#)]` -/
def P929241990129580394.Spec : Prop :=
  ∀ n, (P929241990129580394.a n : ℤ) = A060883 n

/-- Found by the tactic `keepers_merged`. -/
theorem P929241990129580394.correct : P929241990129580394.Spec := by
  sequence_tactic Tactics.keepers_merged [A060883] [A060883.P929241990129580394.f1, A060883.P929241990129580394.a, A060883.P9775535391316657163.a] []

end A060883

/-! ## A060883.P17891285724055394845

`or(1, (n²+n)*((n-1)²+n)*n²)`
-/

namespace A060883.P17891285724055394845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n ^ 2 + n : ℤ) * (((n : ℤ) - 1) ^ 2 + (n : ℤ)) * (n ^ 2 : ℤ))

end

end A060883.P17891285724055394845

namespace A060883

/-- `or(1, (n²+n)*((n-1)²+n)*n²)` -/
def P17891285724055394845.Spec : Prop :=
  ∀ n, P17891285724055394845.a n = A060883 n

end A060883

/-! ## A060883.P11442251033147161484

`xor(1, 2*A071232(n))`
-/

namespace A060883.P11442251033147161484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * A071232 n)

end

end A060883.P11442251033147161484

namespace A060883

/-- `xor(1, 2*A071232(n))` -/
def P11442251033147161484.Spec : Prop :=
  ∀ n, P11442251033147161484.a n = A060883 n

end A060883

/-! ## A060883.P13725047689829001039

`xor(1, n^6+A000578(n))`
-/

namespace A060883.P13725047689829001039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((n ^ 6 : ℤ) + A000578 n)

end

end A060883.P13725047689829001039

namespace A060883

/-- `xor(1, n^6+A000578(n))` -/
def P13725047689829001039.Spec : Prop :=
  ∀ n, P13725047689829001039.a n = A060883 n

end A060883

/-! ## A060883.P13385040140646636988

`ceil((A033431(n)+1)²/4)`
-/

namespace A060883.P13385040140646636988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A033431 n + 1) ^ 2 : ℚ) / 4⌉

end

end A060883.P13385040140646636988

namespace A060883

/-- `ceil((A033431(n)+1)²/4)` -/
def P13385040140646636988.Spec : Prop :=
  ∀ n, P13385040140646636988.a n = A060883 n

end A060883

/-! ## A060883.P12187215875175229616

`A102909(n)/(n²+1+n)`
-/

namespace A060883.P12187215875175229616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102909 n : ℚ) / (n ^ 2 + 1 + n : ℚ)

end

end A060883.P12187215875175229616

namespace A060883

/-- `A102909(n)/(n²+1+n)` -/
def P12187215875175229616.Spec : Prop :=
  ∀ n, P12187215875175229616.a n = (A060883 n : ℚ)

end A060883

/-! ## A060883.P14542375051846148556

`ceil(((n²*A005843(n)+1)/2)²)`
-/

namespace A060883.P14542375051846148556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n ^ 2 : ℤ) * A005843 n + 1 : ℚ) / 2) ^ 2⌉

end

end A060883.P14542375051846148556

namespace A060883

/-- `ceil(((n²*A005843(n)+1)/2)²)` -/
def P14542375051846148556.Spec : Prop :=
  ∀ n, P14542375051846148556.a n = A060883 n

end A060883

/-! ## A060883.P14509664773615988630

`ceil((n²*A004277(n)+1)²/4)`
-/

namespace A060883.P14509664773615988630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(((n ^ 2 : ℤ) * A004277 n + 1) ^ 2 : ℚ) / 4⌉

end

end A060883.P14509664773615988630

namespace A060883

/-- `ceil((n²*A004277(n)+1)²/4)` -/
def P14509664773615988630.Spec : Prop :=
  ∀ n, P14509664773615988630.a n = A060883 n

end A060883

/-!
# A060884: a(n) = n^4 - n^3 + n^2 - n + 1.

The programs for A060884, the canonical program `A060884.P17835107360669808419` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060884 has offset 0).

The definition of A060884 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^4-n^3+n²-n+1` (program `A060884.P17835107360669808419`, by `A060884.P17835107360669808419.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060884.P13602913644251950033

`ogf((1-4x+16x^2+6x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A060884.P13602913644251950033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 16, 6, 5] [1, -5, 10, -10, 5, -1] n

end

end A060884.P13602913644251950033

namespace A060884

/-- `ogf((1-4x+16x^2+6x^3+5x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P13602913644251950033.Spec : Prop :=
  ∀ n, P13602913644251950033.a n = A060884 n

/-- Found by the tactic `generating_function`. -/
theorem P13602913644251950033.correct : P13602913644251950033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060884, Nat.add_sub_cancel, A060884.P13602913644251950033.a, A060884.P17835107360669808419.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060884

/-! ## A060884.P17835107360669808419

`n^4-n^3+n²-n+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060884

/-- `n^4-n^3+n²-n+1` -/
def P17835107360669808419.Spec : Prop :=
  ∀ n, P17835107360669808419.a n = A060884 n

theorem P17835107360669808419.correct : P17835107360669808419.Spec := by
  intro n
  simp only [A060884]

end A060884

/-! ## A060884.P17451835687125857919

`∑{#}[4, (-n)^#]`
-/

namespace A060884.P17451835687125857919
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(n : ℤ)) ^ k

end

end A060884.P17451835687125857919

namespace A060884

/-- `∑{#}[4, (-n)^#]` -/
def P17451835687125857919.Spec : Prop :=
  ∀ n, P17451835687125857919.a n = A060884 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17451835687125857919.correct : P17451835687125857919.Spec := by
  sequence_tactic Tactics.keepers_merged [A060884] [A060884.P17451835687125857919.f1, A060884.P17451835687125857919.a, A060884.P17835107360669808419.a] []

end A060884

/-! ## A060884.P3656464121180808801

`or(1, round(n^5/(n+1)))`
-/

namespace A060884.P3656464121180808801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (SequenceMachineLib.roundAway ((n ^ 5 : ℚ) / (n + 1 : ℚ)))

end

end A060884.P3656464121180808801

namespace A060884

/-- `or(1, round(n^5/(n+1)))` -/
def P3656464121180808801.Spec : Prop :=
  ∀ n, P3656464121180808801.a n = A060884 n

end A060884

/-! ## A060884.P4259063873074689478

`(n^5+1)/C(n+1, n)`
-/

namespace A060884.P4259063873074689478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 5 + 1 : ℚ) / (Nat.choose (n + 1) n : ℚ)

end

end A060884.P4259063873074689478

namespace A060884

/-- `(n^5+1)/C(n+1, n)` -/
def P4259063873074689478.Spec : Prop :=
  ∀ n, P4259063873074689478.a n = (A060884 n : ℚ)

end A060884

/-! ## A060884.P12982866199821947621

`-((n^5+1)/xor(n, -1))`
-/

namespace A060884.P12982866199821947621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((n ^ 5 + 1 : ℚ) / (Int.xor (n : ℤ) (-1) : ℚ))

end

end A060884.P12982866199821947621

namespace A060884

/-- `-((n^5+1)/xor(n, -1))` -/
def P12982866199821947621.Spec : Prop :=
  ∀ n, P12982866199821947621.a n = (A060884 n : ℚ)

end A060884

/-! ## A060884.P12231139033874156345

`2*(n²+1)*C(n, 2)+1`
-/

namespace A060884.P12231139033874156345
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((n ^ 2 + 1) * Nat.choose n 2) + 1

end

end A060884.P12231139033874156345

namespace A060884

/-- `2*(n²+1)*C(n, 2)+1` -/
def P12231139033874156345.Spec : Prop :=
  ∀ n, (P12231139033874156345.a n : ℤ) = A060884 n

/-- Found by the tactic `unfold_references`. -/
theorem P12231139033874156345.correct : P12231139033874156345.Spec := by
  intro n
  simp only [A060884, Nat.add_sub_cancel, A060884.P12231139033874156345.a, A060884.P17835107360669808419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060884

/-! ## A060884.P5087974861944324645

`xor(1, floor(n^4/(n+1))*n)`
-/

namespace A060884.P5087974861944324645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (⌊(n ^ 4 : ℚ) / (n + 1 : ℚ)⌋ * (n : ℤ))

end

end A060884.P5087974861944324645

namespace A060884

/-- `xor(1, floor(n^4/(n+1))*n)` -/
def P5087974861944324645.Spec : Prop :=
  ∀ n, P5087974861944324645.a n = A060884 n

end A060884

/-! ## A060884.P14526020447604183653

`lcm((n-1)²+n, n²)-(n-1)`
-/

namespace A060884.P14526020447604183653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm (((n : ℤ) - 1) ^ 2 + (n : ℤ)) (n ^ 2 : ℤ) : ℤ) - ((n : ℤ) - 1)

end

end A060884.P14526020447604183653

namespace A060884

/-- `lcm((n-1)²+n, n²)-(n-1)` -/
def P14526020447604183653.Spec : Prop :=
  ∀ n, P14526020447604183653.a n = A060884 n

end A060884

/-! ## A060884.P2504165274232986004

`(A000584(n)+1)/(n+1)`
-/

namespace A060884.P2504165274232986004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000584 n + 1 : ℚ) / (n + 1 : ℚ)

end

end A060884.P2504165274232986004

namespace A060884

/-- `(A000584(n)+1)/(n+1)` -/
def P2504165274232986004.Spec : Prop :=
  ∀ n, P2504165274232986004.a n = (A060884 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2504165274232986004.correct : P2504165274232986004.Spec := by
  intro n
  simp only [A060884, Nat.add_sub_cancel, A060884.P2504165274232986004.a, A060884.P17835107360669808419.a, A000584, A000584.P5477385692209315495.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060884

/-! ## A060884.P12376821317980359561

`(2-A024003(n))/(n+1)`
-/

namespace A060884.P12376821317980359561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 - A024003 n : ℚ) / (n + 1 : ℚ)

end

end A060884.P12376821317980359561

namespace A060884

/-- `(2-A024003(n))/(n+1)` -/
def P12376821317980359561.Spec : Prop :=
  ∀ n, P12376821317980359561.a n = (A060884 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12376821317980359561.correct : P12376821317980359561.Spec := by
  intro n
  simp only [A060884, Nat.add_sub_cancel, A060884.P12376821317980359561.a, A060884.P17835107360669808419.a, A024003, A024003.P9184774219160180946.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060884

/-! ## A060884.P7931010579633542004

`(A272162(n)+n)/(n+1)`
-/

namespace A060884.P7931010579633542004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A272162 n + (n : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A060884.P7931010579633542004

namespace A060884

/-- `(A272162(n)+n)/(n+1)` -/
def P7931010579633542004.Spec : Prop :=
  ∀ n, P7931010579633542004.a n = (A060884 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7931010579633542004.correct : P7931010579633542004.Spec := by
  intro n
  simp only [A060884, Nat.add_sub_cancel, A060884.P7931010579633542004.a, A060884.P17835107360669808419.a, A272162, A272162.P3521161050144454669.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060884

/-! ## A060884.P17454783222400014640

`(A271209(n)-n)/(n+1)`
-/

namespace A060884.P17454783222400014640
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271209 n - (n : ℤ) : ℚ) / (n + 1 : ℚ)

end

end A060884.P17454783222400014640

namespace A060884

/-- `(A271209(n)-n)/(n+1)` -/
def P17454783222400014640.Spec : Prop :=
  ∀ n, P17454783222400014640.a n = (A060884 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17454783222400014640.correct : P17454783222400014640.Spec := by
  intro n
  simp only [A060884, Nat.add_sub_cancel, A060884.P17454783222400014640.a, A060884.P17835107360669808419.a, A271209, A271209.P2605828759882047682.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060884

/-! ## A060884.P12345399102703319239

`A059839(n)/A053699(n)`
-/

namespace A060884.P12345399102703319239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059839 n : ℚ) / (A053699 n : ℚ)

end

end A060884.P12345399102703319239

namespace A060884

/-- `A059839(n)/A053699(n)` -/
def P12345399102703319239.Spec : Prop :=
  ∀ n, P12345399102703319239.a n = (A060884 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12345399102703319239.correct : P12345399102703319239.Spec := by
  intro n
  simp only [A060884, Nat.add_sub_cancel, A060884.P12345399102703319239.a, A060884.P17835107360669808419.a, A053699, A053699.P12401549741545410249.a, A059839, A059839.P16029782246819662926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060884

/-! ## A060884.P4183809764867504116

`gcd(A059839(n), A071236(n))`
-/

namespace A060884.P4183809764867504116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A059839 n) (A071236 n)

end

end A060884.P4183809764867504116

namespace A060884

/-- `gcd(A059839(n), A071236(n))` -/
def P4183809764867504116.Spec : Prop :=
  ∀ n, (P4183809764867504116.a n : ℤ) = A060884 n

end A060884

/-! ## A060884.P6373479100794116671

`gcd(A024008(n), A191012(n))`
-/

namespace A060884.P6373479100794116671
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A024008 n) (A191012 n)

end

end A060884.P6373479100794116671

namespace A060884

/-- `gcd(A024008(n), A191012(n))` -/
def P6373479100794116671.Spec : Prop :=
  ∀ n, (P6373479100794116671.a n : ℤ) = A060884 n

end A060884

/-! ## A060884.P14051655071189375933

`A053699(n²)/A053699(n)`
-/

namespace A060884.P14051655071189375933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053699 (n ^ 2) : ℚ) / (A053699 n : ℚ)

end

end A060884.P14051655071189375933

namespace A060884

/-- `A053699(n²)/A053699(n)` -/
def P14051655071189375933.Spec : Prop :=
  ∀ n, P14051655071189375933.a n = (A060884 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14051655071189375933.correct : P14051655071189375933.Spec := by
  intro n
  simp only [A060884, Nat.add_sub_cancel, A060884.P14051655071189375933.a, A060884.P17835107360669808419.a, A053699, A053699.P12401549741545410249.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060884

/-!
# A060885: a(n) = Sum_{j=0..10} n^j.

The programs for A060885, the canonical program `A060885.P7639231727474852943` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060885 has offset 0).

The definition of A060885 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[10, n^#]` (program `A060885.P7639231727474852943`, by `A060885.P7639231727474852943.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060885.P7639231727474852943

`∑{#}[10, n^#]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060885

/-- `∑{#}[10, n^#]` -/
def P7639231727474852943.Spec : Prop :=
  ∀ n, (P7639231727474852943.a n : ℤ) = A060885 n

theorem P7639231727474852943.correct : P7639231727474852943.Spec := by
  intro n
  simp only [A060885]

end A060885

/-! ## A060885.P4548566661907064759

`A228294(n)+1`
-/

namespace A060885.P4548566661907064759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228294 n + 1

end

end A060885.P4548566661907064759

namespace A060885

/-- `A228294(n)+1` -/
def P4548566661907064759.Spec : Prop :=
  ∀ n, P4548566661907064759.a n = A060885 n

end A060885

/-! ## A060885.P13327703544747155060

`n*A103623(n)+1`
-/

namespace A060885.P13327703544747155060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A103623 n + 1

end

end A060885.P13327703544747155060

namespace A060885

/-- `n*A103623(n)+1` -/
def P13327703544747155060.Spec : Prop :=
  ∀ n, P13327703544747155060.a n = A060885 n

end A060885

/-! ## A060885.P6901912794972420859

`n*(A228293(n)+1)+1`
-/

namespace A060885.P6901912794972420859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A228293 n + 1) + 1

end

end A060885.P6901912794972420859

namespace A060885

/-- `n*(A228293(n)+1)+1` -/
def P6901912794972420859.Spec : Prop :=
  ∀ n, P6901912794972420859.a n = A060885 n

end A060885

/-! ## A060885.P11110228452089720663

`n²*A102909(n)+n+1`
-/

namespace A060885.P11110228452089720663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A102909 n + (n : ℤ) + 1

end

end A060885.P11110228452089720663

namespace A060885

/-- `n²*A102909(n)+n+1` -/
def P11110228452089720663.Spec : Prop :=
  ∀ n, P11110228452089720663.a n = A060885 n

end A060885

/-! ## A060885.P1371409571985087646

`(n+1)*n*A059839(n)+1`
-/

namespace A060885.P1371409571985087646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((n : ℤ) * A059839 n) + 1

end

end A060885.P1371409571985087646

namespace A060885

/-- `(n+1)*n*A059839(n)+1` -/
def P1371409571985087646.Spec : Prop :=
  ∀ n, P1371409571985087646.a n = A060885 n

end A060885

/-! ## A060885.P15307901247656089746

`n*(n*A228292(n)+n+1)+1`
-/

namespace A060885.P15307901247656089746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n : ℤ) * A228292 n + (n + 1 : ℤ)) + 1

end

end A060885.P15307901247656089746

namespace A060885

/-- `n*(n*A228292(n)+n+1)+1` -/
def P15307901247656089746.Spec : Prop :=
  ∀ n, P15307901247656089746.a n = A060885 n

end A060885

/-! ## A060885.P13692504952753721753

`A103623(n)+A008454(n)`
-/

namespace A060885.P13692504952753721753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103623 n + A008454 n

end

end A060885.P13692504952753721753

namespace A060885

/-- `A103623(n)+A008454(n)` -/
def P13692504952753721753.Spec : Prop :=
  ∀ n, P13692504952753721753.a n = A060885 n

end A060885

/-! ## A060885.P12569432312201834896

`A105067(n)-A008455(n)`
-/

namespace A060885.P12569432312201834896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105067 n - A008455 n

end

end A060885.P12569432312201834896

namespace A060885

/-- `A105067(n)-A008455(n)` -/
def P12569432312201834896.Spec : Prop :=
  ∀ n, P12569432312201834896.a n = A060885 n

end A060885

/-! ## A060885.P13687401978227819312

`A008454(n)+A228293(n)+1`
-/

namespace A060885.P13687401978227819312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008454 n + (A228293 n + 1)

end

end A060885.P13687401978227819312

namespace A060885

/-- `A008454(n)+A228293(n)+1` -/
def P13687401978227819312.Spec : Prop :=
  ∀ n, P13687401978227819312.a n = A060885 n

end A060885

/-! ## A060885.P17057743007381224022

`A103623(n)+1-A024008(n)`
-/

namespace A060885.P17057743007381224022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103623 n + (1 - A024008 n)

end

end A060885.P17057743007381224022

namespace A060885

/-- `A103623(n)+1-A024008(n)` -/
def P17057743007381224022.Spec : Prop :=
  ∀ n, P17057743007381224022.a n = A060885 n

end A060885

/-! ## A060885.P6780076649359051213

`A002378(n)*A059839(n)+1`
-/

namespace A060885.P6780076649359051213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n * A059839 n + 1

end

end A060885.P6780076649359051213

namespace A060885

/-- `A002378(n)*A059839(n)+1` -/
def P6780076649359051213.Spec : Prop :=
  ∀ n, P6780076649359051213.a n = A060885 n

end A060885

/-! ## A060885.P6298905959738496781

`A053699(n)*A131472(n)+1`
-/

namespace A060885.P6298905959738496781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053699 n * A131472 n + 1

end

end A060885.P6298905959738496781

namespace A060885

/-- `A053699(n)*A131472(n)+1` -/
def P6298905959738496781.Spec : Prop :=
  ∀ n, P6298905959738496781.a n = A060885 n

end A060885

/-! ## A060885.P2813678342980431739

`n*(n+1)*A053699(n²)+1`
-/

namespace A060885.P2813678342980431739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((n + 1 : ℤ) * A053699 (n ^ 2)) + 1

end

end A060885.P2813678342980431739

namespace A060885

/-- `n*(n+1)*A053699(n²)+1` -/
def P2813678342980431739.Spec : Prop :=
  ∀ n, P2813678342980431739.a n = A060885 n

end A060885

/-!
# A060886: a(n) = n^4 - n^2 + 1.

The programs for A060886, the canonical program `A060886.P3465628418501274115` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060886 has offset 0).

The definition of A060886 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^4-n²+1` (program `A060886.P3465628418501274115`, by `A060886.P3465628418501274115.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060886.P3465628418501274115

`n^4-n²+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060886

/-- `n^4-n²+1` -/
def P3465628418501274115.Spec : Prop :=
  ∀ n, P3465628418501274115.a n = A060886 n

theorem P3465628418501274115.correct : P3465628418501274115.Spec := by
  intro n
  simp only [A060886]

end A060886

/-! ## A060886.P701233181573929055

`ogf((1-4x+18x^2+8x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A060886.P701233181573929055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 18, 8, 1] [1, -5, 10, -10, 5, -1] n

end

end A060886.P701233181573929055

namespace A060886

/-- `ogf((1-4x+18x^2+8x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P701233181573929055.Spec : Prop :=
  ∀ n, P701233181573929055.a n = A060886 n

/-- Found by the tactic `generating_function`. -/
theorem P701233181573929055.correct : P701233181573929055.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060886, Nat.add_sub_cancel, A060886.P701233181573929055.a, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060886

/-! ## A060886.P4736703687724748204

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=13, a(3)=73, a(4)=241`
-/

namespace A060886.P4736703687724748204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 13, 73, 241] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A060886.P4736703687724748204

namespace A060886

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P4736703687724748204.Spec : Prop :=
  ∀ n, P4736703687724748204.a n = A060886 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4736703687724748204.correct : P4736703687724748204.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A060886, Nat.add_sub_cancel, A060886.P4736703687724748204.a, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A060886, Nat.add_sub_cancel, A060886.P4736703687724748204.a, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A060886

/-! ## A060886.P16392122408362571961

`∑{#}[2, (-n²)^#]`
-/

namespace A060886.P16392122408362571961
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(n ^ 2 : ℤ)) ^ k

end

end A060886.P16392122408362571961

namespace A060886

/-- `∑{#}[2, (-n²)^#]` -/
def P16392122408362571961.Spec : Prop :=
  ∀ n, P16392122408362571961.a n = A060886 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16392122408362571961.correct : P16392122408362571961.Spec := by
  sequence_tactic Tactics.keepers_merged [A060886] [A060886.P16392122408362571961.f1, A060886.P16392122408362571961.a, A060886.P3465628418501274115.a] []

end A060886

/-! ## A060886.P11634941928610430379

`1+2*C(n², 2)`
-/

namespace A060886.P11634941928610430379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * Nat.choose (n ^ 2) 2

end

end A060886.P11634941928610430379

namespace A060886

/-- `1+2*C(n², 2)` -/
def P11634941928610430379.Spec : Prop :=
  ∀ n, (P11634941928610430379.a n : ℤ) = A060886 n

/-- Found by the tactic `unfold_references`. -/
theorem P11634941928610430379.correct : P11634941928610430379.Spec := by
  intro n
  simp only [A060886, Nat.add_sub_cancel, A060886.P11634941928610430379.a, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060886

/-! ## A060886.P3575095100777422500

`or(1, 2*C(n², 2))`
-/

namespace A060886.P3575095100777422500
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * Nat.choose (n ^ 2) 2)

end

end A060886.P3575095100777422500

namespace A060886

/-- `or(1, 2*C(n², 2))` -/
def P3575095100777422500.Spec : Prop :=
  ∀ n, (P3575095100777422500.a n : ℤ) = A060886 n

end A060886

/-! ## A060886.P14025617146688354403

`xor(1, 2*C(n², 2))`
-/

namespace A060886.P14025617146688354403
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * Nat.choose (n ^ 2) 2)

end

end A060886.P14025617146688354403

namespace A060886

/-- `xor(1, 2*C(n², 2))` -/
def P14025617146688354403.Spec : Prop :=
  ∀ n, (P14025617146688354403.a n : ℤ) = A060886 n

end A060886

/-! ## A060886.P2756580323014904730

`or(1, n^4-n²)`
-/

namespace A060886.P2756580323014904730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n ^ 4 : ℤ) - (n ^ 2 : ℤ))

end

end A060886.P2756580323014904730

namespace A060886

/-- `or(1, n^4-n²)` -/
def P2756580323014904730.Spec : Prop :=
  ∀ n, P2756580323014904730.a n = A060886 n

end A060886

/-! ## A060886.P11369930655889368503

`xor(1, n^4-n²)`
-/

namespace A060886.P11369930655889368503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((n ^ 4 : ℤ) - (n ^ 2 : ℤ))

end

end A060886.P11369930655889368503

namespace A060886

/-- `xor(1, n^4-n²)` -/
def P11369930655889368503.Spec : Prop :=
  ∀ n, P11369930655889368503.a n = A060886 n

end A060886

/-! ## A060886.P10394684162249984923

`∑[a(n-1)-2]+n^4` with `a(0)=1`
-/

namespace A060886.P10394684162249984923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 4 : ℤ)

end

end A060886.P10394684162249984923

namespace A060886

/-- `∑[a(n-1)-2]+n^4` -/
def P10394684162249984923.Spec : Prop :=
  ∀ n, P10394684162249984923.a n = A060886 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10394684162249984923.correct : P10394684162249984923.Spec := by
  sequence_tactic Tactics.keepers_merged [A060886] [A060886.P10394684162249984923.f1, A060886.P10394684162249984923.a, A060886.P3465628418501274115.a] []

end A060886

/-! ## A060886.P6065587856628743720

`∑[a(n-1)-2]²+n²` with `a(0)=1`
-/

namespace A060886.P6065587856628743720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 + (n ^ 2 : ℤ)

end

end A060886.P6065587856628743720

namespace A060886

/-- `∑[a(n-1)-2]²+n²` -/
def P6065587856628743720.Spec : Prop :=
  ∀ n, P6065587856628743720.a n = A060886 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6065587856628743720.correct : P6065587856628743720.Spec := by
  sequence_tactic Tactics.keepers_merged [A060886] [A060886.P6065587856628743720.f1, A060886.P6065587856628743720.a, A060886.P3465628418501274115.a] []

end A060886

/-! ## A060886.P17604739278047547622

`1-n²*∑[a(n-1)-2]` with `a(0)=1`
-/

namespace A060886.P17604739278047547622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n ^ 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A060886.P17604739278047547622

namespace A060886

/-- `1-n²*∑[a(n-1)-2]` -/
def P17604739278047547622.Spec : Prop :=
  ∀ n, P17604739278047547622.a n = A060886 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17604739278047547622.correct : P17604739278047547622.Spec := by
  sequence_tactic Tactics.keepers_merged [A060886] [A060886.P17604739278047547622.f1, A060886.P17604739278047547622.a, A060886.P3465628418501274115.a] []

end A060886

/-! ## A060886.P15331244420139485083

`a(n-1)+(n-1)*((2*n)²-2*n)` with `a(0)=1`
-/

namespace A060886.P15331244420139485083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((n : ℤ) - 1) * (((2 * n) ^ 2 : ℤ) - (2 * n : ℤ))

end

end A060886.P15331244420139485083

namespace A060886

/-- `a(n-1)+(n-1)*((2*n)²-2*n)` -/
def P15331244420139485083.Spec : Prop :=
  ∀ n, P15331244420139485083.a n = A060886 n

/-- Found by the tactic `induction_first_order`. -/
theorem P15331244420139485083.correct : P15331244420139485083.Spec := by
  intro n
  induction n with
  | zero => simp [A060886, A060886.P15331244420139485083.a, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A060886, Nat.add_sub_cancel, A060886.P15331244420139485083.a, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A060886

/-! ## A060886.P1413324773703315280

`(A239607(n)+3)/4`
-/

namespace A060886.P1413324773703315280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A239607 n + 3 : ℚ) / 4

end

end A060886.P1413324773703315280

namespace A060886

/-- `(A239607(n)+3)/4` -/
def P1413324773703315280.Spec : Prop :=
  ∀ n, P1413324773703315280.a n = (A060886 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1413324773703315280.correct : P1413324773703315280.Spec := by
  intro n
  simp only [A060886, Nat.add_sub_cancel, A060886.P1413324773703315280.a, A060886.P3465628418501274115.a, A239607, A239607.P10195960424083872381.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060886

/-! ## A060886.P7168990873069632043

`ceil((A056220(n)/2)²)`
-/

namespace A060886.P7168990873069632043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((A056220 n : ℚ) / 2) ^ 2⌉

end

end A060886.P7168990873069632043

namespace A060886

/-- `ceil((A056220(n)/2)²)` -/
def P7168990873069632043.Spec : Prop :=
  ∀ n, P7168990873069632043.a n = A060886 n

end A060886

/-! ## A060886.P16894519365017909655

`A002604(n)/(n²+1)`
-/

namespace A060886.P16894519365017909655
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002604 n : ℚ) / (n ^ 2 + 1 : ℚ)

end

end A060886.P16894519365017909655

namespace A060886

/-- `A002604(n)/(n²+1)` -/
def P16894519365017909655.Spec : Prop :=
  ∀ n, P16894519365017909655.a n = (A060886 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16894519365017909655.correct : P16894519365017909655.Spec := by
  intro n
  simp only [A060886, Nat.add_sub_cancel, A060886.P16894519365017909655.a, A060886.P3465628418501274115.a, A002604, A002604.P7413616626921950618.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060886

/-! ## A060886.P1001686922287512690

`ceil((2*(n-1)*A011379(n)+1)/2)`
-/

namespace A060886.P1001686922287512690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 * ((n : ℤ) - 1) * A011379 n + 1 : ℚ) / 2⌉

end

end A060886.P1001686922287512690

namespace A060886

/-- `ceil((2*(n-1)*A011379(n)+1)/2)` -/
def P1001686922287512690.Spec : Prop :=
  ∀ n, P1001686922287512690.a n = A060886 n

end A060886

/-! ## A060886.P207801880330632726

`abs(A000290(n)-A000290(n)²-1)`
-/

namespace A060886.P207801880330632726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000290 n - A000290 n ^ 2 - 1|

end

end A060886.P207801880330632726

namespace A060886

/-- `abs(A000290(n)-A000290(n)²-1)` -/
def P207801880330632726.Spec : Prop :=
  ∀ n, P207801880330632726.a n = A060886 n

end A060886

/-! ## A060886.P15794981936737751569

`A002061(n²)`
-/

namespace A060886.P15794981936737751569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 (n ^ 2)

end

end A060886.P15794981936737751569

namespace A060886

/-- `A002061(n²)` -/
def P15794981936737751569.Spec : Prop :=
  ∀ n, P15794981936737751569.a n = A060886 n

/-- Found by the tactic `unfold_references`. -/
theorem P15794981936737751569.correct : P15794981936737751569.Spec := by
  intro n
  simp only [A060886, Nat.add_sub_cancel, A060886.P15794981936737751569.a, A060886.P3465628418501274115.a, A002061, A002061.P13016590216674735232.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060886

/-! ## A060886.P12915281123455972568

`A130770(fp[sqrt(n+2)])`
-/

namespace A060886.P12915281123455972568
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 2 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130770 (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0)

end

end A060886.P12915281123455972568

namespace A060886

/-- `A130770(fp[sqrt(n+2)])` -/
def P12915281123455972568.Spec : Prop :=
  ∀ n, P12915281123455972568.a n = A060886 n

end A060886

/-!
# A060887: a(n) = Sum_{j=0..12} n^j.

The programs for A060887, the canonical program `A060887.P13591581038717310703` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060887 has offset 0).

The definition of A060887 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[12, n^#]` (program `A060887.P13591581038717310703`, by `A060887.P13591581038717310703.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060887.P13591581038717310703

`∑{#}[12, n^#]`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060887

/-- `∑{#}[12, n^#]` -/
def P13591581038717310703.Spec : Prop :=
  ∀ n, (P13591581038717310703.a n : ℤ) = A060887 n

theorem P13591581038717310703.correct : P13591581038717310703.Spec := by
  intro n
  simp only [A060887]

end A060887

/-! ## A060887.P3735097467681790088

`1+n*(1+n²)*(1+n^4+n^8)*(1+n)`
-/

namespace A060887.P3735097467681790088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n * ((1 + n ^ 2) * ((1 + n ^ 4 + n ^ 8) * (1 + n)))

end

end A060887.P3735097467681790088

namespace A060887

/-- `1+n*(1+n²)*(1+n^4+n^8)*(1+n)` -/
def P3735097467681790088.Spec : Prop :=
  ∀ n, (P3735097467681790088.a n : ℤ) = A060887 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P3735097467681790088.correct : P3735097467681790088.Spec := by
  sequence_tactic Tactics.offset_window_closers [A060887] [A060887.P3735097467681790088.a, A060887.P13591581038717310703.f1, A060887.P13591581038717310703.a] []

end A060887

/-! ## A060887.P5801843156790787824

`or(1, n*A105067(n))`
-/

namespace A060887.P5801843156790787824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n : ℤ) * A105067 n)

end

end A060887.P5801843156790787824

namespace A060887

/-- `or(1, n*A105067(n))` -/
def P5801843156790787824.Spec : Prop :=
  ∀ n, P5801843156790787824.a n = A060887 n

end A060887

/-! ## A060887.P16974137834990123645

`round(A104376(n)/A104682(n)*A104376(n))`
-/

namespace A060887.P16974137834990123645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A104376 n : ℚ) / (A104682 n : ℚ) * (A104376 n : ℚ))

end

end A060887.P16974137834990123645

namespace A060887

/-- `round(A104376(n)/A104682(n)*A104376(n))` -/
def P16974137834990123645.Spec : Prop :=
  ∀ n, P16974137834990123645.a n = A060887 n

end A060887

/-! ## A060887.P16585480402544356138

`round(A104376(n)²/A104682(n))`
-/

namespace A060887.P16585480402544356138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A104376 n ^ 2 : ℚ) / (A104682 n : ℚ))

end

end A060887.P16585480402544356138

namespace A060887

/-- `round(A104376(n)²/A104682(n))` -/
def P16585480402544356138.Spec : Prop :=
  ∀ n, P16585480402544356138.a n = A060887 n

end A060887

/-! ## A060887.P10313372541341537997

`A104878(eq[13, A004736(n+1)])`
-/

namespace A060887.P10313372541341537997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104878 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A060887.P10313372541341537997

namespace A060887

/-- `A104878(eq[13, A004736(n+1)])` -/
def P10313372541341537997.Spec : Prop :=
  ∀ n, P10313372541341537997.a n = A060887 n

end A060887

/-!
# A060888: a(n) = n^6 - n^5 + n^4 - n^3 + n^2 - n + 1.

The programs for A060888, the canonical program `A060888.P13267519967057820847` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060888 has offset 0).

The definition of A060888 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^6-n^5+n^4-n^3+n²-n+1` (program `A060888.P13267519967057820847`, by `A060888.P13267519967057820847.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060888.P13567731654327527772

`ogf((1-6x+57x^2+232x^3+351x^4+78x^5+7x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A060888.P13567731654327527772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 57, 232, 351, 78, 7] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A060888.P13567731654327527772

namespace A060888

/-- `ogf((1-6x+57x^2+232x^3+351x^4+78x^5+7x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P13567731654327527772.Spec : Prop :=
  ∀ n, P13567731654327527772.a n = A060888 n

/-- Found by the tactic `generating_function`. -/
theorem P13567731654327527772.correct : P13567731654327527772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060888, Nat.add_sub_cancel, A060888.P13567731654327527772.a, A060888.P13267519967057820847.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060888

/-! ## A060888.P12027666434791019195

`1-n+n²-n^3+n^4-n^5+n^6`
-/

namespace A060888.P12027666434791019195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ) + (n ^ 2 : ℤ) - (n ^ 3 : ℤ) + (n ^ 4 : ℤ) - (n ^ 5 : ℤ) + (n ^ 6 : ℤ)

end

end A060888.P12027666434791019195

namespace A060888

/-- `1-n+n²-n^3+n^4-n^5+n^6` -/
def P12027666434791019195.Spec : Prop :=
  ∀ n, P12027666434791019195.a n = A060888 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12027666434791019195.correct : P12027666434791019195.Spec := by
  intro n
  simp only [A060888, Nat.add_sub_cancel, A060888.P12027666434791019195.a, A060888.P13267519967057820847.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A060888

/-! ## A060888.P13267519967057820847

`n^6-n^5+n^4-n^3+n²-n+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060888

/-- `n^6-n^5+n^4-n^3+n²-n+1` -/
def P13267519967057820847.Spec : Prop :=
  ∀ n, P13267519967057820847.a n = A060888 n

theorem P13267519967057820847.correct : P13267519967057820847.Spec := by
  intro n
  simp only [A060888]

end A060888

/-! ## A060888.P2639914326276920452

`∑{#}[6, (-n)^#]`
-/

namespace A060888.P2639914326276920452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(n : ℤ)) ^ k

end

end A060888.P2639914326276920452

namespace A060888

/-- `∑{#}[6, (-n)^#]` -/
def P2639914326276920452.Spec : Prop :=
  ∀ n, P2639914326276920452.a n = A060888 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2639914326276920452.correct : P2639914326276920452.Spec := by
  sequence_tactic Tactics.keepers_merged [A060888] [A060888.P2639914326276920452.f1, A060888.P2639914326276920452.a, A060888.P13267519967057820847.a] []

end A060888

/-! ## A060888.P15021462739832946843

`A258806(n)/(n+1)`
-/

namespace A060888.P15021462739832946843
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A258806 n : ℚ) / (n + 1 : ℚ)

end

end A060888.P15021462739832946843

namespace A060888

/-- `A258806(n)/(n+1)` -/
def P15021462739832946843.Spec : Prop :=
  ∀ n, P15021462739832946843.a n = (A060888 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15021462739832946843.correct : P15021462739832946843.Spec := by
  intro n
  simp only [A060888, Nat.add_sub_cancel, A060888.P15021462739832946843.a, A060888.P13267519967057820847.a, A258806, A258806.P6095875049815832673.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060888

/-! ## A060888.P18367847710524993445

`(A001015(n)+1)/(n+1)`
-/

namespace A060888.P18367847710524993445
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001015 n + 1 : ℚ) / (n + 1 : ℚ)

end

end A060888.P18367847710524993445

namespace A060888

/-- `(A001015(n)+1)/(n+1)` -/
def P18367847710524993445.Spec : Prop :=
  ∀ n, P18367847710524993445.a n = (A060888 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18367847710524993445.correct : P18367847710524993445.Spec := by
  intro n
  simp only [A060888, Nat.add_sub_cancel, A060888.P18367847710524993445.a, A060888.P13267519967057820847.a, A001015, A001015.P16876498052081657174.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060888

/-! ## A060888.P1268096027452407142

`(2-A024005(n))/(n+1)`
-/

namespace A060888.P1268096027452407142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 - A024005 n : ℚ) / (n + 1 : ℚ)

end

end A060888.P1268096027452407142

namespace A060888

/-- `(2-A024005(n))/(n+1)` -/
def P1268096027452407142.Spec : Prop :=
  ∀ n, P1268096027452407142.a n = (A060888 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1268096027452407142.correct : P1268096027452407142.Spec := by
  intro n
  simp only [A060888, Nat.add_sub_cancel, A060888.P1268096027452407142.a, A060888.P13267519967057820847.a, A024005, A024005.P8923362675459539356.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060888

/-!
# A060889: a(n) = n^8 - n^7 + n^5 - n^4 + n^3 - n + 1.

The programs for A060889, the canonical program `A060889.P6696843586154844602` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060889 has offset 0).

The definition of A060889 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^8-n^7+n^5-n^4+n^3-n+1` (program `A060889.P6696843586154844602`, by `A060889.P6696843586154844602.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060889.P6696843586154844602

`n^8-n^7+n^5-n^4+n^3-n+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060889

/-- `n^8-n^7+n^5-n^4+n^3-n+1` -/
def P6696843586154844602.Spec : Prop :=
  ∀ n, P6696843586154844602.a n = A060889 n

theorem P6696843586154844602.correct : P6696843586154844602.Spec := by
  intro n
  simp only [A060889]

end A060889

/-! ## A060889.P16469463807487567255

`A104682(n)/(A002061(n+1)*A053699(n))`
-/

namespace A060889.P16469463807487567255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104682 n : ℚ) / (A002061 (n + 1) * A053699 n : ℚ)

end

end A060889.P16469463807487567255

namespace A060889

/-- `A104682(n)/(A002061(n+1)*A053699(n))` -/
def P16469463807487567255.Spec : Prop :=
  ∀ n, P16469463807487567255.a n = (A060889 n : ℚ)

end A060889

/-! ## A060889.P15227832246125155872

`A053699(A000578(n))/A053699(n)`
-/

namespace A060889.P15227832246125155872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053699 (A000578 n).toNat : ℚ) / (A053699 n : ℚ)

end

end A060889.P15227832246125155872

namespace A060889

/-- `A053699(A000578(n))/A053699(n)` -/
def P15227832246125155872.Spec : Prop :=
  ∀ n, P15227832246125155872.a n = (A060889 n : ℚ)

end A060889

/-!
# A060890: a(n) = n^8 + 1.

The programs for A060890, the canonical program `A060890.P12762543378779748885` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060890 has offset 0).

The definition of A060890 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^8+1` (program `A060890.P12762543378779748885`, by `A060890.P12762543378779748885.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060890.P12762543378779748885

`n^8+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060890

/-- `n^8+1` -/
def P12762543378779748885.Spec : Prop :=
  ∀ n, (P12762543378779748885.a n : ℤ) = A060890 n

theorem P12762543378779748885.correct : P12762543378779748885.Spec := by
  intro n
  simp only [A060890]

end A060890

/-!
# A060891: a(n) = n^6 - n^3 + 1.

The programs for A060891, the canonical program `A060891.P3794235143874389866` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060891 has offset 0).

The definition of A060891 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^6-n^3+1` (program `A060891.P3794235143874389866`, by `A060891.P3794235143874389866.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060891.P3794235143874389866

`n^6-n^3+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060891

/-- `n^6-n^3+1` -/
def P3794235143874389866.Spec : Prop :=
  ∀ n, P3794235143874389866.a n = A060891 n

theorem P3794235143874389866.correct : P3794235143874389866.Spec := by
  intro n
  simp only [A060891]

end A060891

/-! ## A060891.P14956726956334638358

`ogf((1-6x+71x^2+290x^3+309x^4+52x^5+3x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A060891.P14956726956334638358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 71, 290, 309, 52, 3] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A060891.P14956726956334638358

namespace A060891

/-- `ogf((1-6x+71x^2+290x^3+309x^4+52x^5+3x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P14956726956334638358.Spec : Prop :=
  ∀ n, P14956726956334638358.a n = A060891 n

/-- Found by the tactic `generating_function`. -/
theorem P14956726956334638358.correct : P14956726956334638358.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A060891, Nat.add_sub_cancel, A060891.P14956726956334638358.a, A060891.P3794235143874389866.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A060891

/-! ## A060891.P15956487972686136522

`∑{#}[2, (-n^3)^#]`
-/

namespace A060891.P15956487972686136522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(n ^ 3 : ℤ)) ^ k

end

end A060891.P15956487972686136522

namespace A060891

/-- `∑{#}[2, (-n^3)^#]` -/
def P15956487972686136522.Spec : Prop :=
  ∀ n, P15956487972686136522.a n = A060891 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15956487972686136522.correct : P15956487972686136522.Spec := by
  sequence_tactic Tactics.keepers_merged [A060891] [A060891.P15956487972686136522.f1, A060891.P15956487972686136522.a, A060891.P3794235143874389866.a] []

end A060891

/-! ## A060891.P12223515918279915922

`1+2*C(n^3, 2)`
-/

namespace A060891.P12223515918279915922
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * Nat.choose (n ^ 3) 2

end

end A060891.P12223515918279915922

namespace A060891

/-- `1+2*C(n^3, 2)` -/
def P12223515918279915922.Spec : Prop :=
  ∀ n, (P12223515918279915922.a n : ℤ) = A060891 n

/-- Found by the tactic `unfold_references`. -/
theorem P12223515918279915922.correct : P12223515918279915922.Spec := by
  intro n
  simp only [A060891, Nat.add_sub_cancel, A060891.P12223515918279915922.a, A060891.P3794235143874389866.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060891

/-! ## A060891.P14120154175987567836

`or(1, 2*C(n^3, 2))`
-/

namespace A060891.P14120154175987567836
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * Nat.choose (n ^ 3) 2)

end

end A060891.P14120154175987567836

namespace A060891

/-- `or(1, 2*C(n^3, 2))` -/
def P14120154175987567836.Spec : Prop :=
  ∀ n, (P14120154175987567836.a n : ℤ) = A060891 n

end A060891

/-! ## A060891.P14049187585782836191

`xor(1, 2*C(n^3, 2))`
-/

namespace A060891.P14049187585782836191
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * Nat.choose (n ^ 3) 2)

end

end A060891.P14049187585782836191

namespace A060891

/-- `xor(1, 2*C(n^3, 2))` -/
def P14049187585782836191.Spec : Prop :=
  ∀ n, (P14049187585782836191.a n : ℤ) = A060891 n

end A060891

/-! ## A060891.P1474808457060221804

`or(1, n^6-n^3)`
-/

namespace A060891.P1474808457060221804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n ^ 6 : ℤ) - (n ^ 3 : ℤ))

end

end A060891.P1474808457060221804

namespace A060891

/-- `or(1, n^6-n^3)` -/
def P1474808457060221804.Spec : Prop :=
  ∀ n, P1474808457060221804.a n = A060891 n

end A060891

/-! ## A060891.P18385722070499921290

`xor(1, A136006(n))`
-/

namespace A060891.P18385722070499921290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A136006 n)

end

end A060891.P18385722070499921290

namespace A060891

/-- `xor(1, A136006(n))` -/
def P18385722070499921290.Spec : Prop :=
  ∀ n, P18385722070499921290.a n = A060891 n

end A060891

/-! ## A060891.P12190705045066261990

`xor(1, 2*A085744(n))`
-/

namespace A060891.P12190705045066261990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * A085744 n)

end

end A060891.P12190705045066261990

namespace A060891

/-- `xor(1, 2*A085744(n))` -/
def P12190705045066261990.Spec : Prop :=
  ∀ n, P12190705045066261990.a n = A060891 n

end A060891

/-! ## A060891.P16058403813850665987

`abs(n^3-A002604(n))`
-/

namespace A060891.P16058403813850665987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 3 : ℤ) - A002604 n|

end

end A060891.P16058403813850665987

namespace A060891

/-- `abs(n^3-A002604(n))` -/
def P16058403813850665987.Spec : Prop :=
  ∀ n, P16058403813850665987.a n = A060891 n

end A060891

/-! ## A060891.P2350217752692453272

`A060883(n²)/A060883(n)`
-/

namespace A060891.P2350217752692453272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060883 (n ^ 2) : ℚ) / (A060883 n : ℚ)

end

end A060891.P2350217752692453272

namespace A060891

/-- `A060883(n²)/A060883(n)` -/
def P2350217752692453272.Spec : Prop :=
  ∀ n, P2350217752692453272.a n = (A060891 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2350217752692453272.correct : P2350217752692453272.Spec := by
  intro n
  simp only [A060891, Nat.add_sub_cancel, A060891.P2350217752692453272.a, A060891.P3794235143874389866.a, A060883, A060883.P9775535391316657163.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060891

/-!
# A060892: a(n) = n^8 - n^6 + n^4 - n^2 + 1.

The programs for A060892, the canonical program `A060892.P2885025687055146704` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060892 has offset 0).

The definition of A060892 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^8-n^6+n^4-n²+1` (program `A060892.P2885025687055146704`, by `A060892.P2885025687055146704.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060892.P2885025687055146704

`n^8-n^6+n^4-n²+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060892

/-- `n^8-n^6+n^4-n²+1` -/
def P2885025687055146704.Spec : Prop :=
  ∀ n, P2885025687055146704.a n = A060892 n

theorem P2885025687055146704.correct : P2885025687055146704.Spec := by
  intro n
  simp only [A060892]

end A060892

/-! ## A060892.P8611122882050998630

`∑{#}[4, (-n²)^#]`
-/

namespace A060892.P8611122882050998630
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(n ^ 2 : ℤ)) ^ k

end

end A060892.P8611122882050998630

namespace A060892

/-- `∑{#}[4, (-n²)^#]` -/
def P8611122882050998630.Spec : Prop :=
  ∀ n, P8611122882050998630.a n = A060892 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8611122882050998630.correct : P8611122882050998630.Spec := by
  sequence_tactic Tactics.keepers_merged [A060892] [A060892.P8611122882050998630.f1, A060892.P8611122882050998630.a, A060892.P2885025687055146704.a] []

end A060892

/-! ## A060892.P12928085294720229178

`(n^10+1)/A002522(n)`
-/

namespace A060892.P12928085294720229178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 10 + 1 : ℚ) / (A002522 n : ℚ)

end

end A060892.P12928085294720229178

namespace A060892

/-- `(n^10+1)/A002522(n)` -/
def P12928085294720229178.Spec : Prop :=
  ∀ n, P12928085294720229178.a n = (A060892 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12928085294720229178.correct : P12928085294720229178.Spec := by
  intro n
  simp only [A060892, Nat.add_sub_cancel, A060892.P12928085294720229178.a, A060892.P2885025687055146704.a, A002522, A002522.P3778392011853271743.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060892

/-! ## A060892.P13143401822241410248

`A060884(n²)`
-/

namespace A060892.P13143401822241410248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060884 (n ^ 2)

end

end A060892.P13143401822241410248

namespace A060892

/-- `A060884(n²)` -/
def P13143401822241410248.Spec : Prop :=
  ∀ n, P13143401822241410248.a n = A060892 n

/-- Found by the tactic `unfold_references`. -/
theorem P13143401822241410248.correct : P13143401822241410248.Spec := by
  intro n
  simp only [A060892, Nat.add_sub_cancel, A060892.P13143401822241410248.a, A060892.P2885025687055146704.a, A060884, A060884.P17835107360669808419.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060892

/-! ## A060892.P18063374957585011830

`A059839(n²)/A059839(n)`
-/

namespace A060892.P18063374957585011830
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059839 (n ^ 2) : ℚ) / (A059839 n : ℚ)

end

end A060892.P18063374957585011830

namespace A060892

/-- `A059839(n²)/A059839(n)` -/
def P18063374957585011830.Spec : Prop :=
  ∀ n, P18063374957585011830.a n = (A060892 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18063374957585011830.correct : P18063374957585011830.Spec := by
  intro n
  simp only [A060892, Nat.add_sub_cancel, A060892.P18063374957585011830.a, A060892.P2885025687055146704.a, A059839, A059839.P16029782246819662926.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060892

/-!
# A060893: a(n) = n^8 - n^4 + 1.

The programs for A060893, the canonical program `A060893.P873499524863098441` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060893 has offset 0).

The definition of A060893 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^8-n^4+1` (program `A060893.P873499524863098441`, by `A060893.P873499524863098441.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060893.P873499524863098441

`n^8-n^4+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060893

/-- `n^8-n^4+1` -/
def P873499524863098441.Spec : Prop :=
  ∀ n, P873499524863098441.a n = A060893 n

theorem P873499524863098441.correct : P873499524863098441.Spec := by
  intro n
  simp only [A060893]

end A060893

/-! ## A060893.P13853863147386968573

`∑{#}[2, (-n^4)^#]`
-/

namespace A060893.P13853863147386968573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-(n ^ 4 : ℤ)) ^ k

end

end A060893.P13853863147386968573

namespace A060893

/-- `∑{#}[2, (-n^4)^#]` -/
def P13853863147386968573.Spec : Prop :=
  ∀ n, P13853863147386968573.a n = A060893 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13853863147386968573.correct : P13853863147386968573.Spec := by
  sequence_tactic Tactics.keepers_merged [A060893] [A060893.P13853863147386968573.f1, A060893.P13853863147386968573.a, A060893.P873499524863098441.a] []

end A060893

/-! ## A060893.P16700734273466597555

`or(1, 2*C(n^4, 2))`
-/

namespace A060893.P16700734273466597555
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * Nat.choose (n ^ 4) 2)

end

end A060893.P16700734273466597555

namespace A060893

/-- `or(1, 2*C(n^4, 2))` -/
def P16700734273466597555.Spec : Prop :=
  ∀ n, (P16700734273466597555.a n : ℤ) = A060893 n

end A060893

/-! ## A060893.P1956366663847065281

`xor(1, 2*C(n^4, 2))`
-/

namespace A060893.P1956366663847065281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * Nat.choose (n ^ 4) 2)

end

end A060893.P1956366663847065281

namespace A060893

/-- `xor(1, 2*C(n^4, 2))` -/
def P1956366663847065281.Spec : Prop :=
  ∀ n, (P1956366663847065281.a n : ℤ) = A060893 n

end A060893

/-! ## A060893.P987766855953933501

`or(1, n^8-n^4)`
-/

namespace A060893.P987766855953933501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((n ^ 8 : ℤ) - (n ^ 4 : ℤ))

end

end A060893.P987766855953933501

namespace A060893

/-- `or(1, n^8-n^4)` -/
def P987766855953933501.Spec : Prop :=
  ∀ n, P987766855953933501.a n = A060893 n

end A060893

/-! ## A060893.P7956216001532550767

`xor(1, A218131(n))`
-/

namespace A060893.P7956216001532550767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A218131 n)

end

end A060893.P7956216001532550767

namespace A060893

/-- `xor(1, A218131(n))` -/
def P7956216001532550767.Spec : Prop :=
  ∀ n, P7956216001532550767.a n = A060893 n

end A060893

/-! ## A060893.P12375154319772225584

`(A001014(n)²+1)/A002523(n)`
-/

namespace A060893.P12375154319772225584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001014 n ^ 2 + 1 : ℚ) / (A002523 n : ℚ)

end

end A060893.P12375154319772225584

namespace A060893

/-- `(A001014(n)²+1)/A002523(n)` -/
def P12375154319772225584.Spec : Prop :=
  ∀ n, P12375154319772225584.a n = (A060893 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12375154319772225584.correct : P12375154319772225584.Spec := by
  intro n
  simp only [A060893, Nat.add_sub_cancel, A060893.P12375154319772225584.a, A060893.P873499524863098441.a, A001014, A001014.P10270364271630987481.a, A002523, A002523.P178649398705969946.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060893

/-! ## A060893.P7953884341938464159

`A060886(n²)`
-/

namespace A060893.P7953884341938464159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060886 (n ^ 2)

end

end A060893.P7953884341938464159

namespace A060893

/-- `A060886(n²)` -/
def P7953884341938464159.Spec : Prop :=
  ∀ n, P7953884341938464159.a n = A060893 n

/-- Found by the tactic `unfold_references`. -/
theorem P7953884341938464159.correct : P7953884341938464159.Spec := by
  intro n
  simp only [A060893, Nat.add_sub_cancel, A060893.P7953884341938464159.a, A060893.P873499524863098441.a, A060886, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060893

/-! ## A060893.P18334290217436213412

`A002604(n²)/A002523(n)`
-/

namespace A060893.P18334290217436213412
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002604 (n ^ 2) : ℚ) / (A002523 n : ℚ)

end

end A060893.P18334290217436213412

namespace A060893

/-- `A002604(n²)/A002523(n)` -/
def P18334290217436213412.Spec : Prop :=
  ∀ n, P18334290217436213412.a n = (A060893 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18334290217436213412.correct : P18334290217436213412.Spec := by
  intro n
  simp only [A060893, Nat.add_sub_cancel, A060893.P18334290217436213412.a, A060893.P873499524863098441.a, A002523, A002523.P178649398705969946.a, A002604, A002604.P7413616626921950618.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060893

/-! ## A060893.P11692704247765490557

`(A001014(n²)+1)/A002523(n)`
-/

namespace A060893.P11692704247765490557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001014 (n ^ 2) + 1 : ℚ) / (A002523 n : ℚ)

end

end A060893.P11692704247765490557

namespace A060893

/-- `(A001014(n²)+1)/A002523(n)` -/
def P11692704247765490557.Spec : Prop :=
  ∀ n, P11692704247765490557.a n = (A060893 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11692704247765490557.correct : P11692704247765490557.Spec := by
  intro n
  simp only [A060893, Nat.add_sub_cancel, A060893.P11692704247765490557.a, A060893.P873499524863098441.a, A001014, A001014.P10270364271630987481.a, A002523, A002523.P178649398705969946.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060893

/-!
# A060894: a(n) = n^8 + n^7 - n^5 - n^4 - n^3 + n + 1.

The programs for A060894, the canonical program `A060894.P6902733750399708961` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060894 has offset 0).

The definition of A060894 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^8+n^7-n^5-n^4-n^3+n+1` (program `A060894.P6902733750399708961`, by `A060894.P6902733750399708961.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060894.P6902733750399708961

`n^8+n^7-n^5-n^4-n^3+n+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060894

/-- `n^8+n^7-n^5-n^4-n^3+n+1` -/
def P6902733750399708961.Spec : Prop :=
  ∀ n, P6902733750399708961.a n = A060894 n

theorem P6902733750399708961.correct : P6902733750399708961.Spec := by
  intro n
  simp only [A060894]

end A060894

/-! ## A060894.P4115331088165248820

`(A218133(n)+A002061(n))/A002061(n)`
-/

namespace A060894.P4115331088165248820
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218133 n + A002061 n : ℚ) / (A002061 n : ℚ)

end

end A060894.P4115331088165248820

namespace A060894

/-- `(A218133(n)+A002061(n))/A002061(n)` -/
def P4115331088165248820.Spec : Prop :=
  ∀ n, P4115331088165248820.a n = (A060894 n : ℚ)

end A060894

/-! ## A060894.P2859485897415338075

`(A002061(n)+A061167(n)*A271208(n))/A002061(n)`
-/

namespace A060894.P2859485897415338075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002061 n + A061167 n * A271208 n : ℚ) / (A002061 n : ℚ)

end

end A060894.P2859485897415338075

namespace A060894

/-- `(A002061(n)+A061167(n)*A271208(n))/A002061(n)` -/
def P2859485897415338075.Spec : Prop :=
  ∀ n, P2859485897415338075.a n = (A060894 n : ℚ)

end A060894

/-! ## A060894.P4654127972804615619

`(A002061(n)+(A131471(n)-1)*A061167(n))/A002061(n)`
-/

namespace A060894.P4654127972804615619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002061 n + (A131471 n - 1) * A061167 n : ℚ) / (A002061 n : ℚ)

end

end A060894.P4654127972804615619

namespace A060894

/-- `(A002061(n)+(A131471(n)-1)*A061167(n))/A002061(n)` -/
def P4654127972804615619.Spec : Prop :=
  ∀ n, P4654127972804615619.a n = (A060894 n : ℚ)

end A060894

/-! ## A060894.P1694351065395446189

`(A002061(n)+n*(A196289(n)+A024002(n)))/A002061(n)`
-/

namespace A060894.P1694351065395446189
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002061 n + (n : ℤ) * (A196289 n + A024002 n) : ℚ) / (A002061 n : ℚ)

end

end A060894.P1694351065395446189

namespace A060894

/-- `(A002061(n)+n*(A196289(n)+A024002(n)))/A002061(n)` -/
def P1694351065395446189.Spec : Prop :=
  ∀ n, P1694351065395446189.a n = (A060894 n : ℚ)

end A060894

/-! ## A060894.P12382182569937682888

`(A002061(n)+(A060891(n)-n)*A091940(n+1))/A002061(n)`
-/

namespace A060894.P12382182569937682888
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002061 n + (A060891 n - (n : ℤ)) * A091940 (n + 1) : ℚ) / (A002061 n : ℚ)

end

end A060894.P12382182569937682888

namespace A060894

/-- `(A002061(n)+(A060891(n)-n)*A091940(n+1))/A002061(n)` -/
def P12382182569937682888.Spec : Prop :=
  ∀ n, P12382182569937682888.a n = (A060894 n : ℚ)

end A060894

/-! ## A060894.P16497133892494006781

`A060889(n²)/A060889(n)`
-/

namespace A060894.P16497133892494006781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060889 (n ^ 2) : ℚ) / (A060889 n : ℚ)

end

end A060894.P16497133892494006781

namespace A060894

/-- `A060889(n²)/A060889(n)` -/
def P16497133892494006781.Spec : Prop :=
  ∀ n, P16497133892494006781.a n = (A060894 n : ℚ)

end A060894

/-!
# A060895: a(n) = n^16 + 1.

The programs for A060895, the canonical program `A060895.P10166565864394758436` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060895 has offset 0).

The definition of A060895 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^16+1` (program `A060895.P10166565864394758436`, by `A060895.P10166565864394758436.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060895.P10166565864394758436

`n^16+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060895

/-- `n^16+1` -/
def P10166565864394758436.Spec : Prop :=
  ∀ n, (P10166565864394758436.a n : ℤ) = A060895 n

theorem P10166565864394758436.correct : P10166565864394758436.Spec := by
  intro n
  simp only [A060895]

end A060895

/-!
# A060896: a(n) = n^12 - n^6 + 1.

The programs for A060896, the canonical program `A060896.P17158006608412349935` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060896 has offset 0).

The definition of A060896 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^12-n^6+1` (program `A060896.P17158006608412349935`, by `A060896.P17158006608412349935.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A060896.P17158006608412349935

`n^12-n^6+1`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060896

/-- `n^12-n^6+1` -/
def P17158006608412349935.Spec : Prop :=
  ∀ n, P17158006608412349935.a n = A060896 n

theorem P17158006608412349935.correct : P17158006608412349935.Spec := by
  intro n
  simp only [A060896]

end A060896

/-! ## A060896.P846356745947782974

`or(1, A024120(n)-A024126(n))`
-/

namespace A060896.P846356745947782974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A024120 n - A024126 n)

end

end A060896.P846356745947782974

namespace A060896

/-- `or(1, A024120(n)-A024126(n))` -/
def P846356745947782974.Spec : Prop :=
  ∀ n, P846356745947782974.a n = A060896 n

end A060896

/-! ## A060896.P2329299492314900947

`A060891(n²)`
-/

namespace A060896.P2329299492314900947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060891 (n ^ 2)

end

end A060896.P2329299492314900947

namespace A060896

/-- `A060891(n²)` -/
def P2329299492314900947.Spec : Prop :=
  ∀ n, P2329299492314900947.a n = A060896 n

/-- Found by the tactic `unfold_references`. -/
theorem P2329299492314900947.correct : P2329299492314900947.Spec := by
  intro n
  simp only [A060896, Nat.add_sub_cancel, A060896.P2329299492314900947.a, A060896.P17158006608412349935.a, A060891, A060891.P3794235143874389866.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060896

/-! ## A060896.P6987329636572735979

`or(1, A136006(n²))`
-/

namespace A060896.P6987329636572735979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A136006 (n ^ 2))

end

end A060896.P6987329636572735979

namespace A060896

/-- `or(1, A136006(n²))` -/
def P6987329636572735979.Spec : Prop :=
  ∀ n, P6987329636572735979.a n = A060896 n

end A060896

/-! ## A060896.P2389865614138699308

`A060886(n^3)`
-/

namespace A060896.P2389865614138699308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060886 (n ^ 3)

end

end A060896.P2389865614138699308

namespace A060896

/-- `A060886(n^3)` -/
def P2389865614138699308.Spec : Prop :=
  ∀ n, P2389865614138699308.a n = A060896 n

/-- Found by the tactic `unfold_references`. -/
theorem P2389865614138699308.correct : P2389865614138699308.Spec := by
  intro n
  simp only [A060896, Nat.add_sub_cancel, A060896.P2389865614138699308.a, A060896.P17158006608412349935.a, A060886, A060886.P3465628418501274115.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A060896

/-!
# A060897: Number of walks of length n on square lattice, starting at origin, staying in first and third quadrants.

The programs for A060897, there is no canonical definition to state claims against.
-/

/-! ## A060897.P18356865760000230785

`A006516(n)+A000005(A260775(n))`
-/

namespace A060897.P18356865760000230785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006516 n + A000005 (A260775 n).toNat

end

end A060897.P18356865760000230785

/-! ## A060897.P5933420938664643902

`A225545(A373125(n)+A295723(3*n+1))`
-/

namespace A060897.P5933420938664643902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225545 (A373125 n + A295723 (3 * n + 1)).toNat

end

end A060897.P5933420938664643902

/-!
# A060898: Number of walks of length n on square lattice, starting at origin, staying in first, second and third quadrants.

The programs for A060898, there is no canonical definition to state claims against.
-/

/-! ## A060898.P11861808782020710097

`A171896(A273385(n)+A052591(n))`
-/

namespace A060898.P11861808782020710097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171896 (A273385 n + A052591 n).toNat

end

end A060898.P11861808782020710097

/-! ## A060898.P5252684668265242634

`A066508(A149974(n+1))+A000124(n)-A398074(3*n+1)`
-/

namespace A060898.P5252684668265242634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066508 (A149974 (n + 1)).toNat + A000124 n - A398074 (3 * n + 1)

end

end A060898.P5252684668265242634

/-!
# A060899: Number of walks of length n on square lattice, starting at origin, staying on points with x+y >= 0.

The programs for A060899, the canonical program `A060899.P13915951409761380916` is in `Seq.B000.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A060899 has offset 0).

The definition of A060899 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 169 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A060899.P13915951409761380916

`2^n*C(n, floor(n/2))`

The canonical program, it is in `Seq.B000.C012`.
-/

namespace A060899

/-- `2^n*C(n, floor(n/2))` -/
def P13915951409761380916.Spec : Prop :=
  ∀ n, (P13915951409761380916.a n : ℤ) = A060899 n

theorem P13915951409761380916.correct : P13915951409761380916.Spec := by
  intro n
  simp only [A060899]

end A060899

/-! ## A060899.P18056406974843173292

`C(n, ceil(n/2))*2^n`
-/

namespace A060899.P18056406974843173292
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n ⌈(n : ℚ) / 2⌉.toNat * 2 ^ n

end

end A060899.P18056406974843173292

namespace A060899

/-- `C(n, ceil(n/2))*2^n` -/
def P18056406974843173292.Spec : Prop :=
  ∀ n, (P18056406974843173292.a n : ℤ) = A060899 n

end A060899

/-! ## A060899.P6314981097639592872

`∑{#}[n, C(n, #)*C(n, floor(n/2))]`
-/

namespace A060899.P6314981097639592872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose n ⌊(n : ℚ) / 2⌋.toNat

end

end A060899.P6314981097639592872

namespace A060899

/-- `∑{#}[n, C(n, #)*C(n, floor(n/2))]` -/
def P6314981097639592872.Spec : Prop :=
  ∀ n, (P6314981097639592872.a n : ℤ) = A060899 n

end A060899

/-! ## A060899.P17878915622816146194

`2*n/ceil(n/2)*a(n-1)` with `a(0)=1`
-/

namespace A060899.P17878915622816146194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℚ) / (⌈(n : ℚ) / 2⌉ : ℚ) * a (n - 1))

end

end A060899.P17878915622816146194

namespace A060899

/-- `2*n/ceil(n/2)*a(n-1)` -/
def P17878915622816146194.Spec : Prop :=
  ∀ n, P17878915622816146194.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P15481546166421277322

`2*a(n-1)*n/∑[n%2]` with `a(0)=1`
-/

namespace A060899.P15481546166421277322
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) * ((n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)))

end

end A060899.P15481546166421277322

namespace A060899

/-- `2*a(n-1)*n/∑[n%2]` -/
def P15481546166421277322.Spec : Prop :=
  ∀ n, P15481546166421277322.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P14760003326546761675

`2*n*a(n-1)/floor(∑[n]/n)` with `a(0)=1`
-/

namespace A060899.P14760003326546761675
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((n : ℚ) * (a (n - 1) / (⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (n : ℚ)⌋ : ℚ)))

end

end A060899.P14760003326546761675

namespace A060899

/-- `2*n*a(n-1)/floor(∑[n]/n)` -/
def P14760003326546761675.Spec : Prop :=
  ∀ n, P14760003326546761675.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P1530635232847507870

`2*a(n-1)*n/floor((n+1)/2)` with `a(0)=1`
-/

namespace A060899.P1530635232847507870
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) * ((n : ℚ) / (⌊(n + 1 : ℚ) / 2⌋ : ℚ))

end

end A060899.P1530635232847507870

namespace A060899

/-- `2*a(n-1)*n/floor((n+1)/2)` -/
def P1530635232847507870.Spec : Prop :=
  ∀ n, P1530635232847507870.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P17286209524065148943

`2/(1-floor(n/2)/n)*a(n-1)` with `a(0)=1`
-/

namespace A060899.P17286209524065148943
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 / (1 - (⌊(n : ℚ) / 2⌋ : ℚ) / (n : ℚ)) * a (n - 1)

end

end A060899.P17286209524065148943

namespace A060899

/-- `2/(1-floor(n/2)/n)*a(n-1)` -/
def P17286209524065148943.Spec : Prop :=
  ∀ n, P17286209524065148943.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P6281500837608314094

`((∏[2*or(1, n)/(n+1)]-2)/2+1)*2^n`
-/

namespace A060899.P6281500837608314094
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * Nat.lor 1 n : ℚ) / (n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j - 2) / 2 + 1) * (2 ^ n : ℚ)

end

end A060899.P6281500837608314094

namespace A060899

/-- `((∏[2*or(1, n)/(n+1)]-2)/2+1)*2^n` -/
def P6281500837608314094.Spec : Prop :=
  ∀ n, P6281500837608314094.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P1609569944146666452

`2^n*A001405(n)`
-/

namespace A060899.P1609569944146666452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001405 n

end

end A060899.P1609569944146666452

namespace A060899

/-- `2^n*A001405(n)` -/
def P1609569944146666452.Spec : Prop :=
  ∀ n, P1609569944146666452.a n = A060899 n

/-- Found by the tactic `unfold_references`. -/
theorem P1609569944146666452.correct : P1609569944146666452.Spec := by
  intro n
  simp only [A060899, Nat.add_sub_cancel, A060899.P1609569944146666452.a, A060899.P13915951409761380916.a, A001405, A001405.P5205018418992951678.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A060899

/-! ## A060899.P8758260075104430291

`2^n*A210736(n+1)`
-/

namespace A060899.P8758260075104430291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A210736 (n + 1)

end

end A060899.P8758260075104430291

namespace A060899

/-- `2^n*A210736(n+1)` -/
def P8758260075104430291.Spec : Prop :=
  ∀ n, P8758260075104430291.a n = A060899 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8758260075104430291.correct : P8758260075104430291.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A060899] [A060899.P8758260075104430291.a, A060899.P13915951409761380916.a] [A210736, A210736.P1250447749793702526.a, A001405, A001405.P5205018418992951678.a]

end A060899

/-! ## A060899.P10107680987276787165

`gcd(2, n+1)*A098664(n)`
-/

namespace A060899.P10107680987276787165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 (n + 1) : ℤ) * A098664 n

end

end A060899.P10107680987276787165

namespace A060899

/-- `gcd(2, n+1)*A098664(n)` -/
def P10107680987276787165.Spec : Prop :=
  ∀ n, P10107680987276787165.a n = A060899 n

end A060899

/-! ## A060899.P8546036412298209232

`2^(n-1)*A063886(n+1)`
-/

namespace A060899.P8546036412298209232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A063886 (n + 1) : ℚ)

end

end A060899.P8546036412298209232

namespace A060899

/-- `2^(n-1)*A063886(n+1)` -/
def P8546036412298209232.Spec : Prop :=
  ∀ n, P8546036412298209232.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P16625727891389012646

`2^(n-1)*A182027(n+2)`
-/

namespace A060899.P16625727891389012646
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A182027 (n + 2) : ℚ)

end

end A060899.P16625727891389012646

namespace A060899

/-- `2^(n-1)*A182027(n+2)` -/
def P16625727891389012646.Spec : Prop :=
  ∀ n, P16625727891389012646.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P5120933056855101148

`2^(n-2)*A047073(n+2)`
-/

namespace A060899.P5120933056855101148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A047073 (n + 2) : ℚ)

end

end A060899.P5120933056855101148

namespace A060899

/-- `2^(n-2)*A047073(n+2)` -/
def P5120933056855101148.Spec : Prop :=
  ∀ n, P5120933056855101148.a n = (A060899 n : ℚ)

end A060899

/-! ## A060899.P3926239552323071079

`A000034(n)*A098664(n)`
-/

namespace A060899.P3926239552323071079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A098664 n

end

end A060899.P3926239552323071079

namespace A060899

/-- `A000034(n)*A098664(n)` -/
def P3926239552323071079.Spec : Prop :=
  ∀ n, P3926239552323071079.a n = A060899 n

end A060899

/-! ## A060899.P15254829287638693012

`A060546(n)*A098660(n)`
-/

namespace A060899.P15254829287638693012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060546 n * A098660 n

end

end A060899.P15254829287638693012

namespace A060899

/-- `A060546(n)*A098660(n)` -/
def P15254829287638693012.Spec : Prop :=
  ∀ n, P15254829287638693012.a n = A060899 n

end A060899

/-! ## A060899.P15746252775856461995

`A122803(n)*A126930(n)`
-/

namespace A060899.P15746252775856461995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n * A126930 n

end

end A060899.P15746252775856461995

namespace A060899

/-- `A122803(n)*A126930(n)` -/
def P15746252775856461995.Spec : Prop :=
  ∀ n, P15746252775856461995.a n = A060899 n

end A060899

/-! ## A060899.P5011784662873514004

`A158416(n)*A240558(n)`
-/

namespace A060899.P5011784662873514004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 n * A240558 n

end

end A060899.P5011784662873514004

namespace A060899

/-- `A158416(n)*A240558(n)` -/
def P5011784662873514004.Spec : Prop :=
  ∀ n, P5011784662873514004.a n = A060899 n

end A060899

/-! ## A060899.P18209774546859836897

`lcm(A098664(n), A240558(n))`
-/

namespace A060899.P18209774546859836897
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A098664 n) (A240558 n)

end

end A060899.P18209774546859836897

namespace A060899

/-- `lcm(A098664(n), A240558(n))` -/
def P18209774546859836897.Spec : Prop :=
  ∀ n, (P18209774546859836897.a n : ℤ) = A060899 n

end A060899

