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
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C053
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
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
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
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A129000: Start with an integer (in this case, 1). First, add 5 or 8 if the integer is odd or even, respectively. Then divide by 2.

The programs for A129000, the canonical program `A129000.P7755538603161415889` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129000 has offset 1).

The definition of A129000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129000.P7755538603161415889

`ogf((1+3x+3x^2+3x^3+3x^4)/(1-x^2))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129000

/-- `ogf((1+3x+3x^2+3x^3+3x^4)/(1-x^2))` -/
def P7755538603161415889.Spec : Prop :=
  ∀ n, P7755538603161415889.a n = A129000 (n + 1)

theorem P7755538603161415889.correct : P7755538603161415889.Spec := by
  intro n
  simp only [A129000, Nat.add_sub_cancel]

end A129000

/-!
# A129001: Heights of roots in Cartan root systems for exceptional groups: A1, G2, F4, E6, E7, E8.

The programs for A129001, there is no canonical definition to state claims against.
-/

/-! ## A129001.P11956016108433630535

`A387106(A190890(n+2))`
-/

namespace A129001.P11956016108433630535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387106 (A190890 (n + 2)).toNat

end

end A129001.P11956016108433630535

/-! ## A129001.P4711083974368945675

`A331844(n)+A053838(A027375(n))`
-/

namespace A129001.P4711083974368945675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331844 n + A053838 (A027375 n).toNat

end

end A129001.P4711083974368945675

/-! ## A129001.P12386492382994803116

`A336312(A007088(2*(n+2))-A046083(n+1))`
-/

namespace A129001.P12386492382994803116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336312 (A007088 (2 * (n + 2)) - A046083 (n + 1)).toNat

end

end A129001.P12386492382994803116

/-! ## A129001.P8309147733737407054

`A304092(A291142(n)+5)`
-/

namespace A129001.P8309147733737407054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304092 (A291142 n + 5).toNat

end

end A129001.P8309147733737407054

/-! ## A129001.P13387250315511148537

`A023588(A180581(n)+(-1)^∑{e}[n+1, #])`
-/

namespace A129001.P13387250315511148537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023588 (A180581 n + (-1) ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)).toNat

end

end A129001.P13387250315511148537

/-!
# A129002: a(n) = (n^3 + n^2)*2^n.

The programs for A129002, the canonical program `A129002.P2751204566084846886` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129002 has offset 1).

The definition of A129002 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^3+(n+1)²)*2^(n+1)` (program `A129002.P2751204566084846886`, by `A129002.P2751204566084846886.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129002.P2751204566084846886

`((n+1)^3+(n+1)²)*2^(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129002

/-- `((n+1)^3+(n+1)²)*2^(n+1)` -/
def P2751204566084846886.Spec : Prop :=
  ∀ n, (P2751204566084846886.a n : ℤ) = A129002 (n + 1)

theorem P2751204566084846886.correct : P2751204566084846886.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel]

end A129002

/-! ## A129002.P16065625883313485627

`ogf((4+16x)/(1-8x+24x^2-32x^3+16x^4))`
-/

namespace A129002.P16065625883313485627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 16] [1, -8, 24, -32, 16] n

end

end A129002.P16065625883313485627

namespace A129002

/-- `ogf((4+16x)/(1-8x+24x^2-32x^3+16x^4))` -/
def P16065625883313485627.Spec : Prop :=
  ∀ n, P16065625883313485627.a n = A129002 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16065625883313485627.correct : P16065625883313485627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129002, Nat.add_sub_cancel, A129002.P16065625883313485627.a, A129002.P2751204566084846886.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129002

/-! ## A129002.P7454844240194687722

`2*(n+2)*xor(n, -1)²*2^n`
-/

namespace A129002.P7454844240194687722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 2) : ℤ) * Int.xor (n : ℤ) (-1) ^ 2 * (2 ^ n : ℤ)

end

end A129002.P7454844240194687722

namespace A129002

/-- `2*(n+2)*xor(n, -1)²*2^n` -/
def P7454844240194687722.Spec : Prop :=
  ∀ n, P7454844240194687722.a n = A129002 (n + 1)

end A129002

/-! ## A129002.P9131517799516636384

`A128789(n+1)+A007758(n+1)`
-/

namespace A129002.P9131517799516636384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128789 (n + 1) + A007758 (n + 1)

end

end A129002.P9131517799516636384

namespace A129002

/-- `A128789(n+1)+A007758(n+1)` -/
def P9131517799516636384.Spec : Prop :=
  ∀ n, P9131517799516636384.a n = A129002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9131517799516636384.correct : P9131517799516636384.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P9131517799516636384.a, A129002.P2751204566084846886.a, A007758, A007758.P17176775618145894956.a, A128789, A128789.P13129381073551512114.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P13890217701538863043

`A128796(n+1)+A119635(n+1)`
-/

namespace A129002.P13890217701538863043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128796 (n + 1) + A119635 (n + 1)

end

end A129002.P13890217701538863043

namespace A129002

/-- `A128796(n+1)+A119635(n+1)` -/
def P13890217701538863043.Spec : Prop :=
  ∀ n, P13890217701538863043.a n = A129002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13890217701538863043.correct : P13890217701538863043.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P13890217701538863043.a, A129002.P2751204566084846886.a, A119635, A119635.P9144609565879921146.a, A128796, A128796.P2345555735138113176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P9466458391027956223

`A128789(n+1)+2*A014477(n)`
-/

namespace A129002.P9466458391027956223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128789 (n + 1) + 2 * A014477 n

end

end A129002.P9466458391027956223

namespace A129002

/-- `A128789(n+1)+2*A014477(n)` -/
def P9466458391027956223.Spec : Prop :=
  ∀ n, P9466458391027956223.a n = A129002 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9466458391027956223.correct : P9466458391027956223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129002] [A129002.P9466458391027956223.a, A129002.P2751204566084846886.a] [A014477, A014477.P15801602020113746063.a, A128789, A128789.P13129381073551512114.a]

end A129002

/-! ## A129002.P17324003710095931006

`A058922(n+2)+A000096(n)*A058922(n+2)`
-/

namespace A129002.P17324003710095931006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058922 (n + 2) + A000096 n * A058922 (n + 2)

end

end A129002.P17324003710095931006

namespace A129002

/-- `A058922(n+2)+A000096(n)*A058922(n+2)` -/
def P17324003710095931006.Spec : Prop :=
  ∀ n, P17324003710095931006.a n = A129002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17324003710095931006.correct : P17324003710095931006.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P17324003710095931006.a, A129002.P2751204566084846886.a, A000096, A000096.P6925830517264718723.a, A058922, A058922.P3560394704057486784.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P11041262140985851011

`A119635(n+1)+A128960(n+1)-A128985(n+1)`
-/

namespace A129002.P11041262140985851011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119635 (n + 1) + (A128960 (n + 1) - A128985 (n + 1))

end

end A129002.P11041262140985851011

namespace A129002

/-- `A119635(n+1)+A128960(n+1)-A128985(n+1)` -/
def P11041262140985851011.Spec : Prop :=
  ∀ n, P11041262140985851011.a n = A129002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11041262140985851011.correct : P11041262140985851011.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P11041262140985851011.a, A129002.P2751204566084846886.a, A119635, A119635.P9144609565879921146.a, A128960, A128960.P17672098471833153486.a, A128985, A128985.P12184313217683518671.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P1548032560670113718

`A001787(n+1)*A001844(n+1)-A001787(n+1)`
-/

namespace A129002.P1548032560670113718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (n + 1) * A001844 (n + 1) - A001787 (n + 1)

end

end A129002.P1548032560670113718

namespace A129002

/-- `A001787(n+1)*A001844(n+1)-A001787(n+1)` -/
def P1548032560670113718.Spec : Prop :=
  ∀ n, P1548032560670113718.a n = A129002 (n + 1)

end A129002

/-! ## A129002.P10840349229894847147

`A001788(n+1)*A016813(n+1)-A001788(n+1)`
-/

namespace A129002.P10840349229894847147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001788 (n + 1) * A016813 (n + 1) - A001788 (n + 1)

end

end A129002.P10840349229894847147

namespace A129002

/-- `A001788(n+1)*A016813(n+1)-A001788(n+1)` -/
def P10840349229894847147.Spec : Prop :=
  ∀ n, P10840349229894847147.a n = A129002 (n + 1)

end A129002

/-! ## A129002.P7840545585715504590

`A000051(n+1)*A011379(n+1)-A011379(n+1)`
-/

namespace A129002.P7840545585715504590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 1) * A011379 (n + 1) - A011379 (n + 1)

end

end A129002.P7840545585715504590

namespace A129002

/-- `A000051(n+1)*A011379(n+1)-A011379(n+1)` -/
def P7840545585715504590.Spec : Prop :=
  ∀ n, P7840545585715504590.a n = A129002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7840545585715504590.correct : P7840545585715504590.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P7840545585715504590.a, A129002.P2751204566084846886.a, A000051, A000051.P14067217022188782580.a, A011379, A011379.P13170028565952122956.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P5921527424434227224

`(n+1)*A128796(n+2)/2`
-/

namespace A129002.P5921527424434227224
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A128796 (n + 2) : ℚ) / 2

end

end A129002.P5921527424434227224

namespace A129002

/-- `(n+1)*A128796(n+2)/2` -/
def P5921527424434227224.Spec : Prop :=
  ∀ n, P5921527424434227224.a n = (A129002 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5921527424434227224.correct : P5921527424434227224.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P5921527424434227224.a, A129002.P2751204566084846886.a, A128796, A128796.P2345555735138113176.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P18391109704838810712

`Δ[A036827(n)+A036800(n)]`
-/

namespace A129002.P18391109704838810712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036827 n + A036800 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129002.P18391109704838810712

namespace A129002

/-- `Δ[A036827(n)+A036800(n)]` -/
def P18391109704838810712.Spec : Prop :=
  ∀ n, P18391109704838810712.a n = A129002 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18391109704838810712.correct : P18391109704838810712.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P18391109704838810712.f1, A129002.P18391109704838810712.a, A129002.P2751204566084846886.a, A036800, A036800.P2795999232829827059.a, A036827, A036827.P11394607514665482824.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P10002795352697350557

`A128985(n+2)-A128960(n+2)/2`
-/

namespace A129002.P10002795352697350557
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128985 (n + 2) : ℚ) - (A128960 (n + 2) : ℚ) / 2

end

end A129002.P10002795352697350557

namespace A129002

/-- `A128985(n+2)-A128960(n+2)/2` -/
def P10002795352697350557.Spec : Prop :=
  ∀ n, P10002795352697350557.a n = (A129002 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10002795352697350557.correct : P10002795352697350557.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P10002795352697350557.a, A129002.P2751204566084846886.a, A128960, A128960.P17672098471833153486.a, A128985, A128985.P12184313217683518671.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P6143935631473321091

`a(n-1)*∑[n+1]/(n/2)²` with `a(0)=4`
-/

namespace A129002.P6143935631473321091
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / ((n : ℚ) / 2) ^ 2

end

end A129002.P6143935631473321091

namespace A129002

/-- `a(n-1)*∑[n+1]/(n/2)²` -/
def P6143935631473321091.Spec : Prop :=
  ∀ n, P6143935631473321091.a n = (A129002 (n + 1) : ℚ)

end A129002

/-! ## A129002.P13782834421562950459

`A129004(n+1)/A000079(n+1)`
-/

namespace A129002.P13782834421562950459
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129004 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A129002.P13782834421562950459

namespace A129002

/-- `A129004(n+1)/A000079(n+1)` -/
def P13782834421562950459.Spec : Prop :=
  ∀ n, P13782834421562950459.a n = (A129002 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13782834421562950459.correct : P13782834421562950459.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129002] [A129002.P13782834421562950459.a, A129002.P2751204566084846886.a] [A000079, A000079.P10855139691139572931.a, A129004, A129004.P16620639643151888085.a]

end A129002

/-! ## A129002.P2572562185430404528

`A006043(n)*A036289(n+1)/A000244(n)`
-/

namespace A129002.P2572562185430404528
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006043 n * A036289 (n + 1) : ℚ) / (A000244 n : ℚ)

end

end A129002.P2572562185430404528

namespace A129002

/-- `A006043(n)*A036289(n+1)/A000244(n)` -/
def P2572562185430404528.Spec : Prop :=
  ∀ n, P2572562185430404528.a n = (A129002 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2572562185430404528.correct : P2572562185430404528.Spec := by
  intro n
  simp only [A129002, Nat.add_sub_cancel, A129002.P2572562185430404528.a, A129002.P2751204566084846886.a, A000244, A000244.P17162167222172810417.a, A006043, A006043.P694516092793321870.a, A036289, A036289.P13525419631139213940.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129002

/-! ## A129002.P10735959138893638838

`A036289(n+1)*A116138(n+1)/A000244(n+1)`
-/

namespace A129002.P10735959138893638838
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036289 (n + 1) * A116138 (n + 1) : ℚ) / (A000244 (n + 1) : ℚ)

end

end A129002.P10735959138893638838

namespace A129002

/-- `A036289(n+1)*A116138(n+1)/A000244(n+1)` -/
def P10735959138893638838.Spec : Prop :=
  ∀ n, P10735959138893638838.a n = (A129002 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10735959138893638838.correct : P10735959138893638838.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129002] [A129002.P10735959138893638838.a, A129002.P2751204566084846886.a] [A000244, A000244.P17162167222172810417.a, A036289, A036289.P13525419631139213940.a, A116138, A116138.P12016771194482355886.a]

end A129002

/-!
# A129003: a(n) = (n^3 + n^2)*3^n.

The programs for A129003, the canonical program `A129003.P4245029837086348436` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129003 has offset 1).

The definition of A129003 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^3+(n+1)²)*3^(n+1)` (program `A129003.P4245029837086348436`, by `A129003.P4245029837086348436.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129003.P4245029837086348436

`((n+1)^3+(n+1)²)*3^(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129003

/-- `((n+1)^3+(n+1)²)*3^(n+1)` -/
def P4245029837086348436.Spec : Prop :=
  ∀ n, (P4245029837086348436.a n : ℤ) = A129003 (n + 1)

theorem P4245029837086348436.correct : P4245029837086348436.Spec := by
  intro n
  simp only [A129003, Nat.add_sub_cancel]

end A129003

/-! ## A129003.P6356635169139529574

`ogf((6+36x)/(1-12x+54x^2-108x^3+81x^4))`
-/

namespace A129003.P6356635169139529574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 36] [1, -12, 54, -108, 81] n

end

end A129003.P6356635169139529574

namespace A129003

/-- `ogf((6+36x)/(1-12x+54x^2-108x^3+81x^4))` -/
def P6356635169139529574.Spec : Prop :=
  ∀ n, P6356635169139529574.a n = A129003 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6356635169139529574.correct : P6356635169139529574.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129003, Nat.add_sub_cancel, A129003.P6356635169139529574.a, A129003.P4245029837086348436.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129003

/-! ## A129003.P1855107079980707894

`lcm(n+2, (n+1)²)*3^(n+1)`
-/

namespace A129003.P1855107079980707894
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 2) ((n + 1) ^ 2) * 3 ^ (n + 1)

end

end A129003.P1855107079980707894

namespace A129003

/-- `lcm(n+2, (n+1)²)*3^(n+1)` -/
def P1855107079980707894.Spec : Prop :=
  ∀ n, (P1855107079980707894.a n : ℤ) = A129003 (n + 1)

end A129003

/-! ## A129003.P11985446888839759313

`∑[A008776(n)*A144640(n+1)]`
-/

namespace A129003.P11985446888839759313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008776 n * A144640 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129003.P11985446888839759313

namespace A129003

/-- `∑[A008776(n)*A144640(n+1)]` -/
def P11985446888839759313.Spec : Prop :=
  ∀ n, P11985446888839759313.a n = A129003 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11985446888839759313.correct : P11985446888839759313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129003] [A129003.P11985446888839759313.f1, A129003.P11985446888839759313.a, A129003.P4245029837086348436.a] [A008776, A008776.P11088121667404015999.a, A144640, A144640.P2201591586984025393.a]

end A129003

/-! ## A129003.P8505470426302004888

`A128961(n+1)+A116138(n+1)`
-/

namespace A129003.P8505470426302004888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128961 (n + 1) + A116138 (n + 1)

end

end A129003.P8505470426302004888

namespace A129003

/-- `A128961(n+1)+A116138(n+1)` -/
def P8505470426302004888.Spec : Prop :=
  ∀ n, P8505470426302004888.a n = A129003 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8505470426302004888.correct : P8505470426302004888.Spec := by
  intro n
  simp only [A129003, Nat.add_sub_cancel, A129003.P8505470426302004888.a, A129003.P4245029837086348436.a, A116138, A116138.P12016771194482355886.a, A128961, A128961.P10564603461446401338.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129003

/-! ## A129003.P13629884583087818054

`A128797(n+1)+A121607(n+1)`
-/

namespace A129003.P13629884583087818054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128797 (n + 1) + A121607 (n + 1)

end

end A129003.P13629884583087818054

namespace A129003

/-- `A128797(n+1)+A121607(n+1)` -/
def P13629884583087818054.Spec : Prop :=
  ∀ n, P13629884583087818054.a n = A129003 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13629884583087818054.correct : P13629884583087818054.Spec := by
  intro n
  simp only [A129003, Nat.add_sub_cancel, A129003.P13629884583087818054.a, A129003.P4245029837086348436.a, A121607, A121607.P12777103385746461110.a, A128797, A128797.P16414781802524646076.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129003

/-! ## A129003.P13838249015931596273

`(n+1)*A128797(n+2)/3`
-/

namespace A129003.P13838249015931596273
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A128797 (n + 2) : ℚ) / 3

end

end A129003.P13838249015931596273

namespace A129003

/-- `(n+1)*A128797(n+2)/3` -/
def P13838249015931596273.Spec : Prop :=
  ∀ n, P13838249015931596273.a n = (A129003 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13838249015931596273.correct : P13838249015931596273.Spec := by
  intro n
  simp only [A129003, Nat.add_sub_cancel, A129003.P13838249015931596273.a, A129003.P4245029837086348436.a, A128797, A128797.P16414781802524646076.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129003

/-! ## A129003.P461984163923969470

`(n+2)*A062074(n+1)/(n+1)`
-/

namespace A129003.P461984163923969470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) * A062074 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A129003.P461984163923969470

namespace A129003

/-- `(n+2)*A062074(n+1)/(n+1)` -/
def P461984163923969470.Spec : Prop :=
  ∀ n, P461984163923969470.a n = (A129003 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P461984163923969470.correct : P461984163923969470.Spec := by
  intro n
  simp only [A129003, Nat.add_sub_cancel, A129003.P461984163923969470.a, A129003.P4245029837086348436.a, A062074, A062074.P4538995313456586985.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129003

/-! ## A129003.P18060618217245298899

`A129006(n+1)/Δ[A126646(n)]`
-/

namespace A129003.P18060618217245298899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129006 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A129003.P18060618217245298899

namespace A129003

/-- `A129006(n+1)/Δ[A126646(n)]` -/
def P18060618217245298899.Spec : Prop :=
  ∀ n, P18060618217245298899.a n = (A129003 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18060618217245298899.correct : P18060618217245298899.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129003] [A129003.P18060618217245298899.f1, A129003.P18060618217245298899.a, A129003.P4245029837086348436.a] [A126646, A126646.P3746310572697910447.a, A129006, A129006.P2654830530449585545.a]

end A129003

/-! ## A129003.P14519000806470229441

`A129006(n+1)/A000079(n+1)`
-/

namespace A129003.P14519000806470229441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129006 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A129003.P14519000806470229441

namespace A129003

/-- `A129006(n+1)/A000079(n+1)` -/
def P14519000806470229441.Spec : Prop :=
  ∀ n, P14519000806470229441.a n = (A129003 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14519000806470229441.correct : P14519000806470229441.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129003] [A129003.P14519000806470229441.a, A129003.P4245029837086348436.a] [A000079, A000079.P10855139691139572931.a, A129006, A129006.P2654830530449585545.a]

end A129003

/-! ## A129003.P14716826585951834142

`A007758(n+1)*A116138(n+1)/A036289(n+1)`
-/

namespace A129003.P14716826585951834142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007758 (n + 1) * A116138 (n + 1) : ℚ) / (A036289 (n + 1) : ℚ)

end

end A129003.P14716826585951834142

namespace A129003

/-- `A007758(n+1)*A116138(n+1)/A036289(n+1)` -/
def P14716826585951834142.Spec : Prop :=
  ∀ n, P14716826585951834142.a n = (A129003 (n + 1) : ℚ)

end A129003

/-! ## A129003.P3182973804495622306

`A121607(n+1)*A129002(n+1)/A119635(n+1)`
-/

namespace A129003.P3182973804495622306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121607 (n + 1) * A129002 (n + 1) : ℚ) / (A119635 (n + 1) : ℚ)

end

end A129003.P3182973804495622306

namespace A129003

/-- `A121607(n+1)*A129002(n+1)/A119635(n+1)` -/
def P3182973804495622306.Spec : Prop :=
  ∀ n, P3182973804495622306.a n = (A129003 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3182973804495622306.correct : P3182973804495622306.Spec := by
  intro n
  simp only [A129003, Nat.add_sub_cancel, A129003.P3182973804495622306.a, A129003.P4245029837086348436.a, A119635, A119635.P9144609565879921146.a, A121607, A121607.P12777103385746461110.a, A129002, A129002.P2751204566084846886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129003

/-!
# A129004: a(n) = (n^3 + n^2)*4^n.

The programs for A129004, the canonical program `A129004.P16620639643151888085` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129004 has offset 1).

The definition of A129004 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^3+(n+1)²)*4^(n+1)` (program `A129004.P16620639643151888085`, by `A129004.P16620639643151888085.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129004.P16620639643151888085

`((n+1)^3+(n+1)²)*4^(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129004

/-- `((n+1)^3+(n+1)²)*4^(n+1)` -/
def P16620639643151888085.Spec : Prop :=
  ∀ n, (P16620639643151888085.a n : ℤ) = A129004 (n + 1)

theorem P16620639643151888085.correct : P16620639643151888085.Spec := by
  intro n
  simp only [A129004, Nat.add_sub_cancel]

end A129004

/-! ## A129004.P18127490552919159489

`ogf((8+64x)/(1-16x+96x^2-256x^3+256x^4))`
-/

namespace A129004.P18127490552919159489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, 64] [1, -16, 96, -256, 256] n

end

end A129004.P18127490552919159489

namespace A129004

/-- `ogf((8+64x)/(1-16x+96x^2-256x^3+256x^4))` -/
def P18127490552919159489.Spec : Prop :=
  ∀ n, P18127490552919159489.a n = A129004 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18127490552919159489.correct : P18127490552919159489.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129004, Nat.add_sub_cancel, A129004.P18127490552919159489.a, A129004.P16620639643151888085.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129004

/-! ## A129004.P775283747151689036

`A128790(n+1)+A128782(n+1)`
-/

namespace A129004.P775283747151689036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128790 (n + 1) + A128782 (n + 1)

end

end A129004.P775283747151689036

namespace A129004

/-- `A128790(n+1)+A128782(n+1)` -/
def P775283747151689036.Spec : Prop :=
  ∀ n, P775283747151689036.a n = A129004 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P775283747151689036.correct : P775283747151689036.Spec := by
  intro n
  simp only [A129004, Nat.add_sub_cancel, A129004.P775283747151689036.a, A129004.P16620639643151888085.a, A128782, A128782.P8267303298175215525.a, A128790, A128790.P18260975557873993254.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129004

/-! ## A129004.P10890403597594970919

`A128790(n+1)+A036289(n+1)²`
-/

namespace A129004.P10890403597594970919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128790 (n + 1) + A036289 (n + 1) ^ 2

end

end A129004.P10890403597594970919

namespace A129004

/-- `A128790(n+1)+A036289(n+1)²` -/
def P10890403597594970919.Spec : Prop :=
  ∀ n, P10890403597594970919.a n = A129004 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10890403597594970919.correct : P10890403597594970919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129004] [A129004.P10890403597594970919.a, A129004.P16620639643151888085.a] [A036289, A036289.P13525419631139213940.a, A128790, A128790.P18260975557873993254.a]

end A129004

/-! ## A129004.P14619482326616711255

`A116144(n+1)+n*A116144(n+1)`
-/

namespace A129004.P14619482326616711255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116144 (n + 1) + (n : ℤ) * A116144 (n + 1)

end

end A129004.P14619482326616711255

namespace A129004

/-- `A116144(n+1)+n*A116144(n+1)` -/
def P14619482326616711255.Spec : Prop :=
  ∀ n, P14619482326616711255.a n = A129004 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14619482326616711255.correct : P14619482326616711255.Spec := by
  intro n
  simp only [A129004, Nat.add_sub_cancel, A129004.P14619482326616711255.a, A129004.P16620639643151888085.a, A116144, A116144.P18441866221327377996.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129004

/-! ## A129004.P11142932623319115045

`A001789(2*n+3)+A001789(2*(n+2))-A001792(2*n)`
-/

namespace A129004.P11142932623319115045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001789 (2 * n + 3) + (A001789 (2 * (n + 2)) - A001792 (2 * n))

end

end A129004.P11142932623319115045

namespace A129004

/-- `A001789(2*n+3)+A001789(2*(n+2))-A001792(2*n)` -/
def P11142932623319115045.Spec : Prop :=
  ∀ n, P11142932623319115045.a n = A129004 (n + 1)

end A129004

/-! ## A129004.P9944477323322486348

`Δ[∑[A128782(n)*(n+1)+1]-n]`
-/

namespace A129004.P9944477323322486348
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128782 n * (n + 1 : ℤ) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129004.P9944477323322486348

namespace A129004

/-- `Δ[∑[A128782(n)*(n+1)+1]-n]` -/
def P9944477323322486348.Spec : Prop :=
  ∀ n, P9944477323322486348.a n = A129004 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9944477323322486348.correct : P9944477323322486348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129004] [A129004.P9944477323322486348.f2, A129004.P9944477323322486348.f1, A129004.P9944477323322486348.a, A129004.P16620639643151888085.a] [A128782, A128782.P8267303298175215525.a]

end A129004

/-! ## A129004.P14738129019714371288

`A085750(2*n+5)*(n+1)²/4`
-/

namespace A129004.P14738129019714371288
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A085750 (2 * n + 5) * ((n + 1) ^ 2 : ℤ) : ℚ) / 4

end

end A129004.P14738129019714371288

namespace A129004

/-- `A085750(2*n+5)*(n+1)²/4` -/
def P14738129019714371288.Spec : Prop :=
  ∀ n, P14738129019714371288.a n = (A129004 (n + 1) : ℚ)

end A129004

/-! ## A129004.P8559694038610640896

`A176027(n+1)²-A178987(n+1)²`
-/

namespace A129004.P8559694038610640896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176027 (n + 1) ^ 2 - A178987 (n + 1) ^ 2

end

end A129004.P8559694038610640896

namespace A129004

/-- `A176027(n+1)²-A178987(n+1)²` -/
def P8559694038610640896.Spec : Prop :=
  ∀ n, P8559694038610640896.a n = A129004 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8559694038610640896.correct : P8559694038610640896.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129004] [A129004.P8559694038610640896.a, A129004.P16620639643151888085.a] [A176027, A176027.P5107042245820206540.a, A178987, A178987.P12516379404190588547.a, A001793, A001793.P3369788768665076817.a]

end A129004

/-! ## A129004.P14246001629115002438

`Δ[A196514(n)]²/(n+2)`
-/

namespace A129004.P14246001629115002438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196514 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n) ^ 2 : ℚ) / (n + 2 : ℚ)

end

end A129004.P14246001629115002438

namespace A129004

/-- `Δ[A196514(n)]²/(n+2)` -/
def P14246001629115002438.Spec : Prop :=
  ∀ n, P14246001629115002438.a n = (A129004 (n + 1) : ℚ)

end A129004

/-! ## A129004.P4646965836976421323

`A100381(n+2)²/(n+2)`
-/

namespace A129004.P4646965836976421323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100381 (n + 2) ^ 2 : ℚ) / (n + 2 : ℚ)

end

end A129004.P4646965836976421323

namespace A129004

/-- `A100381(n+2)²/(n+2)` -/
def P4646965836976421323.Spec : Prop :=
  ∀ n, P4646965836976421323.a n = (A129004 (n + 1) : ℚ)

end A129004

/-! ## A129004.P1054895775750955025

`A038208(∑[n+3])²/(n+2)`
-/

namespace A129004.P1054895775750955025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038208 (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℚ) / (n + 2 : ℚ)

end

end A129004.P1054895775750955025

namespace A129004

/-- `A038208(∑[n+3])²/(n+2)` -/
def P1054895775750955025.Spec : Prop :=
  ∀ n, P1054895775750955025.a n = (A129004 (n + 1) : ℚ)

end A129004

/-! ## A129004.P4778755951604495240

`A129008(n+1)/A000079(n+1)`
-/

namespace A129004.P4778755951604495240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129008 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A129004.P4778755951604495240

namespace A129004

/-- `A129008(n+1)/A000079(n+1)` -/
def P4778755951604495240.Spec : Prop :=
  ∀ n, P4778755951604495240.a n = (A129004 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4778755951604495240.correct : P4778755951604495240.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129004] [A129004.P4778755951604495240.a, A129004.P16620639643151888085.a] [A000079, A000079.P10855139691139572931.a, A129008, A129008.P890738851736368271.a]

end A129004

/-!
# A129005: a(n) = (n^3 + n^2)*5^n.

The programs for A129005, the canonical program `A129005.P12135094817087894389` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129005 has offset 0).

The definition of A129005 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^3+n²)*5^n` (program `A129005.P12135094817087894389`, by `A129005.P12135094817087894389.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129005.P7955628499538797887

`5^n*(1+n)*n²`
-/

namespace A129005.P7955628499538797887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n * (1 + n) * n ^ 2

end

end A129005.P7955628499538797887

namespace A129005

/-- `5^n*(1+n)*n²` -/
def P7955628499538797887.Spec : Prop :=
  ∀ n, (P7955628499538797887.a n : ℤ) = A129005 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7955628499538797887.correct : P7955628499538797887.Spec := by
  intro n
  simp only [A129005, Nat.add_sub_cancel, A129005.P7955628499538797887.a, A129005.P12135094817087894389.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A129005

/-! ## A129005.P12135094817087894389

`(n^3+n²)*5^n`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129005

/-- `(n^3+n²)*5^n` -/
def P12135094817087894389.Spec : Prop :=
  ∀ n, (P12135094817087894389.a n : ℤ) = A129005 n

theorem P12135094817087894389.correct : P12135094817087894389.Spec := by
  intro n
  simp only [A129005]

end A129005

/-! ## A129005.P8916230383939401816

`10*A081143(n+2)+100*A081143(n+1)`
-/

namespace A129005.P8916230383939401816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * A081143 (n + 2) + 100 * A081143 (n + 1)

end

end A129005.P8916230383939401816

namespace A129005

/-- `10*A081143(n+2)+100*A081143(n+1)` -/
def P8916230383939401816.Spec : Prop :=
  ∀ n, P8916230383939401816.a n = A129005 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8916230383939401816.correct : P8916230383939401816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129005] [A129005.P8916230383939401816.a, A129005.P12135094817087894389.a] [A081143, A081143.P6755850672867026893.a]

end A129005

/-! ## A129005.P11125408275546336335

`ogf((10x+100x^2)/(1-20x+150x^2-500x^3+625x^4))`
-/

namespace A129005.P11125408275546336335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 100] [1, -20, 150, -500, 625] n

end

end A129005.P11125408275546336335

namespace A129005

/-- `ogf((10x+100x^2)/(1-20x+150x^2-500x^3+625x^4))` -/
def P11125408275546336335.Spec : Prop :=
  ∀ n, P11125408275546336335.a n = A129005 n

/-- Found by the tactic `generating_function`. -/
theorem P11125408275546336335.correct : P11125408275546336335.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129005, Nat.add_sub_cancel, A129005.P11125408275546336335.a, A129005.P12135094817087894389.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129005

/-! ## A129005.P5156576024082561396

`lcm(2, 2*n*5^n*∑[n])`
-/

namespace A129005.P5156576024082561396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 (2 * n * (5 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)))

end

end A129005.P5156576024082561396

namespace A129005

/-- `lcm(2, 2*n*5^n*∑[n])` -/
def P5156576024082561396.Spec : Prop :=
  ∀ n, (P5156576024082561396.a n : ℤ) = A129005 n

end A129005

/-! ## A129005.P13909445640381479267

`∑{#}[1, n*n*5^n*C(n, #)]`
-/

namespace A129005.P13909445640381479267
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n * (n * 5 ^ n) * Nat.choose n k

end

end A129005.P13909445640381479267

namespace A129005

/-- `∑{#}[1, n*n*5^n*C(n, #)]` -/
def P13909445640381479267.Spec : Prop :=
  ∀ n, (P13909445640381479267.a n : ℤ) = A129005 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13909445640381479267.correct : P13909445640381479267.Spec := by
  sequence_tactic Tactics.keepers_merged [A129005] [A129005.P13909445640381479267.f1, A129005.P13909445640381479267.a, A129005.P12135094817087894389.a] []

end A129005

/-! ## A129005.P3034005565125966534

`n²/2*A212699(n+1)/2`
-/

namespace A129005.P3034005565125966534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / 2 * (A212699 (n + 1) : ℚ) / 2

end

end A129005.P3034005565125966534

namespace A129005

/-- `n²/2*A212699(n+1)/2` -/
def P3034005565125966534.Spec : Prop :=
  ∀ n, P3034005565125966534.a n = (A129005 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3034005565125966534.correct : P3034005565125966534.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129005] [A129005.P3034005565125966534.a, A129005.P12135094817087894389.a] [A212699, A212699.P12628470739363750558.a]

end A129005

/-! ## A129005.P4998411987535658245

`A128791(n)+A128784(n)`
-/

namespace A129005.P4998411987535658245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128791 n + A128784 n

end

end A129005.P4998411987535658245

namespace A129005

/-- `A128791(n)+A128784(n)` -/
def P4998411987535658245.Spec : Prop :=
  ∀ n, P4998411987535658245.a n = A129005 n

/-- Found by the tactic `unfold_references`. -/
theorem P4998411987535658245.correct : P4998411987535658245.Spec := by
  intro n
  simp only [A129005, Nat.add_sub_cancel, A129005.P4998411987535658245.a, A129005.P12135094817087894389.a, A128784, A128784.P7871800214283789235.a, A128791, A128791.P4585751115799897645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129005

/-! ## A129005.P17088908961405450291

`abs(A001489(n)*A116156(n))`
-/

namespace A129005.P17088908961405450291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001489 n * A116156 n|

end

end A129005.P17088908961405450291

namespace A129005

/-- `abs(A001489(n)*A116156(n))` -/
def P17088908961405450291.Spec : Prop :=
  ∀ n, P17088908961405450291.a n = A129005 n

end A129005

/-! ## A129005.P4172906509882658783

`A128791(n)+n*A036291(n)`
-/

namespace A129005.P4172906509882658783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128791 n + (n : ℤ) * A036291 n

end

end A129005.P4172906509882658783

namespace A129005

/-- `A128791(n)+n*A036291(n)` -/
def P4172906509882658783.Spec : Prop :=
  ∀ n, P4172906509882658783.a n = A129005 n

/-- Found by the tactic `unfold_references`. -/
theorem P4172906509882658783.correct : P4172906509882658783.Spec := by
  intro n
  simp only [A129005, Nat.add_sub_cancel, A129005.P4172906509882658783.a, A129005.P12135094817087894389.a, A036291, A036291.P15305288486312192511.a, A128791, A128791.P4585751115799897645.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129005

/-! ## A129005.P8833839007894907760

`A005843(n+1)*A128784(n)/2`
-/

namespace A129005.P8833839007894907760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005843 (n + 1) * A128784 n : ℚ) / 2

end

end A129005.P8833839007894907760

namespace A129005

/-- `A005843(n+1)*A128784(n)/2` -/
def P8833839007894907760.Spec : Prop :=
  ∀ n, P8833839007894907760.a n = (A129005 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8833839007894907760.correct : P8833839007894907760.Spec := by
  intro n
  simp only [A129005, Nat.add_sub_cancel, A129005.P8833839007894907760.a, A129005.P12135094817087894389.a, A005843, A005843.P3167286115683555970.a, A128784, A128784.P7871800214283789235.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129005

/-!
# A129006: a(n) = (n^3 + n^2)*6^n.

The programs for A129006, the canonical program `A129006.P2654830530449585545` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129006 has offset 1).

The definition of A129006 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^3+(n+1)²)*6^(n+1)` (program `A129006.P2654830530449585545`, by `A129006.P2654830530449585545.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129006.P2654830530449585545

`((n+1)^3+(n+1)²)*6^(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129006

/-- `((n+1)^3+(n+1)²)*6^(n+1)` -/
def P2654830530449585545.Spec : Prop :=
  ∀ n, (P2654830530449585545.a n : ℤ) = A129006 (n + 1)

theorem P2654830530449585545.correct : P2654830530449585545.Spec := by
  intro n
  simp only [A129006, Nat.add_sub_cancel]

end A129006

/-! ## A129006.P11808014533906643885

`A129003(n+1)*2^(n+2)/2`
-/

namespace A129006.P11808014533906643885
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129003 (n + 1) * (2 ^ (n + 2) : ℤ) : ℚ) / 2

end

end A129006.P11808014533906643885

namespace A129006

/-- `A129003(n+1)*2^(n+2)/2` -/
def P11808014533906643885.Spec : Prop :=
  ∀ n, P11808014533906643885.a n = (A129006 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11808014533906643885.correct : P11808014533906643885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129006] [A129006.P11808014533906643885.a, A129006.P2654830530449585545.a] [A129003, A129003.P4245029837086348436.a]

end A129006

/-! ## A129006.P2483567822772261280

`A128792(n+1)+A128785(n+1)`
-/

namespace A129006.P2483567822772261280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128792 (n + 1) + A128785 (n + 1)

end

end A129006.P2483567822772261280

namespace A129006

/-- `A128792(n+1)+A128785(n+1)` -/
def P2483567822772261280.Spec : Prop :=
  ∀ n, P2483567822772261280.a n = A129006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2483567822772261280.correct : P2483567822772261280.Spec := by
  intro n
  simp only [A129006, Nat.add_sub_cancel, A129006.P2483567822772261280.a, A129006.P2654830530449585545.a, A128785, A128785.P13046394259781789652.a, A128792, A128792.P7863353324319674705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129006

/-! ## A129006.P15743867905280744550

`lcm(A129002(1+n), A129003(n+1))`
-/

namespace A129006.P15743867905280744550
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A129002 (1 + n)) (A129003 (n + 1))

end

end A129006.P15743867905280744550

namespace A129006

/-- `lcm(A129002(1+n), A129003(n+1))` -/
def P15743867905280744550.Spec : Prop :=
  ∀ n, (P15743867905280744550.a n : ℤ) = A129006 (n + 1)

end A129006

/-! ## A129006.P11387636262172075406

`-(A001489(n+2)*A128785(n+1))`
-/

namespace A129006.P11387636262172075406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A001489 (n + 2) * A128785 (n + 1))

end

end A129006.P11387636262172075406

namespace A129006

/-- `-(A001489(n+2)*A128785(n+1))` -/
def P11387636262172075406.Spec : Prop :=
  ∀ n, P11387636262172075406.a n = A129006 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11387636262172075406.correct : P11387636262172075406.Spec := by
  intro n
  simp only [A129006, Nat.add_sub_cancel, A129006.P11387636262172075406.a, A129006.P2654830530449585545.a, A001489, A001489.P15233530513763566776.a, A128785, A128785.P13046394259781789652.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129006

/-! ## A129006.P1701127720793516892

`abs(n-(1+A116164(n+1))*n)+A116164(n+1)`
-/

namespace A129006.P1701127720793516892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n : ℤ) - (1 + A116164 (n + 1)) * (n : ℤ)| + A116164 (n + 1)

end

end A129006.P1701127720793516892

namespace A129006

/-- `abs(n-(1+A116164(n+1))*n)+A116164(n+1)` -/
def P1701127720793516892.Spec : Prop :=
  ∀ n, P1701127720793516892.a n = A129006 (n + 1)

end A129006

/-! ## A129006.P17028216436708071703

`A000051(n+1)*A129003(n+1)-A129003(n+1)`
-/

namespace A129006.P17028216436708071703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 1) * A129003 (n + 1) - A129003 (n + 1)

end

end A129006.P17028216436708071703

namespace A129006

/-- `A000051(n+1)*A129003(n+1)-A129003(n+1)` -/
def P17028216436708071703.Spec : Prop :=
  ∀ n, P17028216436708071703.a n = A129006 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17028216436708071703.correct : P17028216436708071703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129006] [A129006.P17028216436708071703.a, A129006.P2654830530449585545.a] [A000051, A000051.P14067217022188782580.a, A129003, A129003.P4245029837086348436.a]

end A129006

/-! ## A129006.P7780055225767582849

`A128043(n+1)*A129002(n+1)/A119635(n+1)`
-/

namespace A129006.P7780055225767582849
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128043 (n + 1) * A129002 (n + 1) : ℚ) / (A119635 (n + 1) : ℚ)

end

end A129006.P7780055225767582849

namespace A129006

/-- `A128043(n+1)*A129002(n+1)/A119635(n+1)` -/
def P7780055225767582849.Spec : Prop :=
  ∀ n, P7780055225767582849.a n = (A129006 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7780055225767582849.correct : P7780055225767582849.Spec := by
  intro n
  simp only [A129006, Nat.add_sub_cancel, A129006.P7780055225767582849.a, A129006.P2654830530449585545.a, A119635, A119635.P9144609565879921146.a, A128043, A128043.P14865577018167597184.a, A129002, A129002.P2751204566084846886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129006

/-! ## A129006.P16110215299306648353

`sqrt(A129004(n+1)*A129009(n+1))`
-/

namespace A129006.P16110215299306648353
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A129004 (n + 1) * A129009 (n + 1) : ℝ)

end

end A129006.P16110215299306648353

namespace A129006

/-- `sqrt(A129004(n+1)*A129009(n+1))` -/
def P16110215299306648353.Spec : Prop :=
  ∀ n, P16110215299306648353.a n = (A129006 (n + 1) : ℝ)

end A129006

/-!
# A129007: a(n) = (n^3+n^2)*7^n.

The programs for A129007, the canonical program `A129007.P367520848224931029` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129007 has offset 1).

The definition of A129007 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^3+(n+1)²)*7^(n+1)` (program `A129007.P367520848224931029`, by `A129007.P367520848224931029.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129007.P367520848224931029

`((n+1)^3+(n+1)²)*7^(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129007

/-- `((n+1)^3+(n+1)²)*7^(n+1)` -/
def P367520848224931029.Spec : Prop :=
  ∀ n, (P367520848224931029.a n : ℤ) = A129007 (n + 1)

theorem P367520848224931029.correct : P367520848224931029.Spec := by
  intro n
  simp only [A129007, Nat.add_sub_cancel]

end A129007

/-! ## A129007.P18047031755674941837

`lcm(n+2, (n+1)²)*7^(n+1)`
-/

namespace A129007.P18047031755674941837
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (n + 2) ((n + 1) ^ 2) * 7 ^ (n + 1)

end

end A129007.P18047031755674941837

namespace A129007

/-- `lcm(n+2, (n+1)²)*7^(n+1)` -/
def P18047031755674941837.Spec : Prop :=
  ∀ n, (P18047031755674941837.a n : ℤ) = A129007 (n + 1)

end A129007

/-! ## A129007.P9780598598440719476

`A128793(n+1)+A128786(n+1)`
-/

namespace A129007.P9780598598440719476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128793 (n + 1) + A128786 (n + 1)

end

end A129007.P9780598598440719476

namespace A129007

/-- `A128793(n+1)+A128786(n+1)` -/
def P9780598598440719476.Spec : Prop :=
  ∀ n, P9780598598440719476.a n = A129007 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9780598598440719476.correct : P9780598598440719476.Spec := by
  intro n
  simp only [A129007, Nat.add_sub_cancel, A129007.P9780598598440719476.a, A129007.P367520848224931029.a, A128786, A128786.P9666995029026690429.a, A128793, A128793.P3269818969368987692.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129007

/-! ## A129007.P12637209761501047441

`A116165(n+1)+A116165(n+1)*n`
-/

namespace A129007.P12637209761501047441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116165 (n + 1) + A116165 (n + 1) * (n : ℤ)

end

end A129007.P12637209761501047441

namespace A129007

/-- `A116165(n+1)+A116165(n+1)*n` -/
def P12637209761501047441.Spec : Prop :=
  ∀ n, P12637209761501047441.a n = A129007 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12637209761501047441.correct : P12637209761501047441.Spec := by
  intro n
  simp only [A129007, Nat.add_sub_cancel, A129007.P12637209761501047441.a, A129007.P367520848224931029.a, A116165, A116165.P322017445968686295.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129007

/-! ## A129007.P46662990830545631

`Δ[(n+1)*A128786(n)]+(n+1)*A128786(n)`
-/

namespace A129007.P46662990830545631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A128786 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n + 1 : ℤ) * A128786 n

end

end A129007.P46662990830545631

namespace A129007

/-- `Δ[(n+1)*A128786(n)]+(n+1)*A128786(n)` -/
def P46662990830545631.Spec : Prop :=
  ∀ n, P46662990830545631.a n = A129007 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P46662990830545631.correct : P46662990830545631.Spec := by
  intro n
  simp only [A129007, Nat.add_sub_cancel, A129007.P46662990830545631.f1, A129007.P46662990830545631.a, A129007.P367520848224931029.a, A128786, A128786.P9666995029026690429.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129007

/-!
# A129008: a(n) = (n^3 + n^2)*8^n.

The programs for A129008, the canonical program `A129008.P890738851736368271` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129008 has offset 1).

The definition of A129008 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^3+(n+1)²)*8^(n+1)` (program `A129008.P890738851736368271`, by `A129008.P890738851736368271.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129008.P890738851736368271

`((n+1)^3+(n+1)²)*8^(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129008

/-- `((n+1)^3+(n+1)²)*8^(n+1)` -/
def P890738851736368271.Spec : Prop :=
  ∀ n, (P890738851736368271.a n : ℤ) = A129008 (n + 1)

theorem P890738851736368271.correct : P890738851736368271.Spec := by
  intro n
  simp only [A129008, Nat.add_sub_cancel]

end A129008

/-! ## A129008.P4596243171358297511

`A128794(1+n)+A128787(n+1)`
-/

namespace A129008.P4596243171358297511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128794 (1 + n) + A128787 (n + 1)

end

end A129008.P4596243171358297511

namespace A129008

/-- `A128794(1+n)+A128787(n+1)` -/
def P4596243171358297511.Spec : Prop :=
  ∀ n, P4596243171358297511.a n = A129008 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4596243171358297511.correct : P4596243171358297511.Spec := by
  intro n
  simp only [A129008, Nat.add_sub_cancel, A129008.P4596243171358297511.a, A129008.P890738851736368271.a, A128787, A128787.P2077013603776167473.a, A128794, A128794.P2230672432098309614.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129008

/-! ## A129008.P17268214808959950850

`A128787(n+1)+A036289(n+1)*A128782(n+1)`
-/

namespace A129008.P17268214808959950850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128787 (n + 1) + A036289 (n + 1) * A128782 (n + 1)

end

end A129008.P17268214808959950850

namespace A129008

/-- `A128787(n+1)+A036289(n+1)*A128782(n+1)` -/
def P17268214808959950850.Spec : Prop :=
  ∀ n, P17268214808959950850.a n = A129008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17268214808959950850.correct : P17268214808959950850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129008] [A129008.P17268214808959950850.a, A129008.P890738851736368271.a] [A036289, A036289.P13525419631139213940.a, A128782, A128782.P8267303298175215525.a, A128787, A128787.P2077013603776167473.a]

end A129008

/-! ## A129008.P11992763939334697988

`A000051(n+1)*A129004(n+1)-A129004(n+1)`
-/

namespace A129008.P11992763939334697988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 (n + 1) * A129004 (n + 1) - A129004 (n + 1)

end

end A129008.P11992763939334697988

namespace A129008

/-- `A000051(n+1)*A129004(n+1)-A129004(n+1)` -/
def P11992763939334697988.Spec : Prop :=
  ∀ n, P11992763939334697988.a n = A129008 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11992763939334697988.correct : P11992763939334697988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129008] [A129008.P11992763939334697988.a, A129008.P890738851736368271.a] [A000051, A000051.P14067217022188782580.a, A129004, A129004.P16620639643151888085.a]

end A129008

/-! ## A129008.P4506166249198160589

`A129004(n+1)²/A129002(n+1)`
-/

namespace A129008.P4506166249198160589
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129004 (n + 1) ^ 2 : ℚ) / (A129002 (n + 1) : ℚ)

end

end A129008.P4506166249198160589

namespace A129008

/-- `A129004(n+1)²/A129002(n+1)` -/
def P4506166249198160589.Spec : Prop :=
  ∀ n, P4506166249198160589.a n = (A129008 (n + 1) : ℚ)

end A129008

/-! ## A129008.P4993700510686886428

`A128048(n+1)*A129002(n+1)/A119635(n+1)`
-/

namespace A129008.P4993700510686886428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128048 (n + 1) * A129002 (n + 1) : ℚ) / (A119635 (n + 1) : ℚ)

end

end A129008.P4993700510686886428

namespace A129008

/-- `A128048(n+1)*A129002(n+1)/A119635(n+1)` -/
def P4993700510686886428.Spec : Prop :=
  ∀ n, P4993700510686886428.a n = (A129008 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4993700510686886428.correct : P4993700510686886428.Spec := by
  intro n
  simp only [A129008, Nat.add_sub_cancel, A129008.P4993700510686886428.a, A129008.P890738851736368271.a, A119635, A119635.P9144609565879921146.a, A128048, A128048.P94914982982816563.a, A129002, A129002.P2751204566084846886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129008

/-!
# A129009: a(n) = (n^3 + n^2)*9^n.

The programs for A129009, the canonical program `A129009.P1493963812986752788` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129009 has offset 1).

The definition of A129009 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)^3+(n+1)²)*9^(n+1)` (program `A129009.P1493963812986752788`, by `A129009.P1493963812986752788.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129009.P1493963812986752788

`((n+1)^3+(n+1)²)*9^(n+1)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129009

/-- `((n+1)^3+(n+1)²)*9^(n+1)` -/
def P1493963812986752788.Spec : Prop :=
  ∀ n, (P1493963812986752788.a n : ℤ) = A129009 (n + 1)

theorem P1493963812986752788.correct : P1493963812986752788.Spec := by
  intro n
  simp only [A129009, Nat.add_sub_cancel]

end A129009

/-! ## A129009.P18373265181683616856

`A128969(n+1)+A116176(n+1)`
-/

namespace A129009.P18373265181683616856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128969 (n + 1) + A116176 (n + 1)

end

end A129009.P18373265181683616856

namespace A129009

/-- `A128969(n+1)+A116176(n+1)` -/
def P18373265181683616856.Spec : Prop :=
  ∀ n, P18373265181683616856.a n = A129009 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18373265181683616856.correct : P18373265181683616856.Spec := by
  intro n
  simp only [A129009, Nat.add_sub_cancel, A129009.P18373265181683616856.a, A129009.P1493963812986752788.a, A116176, A116176.P13601903676072816143.a, A128969, A128969.P5506366293102074918.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129009

/-! ## A129009.P5173372664482953869

`A128795(n+1)+A128788(n+1)`
-/

namespace A129009.P5173372664482953869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128795 (n + 1) + A128788 (n + 1)

end

end A129009.P5173372664482953869

namespace A129009

/-- `A128795(n+1)+A128788(n+1)` -/
def P5173372664482953869.Spec : Prop :=
  ∀ n, P5173372664482953869.a n = A129009 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5173372664482953869.correct : P5173372664482953869.Spec := by
  intro n
  simp only [A129009, Nat.add_sub_cancel, A129009.P5173372664482953869.a, A129009.P1493963812986752788.a, A128788, A128788.P5167137184545089802.a, A128795, A128795.P16103889940377404626.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129009

/-! ## A129009.P6818760959371808154

`A116138(n+1)²/(n+2)`
-/

namespace A129009.P6818760959371808154
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116138 (n + 1) ^ 2 : ℚ) / (n + 2 : ℚ)

end

end A129009.P6818760959371808154

namespace A129009

/-- `A116138(n+1)²/(n+2)` -/
def P6818760959371808154.Spec : Prop :=
  ∀ n, P6818760959371808154.a n = (A129009 (n + 1) : ℚ)

end A129009

/-! ## A129009.P18403893055233963507

`A128074(n+1)*A129002(n+1)/A119635(n+1)`
-/

namespace A129009.P18403893055233963507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128074 (n + 1) * A129002 (n + 1) : ℚ) / (A119635 (n + 1) : ℚ)

end

end A129009.P18403893055233963507

namespace A129009

/-- `A128074(n+1)*A129002(n+1)/A119635(n+1)` -/
def P18403893055233963507.Spec : Prop :=
  ∀ n, P18403893055233963507.a n = (A129009 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P18403893055233963507.correct : P18403893055233963507.Spec := by
  intro n
  simp only [A129009, Nat.add_sub_cancel, A129009.P18403893055233963507.a, A129009.P1493963812986752788.a, A119635, A119635.P9144609565879921146.a, A128074, A128074.P3953472624472269561.a, A129002, A129002.P2751204566084846886.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129009

/-! ## A129009.P10086421800248192902

`A129003(n+1)*A129006(n+1)/A129002(n+1)`
-/

namespace A129009.P10086421800248192902
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129003 (n + 1) * A129006 (n + 1) : ℚ) / (A129002 (n + 1) : ℚ)

end

end A129009.P10086421800248192902

namespace A129009

/-- `A129003(n+1)*A129006(n+1)/A129002(n+1)` -/
def P10086421800248192902.Spec : Prop :=
  ∀ n, P10086421800248192902.a n = (A129009 (n + 1) : ℚ)

end A129009

/-! ## A129009.P16630165270088182729

`A129006(n+1)²/A129004(n+1)`
-/

namespace A129009.P16630165270088182729
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129006 (n + 1) ^ 2 : ℚ) / (A129004 (n + 1) : ℚ)

end

end A129009.P16630165270088182729

namespace A129009

/-- `A129006(n+1)²/A129004(n+1)` -/
def P16630165270088182729.Spec : Prop :=
  ∀ n, P16630165270088182729.a n = (A129009 (n + 1) : ℚ)

end A129009

/-!
# A129011: a(n) = floor(n^(4/3)).

The programs for A129011, the canonical program `A129011.P7203217157660561188` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129011 has offset 0).

The definition of A129011 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n^(4/3))` (program `A129011.P7203217157660561188`, by `A129011.P7203217157660561188.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129011.P7203217157660561188

`floor(n^(4/3))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129011

/-- `floor(n^(4/3))` -/
def P7203217157660561188.Spec : Prop :=
  ∀ n, P7203217157660561188.a n = A129011 n

theorem P7203217157660561188.correct : P7203217157660561188.Spec := by
  intro n
  simp only [A129011]

end A129011

/-! ## A129011.P6425790299815241388

`ceil(root(A000583(n)+1, 3))-1`
-/

namespace A129011.P6425790299815241388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000583 n + 1 : ℝ) ^ (1 / (3 : ℝ))⌉ - 1

end

end A129011.P6425790299815241388

namespace A129011

/-- `ceil(root(A000583(n)+1, 3))-1` -/
def P6425790299815241388.Spec : Prop :=
  ∀ n, P6425790299815241388.a n = A129011 n

end A129011

/-! ## A129011.P15959972144174558300

`A135676(abs(1-n)+1)+n`
-/

namespace A129011.P15959972144174558300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135676 (|1 - (n : ℤ)| + 1).toNat + (n : ℤ)

end

end A129011.P15959972144174558300

namespace A129011

/-- `A135676(abs(1-n)+1)+n` -/
def P15959972144174558300.Spec : Prop :=
  ∀ n, P15959972144174558300.a n = A129011 n

end A129011

/-! ## A129011.P15737213368778801145

`ceil(root(A000290(n)²+1, 3))-1`
-/

namespace A129011.P15737213368778801145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A000290 n ^ 2 + 1 : ℝ) ^ (1 / (3 : ℝ))⌉ - 1

end

end A129011.P15737213368778801145

namespace A129011

/-- `ceil(root(A000290(n)²+1, 3))-1` -/
def P15737213368778801145.Spec : Prop :=
  ∀ n, P15737213368778801145.a n = A129011 n

end A129011

/-! ## A129011.P14691498568821950294

`A135676(A000038(n)+n)%A037165(n+1)+n`
-/

namespace A129011.P14691498568821950294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A135676 (A000038 n + (n : ℤ)).toNat) (A037165 (n + 1)) + (n : ℤ)

end

end A129011.P14691498568821950294

namespace A129011

/-- `A135676(A000038(n)+n)%A037165(n+1)+n` -/
def P14691498568821950294.Spec : Prop :=
  ∀ n, P14691498568821950294.a n = A129011 n

end A129011

/-! ## A129011.P1292760499208185004

`fp[(n+1)^(3/4)]`
-/

namespace A129011.P1292760499208185004
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((3 : ℚ) / 4 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A129011.P1292760499208185004

namespace A129011

/-- `fp[(n+1)^(3/4)]` -/
def P1292760499208185004.Spec : Prop :=
  ∀ n, (P1292760499208185004.a n : ℤ) = A129011 n

end A129011

/-! ## A129011.P12180114558611683420

`fp[n^(3/4)]-1`
-/

namespace A129011.P12180114558611683420
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) ^ ((3 : ℚ) / 4 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 : ℤ) - 1

end

end A129011.P12180114558611683420

namespace A129011

/-- `fp[n^(3/4)]-1` -/
def P12180114558611683420.Spec : Prop :=
  ∀ n, P12180114558611683420.a n = A129011 n

end A129011

/-! ## A129011.P15270450967717923023

`n+A135676(A233583(n+1))`
-/

namespace A129011.P15270450967717923023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A135676 (A233583 (n + 1)).toNat

end

end A129011.P15270450967717923023

namespace A129011

/-- `n+A135676(A233583(n+1))` -/
def P15270450967717923023.Spec : Prop :=
  ∀ n, P15270450967717923023.a n = A129011 n

end A129011

/-! ## A129011.P8189349132675531291

`A100196(n²)`
-/

namespace A129011.P8189349132675531291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (n ^ 2)

end

end A129011.P8189349132675531291

namespace A129011

/-- `A100196(n²)` -/
def P8189349132675531291.Spec : Prop :=
  ∀ n, P8189349132675531291.a n = A129011 n

end A129011

/-! ## A129011.P8183067567474983919

`A077113(n²)-1`
-/

namespace A129011.P8183067567474983919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077113 (n ^ 2) - 1

end

end A129011.P8183067567474983919

namespace A129011

/-- `A077113(n²)-1` -/
def P8183067567474983919.Spec : Prop :=
  ∀ n, P8183067567474983919.a n = A129011 n

end A129011

/-! ## A129011.P15141244899119887985

`n²-A135671(A253909(n))`
-/

namespace A129011.P15141244899119887985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - A135671 (A253909 n).toNat

end

end A129011.P15141244899119887985

namespace A129011

/-- `n²-A135671(A253909(n))` -/
def P15141244899119887985.Spec : Prop :=
  ∀ n, P15141244899119887985.a n = A129011 n

end A129011

/-! ## A129011.P2016963629140838345

`record[A100196(A056239(n+1)^2)]`
-/

namespace A129011.P2016963629140838345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100196 (A056239 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129011.P2016963629140838345

namespace A129011

/-- `record[A100196(A056239(n+1)^2)]` -/
def P2016963629140838345.Spec : Prop :=
  ∀ n, P2016963629140838345.a n = A129011 n

end A129011

/-!
# A129012: Isomer numbers for the constant-isomer series: the Kekulean even carbon series (ordinary and TRS benzenoid hydrocarbons).

The programs for A129012, there is no canonical definition to state claims against.
-/

/-! ## A129012.P14250708497549783855

`A129016(round(2*n/3))`
-/

namespace A129012.P14250708497549783855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129016 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A129012.P14250708497549783855

/-!
# A129013: A129012(3n).

The programs for A129013, there is no canonical definition to state claims against.
-/

/-! ## A129013.P12590282019044391041

`A129012(3*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129013.P12590282019044391041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129012 (3 * n)

end

end A129013.P12590282019044391041

/-! ## A129013.P18213624118828472159

`A129016(2*n)`
-/

namespace A129013.P18213624118828472159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129016 (2 * n)

end

end A129013.P18213624118828472159

/-! ## A129013.P10182035709418156504

`record[A129016(n)/(-1)^n]`
-/

namespace A129013.P10182035709418156504
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129016 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129013.P10182035709418156504

/-! ## A129013.P7869352086678113584

`record[A129016((n-1)^(n%2))]`
-/

namespace A129013.P7869352086678113584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129016 (((n : ℤ) - 1) ^ (n % 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129013.P7869352086678113584

/-!
# A129014: A129012(3n+1).

The programs for A129014, there is no canonical definition to state claims against.
-/

/-! ## A129014.P4614067869008683251

`A129012(3*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129014.P4614067869008683251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129012 (3 * n + 1)

end

end A129014.P4614067869008683251

/-! ## A129014.P5229749609969659433

`A129016(Δ[n²])`
-/

namespace A129014.P5229749609969659433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129016 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A129014.P5229749609969659433

/-! ## A129014.P1660398758700883231

`record[A129016(xor(1, n))]`
-/

namespace A129014.P1660398758700883231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129016 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129014.P1660398758700883231

/-! ## A129014.P1231695678318419445

`record[A129012(A014682(n))]`
-/

namespace A129014.P1231695678318419445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129012 (A014682 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129014.P1231695678318419445

/-!
# A129015: A129014(n) - A129013(n).

The programs for A129015, there is no canonical definition to state claims against.
-/

/-! ## A129015.P10952801612488270957

`A129014(n)-A129013(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129015.P10952801612488270957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129014 n - A129013 n

end

end A129015.P10952801612488270957

/-! ## A129015.P10652598713278090236

`record[Δ[Δ[-A129012(n)]]]`
-/

namespace A129015.P10652598713278090236
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A129012 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129015.P10652598713278090236

/-! ## A129015.P6895879798430901287

`record[Δ[-A129016(xor(1, n))]]`
-/

namespace A129015.P6895879798430901287
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A129016 (Nat.xor 1 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129015.P6895879798430901287

/-! ## A129015.P9570880703556611511

`A129014(n)-A129016(2*n)`
-/

namespace A129015.P9570880703556611511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129014 n - A129016 (2 * n)

end

end A129015.P9570880703556611511

/-!
# A129016: A129012 with the third term from each triple omitted.

The programs for A129016, there is no canonical definition to state claims against.
-/

/-! ## A129016.P13783005959847387194

`A129012(floor(3*n/2))`
-/

namespace A129016.P13783005959847387194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129012 ⌊3 * ((n : ℚ) / 2)⌋.toNat

end

end A129016.P13783005959847387194

/-!
# A129017: Isomer numbers for the constant-isomer series: the monradical, diradical, triradical, tetraradical, etc. series.

The programs for A129017, there is no canonical definition to state claims against.
-/

/-! ## A129017.P17070634735813607455

`A129021(round(2*n/3))`
-/

namespace A129017.P17070634735813607455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129021 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A129017.P17070634735813607455

/-!
# A129018: A129017(3n).

The programs for A129018, there is no canonical definition to state claims against.
-/

/-! ## A129018.P6322591462955445693

`A129017(3*n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129018.P6322591462955445693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129017 (3 * n)

end

end A129018.P6322591462955445693

/-! ## A129018.P11282703744681866854

`A129021(2*n)`
-/

namespace A129018.P11282703744681866854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129021 (2 * n)

end

end A129018.P11282703744681866854

/-! ## A129018.P6005585247026463857

`∏{e}[4^n, A129021(#)]`
-/

namespace A129018.P6005585247026463857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A129021 (Nat.factorization (f1 n) p)

end

end A129018.P6005585247026463857

/-!
# A129019: a(n) = A129017(3*n+1).

The programs for A129019, there is no canonical definition to state claims against.
-/

/-! ## A129019.P6209023517336551878

`A129017(3*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129019.P6209023517336551878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129017 (3 * n + 1)

end

end A129019.P6209023517336551878

/-! ## A129019.P17822398415275969938

`A129021(Δ[n²])`
-/

namespace A129019.P17822398415275969938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129021 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A129019.P17822398415275969938

/-! ## A129019.P6356476997704004847

`record[A129021(xor(1, n))]`
-/

namespace A129019.P6356476997704004847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129021 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129019.P6356476997704004847

/-!
# A129020: A129019(n)-A129018(n).

The programs for A129020, there is no canonical definition to state claims against.
-/

/-! ## A129020.P16780237152238680069

`A129019(n)-A129018(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129020.P16780237152238680069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129019 n - A129018 n

end

end A129020.P16780237152238680069

/-! ## A129020.P16357306420063358336

`record[Δ[Δ[-A129017(n)]]]`
-/

namespace A129020.P16357306420063358336
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A129017 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129020.P16357306420063358336

/-! ## A129020.P5280687107021932007

`A396638(n)-A116728(n+1)`
-/

namespace A129020.P5280687107021932007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396638 n - A116728 (n + 1)

end

end A129020.P5280687107021932007

/-!
# A129021: A129017 with the third term from each triple omitted.

The programs for A129021, there is no canonical definition to state claims against.
-/

/-! ## A129021.P5029976056845130502

`A129017(ceil(3*n/2))`
-/

namespace A129021.P5029976056845130502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129017 ⌈3 * ((n : ℚ) / 2)⌉.toNat

end

end A129021.P5029976056845130502

/-! ## A129021.P15685305877118069371

`∏{e}[-∏[-((2^n)%6)], A129017(#)]`
-/

namespace A129021.P15685305877118069371
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((2 ^ n % 6 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A129017 (Nat.factorization (f1 n).natAbs p)

end

end A129021.P15685305877118069371

/-!
# A129024: The first 8 values are predefined, the remaining set to a(n) = 24*prime(n).

The programs for A129024, there is no canonical definition to state claims against.
-/

/-! ## A129024.P2066820283753707269

`A006156(n)*A329509(A131451(n+1))`
-/

namespace A129024.P2066820283753707269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006156 n * A329509 (A131451 (n + 1)).toNat

end

end A129024.P2066820283753707269

/-! ## A129024.P879918674943845231

`A191414(eq[A008624(n), A080342(n+1)])`
-/

namespace A129024.P879918674943845231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080342 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191414 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A129024.P879918674943845231

/-! ## A129024.P15339724882522977977

`A139491(lt[A365661(3*n+1), A219842(n+1)])`
-/

namespace A129024.P15339724882522977977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365661 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219842 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139491 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A129024.P15339724882522977977

/-!
# A129025: The first 8 values are predefined, the remaining set to a(n) = 48*prime(n)+n+2.

The programs for A129025, there is no canonical definition to state claims against.
-/

/-! ## A129025.P6132376987417763196

`∪[A043571(A213891(2*(n+2))), A113907(n+1)]`
-/

namespace A129025.P6132376987417763196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043571 (A213891 (2 * (n + 2))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113907 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129025.P6132376987417763196

/-!
# A129026: a(n) = (1/2)*(n^4 + 11*n^3 + 53*n^2 + 97*n + 54).

The programs for A129026, there is no canonical definition to state claims against.
-/

/-! ## A129026.P3937245335081845235

`n*(n+1)*((n-1)²+8*(n-1)+27)/2`
-/

namespace A129026.P3937245335081845235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n * (n + 1) : ℤ) * (((n : ℤ) - 1) ^ 2 + 8 * ((n : ℤ) - 1) + 27) : ℚ) / 2

end

end A129026.P3937245335081845235

/-! ## A129026.P15592915158680410220

`1/2*((n-1)^4+11*(n-1)^3+53*(n-1)²+97*(n-1)+54)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129026.P15592915158680410220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (((n : ℤ) - 1) ^ 4 + 11 * ((n : ℤ) - 1) ^ 3 + 53 * ((n : ℤ) - 1) ^ 2 + 97 * ((n : ℤ) - 1) + 54 : ℚ)

end

end A129026.P15592915158680410220

/-! ## A129026.P5852435564673098471

`A083374(n+1)+3*n*∑[n+3]`
-/

namespace A129026.P5852435564673098471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083374 (n + 1) + ((3 * n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ)

end

end A129026.P5852435564673098471

/-! ## A129026.P9187047065574295552

`A000537(n)+(A000217(n+5)+5)*A000217(n)`
-/

namespace A129026.P9187047065574295552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000537 n + (A000217 (n + 5) + 5) * A000217 n

end

end A129026.P9187047065574295552

/-! ## A129026.P8430246538071165063

`n*A067728(n+1)+A000217(n)*A005563(n)`
-/

namespace A129026.P8430246538071165063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A067728 (n + 1) + A000217 n * A005563 n

end

end A129026.P8430246538071165063

/-! ## A129026.P9637626069850167599

`(A000096(n+2)+5)*(n²+n)-A002411(n)`
-/

namespace A129026.P9637626069850167599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000096 (n + 2) + 5) * (n ^ 2 + n : ℤ) - A002411 n

end

end A129026.P9637626069850167599

/-! ## A129026.P131186970627803547

`A000217(A005563(n))+∑[3*A059845(n)]`
-/

namespace A129026.P131186970627803547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A059845 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (A005563 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129026.P131186970627803547

/-!
# A129027: Odd-indexed terms of A129026.

The programs for A129027, the canonical program `A129027.P3881428370046783663` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129027 has offset 0).

The definition of A129027 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129027.P10940093872034626453

`ogf((108x+60x^2+12x^3+12x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A129027.P10940093872034626453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 108, 60, 12, 12] [1, -5, 10, -10, 5, -1] n

end

end A129027.P10940093872034626453

namespace A129027

/-- `ogf((108x+60x^2+12x^3+12x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P10940093872034626453.Spec : Prop :=
  ∀ n, P10940093872034626453.a n = A129027 n

/-- Found by the tactic `generating_function`. -/
theorem P10940093872034626453.correct : P10940093872034626453.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129027, Nat.add_sub_cancel, A129027.P10940093872034626453.a, A129027.P3881428370046783663.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129027

/-! ## A129027.P3881428370046783663

`4*n*(5+13*n+7*n²+2*n^3)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129027

/-- `4*n*(5+13*n+7*n²+2*n^3)` -/
def P3881428370046783663.Spec : Prop :=
  ∀ n, (P3881428370046783663.a n : ℤ) = A129027 n

theorem P3881428370046783663.correct : P3881428370046783663.Spec := by
  intro n
  simp only [A129027]

end A129027

/-! ## A129027.P18207057633120484228

`lcm(A008574(n), A129028(n))`
-/

namespace A129027.P18207057633120484228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008574 n) (A129028 n)

end

end A129027.P18207057633120484228

namespace A129027

/-- `lcm(A008574(n), A129028(n))` -/
def P18207057633120484228.Spec : Prop :=
  ∀ n, (P18207057633120484228.a n : ℤ) = A129027 n

end A129027

/-! ## A129027.P16184450898540984571

`A033586(n)+A003682(n+2)*A033586(n)`
-/

namespace A129027.P16184450898540984571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033586 n + A003682 (n + 2) * A033586 n

end

end A129027.P16184450898540984571

namespace A129027

/-- `A033586(n)+A003682(n+2)*A033586(n)` -/
def P16184450898540984571.Spec : Prop :=
  ∀ n, P16184450898540984571.a n = A129027 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16184450898540984571.correct : P16184450898540984571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129027] [A129027.P16184450898540984571.a, A129027.P3881428370046783663.a] [A003682, A003682.P8992013216299356380.a, A033586, A033586.P18185911393067431697.a]

end A129027

/-!
# A129028: A129027(n)/4.

The programs for A129028, the canonical program `A129028.P5400378385010260057` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129028 has offset 0).

The definition of A129028 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129028.P15041706147039839632

`ogf((27x+15x^2+3x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A129028.P15041706147039839632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 27, 15, 3, 3] [1, -5, 10, -10, 5, -1] n

end

end A129028.P15041706147039839632

namespace A129028

/-- `ogf((27x+15x^2+3x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P15041706147039839632.Spec : Prop :=
  ∀ n, P15041706147039839632.a n = A129028 n

/-- Found by the tactic `generating_function`. -/
theorem P15041706147039839632.correct : P15041706147039839632.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129028, Nat.add_sub_cancel, A129028.P15041706147039839632.a, A129028.P5400378385010260057.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A129028

/-! ## A129028.P5400378385010260057

`n*(5+13*n+7*n²+2*n^3)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129028

/-- `n*(5+13*n+7*n²+2*n^3)` -/
def P5400378385010260057.Spec : Prop :=
  ∀ n, (P5400378385010260057.a n : ℤ) = A129028 n

theorem P5400378385010260057.correct : P5400378385010260057.Spec := by
  intro n
  simp only [A129028]

end A129028

/-! ## A129028.P3335923844663409123

`A129027(n)/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129028.P3335923844663409123
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129027 n : ℚ) / 4

end

end A129028.P3335923844663409123

namespace A129028

/-- `A129027(n)/4` -/
def P3335923844663409123.Spec : Prop :=
  ∀ n, P3335923844663409123.a n = (A129028 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3335923844663409123.correct : P3335923844663409123.Spec := by
  intro n
  simp only [A129028, Nat.add_sub_cancel, A129028.P3335923844663409123.a, A129028.P5400378385010260057.a, A129027, A129027.P3881428370046783663.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129028

/-! ## A129028.P14224401285824173851

`((n+2)²-(n-1))*C(2*n+1, 2)`
-/

namespace A129028.P14224401285824173851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2 : ℤ) - ((n : ℤ) - 1)) * (Nat.choose (2 * n + 1) 2 : ℤ)

end

end A129028.P14224401285824173851

namespace A129028

/-- `((n+2)²-(n-1))*C(2*n+1, 2)` -/
def P14224401285824173851.Spec : Prop :=
  ∀ n, P14224401285824173851.a n = A129028 n

/-- Found by the tactic `unfold_references`. -/
theorem P14224401285824173851.correct : P14224401285824173851.Spec := by
  intro n
  simp only [A129028, Nat.add_sub_cancel, A129028.P14224401285824173851.a, A129028.P5400378385010260057.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A129028

/-! ## A129028.P5216885838706734885

`A000466(n)+(n+1)²*A000384(n+1)`
-/

namespace A129028.P5216885838706734885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000466 n + ((n + 1) ^ 2 : ℤ) * A000384 (n + 1)

end

end A129028.P5216885838706734885

namespace A129028

/-- `A000466(n)+(n+1)²*A000384(n+1)` -/
def P5216885838706734885.Spec : Prop :=
  ∀ n, P5216885838706734885.a n = A129028 n

/-- Found by the tactic `unfold_references`. -/
theorem P5216885838706734885.correct : P5216885838706734885.Spec := by
  intro n
  simp only [A129028, Nat.add_sub_cancel, A129028.P5216885838706734885.a, A129028.P5400378385010260057.a, A000384, A000384.P5392390561999168282.a, A000466, A000466.P5626493666969552810.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129028

/-! ## A129028.P7547268558767766041

`A000217(2*n)+A000124(n+1)*A002378(2*n)`
-/

namespace A129028.P7547268558767766041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (2 * n) + A000124 (n + 1) * A002378 (2 * n)

end

end A129028.P7547268558767766041

namespace A129028

/-- `A000217(2*n)+A000124(n+1)*A002378(2*n)` -/
def P7547268558767766041.Spec : Prop :=
  ∀ n, P7547268558767766041.a n = A129028 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7547268558767766041.correct : P7547268558767766041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129028] [A129028.P7547268558767766041.a, A129028.P5400378385010260057.a] [A000124, A000124.P675563980313077261.a, A000217, A000217.P10269402890581615239.a, A002378, A002378.P6342434596694243671.a]

end A129028

/-! ## A129028.P17239898044784872111

`A045943(2*n)+A000217(2*n)*A002378(n+1)`
-/

namespace A129028.P17239898044784872111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 (2 * n) + A000217 (2 * n) * A002378 (n + 1)

end

end A129028.P17239898044784872111

namespace A129028

/-- `A045943(2*n)+A000217(2*n)*A002378(n+1)` -/
def P17239898044784872111.Spec : Prop :=
  ∀ n, P17239898044784872111.a n = A129028 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17239898044784872111.correct : P17239898044784872111.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129028] [A129028.P17239898044784872111.a, A129028.P5400378385010260057.a] [A000217, A000217.P10269402890581615239.a, A002378, A002378.P6342434596694243671.a, A045943, A045943.P17051650107671239344.a]

end A129028

/-!
# A129029: a(n) = 8*n^4+44*n^3+106*n^2+100*n+30.

The programs for A129029, there is no canonical definition to state claims against.
-/

/-! ## A129029.P17847019578966118773

`2*n*(4*(n-1)^3+18*(n-1)²+35*(n-1)+15)`
-/

namespace A129029.P17847019578966118773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * (4 * ((n : ℤ) - 1) ^ 3 + 18 * ((n : ℤ) - 1) ^ 2 + 35 * ((n : ℤ) - 1) + 15)

end

end A129029.P17847019578966118773

/-! ## A129029.P10699070522405510706

`8*(n-1)^4+44*(n-1)^3+106*(n-1)²+100*(n-1)+30`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129029.P10699070522405510706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * ((n : ℤ) - 1) ^ 4 + 44 * ((n : ℤ) - 1) ^ 3 + 106 * ((n : ℤ) - 1) ^ 2 + 100 * ((n : ℤ) - 1) + 30

end

end A129029.P10699070522405510706

/-!
# A129030: Number of n-node triangulations of the torus S_1 in which every node has degree >= 3.

The programs for A129030, there is no canonical definition to state claims against.
-/

/-! ## A129030.P11045128836994110408

`A337250(A194658(a(n-1)))` with `a(0)=0, a(1)=1`
-/

namespace A129030.P11045128836994110408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A337250 (A194658 (a (n - 1)).toNat).toNat

end

end A129030.P11045128836994110408

/-!
# A129031: Number of n-node triangulations of the torus S_1 in which every node has degree >= 4.

The programs for A129031, there is no canonical definition to state claims against.
-/

/-! ## A129031.P15252753802273712758

`A333381(n)+A001414(A096538(n))`
-/

namespace A129031.P15252753802273712758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333381 n + A001414 (A096538 n).toNat

end

end A129031.P15252753802273712758

/-!
# A129032: Number of n-node triangulations of the torus S_1 in which every node has degree >= 5.

The programs for A129032, there is no canonical definition to state claims against.
-/

/-! ## A129032.P14095279765840694053

`A111852(A055422(n))`
-/

namespace A129032.P14095279765840694053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111852 (A055422 n).toNat

end

end A129032.P14095279765840694053

/-! ## A129032.P10176655073684926445

`round(A124591(A326346(n+1))/10)`
-/

namespace A129032.P10176655073684926445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A124591 (A326346 (n + 1)).toNat : ℚ) / 10)

end

end A129032.P10176655073684926445

/-!
# A129033: Number of n-node triangulations of the torus S_1 in which every node has degree >= 6.

The programs for A129033, the canonical program `A129033.P13034651442379249591` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129033 has offset 6).

The definition of A129033 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A003051, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A129033.P13034651442379249591

`A003051(n+6)-A131743(n+5)-2`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A129033

/-- `A003051(n+6)-A131743(n+5)-2` -/
def P13034651442379249591.Spec : Prop :=
  ∀ n, P13034651442379249591.a n = A129033 (n + 6)

theorem P13034651442379249591.correct : P13034651442379249591.Spec := by
  intro n
  simp only [A129033, Nat.add_sub_cancel]

end A129033

/-! ## A129033.P282821723151286157

`A165074(A258730(n+1))-2`
-/

namespace A129033.P282821723151286157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165074 (A258730 (n + 1)).toNat - 2

end

end A129033.P282821723151286157

namespace A129033

/-- `A165074(A258730(n+1))-2` -/
def P282821723151286157.Spec : Prop :=
  ∀ n, P282821723151286157.a n = A129033 (n + 6)

end A129033

/-!
# A129043: Number of n-node triangulations of the projective plane N_1 in which every node has degree >= 3.

The programs for A129043, there is no canonical definition to state claims against.
-/

/-! ## A129043.P7221048439303613705

`A001065(A342603(n)+A305550(n))`
-/

namespace A129043.P7221048439303613705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001065 (A342603 n + A305550 n).toNat

end

end A129043.P7221048439303613705

/-! ## A129043.P7941572467530619727

`A008624(A094388(n)*A111277(n))`
-/

namespace A129043.P7941572467530619727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A094388 n * A111277 n).toNat

end

end A129043.P7941572467530619727

/-!
# A129044: Number of n-node triangulations of the projective plane N_1 in which every node has degree >= 4.

The programs for A129044, there is no canonical definition to state claims against.
-/

/-! ## A129044.P9386940338039975382

`A002264(A324591(n)+A152718(n))`
-/

namespace A129044.P9386940338039975382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A324591 n + A152718 n).toNat

end

end A129044.P9386940338039975382

/-!
# A129045: Number of n-node triangulations of the projective plane N_1 in which every node has degree >= 5.

The programs for A129045, there is no canonical definition to state claims against.
-/

/-! ## A129045.P16574301436172532435

`floor(A134986(A107031(n))/3)`
-/

namespace A129045.P16574301436172532435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A134986 (A107031 n).toNat : ℚ) / 3⌋

end

end A129045.P16574301436172532435

/-! ## A129045.P7834472539793808422

`A394301(A215771(3+∑[n]))`
-/

namespace A129045.P7834472539793808422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394301 (A215771 (3 + ∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A129045.P7834472539793808422

/-! ## A129045.P4908681483424463365

`A167157(A001371(n+1)+2)`
-/

namespace A129045.P4908681483424463365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167157 (A001371 (n + 1) + 2).toNat

end

end A129045.P4908681483424463365

/-! ## A129045.P11811785345193983522

`A008615(∑[∏{e}[2^n, A321994(#)]])`
-/

namespace A129045.P11811785345193983522
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), A321994 (Nat.factorization (f2 n) p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A129045.P11811785345193983522

/-! ## A129045.P15353201572171458817

`A113218(A113217(n)+A065497(n))`
-/

namespace A129045.P15353201572171458817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113218 (A113217 n + A065497 n).toNat

end

end A129045.P15353201572171458817

/-!
# A129048: Number of n-node triangulations of the Klein bottle N_2 in which every node has degree >= 5.

The programs for A129048, there is no canonical definition to state claims against.
-/

/-! ## A129048.P14605628146693013845

`A252679(n+3)%A058787(A087190(3*n+4))`
-/

namespace A129048.P14605628146693013845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A252679 (n + 3)) (A058787 (A087190 (3 * n + 4)).toNat)

end

end A129048.P14605628146693013845

/-!
# A129062: T(n, k) = [x^k] Sum_{k=0..n} Stirling2(n, k)*RisingFactorial(x, k), triangle read by rows, for n >= 0 and 0 <= k <= n.

The programs for A129062, there is no canonical definition to state claims against.
-/

/-! ## A129062.P8529089115869631181

`A122354(A069770(A271703(n)))`
-/

namespace A129062.P8529089115869631181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122354 (A069770 (A271703 n).toNat).toNat

end

end A129062.P8529089115869631181

/-! ## A129062.P244040075652805631

`A271703(n)+A000122(A022115(n))`
-/

namespace A129062.P244040075652805631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271703 n + A000122 (A022115 n).toNat

end

end A129062.P244040075652805631

/-! ## A129062.P3042043450355837409

`A271703(n)+A102683(A022345(n))`
-/

namespace A129062.P3042043450355837409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271703 n + A102683 (A022345 n).toNat

end

end A129062.P3042043450355837409

/-! ## A129062.P10266463948477478418

`A241062(A113081(n))+A111184(n)`
-/

namespace A129062.P10266463948477478418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241062 (A113081 n).toNat + A111184 n

end

end A129062.P10266463948477478418

/-! ## A129062.P16354348667178138365

`A325836(A268435(n))+A271703(n)`
-/

namespace A129062.P16354348667178138365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325836 (A268435 n).toNat + A271703 n

end

end A129062.P16354348667178138365

/-!
# A129063: Third column (m=2) of triangle A129062 and second column of triangle A079641.

The programs for A129063, there is no canonical definition to state claims against.
-/

/-! ## A129063.P463889698114818085

`A129062(eq[2, col(n)])`
-/

namespace A129063.P463889698114818085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129062 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A129063.P463889698114818085

/-! ## A129063.P5667962085960903584

`A052833(n+2)/2`
-/

namespace A129063.P5667962085960903584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052833 (n + 2) : ℚ) / 2

end

end A129063.P5667962085960903584

/-! ## A129063.P13667125341416530370

`record[A129062(∑[n]+2)]`
-/

namespace A129063.P13667125341416530370
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129062 (∑ j ∈ Finset.range (n + 1), f2 j + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129063.P13667125341416530370

/-! ## A129063.P2141120877929966449

`A079641(∑[1+n]+2)`
-/

namespace A129063.P2141120877929966449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079641 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A129063.P2141120877929966449

/-! ## A129063.P975859541320525234

`(2-A000007(n))*A176277(n+1)`
-/

namespace A129063.P975859541320525234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A176277 (n + 1)

end

end A129063.P975859541320525234

/-! ## A129063.P11681656861472446336

`A129062(A340266(n+1))^A178334(n)`
-/

namespace A129063.P11681656861472446336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129062 (A340266 (n + 1)).toNat : ℚ) ^ (A178334 n : ℤ)

end

end A129063.P11681656861472446336

/-! ## A129063.P16831489634462472634

`A020639(A004275(n+1))*A176277(n+1)`
-/

namespace A129063.P16831489634462472634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A004275 (n + 1)).toNat * A176277 (n + 1)

end

end A129063.P16831489634462472634

/-! ## A129063.P3429684115312118981

`A020639(A009195(2*(n+1)))*A176277(n+1)`
-/

namespace A129063.P3429684115312118981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A009195 (2 * (n + 1))).toNat * A176277 (n + 1)

end

end A129063.P3429684115312118981

/-! ## A129063.P7025331095209934758

`A176277(n+1)+A176277(1-A000007(n)+n)`
-/

namespace A129063.P7025331095209934758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176277 (n + 1) + A176277 (1 - A000007 n + (n : ℤ)).toNat

end

end A129063.P7025331095209934758

/-!
# A129064: Fourth column (m=3) of triangle A129062 and third column of triangle A079641.

The programs for A129064, there is no canonical definition to state claims against.
-/

/-! ## A129064.P9712750689564339030

`A129062(eq[3, col(n)])`
-/

namespace A129064.P9712750689564339030
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129062 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A129064.P9712750689564339030

/-! ## A129064.P1086017681715710106

`A079641(∑[2+n]+4)`
-/

namespace A129064.P1086017681715710106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079641 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A129064.P1086017681715710106

/-! ## A129064.P6798710749682010859

`record[A129062(A198464(n+1)+5)]`
-/

namespace A129064.P6798710749682010859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129062 (A198464 (n + 1) + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129064.P6798710749682010859

/-!
# A129065: Coefficients of the v=1 member of a family of certain orthogonal polynomials.

The programs for A129065, there is no canonical definition to state claims against.
-/

/-! ## A129065.P16777586526990689057

`A048266(A330490(n+1))*A130167(n)`
-/

namespace A129065.P16777586526990689057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048266 (A330490 (n + 1)).toNat * A130167 n

end

end A129065.P16777586526990689057

/-!
# A129066: Numbers k such that k divides Fibonacci(k) with multiples of 12 excluded.

The programs for A129066, there is no canonical definition to state claims against.
-/

/-! ## A129066.P8887111428395892238

`∪[A000351(n), A049998(A248347(3*n+1))]`
-/

namespace A129066.P8887111428395892238
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000351 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049998 (A248347 (3 * n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A129066.P8887111428395892238

/-!
# A129067: Leading term in row n of triangle in A128894.

The programs for A129067, there is no canonical definition to state claims against.
-/

/-! ## A129067.P13349173872156668180

`A169929(∑[A171850(n)])`
-/

namespace A129067.P13349173872156668180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171850 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169929 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A129067.P13349173872156668180

/-! ## A129067.P14122316689046093387

`filter[A169929(n+1), A145362(#)]`
-/

namespace A129067.P14122316689046093387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169929 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145362 (f1 j).toNat = 1) n)

end

end A129067.P14122316689046093387

/-! ## A129067.P15439640838599531973

`record[lcm(A141679(n+1), A169929(n+1))]`
-/

namespace A129067.P15439640838599531973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A141679 (n + 1)) (A169929 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129067.P15439640838599531973

/-! ## A129067.P10690073109494865838

`A128894(∑[n]+1)`
-/

namespace A129067.P10690073109494865838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128894 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A129067.P10690073109494865838

/-!
# A129068: A128894[n,k] for k=1 : Coxeter numbers as defined by Bulgadaev for exceptional group sequence using critical exponent solution.

The programs for A129068, there is no canonical definition to state claims against.
-/

/-! ## A129068.P3817155644511864861

`A144677(A000115(n+1))`
-/

namespace A129068.P3817155644511864861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144677 (A000115 (n + 1)).toNat

end

end A129068.P3817155644511864861

/-!
# A129069: Numbers k such that (k-3)/2 is prime.

The programs for A129069, the canonical program `A129069.P1730810587281407252` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129069 has offset 1).

The definition of A129069 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129069.P1730810587281407252

`2*A000040(n+1)+3`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129069

/-- `2*A000040(n+1)+3` -/
def P1730810587281407252.Spec : Prop :=
  ∀ n, P1730810587281407252.a n = A129069 (n + 1)

theorem P1730810587281407252.correct : P1730810587281407252.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel]

end A129069

/-! ## A129069.P1100565225034625866

`4*p?[round(8*n/7)]/2+3`
-/

namespace A129069.P1100565225034625866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 2 + 3

end

end A129069.P1100565225034625866

namespace A129069

/-- `4*p?[round(8*n/7)]/2+3` -/
def P1100565225034625866.Spec : Prop :=
  ∀ n, P1100565225034625866.a n = (A129069 (n + 1) : ℚ)

end A129069

/-! ## A129069.P10392978023946853703

`1+A089241(1+n)`
-/

namespace A129069.P10392978023946853703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A089241 (1 + n)

end

end A129069.P10392978023946853703

namespace A129069

/-- `1+A089241(1+n)` -/
def P10392978023946853703.Spec : Prop :=
  ∀ n, P10392978023946853703.a n = A129069 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10392978023946853703.correct : P10392978023946853703.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129069] [A129069.P10392978023946853703.a, A129069.P1730810587281407252.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a]

end A129069

/-! ## A129069.P4579599430454479563

`A072055(1+n)+2`
-/

namespace A129069.P4579599430454479563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (1 + n) + 2

end

end A129069.P4579599430454479563

namespace A129069

/-- `A072055(1+n)+2` -/
def P4579599430454479563.Spec : Prop :=
  ∀ n, P4579599430454479563.a n = A129069 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4579599430454479563.correct : P4579599430454479563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129069] [A129069.P4579599430454479563.a, A129069.P1730810587281407252.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a]

end A129069

/-! ## A129069.P7504438602806121118

`A100484(1+n)+3`
-/

namespace A129069.P7504438602806121118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (1 + n) + 3

end

end A129069.P7504438602806121118

namespace A129069

/-- `A100484(1+n)+3` -/
def P7504438602806121118.Spec : Prop :=
  ∀ n, P7504438602806121118.a n = A129069 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7504438602806121118.correct : P7504438602806121118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129069] [A129069.P7504438602806121118.a, A129069.P1730810587281407252.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a]

end A129069

/-! ## A129069.P2992891189248585116

`A037168(n+1)+5`
-/

namespace A129069.P2992891189248585116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037168 (n + 1) + 5

end

end A129069.P2992891189248585116

namespace A129069

/-- `A037168(n+1)+5` -/
def P2992891189248585116.Spec : Prop :=
  ∀ n, P2992891189248585116.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2992891189248585116.correct : P2992891189248585116.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P2992891189248585116.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A037168, A037168.P225285487484933431.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P8137645832416513900

`A131426(n+1)+6`
-/

namespace A129069.P8137645832416513900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131426 (n + 1) + 6

end

end A129069.P8137645832416513900

namespace A129069

/-- `A131426(n+1)+6` -/
def P8137645832416513900.Spec : Prop :=
  ∀ n, P8137645832416513900.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8137645832416513900.correct : P8137645832416513900.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P8137645832416513900.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A131426, A131426.P1992533446428371945.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P9899534084623199094

`A140777(n+1)+7`
-/

namespace A129069.P9899534084623199094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140777 (n + 1) + 7

end

end A129069.P9899534084623199094

namespace A129069

/-- `A140777(n+1)+7` -/
def P9899534084623199094.Spec : Prop :=
  ∀ n, P9899534084623199094.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9899534084623199094.correct : P9899534084623199094.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P9899534084623199094.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A140777, A140777.P12433789027448162273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P1951063148355542782

`sqrt(A069262(n+1))+3`
-/

namespace A129069.P1951063148355542782
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A069262 (n + 1) : ℝ) + 3

end

end A129069.P1951063148355542782

namespace A129069

/-- `sqrt(A069262(n+1))+3` -/
def P1951063148355542782.Spec : Prop :=
  ∀ n, P1951063148355542782.a n = (A129069 (n + 1) : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1951063148355542782.correct : P1951063148355542782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129069] [A129069.P1951063148355542782.a, A129069.P1730810587281407252.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A069262, A069262.P1637468412186767431.a]

end A129069

/-! ## A129069.P10023417337507557835

`2*A008864(n+1)+1`
-/

namespace A129069.P10023417337507557835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008864 (n + 1) + 1

end

end A129069.P10023417337507557835

namespace A129069

/-- `2*A008864(n+1)+1` -/
def P10023417337507557835.Spec : Prop :=
  ∀ n, P10023417337507557835.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10023417337507557835.correct : P10023417337507557835.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P10023417337507557835.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P570213101056397399

`2*A028815(n+1)+1`
-/

namespace A129069.P570213101056397399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028815 (n + 1) + 1

end

end A129069.P570213101056397399

namespace A129069

/-- `2*A028815(n+1)+1` -/
def P570213101056397399.Spec : Prop :=
  ∀ n, P570213101056397399.a n = A129069 (n + 1)

end A129069

/-! ## A129069.P6135201408616349613

`2*A052147(n+1)-1`
-/

namespace A129069.P6135201408616349613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052147 (n + 1) - 1

end

end A129069.P6135201408616349613

namespace A129069

/-- `2*A052147(n+1)-1` -/
def P6135201408616349613.Spec : Prop :=
  ∀ n, P6135201408616349613.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6135201408616349613.correct : P6135201408616349613.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P6135201408616349613.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P12458153736600132074

`(A129070(n+1)+1)/2`
-/

namespace A129069.P12458153736600132074
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129070 (n + 1) + 1 : ℚ) / 2

end

end A129069.P12458153736600132074

namespace A129069

/-- `(A129070(n+1)+1)/2` -/
def P12458153736600132074.Spec : Prop :=
  ∀ n, P12458153736600132074.a n = (A129069 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12458153736600132074.correct : P12458153736600132074.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P12458153736600132074.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129070, A129070.P1599856947045960151.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P15197563977502624363

`A001749(n+1)/2+3`
-/

namespace A129069.P15197563977502624363
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001749 (n + 1) : ℚ) / 2 + 3

end

end A129069.P15197563977502624363

namespace A129069

/-- `A001749(n+1)/2+3` -/
def P15197563977502624363.Spec : Prop :=
  ∀ n, P15197563977502624363.a n = (A129069 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15197563977502624363.correct : P15197563977502624363.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P15197563977502624363.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P13072158353992207917

`ceil(sqrt(A060429(n+1)))+2`
-/

namespace A129069.P13072158353992207917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A060429 (n + 1) : ℝ)⌉ + 2

end

end A129069.P13072158353992207917

namespace A129069

/-- `ceil(sqrt(A060429(n+1)))+2` -/
def P13072158353992207917.Spec : Prop :=
  ∀ n, P13072158353992207917.a n = A129069 (n + 1)

end A129069

/-! ## A129069.P11933041142539297249

`A134591(n+1)+A020705(n)`
-/

namespace A129069.P11933041142539297249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134591 (n + 1) + A020705 n

end

end A129069.P11933041142539297249

namespace A129069

/-- `A134591(n+1)+A020705(n)` -/
def P11933041142539297249.Spec : Prop :=
  ∀ n, P11933041142539297249.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11933041142539297249.correct : P11933041142539297249.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P11933041142539297249.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020705, A020705.P1213730512334166827.a, A134591, A134591.P13784663667261059065.a, A014689, A014689.P6286543075765329050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P9815778367420460548

`A166496(n+1)+A040000(n)`
-/

namespace A129069.P9815778367420460548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166496 (n + 1) + A040000 n

end

end A129069.P9815778367420460548

namespace A129069

/-- `A166496(n+1)+A040000(n)` -/
def P9815778367420460548.Spec : Prop :=
  ∀ n, P9815778367420460548.a n = A129069 (n + 1)

end A129069

/-! ## A129069.P11131942461532168339

`A239636(n+1)+A020739(n)`
-/

namespace A129069.P11131942461532168339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239636 (n + 1) + A020739 n

end

end A129069.P11131942461532168339

namespace A129069

/-- `A239636(n+1)+A020739(n)` -/
def P11131942461532168339.Spec : Prop :=
  ∀ n, P11131942461532168339.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11131942461532168339.correct : P11131942461532168339.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P11131942461532168339.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A020739, A020739.P2210282862978748125.a, A239636, A239636.P9315992942707104834.a, A014689, A014689.P6286543075765329050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P12865644689278081197

`A052147(n+1)+A008864(n+1)`
-/

namespace A129069.P12865644689278081197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1) + A008864 (n + 1)

end

end A129069.P12865644689278081197

namespace A129069

/-- `A052147(n+1)+A008864(n+1)` -/
def P12865644689278081197.Spec : Prop :=
  ∀ n, P12865644689278081197.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12865644689278081197.correct : P12865644689278081197.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P12865644689278081197.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A052147, A052147.P15217781913070555828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-! ## A129069.P5843879183870070821

`A113935(n+1)+A000040(n+1)`
-/

namespace A129069.P5843879183870070821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) + A000040 (n + 1)

end

end A129069.P5843879183870070821

namespace A129069

/-- `A113935(n+1)+A000040(n+1)` -/
def P5843879183870070821.Spec : Prop :=
  ∀ n, P5843879183870070821.a n = A129069 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5843879183870070821.correct : P5843879183870070821.Spec := by
  intro n
  simp only [A129069, Nat.add_sub_cancel, A129069.P5843879183870070821.a, A129069.P1730810587281407252.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129069

/-!
# A129070: Numbers k such that (k-5)/4 is prime.

The programs for A129070, the canonical program `A129070.P1599856947045960151` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129070 has offset 1).

The definition of A129070 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129070.P1599856947045960151

`4*A000040(n+1)+5`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129070

/-- `4*A000040(n+1)+5` -/
def P1599856947045960151.Spec : Prop :=
  ∀ n, P1599856947045960151.a n = A129070 (n + 1)

theorem P1599856947045960151.correct : P1599856947045960151.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel]

end A129070

/-! ## A129070.P9248038007211946583

`4*p?[ceil(2/acot(n))]+5`
-/

namespace A129070.P9248038007211946583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 5

end

end A129070.P9248038007211946583

namespace A129070

/-- `4*p?[ceil(2/acot(n))]+5` -/
def P9248038007211946583.Spec : Prop :=
  ∀ n, P9248038007211946583.a n = A129070 (n + 1)

end A129070

/-! ## A129070.P16960525767214763684

`4*p?[round(8*n/7)]+5`
-/

namespace A129070.P16960525767214763684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 5

end

end A129070.P16960525767214763684

namespace A129070

/-- `4*p?[round(8*n/7)]+5` -/
def P16960525767214763684.Spec : Prop :=
  ∀ n, P16960525767214763684.a n = A129070 (n + 1)

end A129070

/-! ## A129070.P15430096101245830715

`1-xor(4*p?[round(8*n/7)], -4)`
-/

namespace A129070.P15430096101245830715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.xor (4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) (-4)

end

end A129070.P15430096101245830715

namespace A129070

/-- `1-xor(4*p?[round(8*n/7)], -4)` -/
def P15430096101245830715.Spec : Prop :=
  ∀ n, P15430096101245830715.a n = A129070 (n + 1)

end A129070

/-! ## A129070.P11771609422906581343

`A001749(1+n)+5`
-/

namespace A129070.P11771609422906581343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001749 (1 + n) + 5

end

end A129070.P11771609422906581343

namespace A129070

/-- `A001749(1+n)+5` -/
def P11771609422906581343.Spec : Prop :=
  ∀ n, P11771609422906581343.a n = A129070 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11771609422906581343.correct : P11771609422906581343.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129070] [A129070.P11771609422906581343.a, A129070.P1599856947045960151.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001749, A001749.P16106244962881767471.a]

end A129070

/-! ## A129070.P13387305086961441939

`2*A089241(n+1)+1`
-/

namespace A129070.P13387305086961441939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A089241 (n + 1) + 1

end

end A129070.P13387305086961441939

namespace A129070

/-- `2*A089241(n+1)+1` -/
def P13387305086961441939.Spec : Prop :=
  ∀ n, P13387305086961441939.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13387305086961441939.correct : P13387305086961441939.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P13387305086961441939.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P7714481210501136868

`2*A129069(n+1)-1`
-/

namespace A129070.P7714481210501136868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129069 (n + 1) - 1

end

end A129070.P7714481210501136868

namespace A129070

/-- `2*A129069(n+1)-1` -/
def P7714481210501136868.Spec : Prop :=
  ∀ n, P7714481210501136868.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7714481210501136868.correct : P7714481210501136868.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P7714481210501136868.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129069, A129069.P1730810587281407252.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P10245149669643621300

`(A129074(n+1)+1)/2`
-/

namespace A129070.P10245149669643621300
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129074 (n + 1) + 1 : ℚ) / 2

end

end A129070.P10245149669643621300

namespace A129070

/-- `(A129074(n+1)+1)/2` -/
def P10245149669643621300.Spec : Prop :=
  ∀ n, P10245149669643621300.a n = (A129070 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P10245149669643621300.correct : P10245149669643621300.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P10245149669643621300.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129074, A129074.P7178816935936618635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P15995194588311208179

`A240068(n+1)/2+1`
-/

namespace A129070.P15995194588311208179
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A240068 (n + 1) : ℚ) / 2 + 1

end

end A129070.P15995194588311208179

namespace A129070

/-- `A240068(n+1)/2+1` -/
def P15995194588311208179.Spec : Prop :=
  ∀ n, P15995194588311208179.a n = (A129070 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15995194588311208179.correct : P15995194588311208179.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P15995194588311208179.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A240068, A240068.P6814075163463490224.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P8268850393222054264

`4*A008864(n+1)+1`
-/

namespace A129070.P8268850393222054264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A008864 (n + 1) + 1

end

end A129070.P8268850393222054264

namespace A129070

/-- `4*A008864(n+1)+1` -/
def P8268850393222054264.Spec : Prop :=
  ∀ n, P8268850393222054264.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8268850393222054264.correct : P8268850393222054264.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P8268850393222054264.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P1938837429292529893

`2*A072055(n+1)+3`
-/

namespace A129070.P1938837429292529893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072055 (n + 1) + 3

end

end A129070.P1938837429292529893

namespace A129070

/-- `2*A072055(n+1)+3` -/
def P1938837429292529893.Spec : Prop :=
  ∀ n, P1938837429292529893.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1938837429292529893.correct : P1938837429292529893.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P1938837429292529893.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P5691897001082948791

`(A129072(n+1)+2)/3`
-/

namespace A129070.P5691897001082948791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129072 (n + 1) + 2 : ℚ) / 3

end

end A129070.P5691897001082948791

namespace A129070

/-- `(A129072(n+1)+2)/3` -/
def P5691897001082948791.Spec : Prop :=
  ∀ n, P5691897001082948791.a n = (A129070 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5691897001082948791.correct : P5691897001082948791.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P5691897001082948791.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129072, A129072.P1710607417791433833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P4132699997108711594

`2*A100484(n+1)+5`
-/

namespace A129070.P4132699997108711594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100484 (n + 1) + 5

end

end A129070.P4132699997108711594

namespace A129070

/-- `2*A100484(n+1)+5` -/
def P4132699997108711594.Spec : Prop :=
  ∀ n, P4132699997108711594.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4132699997108711594.correct : P4132699997108711594.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P4132699997108711594.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P2094052278005187898

`4*A052147(n+1)-3`
-/

namespace A129070.P2094052278005187898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A052147 (n + 1) - 3

end

end A129070.P2094052278005187898

namespace A129070

/-- `4*A052147(n+1)-3` -/
def P2094052278005187898.Spec : Prop :=
  ∀ n, P2094052278005187898.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2094052278005187898.correct : P2094052278005187898.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P2094052278005187898.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P14144003768644711706

`A382097(n+1)-A153480(n)`
-/

namespace A129070.P14144003768644711706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382097 (n + 1) - A153480 n

end

end A129070.P14144003768644711706

namespace A129070

/-- `A382097(n+1)-A153480(n)` -/
def P14144003768644711706.Spec : Prop :=
  ∀ n, P14144003768644711706.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14144003768644711706.correct : P14144003768644711706.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P14144003768644711706.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A153480, A153480.P7601742437354690742.a, A382097, A382097.P6504080317338827745.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P3916386238533773313

`A129075(n+1)+A008864(n+1)`
-/

namespace A129070.P3916386238533773313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129075 (n + 1) + A008864 (n + 1)

end

end A129070.P3916386238533773313

namespace A129070

/-- `A129075(n+1)+A008864(n+1)` -/
def P3916386238533773313.Spec : Prop :=
  ∀ n, P3916386238533773313.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3916386238533773313.correct : P3916386238533773313.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P3916386238533773313.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A129075, A129075.P13202692514194674557.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P2076916062411770157

`A175222(n+1)+A001748(n+1)`
-/

namespace A129070.P2076916062411770157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175222 (n + 1) + A001748 (n + 1)

end

end A129070.P2076916062411770157

namespace A129070

/-- `A175222(n+1)+A001748(n+1)` -/
def P2076916062411770157.Spec : Prop :=
  ∀ n, P2076916062411770157.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2076916062411770157.correct : P2076916062411770157.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P2076916062411770157.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a, A175222, A175222.P10933161600630644520.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P10793404802717914224

`A129069(n+1)+A089241(n+1)`
-/

namespace A129070.P10793404802717914224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129069 (n + 1) + A089241 (n + 1)

end

end A129070.P10793404802717914224

namespace A129070

/-- `A129069(n+1)+A089241(n+1)` -/
def P10793404802717914224.Spec : Prop :=
  ∀ n, P10793404802717914224.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10793404802717914224.correct : P10793404802717914224.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P10793404802717914224.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129069, A129069.P1730810587281407252.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P7284311472358364398

`A175225(n+1)+A132227(n+1)`
-/

namespace A129070.P7284311472358364398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175225 (n + 1) + A132227 (n + 1)

end

end A129070.P7284311472358364398

namespace A129070

/-- `A175225(n+1)+A132227(n+1)` -/
def P7284311472358364398.Spec : Prop :=
  ∀ n, P7284311472358364398.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7284311472358364398.correct : P7284311472358364398.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P7284311472358364398.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A132227, A132227.P15905893461630851685.a, A175225, A175225.P11130791090975499720.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-! ## A129070.P14802721988470606034

`A129071(n+1)-A089241(n+1)`
-/

namespace A129070.P14802721988470606034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129071 (n + 1) - A089241 (n + 1)

end

end A129070.P14802721988470606034

namespace A129070

/-- `A129071(n+1)-A089241(n+1)` -/
def P14802721988470606034.Spec : Prop :=
  ∀ n, P14802721988470606034.a n = A129070 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14802721988470606034.correct : P14802721988470606034.Spec := by
  intro n
  simp only [A129070, Nat.add_sub_cancel, A129070.P14802721988470606034.a, A129070.P1599856947045960151.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129071, A129071.P12117128813833994904.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129070

/-!
# A129071: Numbers k such that (k-7)/6 is prime.

The programs for A129071, the canonical program `A129071.P12117128813833994904` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129071 has offset 1).

The definition of A129071 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129071.P12117128813833994904

`6*A000040(n+1)+7`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129071

/-- `6*A000040(n+1)+7` -/
def P12117128813833994904.Spec : Prop :=
  ∀ n, P12117128813833994904.a n = A129071 (n + 1)

theorem P12117128813833994904.correct : P12117128813833994904.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel]

end A129071

/-! ## A129071.P11853236158274094013

`A138636(1+n)+7`
-/

namespace A129071.P11853236158274094013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138636 (1 + n) + 7

end

end A129071.P11853236158274094013

namespace A129071

/-- `A138636(1+n)+7` -/
def P11853236158274094013.Spec : Prop :=
  ∀ n, P11853236158274094013.a n = A129071 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11853236158274094013.correct : P11853236158274094013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129071] [A129071.P11853236158274094013.a, A129071.P12117128813833994904.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A138636, A138636.P18275506092715506513.a]

end A129071

/-! ## A129071.P17135252885123148752

`A330410(1+n)+8`
-/

namespace A129071.P17135252885123148752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330410 (1 + n) + 8

end

end A129071.P17135252885123148752

namespace A129071

/-- `A330410(1+n)+8` -/
def P17135252885123148752.Spec : Prop :=
  ∀ n, P17135252885123148752.a n = A129071 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17135252885123148752.correct : P17135252885123148752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129071] [A129071.P17135252885123148752.a, A129071.P12117128813833994904.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A330410, A330410.P2415443686084045229.a]

end A129071

/-! ## A129071.P14431072793296123520

`Δ[6*A007504(n)]+7`
-/

namespace A129071.P14431072793296123520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 7

end

end A129071.P14431072793296123520

namespace A129071

/-- `Δ[6*A007504(n)]+7` -/
def P14431072793296123520.Spec : Prop :=
  ∀ n, P14431072793296123520.a n = A129071 (n + 1)

end A129071

/-! ## A129071.P10682565570999754203

`1+3*A089241(n+1)`
-/

namespace A129071.P10682565570999754203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 3 * A089241 (n + 1)

end

end A129071.P10682565570999754203

namespace A129071

/-- `1+3*A089241(n+1)` -/
def P10682565570999754203.Spec : Prop :=
  ∀ n, P10682565570999754203.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10682565570999754203.correct : P10682565570999754203.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P10682565570999754203.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P16454765329037603670

`(A129072(n+1)+1)/2`
-/

namespace A129071.P16454765329037603670
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129072 (n + 1) + 1 : ℚ) / 2

end

end A129071.P16454765329037603670

namespace A129071

/-- `(A129072(n+1)+1)/2` -/
def P16454765329037603670.Spec : Prop :=
  ∀ n, P16454765329037603670.a n = (A129071 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P16454765329037603670.correct : P16454765329037603670.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P16454765329037603670.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129072, A129072.P1710607417791433833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P7339599379555750596

`2*A129075(n+1)-1`
-/

namespace A129071.P7339599379555750596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129075 (n + 1) - 1

end

end A129071.P7339599379555750596

namespace A129071

/-- `2*A129075(n+1)-1` -/
def P7339599379555750596.Spec : Prop :=
  ∀ n, P7339599379555750596.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7339599379555750596.correct : P7339599379555750596.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P7339599379555750596.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129075, A129075.P13202692514194674557.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P15865795363076729918

`3*A129069(n+1)-2`
-/

namespace A129071.P15865795363076729918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A129069 (n + 1) - 2

end

end A129071.P15865795363076729918

namespace A129071

/-- `3*A129069(n+1)-2` -/
def P15865795363076729918.Spec : Prop :=
  ∀ n, P15865795363076729918.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15865795363076729918.correct : P15865795363076729918.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P15865795363076729918.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129069, A129069.P1730810587281407252.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P3673718777749392079

`6*A008864(n+1)+1`
-/

namespace A129071.P3673718777749392079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A008864 (n + 1) + 1

end

end A129071.P3673718777749392079

namespace A129071

/-- `6*A008864(n+1)+1` -/
def P3673718777749392079.Spec : Prop :=
  ∀ n, P3673718777749392079.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3673718777749392079.correct : P3673718777749392079.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P3673718777749392079.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P8581159557981879479

`3*A072055(n+1)+4`
-/

namespace A129071.P8581159557981879479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A072055 (n + 1) + 4

end

end A129071.P8581159557981879479

namespace A129071

/-- `3*A072055(n+1)+4` -/
def P8581159557981879479.Spec : Prop :=
  ∀ n, P8581159557981879479.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8581159557981879479.correct : P8581159557981879479.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P8581159557981879479.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P509664564687983180

`A175223(n+1)+A001750(n+1)`
-/

namespace A129071.P509664564687983180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175223 (n + 1) + A001750 (n + 1)

end

end A129071.P509664564687983180

namespace A129071

/-- `A175223(n+1)+A001750(n+1)` -/
def P509664564687983180.Spec : Prop :=
  ∀ n, P509664564687983180.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P509664564687983180.correct : P509664564687983180.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P509664564687983180.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001750, A001750.P4133817528224649628.f1, A001750.P4133817528224649628.a, A175223, A175223.P2338184414980826064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P18094621703893209908

`A129070(n+1)+A089241(n+1)`
-/

namespace A129071.P18094621703893209908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129070 (n + 1) + A089241 (n + 1)

end

end A129071.P18094621703893209908

namespace A129071

/-- `A129070(n+1)+A089241(n+1)` -/
def P18094621703893209908.Spec : Prop :=
  ∀ n, P18094621703893209908.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18094621703893209908.correct : P18094621703893209908.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P18094621703893209908.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129070, A129070.P1599856947045960151.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P18156173382969791066

`A129073(n+1)-A008864(n+1)`
-/

namespace A129071.P18156173382969791066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129073 (n + 1) - A008864 (n + 1)

end

end A129071.P18156173382969791066

namespace A129071

/-- `A129073(n+1)-A008864(n+1)` -/
def P18156173382969791066.Spec : Prop :=
  ∀ n, P18156173382969791066.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18156173382969791066.correct : P18156173382969791066.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P18156173382969791066.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A129073, A129073.P9510338880644237870.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P16915039681894391885

`A129074(n+1)-A089241(n+1)`
-/

namespace A129071.P16915039681894391885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129074 (n + 1) - A089241 (n + 1)

end

end A129071.P16915039681894391885

namespace A129071

/-- `A129074(n+1)-A089241(n+1)` -/
def P16915039681894391885.Spec : Prop :=
  ∀ n, P16915039681894391885.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16915039681894391885.correct : P16915039681894391885.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P16915039681894391885.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129074, A129074.P7178816935936618635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P2904888950790393725

`A240068(n+1)-A072055(n+1)`
-/

namespace A129071.P2904888950790393725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240068 (n + 1) - A072055 (n + 1)

end

end A129071.P2904888950790393725

namespace A129071

/-- `A240068(n+1)-A072055(n+1)` -/
def P2904888950790393725.Spec : Prop :=
  ∀ n, P2904888950790393725.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2904888950790393725.correct : P2904888950790393725.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P2904888950790393725.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, A240068, A240068.P6814075163463490224.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P6976054659504099078

`A113935(n+1)²-A061725(n+1)`
-/

namespace A129071.P6976054659504099078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) ^ 2 - A061725 (n + 1)

end

end A129071.P6976054659504099078

namespace A129071

/-- `A113935(n+1)²-A061725(n+1)` -/
def P6976054659504099078.Spec : Prop :=
  ∀ n, P6976054659504099078.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6976054659504099078.correct : P6976054659504099078.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P6976054659504099078.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A061725, A061725.P7248628641150990420.a, A113935, A113935.P8490065931569907193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P9836287187814434240

`A129073(n+1)-(A000040(n+1)+1)`
-/

namespace A129071.P9836287187814434240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129073 (n + 1) - (A000040 (n + 1) + 1)

end

end A129071.P9836287187814434240

namespace A129071

/-- `A129073(n+1)-(A000040(n+1)+1)` -/
def P9836287187814434240.Spec : Prop :=
  ∀ n, P9836287187814434240.a n = A129071 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9836287187814434240.correct : P9836287187814434240.Spec := by
  intro n
  simp only [A129071, Nat.add_sub_cancel, A129071.P9836287187814434240.a, A129071.P12117128813833994904.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129073, A129073.P9510338880644237870.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129071

/-! ## A129071.P8596440064365983758

`record[6*A006530(n+2)+7]`
-/

namespace A129071.P8596440064365983758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A006530 (n + 2) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129071.P8596440064365983758

namespace A129071

/-- `record[6*A006530(n+2)+7]` -/
def P8596440064365983758.Spec : Prop :=
  ∀ n, P8596440064365983758.a n = A129071 (n + 1)

end A129071

/-! ## A129071.P8026466456264679279

`record[6*A020639(n+2)+7]`
-/

namespace A129071.P8026466456264679279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A020639 (n + 2) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129071.P8026466456264679279

namespace A129071

/-- `record[6*A020639(n+2)+7]` -/
def P8026466456264679279.Spec : Prop :=
  ∀ n, P8026466456264679279.a n = A129071 (n + 1)

end A129071

/-! ## A129071.P13963170977649904003

`6*p?[comp[A018252(n+1)]]+7`
-/

namespace A129071.P13963170977649904003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 7

end

end A129071.P13963170977649904003

namespace A129071

/-- `6*p?[comp[A018252(n+1)]]+7` -/
def P13963170977649904003.Spec : Prop :=
  ∀ n, (P13963170977649904003.a n : ℤ) = A129071 (n + 1)

end A129071

/-!
# A129072: Numbers k such that (k-13)/12 is prime.

The programs for A129072, the canonical program `A129072.P1710607417791433833` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129072 has offset 1).

The definition of A129072 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129072.P1710607417791433833

`12*A000040(n+1)+13`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129072

/-- `12*A000040(n+1)+13` -/
def P1710607417791433833.Spec : Prop :=
  ∀ n, P1710607417791433833.a n = A129072 (n + 1)

theorem P1710607417791433833.correct : P1710607417791433833.Spec := by
  intro n
  simp only [A129072, Nat.add_sub_cancel]

end A129072

/-! ## A129072.P2068960700296320940

`12*(p?[round(8*n/7)]+1)+1`
-/

namespace A129072.P2068960700296320940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (8 * ((n : ℚ) / 7))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1) + 1

end

end A129072.P2068960700296320940

namespace A129072

/-- `12*(p?[round(8*n/7)]+1)+1` -/
def P2068960700296320940.Spec : Prop :=
  ∀ n, P2068960700296320940.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P3209392789084118828

`Δ[12*A007504(n)]+13`
-/

namespace A129072.P3209392789084118828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 13

end

end A129072.P3209392789084118828

namespace A129072

/-- `Δ[12*A007504(n)]+13` -/
def P3209392789084118828.Spec : Prop :=
  ∀ n, P3209392789084118828.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P1743711696476117799

`2*A129071(n+1)-1`
-/

namespace A129072.P1743711696476117799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129071 (n + 1) - 1

end

end A129072.P1743711696476117799

namespace A129072

/-- `2*A129071(n+1)-1` -/
def P1743711696476117799.Spec : Prop :=
  ∀ n, P1743711696476117799.a n = A129072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1743711696476117799.correct : P1743711696476117799.Spec := by
  intro n
  simp only [A129072, Nat.add_sub_cancel, A129072.P1743711696476117799.a, A129072.P1710607417791433833.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129071, A129071.P12117128813833994904.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129072

/-! ## A129072.P12001140165014321425

`3*A129070(n+1)-2`
-/

namespace A129072.P12001140165014321425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A129070 (n + 1) - 2

end

end A129072.P12001140165014321425

namespace A129072

/-- `3*A129070(n+1)-2` -/
def P12001140165014321425.Spec : Prop :=
  ∀ n, P12001140165014321425.a n = A129072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12001140165014321425.correct : P12001140165014321425.Spec := by
  intro n
  simp only [A129072, Nat.add_sub_cancel, A129072.P12001140165014321425.a, A129072.P1710607417791433833.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129070, A129070.P1599856947045960151.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129072

/-! ## A129072.P489198880960670958

`4*A129075(n+1)-3`
-/

namespace A129072.P489198880960670958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A129075 (n + 1) - 3

end

end A129072.P489198880960670958

namespace A129072

/-- `4*A129075(n+1)-3` -/
def P489198880960670958.Spec : Prop :=
  ∀ n, P489198880960670958.a n = A129072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P489198880960670958.correct : P489198880960670958.Spec := by
  intro n
  simp only [A129072, Nat.add_sub_cancel, A129072.P489198880960670958.a, A129072.P1710607417791433833.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129075, A129075.P13202692514194674557.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129072

/-! ## A129072.P10934461980318273102

`2*(A138636(n+1)+7)-1`
-/

namespace A129072.P10934461980318273102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A138636 (n + 1) + 7) - 1

end

end A129072.P10934461980318273102

namespace A129072

/-- `2*(A138636(n+1)+7)-1` -/
def P10934461980318273102.Spec : Prop :=
  ∀ n, P10934461980318273102.a n = A129072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10934461980318273102.correct : P10934461980318273102.Spec := by
  intro n
  simp only [A129072, Nat.add_sub_cancel, A129072.P10934461980318273102.a, A129072.P1710607417791433833.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A138636, A138636.P18275506092715506513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129072

/-! ## A129072.P7936223250017919340

`A240068(n+1)+A129070(n+1)`
-/

namespace A129072.P7936223250017919340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240068 (n + 1) + A129070 (n + 1)

end

end A129072.P7936223250017919340

namespace A129072

/-- `A240068(n+1)+A129070(n+1)` -/
def P7936223250017919340.Spec : Prop :=
  ∀ n, P7936223250017919340.a n = A129072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7936223250017919340.correct : P7936223250017919340.Spec := by
  intro n
  simp only [A129072, Nat.add_sub_cancel, A129072.P7936223250017919340.a, A129072.P1710607417791433833.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129070, A129070.P1599856947045960151.a, A240068, A240068.P6814075163463490224.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129072

/-! ## A129072.P9782466189573540738

`A129074(n+1)+2*A089241(n+1)`
-/

namespace A129072.P9782466189573540738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129074 (n + 1) + 2 * A089241 (n + 1)

end

end A129072.P9782466189573540738

namespace A129072

/-- `A129074(n+1)+2*A089241(n+1)` -/
def P9782466189573540738.Spec : Prop :=
  ∀ n, P9782466189573540738.a n = A129072 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9782466189573540738.correct : P9782466189573540738.Spec := by
  intro n
  simp only [A129072, Nat.add_sub_cancel, A129072.P9782466189573540738.a, A129072.P1710607417791433833.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129074, A129074.P7178816935936618635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129072

/-! ## A129072.P10302747504456714604

`3*(4*p?[abs(xor(n, -2))]+5)-2`
-/

namespace A129072.P10302747504456714604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (4 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 5) - 2

end

end A129072.P10302747504456714604

namespace A129072

/-- `3*(4*p?[abs(xor(n, -2))]+5)-2` -/
def P10302747504456714604.Spec : Prop :=
  ∀ n, P10302747504456714604.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P15254686795670536070

`record[12*A162753(n)]+13`
-/

namespace A129072.P15254686795670536070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A162753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 13

end

end A129072.P15254686795670536070

namespace A129072

/-- `record[12*A162753(n)]+13` -/
def P15254686795670536070.Spec : Prop :=
  ∀ n, P15254686795670536070.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P14314864299961626983

`A003959(A138636(n+1))+1`
-/

namespace A129072.P14314864299961626983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003959 (A138636 (n + 1)).toNat + 1

end

end A129072.P14314864299961626983

namespace A129072

/-- `A003959(A138636(n+1))+1` -/
def P14314864299961626983.Spec : Prop :=
  ∀ n, P14314864299961626983.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P8216668095780439276

`A017533(A008864(n+1))`
-/

namespace A129072.P8216668095780439276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017533 (A008864 (n + 1)).toNat

end

end A129072.P8216668095780439276

namespace A129072

/-- `A017533(A008864(n+1))` -/
def P8216668095780439276.Spec : Prop :=
  ∀ n, P8216668095780439276.a n = A129072 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8216668095780439276.correct : P8216668095780439276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129072] [A129072.P8216668095780439276.a, A129072.P1710607417791433833.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A017533, A017533.P146508076441825746.a]

end A129072

/-! ## A129072.P15071162121458224561

`A016921(A089241(n+1))`
-/

namespace A129072.P15071162121458224561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016921 (A089241 (n + 1)).toNat

end

end A129072.P15071162121458224561

namespace A129072

/-- `A016921(A089241(n+1))` -/
def P15071162121458224561.Spec : Prop :=
  ∀ n, P15071162121458224561.a n = A129072 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15071162121458224561.correct : P15071162121458224561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129072] [A129072.P15071162121458224561.a, A129072.P1710607417791433833.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A016921, A016921.P18318603358862595186.a, A089241, A089241.P14705987553220613803.a]

end A129072

/-! ## A129072.P2782384272968757688

`A087445(A129069(n+1))`
-/

namespace A129072.P2782384272968757688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087445 (A129069 (n + 1)).toNat

end

end A129072.P2782384272968757688

namespace A129072

/-- `A087445(A129069(n+1))` -/
def P2782384272968757688.Spec : Prop :=
  ∀ n, P2782384272968757688.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P17023118403712674013

`A056530(A129075(n+1))`
-/

namespace A129072.P17023118403712674013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056530 (A129075 (n + 1)).toNat

end

end A129072.P17023118403712674013

namespace A129072

/-- `A056530(A129075(n+1))` -/
def P17023118403712674013.Spec : Prop :=
  ∀ n, P17023118403712674013.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P1725847257112919233

`A007310(A129070(n+1))`
-/

namespace A129072.P1725847257112919233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (A129070 (n + 1)).toNat

end

end A129072.P1725847257112919233

namespace A129072

/-- `A007310(A129070(n+1))` -/
def P1725847257112919233.Spec : Prop :=
  ∀ n, P1725847257112919233.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P908426678136360716

`A060565(A240068(n+1))`
-/

namespace A129072.P908426678136360716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060565 (A240068 (n + 1)).toNat

end

end A129072.P908426678136360716

namespace A129072

/-- `A060565(A240068(n+1))` -/
def P908426678136360716.Spec : Prop :=
  ∀ n, P908426678136360716.a n = A129072 (n + 1)

end A129072

/-! ## A129072.P16795975996359783471

`A004273(A129071(n+1))`
-/

namespace A129072.P16795975996359783471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A129071 (n + 1)).toNat

end

end A129072.P16795975996359783471

namespace A129072

/-- `A004273(A129071(n+1))` -/
def P16795975996359783471.Spec : Prop :=
  ∀ n, P16795975996359783471.a n = A129072 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16795975996359783471.correct : P16795975996359783471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129072] [A129072.P16795975996359783471.a, A129072.P1710607417791433833.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A004273, A004273.P9524693812682207658.a, A129071, A129071.P12117128813833994904.a]

end A129072

/-! ## A129072.P11989233745010878123

`A005818(A005818(A112414(A040976(n+1))))`
-/

namespace A129072.P11989233745010878123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005818 (A005818 (A112414 (A040976 (n + 1)).toNat).toNat).toNat

end

end A129072.P11989233745010878123

namespace A129072

/-- `A005818(A005818(A112414(A040976(n+1))))` -/
def P11989233745010878123.Spec : Prop :=
  ∀ n, P11989233745010878123.a n = A129072 (n + 1)

end A129072

/-!
# A129073: Numbers k such that (k-8)/7 is prime.

The programs for A129073, the canonical program `A129073.P9510338880644237870` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129073 has offset 1).

The definition of A129073 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129073.P9510338880644237870

`7*A000040(n+1)+8`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129073

/-- `7*A000040(n+1)+8` -/
def P9510338880644237870.Spec : Prop :=
  ∀ n, P9510338880644237870.a n = A129073 (n + 1)

theorem P9510338880644237870.correct : P9510338880644237870.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel]

end A129073

/-! ## A129073.P11317563527415911696

`7*p?[ceil(2/acot(n))]+8`
-/

namespace A129073.P11317563527415911696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (n : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 8

end

end A129073.P11317563527415911696

namespace A129073

/-- `7*p?[ceil(2/acot(n))]+8` -/
def P11317563527415911696.Spec : Prop :=
  ∀ n, P11317563527415911696.a n = A129073 (n + 1)

end A129073

/-! ## A129073.P8780162588366348474

`A272470(n+1)+8`
-/

namespace A129073.P8780162588366348474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272470 (n + 1) + 8

end

end A129073.P8780162588366348474

namespace A129073

/-- `A272470(n+1)+8` -/
def P8780162588366348474.Spec : Prop :=
  ∀ n, P8780162588366348474.a n = A129073 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8780162588366348474.correct : P8780162588366348474.Spec := by
  sequence_tactic Tactics.offset_window_closers [A129073] [A129073.P8780162588366348474.a, A129073.P9510338880644237870.a] []

end A129073

/-! ## A129073.P16580775792344145742

`Δ[7*A007504(n)]+8`
-/

namespace A129073.P16580775792344145742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 8

end

end A129073.P16580775792344145742

namespace A129073

/-- `Δ[7*A007504(n)]+8` -/
def P16580775792344145742.Spec : Prop :=
  ∀ n, P16580775792344145742.a n = A129073 (n + 1)

end A129073

/-! ## A129073.P17736842117029644714

`A129071(n+1)+A008864(n+1)`
-/

namespace A129073.P17736842117029644714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129071 (n + 1) + A008864 (n + 1)

end

end A129073.P17736842117029644714

namespace A129073

/-- `A129071(n+1)+A008864(n+1)` -/
def P17736842117029644714.Spec : Prop :=
  ∀ n, P17736842117029644714.a n = A129073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17736842117029644714.correct : P17736842117029644714.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P17736842117029644714.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A129071, A129071.P12117128813833994904.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P9631909349261250565

`A175224(n+1)+A138636(n+1)`
-/

namespace A129073.P9631909349261250565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1) + A138636 (n + 1)

end

end A129073.P9631909349261250565

namespace A129073

/-- `A175224(n+1)+A138636(n+1)` -/
def P9631909349261250565.Spec : Prop :=
  ∀ n, P9631909349261250565.a n = A129073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9631909349261250565.correct : P9631909349261250565.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P9631909349261250565.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A138636, A138636.P18275506092715506513.a, A175224, A175224.P1386793928636688251.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P10893908088890307888

`A330410(n+1)+A140353(n+1)`
-/

namespace A129073.P10893908088890307888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330410 (n + 1) + A140353 (n + 1)

end

end A129073.P10893908088890307888

namespace A129073

/-- `A330410(n+1)+A140353(n+1)` -/
def P10893908088890307888.Spec : Prop :=
  ∀ n, P10893908088890307888.a n = A129073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10893908088890307888.correct : P10893908088890307888.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P10893908088890307888.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A140353, A140353.P3819678062006389091.a, A330410, A330410.P2415443686084045229.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P2533474195259455663

`A129074(n+1)-A008864(n+1)`
-/

namespace A129073.P2533474195259455663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129074 (n + 1) - A008864 (n + 1)

end

end A129073.P2533474195259455663

namespace A129073

/-- `A129074(n+1)-A008864(n+1)` -/
def P2533474195259455663.Spec : Prop :=
  ∀ n, P2533474195259455663.a n = A129073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2533474195259455663.correct : P2533474195259455663.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P2533474195259455663.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A129074, A129074.P7178816935936618635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P1968694698051737868

`A240068(n+1)-A000040(n+1)`
-/

namespace A129073.P1968694698051737868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240068 (n + 1) - A000040 (n + 1)

end

end A129073.P1968694698051737868

namespace A129073

/-- `A240068(n+1)-A000040(n+1)` -/
def P1968694698051737868.Spec : Prop :=
  ∀ n, P1968694698051737868.a n = A129073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1968694698051737868.correct : P1968694698051737868.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P1968694698051737868.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A240068, A240068.P6814075163463490224.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P249984214496241693

`A113935(n+1)²-A119959(n+1)`
-/

namespace A129073.P249984214496241693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) ^ 2 - A119959 (n + 1)

end

end A129073.P249984214496241693

namespace A129073

/-- `A113935(n+1)²-A119959(n+1)` -/
def P249984214496241693.Spec : Prop :=
  ∀ n, P249984214496241693.a n = A129073 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P249984214496241693.correct : P249984214496241693.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129073] [A129073.P249984214496241693.a, A129073.P9510338880644237870.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a, A119959, A119959.P4281055522414307694.a, A002061, A002061.P13016590216674735232.a]

end A129073

/-! ## A129073.P968450869644710685

`A129071(n+1)+A089241(n+1)/2`
-/

namespace A129073.P968450869644710685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129071 (n + 1) : ℚ) + (A089241 (n + 1) : ℚ) / 2

end

end A129073.P968450869644710685

namespace A129073

/-- `A129071(n+1)+A089241(n+1)/2` -/
def P968450869644710685.Spec : Prop :=
  ∀ n, P968450869644710685.a n = (A129073 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P968450869644710685.correct : P968450869644710685.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P968450869644710685.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129071, A129071.P12117128813833994904.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P14240781950845982580

`A129074(n+1)-A089241(n+1)/2`
-/

namespace A129073.P14240781950845982580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129074 (n + 1) : ℚ) - (A089241 (n + 1) : ℚ) / 2

end

end A129073.P14240781950845982580

namespace A129073

/-- `A129074(n+1)-A089241(n+1)/2` -/
def P14240781950845982580.Spec : Prop :=
  ∀ n, P14240781950845982580.a n = (A129073 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14240781950845982580.correct : P14240781950845982580.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P14240781950845982580.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129074, A129074.P7178816935936618635.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P15331374510281912630

`A129075(n+1)+A129075(n+1)+A000040(n+1)`
-/

namespace A129073.P15331374510281912630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129075 (n + 1) + A129075 (n + 1) + A000040 (n + 1)

end

end A129073.P15331374510281912630

namespace A129073

/-- `A129075(n+1)+A129075(n+1)+A000040(n+1)` -/
def P15331374510281912630.Spec : Prop :=
  ∀ n, P15331374510281912630.a n = A129073 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15331374510281912630.correct : P15331374510281912630.Spec := by
  intro n
  simp only [A129073, Nat.add_sub_cancel, A129073.P15331374510281912630.a, A129073.P9510338880644237870.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129075, A129075.P13202692514194674557.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129073

/-! ## A129073.P14386326764981050164

`7*p?[abs(xor(n, -2))]+8`
-/

namespace A129073.P14386326764981050164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 8

end

end A129073.P14386326764981050164

namespace A129073

/-- `7*p?[abs(xor(n, -2))]+8` -/
def P14386326764981050164.Spec : Prop :=
  ∀ n, P14386326764981050164.a n = A129073 (n + 1)

end A129073

/-! ## A129073.P10226545741539717151

`7*p?[xor(1, n)+1]+8`
-/

namespace A129073.P10226545741539717151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 8

end

end A129073.P10226545741539717151

namespace A129073

/-- `7*p?[xor(1, n)+1]+8` -/
def P10226545741539717151.Spec : Prop :=
  ∀ n, (P10226545741539717151.a n : ℤ) = A129073 (n + 1)

end A129073

/-! ## A129073.P756409460403340464

`7*p?[n%3+n]+8`
-/

namespace A129073.P756409460403340464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) + 8

end

end A129073.P756409460403340464

namespace A129073

/-- `7*p?[n%3+n]+8` -/
def P756409460403340464.Spec : Prop :=
  ∀ n, (P756409460403340464.a n : ℤ) = A129073 (n + 1)

end A129073

/-! ## A129073.P16939157080596342708

`7*p?[n-(-1)^n]+8`
-/

namespace A129073.P16939157080596342708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 8

end

end A129073.P16939157080596342708

namespace A129073

/-- `7*p?[n-(-1)^n]+8` -/
def P16939157080596342708.Spec : Prop :=
  ∀ n, P16939157080596342708.a n = A129073 (n + 1)

end A129073

/-! ## A129073.P17618777991128853496

`A016993(A008864(n+1))`
-/

namespace A129073.P17618777991128853496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 (A008864 (n + 1)).toNat

end

end A129073.P17618777991128853496

namespace A129073

/-- `A016993(A008864(n+1))` -/
def P17618777991128853496.Spec : Prop :=
  ∀ n, P17618777991128853496.a n = A129073 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17618777991128853496.correct : P17618777991128853496.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129073] [A129073.P17618777991128853496.a, A129073.P9510338880644237870.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A016993, A016993.P16783903167149097063.a]

end A129073

/-! ## A129073.P213858263259690172

`A026474(A175221(n+1))`
-/

namespace A129073.P213858263259690172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026474 (A175221 (n + 1)).toNat

end

end A129073.P213858263259690172

namespace A129073

/-- `A026474(A175221(n+1))` -/
def P213858263259690172.Spec : Prop :=
  ∀ n, P213858263259690172.a n = A129073 (n + 1)

end A129073

/-! ## A129073.P12491540321358960587

`A017053(A000040(n+1))+2`
-/

namespace A129073.P12491540321358960587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017053 (A000040 (n + 1)).toNat + 2

end

end A129073.P12491540321358960587

namespace A129073

/-- `A017053(A000040(n+1))+2` -/
def P12491540321358960587.Spec : Prop :=
  ∀ n, P12491540321358960587.a n = A129073 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12491540321358960587.correct : P12491540321358960587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129073] [A129073.P12491540321358960587.a, A129073.P9510338880644237870.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A017053, A017053.P7458143650627556555.a]

end A129073

/-!
# A129074: Numbers k such that (k-9)/8 is prime.

The programs for A129074, the canonical program `A129074.P7178816935936618635` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129074 has offset 1).

The definition of A129074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129074.P7178816935936618635

`8*A000040(n+1)+9`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129074

/-- `8*A000040(n+1)+9` -/
def P7178816935936618635.Spec : Prop :=
  ∀ n, P7178816935936618635.a n = A129074 (n + 1)

theorem P7178816935936618635.correct : P7178816935936618635.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel]

end A129074

/-! ## A129074.P4882951863505437483

`A240068(1+n)+1`
-/

namespace A129074.P4882951863505437483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240068 (1 + n) + 1

end

end A129074.P4882951863505437483

namespace A129074

/-- `A240068(1+n)+1` -/
def P4882951863505437483.Spec : Prop :=
  ∀ n, P4882951863505437483.a n = A129074 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4882951863505437483.correct : P4882951863505437483.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129074] [A129074.P4882951863505437483.a, A129074.P7178816935936618635.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A240068, A240068.P6814075163463490224.a, A008864, A008864.P9177617808325052279.a]

end A129074

/-! ## A129074.P1784115524581599604

`8*Δ[A007504(n)]+9`
-/

namespace A129074.P1784115524581599604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (f1 (n + 1) - f1 n) + 9

end

end A129074.P1784115524581599604

namespace A129074

/-- `8*Δ[A007504(n)]+9` -/
def P1784115524581599604.Spec : Prop :=
  ∀ n, P1784115524581599604.a n = A129074 (n + 1)

end A129074

/-! ## A129074.P15010075502388195749

`2*A129070(n+1)-1`
-/

namespace A129074.P15010075502388195749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A129070 (n + 1) - 1

end

end A129074.P15010075502388195749

namespace A129074

/-- `2*A129070(n+1)-1` -/
def P15010075502388195749.Spec : Prop :=
  ∀ n, P15010075502388195749.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15010075502388195749.correct : P15010075502388195749.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P15010075502388195749.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129070, A129070.P1599856947045960151.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P7348333701910707213

`1+4*A089241(n+1)`
-/

namespace A129074.P7348333701910707213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 4 * A089241 (n + 1)

end

end A129074.P7348333701910707213

namespace A129074

/-- `1+4*A089241(n+1)` -/
def P7348333701910707213.Spec : Prop :=
  ∀ n, P7348333701910707213.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7348333701910707213.correct : P7348333701910707213.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P7348333701910707213.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P12431418196661373736

`4*A129069(n+1)-3`
-/

namespace A129074.P12431418196661373736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A129069 (n + 1) - 3

end

end A129074.P12431418196661373736

namespace A129074

/-- `4*A129069(n+1)-3` -/
def P12431418196661373736.Spec : Prop :=
  ∀ n, P12431418196661373736.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12431418196661373736.correct : P12431418196661373736.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P12431418196661373736.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129069, A129069.P1730810587281407252.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P11340675554147980647

`8*A008864(n+1)+1`
-/

namespace A129074.P11340675554147980647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A008864 (n + 1) + 1

end

end A129074.P11340675554147980647

namespace A129074

/-- `8*A008864(n+1)+1` -/
def P11340675554147980647.Spec : Prop :=
  ∀ n, P11340675554147980647.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11340675554147980647.correct : P11340675554147980647.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P11340675554147980647.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P10361789398934947798

`8*A028815(n+1)+1`
-/

namespace A129074.P10361789398934947798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A028815 (n + 1) + 1

end

end A129074.P10361789398934947798

namespace A129074

/-- `8*A028815(n+1)+1` -/
def P10361789398934947798.Spec : Prop :=
  ∀ n, P10361789398934947798.a n = A129074 (n + 1)

end A129074

/-! ## A129074.P17836702404727202175

`4*A072055(n+1)+5`
-/

namespace A129074.P17836702404727202175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A072055 (n + 1) + 5

end

end A129074.P17836702404727202175

namespace A129074

/-- `4*A072055(n+1)+5` -/
def P17836702404727202175.Spec : Prop :=
  ∀ n, P17836702404727202175.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P17836702404727202175.correct : P17836702404727202175.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P17836702404727202175.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P1033481541945179418

`A129073(n+1)+A008864(n+1)`
-/

namespace A129074.P1033481541945179418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129073 (n + 1) + A008864 (n + 1)

end

end A129074.P1033481541945179418

namespace A129074

/-- `A129073(n+1)+A008864(n+1)` -/
def P1033481541945179418.Spec : Prop :=
  ∀ n, P1033481541945179418.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1033481541945179418.correct : P1033481541945179418.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P1033481541945179418.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A129073, A129073.P9510338880644237870.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P4450369027428464156

`A129071(n+1)+A089241(n+1)`
-/

namespace A129074.P4450369027428464156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129071 (n + 1) + A089241 (n + 1)

end

end A129074.P4450369027428464156

namespace A129074

/-- `A129071(n+1)+A089241(n+1)` -/
def P4450369027428464156.Spec : Prop :=
  ∀ n, P4450369027428464156.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4450369027428464156.correct : P4450369027428464156.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P4450369027428464156.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A089241, A089241.P14705987553220613803.a, A129071, A129071.P12117128813833994904.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P6087199029945888796

`A272470(n+1)+A140353(n+1)`
-/

namespace A129074.P6087199029945888796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272470 (n + 1) + A140353 (n + 1)

end

end A129074.P6087199029945888796

namespace A129074

/-- `A272470(n+1)+A140353(n+1)` -/
def P6087199029945888796.Spec : Prop :=
  ∀ n, P6087199029945888796.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6087199029945888796.correct : P6087199029945888796.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P6087199029945888796.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A140353, A140353.P3819678062006389091.a, A272470, A272470.P18354335613044509669.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P5690830550711668726

`A055669(n+1)/A122553(n)+1`
-/

namespace A129074.P5690830550711668726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055669 (n + 1) : ℚ) / (A122553 n : ℚ) + 1

end

end A129074.P5690830550711668726

namespace A129074

/-- `A055669(n+1)/A122553(n)+1` -/
def P5690830550711668726.Spec : Prop :=
  ∀ n, P5690830550711668726.a n = (A129074 (n + 1) : ℚ)

end A129074

/-! ## A129074.P16072837861678844590

`A000040(n+1)+A129073(n+1)+1`
-/

namespace A129074.P16072837861678844590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + (A129073 (n + 1) + 1)

end

end A129074.P16072837861678844590

namespace A129074

/-- `A000040(n+1)+A129073(n+1)+1` -/
def P16072837861678844590.Spec : Prop :=
  ∀ n, P16072837861678844590.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16072837861678844590.correct : P16072837861678844590.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P16072837861678844590.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129073, A129073.P9510338880644237870.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P4961376058430919247

`A072055(n+1)+A129071(n+1)+1`
-/

namespace A129074.P4961376058430919247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072055 (n + 1) + (A129071 (n + 1) + 1)

end

end A129074.P4961376058430919247

namespace A129074

/-- `A072055(n+1)+A129071(n+1)+1` -/
def P4961376058430919247.Spec : Prop :=
  ∀ n, P4961376058430919247.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4961376058430919247.correct : P4961376058430919247.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P4961376058430919247.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, A129071, A129071.P12117128813833994904.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P6597419795899348586

`A175224(n+1)+A272470(n+1)+1`
-/

namespace A129074.P6597419795899348586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1) + (A272470 (n + 1) + 1)

end

end A129074.P6597419795899348586

namespace A129074

/-- `A175224(n+1)+A272470(n+1)+1` -/
def P6597419795899348586.Spec : Prop :=
  ∀ n, P6597419795899348586.a n = A129074 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6597419795899348586.correct : P6597419795899348586.Spec := by
  intro n
  simp only [A129074, Nat.add_sub_cancel, A129074.P6597419795899348586.a, A129074.P7178816935936618635.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175224, A175224.P1386793928636688251.a, A272470, A272470.P18354335613044509669.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129074

/-! ## A129074.P7985621842030478117

`record[8*A006530(n+2)+9]`
-/

namespace A129074.P7985621842030478117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A006530 (n + 2) + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129074.P7985621842030478117

namespace A129074

/-- `record[8*A006530(n+2)+9]` -/
def P7985621842030478117.Spec : Prop :=
  ∀ n, P7985621842030478117.a n = A129074 (n + 1)

end A129074

/-! ## A129074.P13890299204864301005

`record[8*A020639(n+2)+9]`
-/

namespace A129074.P13890299204864301005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A020639 (n + 2) + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129074.P13890299204864301005

namespace A129074

/-- `record[8*A020639(n+2)+9]` -/
def P13890299204864301005.Spec : Prop :=
  ∀ n, P13890299204864301005.a n = A129074 (n + 1)

end A129074

/-! ## A129074.P16465917555921707078

`8*(record[A000010(n+1)]+2)+1`
-/

namespace A129074.P16465917555921707078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2) + 1

end

end A129074.P16465917555921707078

namespace A129074

/-- `8*(record[A000010(n+1)]+2)+1` -/
def P16465917555921707078.Spec : Prop :=
  ∀ n, P16465917555921707078.a n = A129074 (n + 1)

end A129074

/-! ## A129074.P8865031698656037456

`A000118(Δ[A007504(n)])+1`
-/

namespace A129074.P8865031698656037456
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000118 (f1 (n + 1) - f1 n).toNat + 1

end

end A129074.P8865031698656037456

namespace A129074

/-- `A000118(Δ[A007504(n)])+1` -/
def P8865031698656037456.Spec : Prop :=
  ∀ n, P8865031698656037456.a n = A129074 (n + 1)

end A129074

/-!
# A129075: Numbers k such that (k-4)/3 is prime.

The programs for A129075, the canonical program `A129075.P13202692514194674557` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129075 has offset 1).

The definition of A129075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A129075.P13202692514194674557

`3*A000040(n+1)+4`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129075

/-- `3*A000040(n+1)+4` -/
def P13202692514194674557.Spec : Prop :=
  ∀ n, P13202692514194674557.a n = A129075 (n + 1)

theorem P13202692514194674557.correct : P13202692514194674557.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel]

end A129075

/-! ## A129075.P8408723544685512784

`A001748(1+n)+4`
-/

namespace A129075.P8408723544685512784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001748 (1 + n) + 4

end

end A129075.P8408723544685512784

namespace A129075

/-- `A001748(1+n)+4` -/
def P8408723544685512784.Spec : Prop :=
  ∀ n, P8408723544685512784.a n = A129075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8408723544685512784.correct : P8408723544685512784.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129075] [A129075.P8408723544685512784.a, A129075.P13202692514194674557.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001748, A001748.P16019639290970068825.a]

end A129075

/-! ## A129075.P10203154085347892986

`A132227(1+n)+9`
-/

namespace A129075.P10203154085347892986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132227 (1 + n) + 9

end

end A129075.P10203154085347892986

namespace A129075

/-- `A132227(1+n)+9` -/
def P10203154085347892986.Spec : Prop :=
  ∀ n, P10203154085347892986.a n = A129075 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10203154085347892986.correct : P10203154085347892986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129075] [A129075.P10203154085347892986.a, A129075.P13202692514194674557.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A132227, A132227.P15905893461630851685.a]

end A129075

/-! ## A129075.P11242594870774771005

`ceil(A129071(n+1)/2)`
-/

namespace A129075.P11242594870774771005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A129071 (n + 1) : ℚ) / 2⌉

end

end A129075.P11242594870774771005

namespace A129075

/-- `ceil(A129071(n+1)/2)` -/
def P11242594870774771005.Spec : Prop :=
  ∀ n, P11242594870774771005.a n = A129075 (n + 1)

end A129075

/-! ## A129075.P18290042660194258200

`Δ[3*A007504(n)]+4`
-/

namespace A129075.P18290042660194258200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 4

end

end A129075.P18290042660194258200

namespace A129075

/-- `Δ[3*A007504(n)]+4` -/
def P18290042660194258200.Spec : Prop :=
  ∀ n, P18290042660194258200.a n = A129075 (n + 1)

end A129075

/-! ## A129075.P10109115507572387263

`3*A008864(n+1)+1`
-/

namespace A129075.P10109115507572387263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A008864 (n + 1) + 1

end

end A129075.P10109115507572387263

namespace A129075

/-- `3*A008864(n+1)+1` -/
def P10109115507572387263.Spec : Prop :=
  ∀ n, P10109115507572387263.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10109115507572387263.correct : P10109115507572387263.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P10109115507572387263.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P5255527312996888122

`3*A028815(n+1)+1`
-/

namespace A129075.P5255527312996888122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A028815 (n + 1) + 1

end

end A129075.P5255527312996888122

namespace A129075

/-- `3*A028815(n+1)+1` -/
def P5255527312996888122.Spec : Prop :=
  ∀ n, P5255527312996888122.a n = A129075 (n + 1)

end A129075

/-! ## A129075.P2625553405392310307

`3*A052147(n+1)-2`
-/

namespace A129075.P2625553405392310307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A052147 (n + 1) - 2

end

end A129075.P2625553405392310307

namespace A129075

/-- `3*A052147(n+1)-2` -/
def P2625553405392310307.Spec : Prop :=
  ∀ n, P2625553405392310307.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2625553405392310307.correct : P2625553405392310307.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P2625553405392310307.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P3584144266207742283

`A138636(n+1)/2+4`
-/

namespace A129075.P3584144266207742283
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A138636 (n + 1) : ℚ) / 2 + 4

end

end A129075.P3584144266207742283

namespace A129075

/-- `A138636(n+1)/2+4` -/
def P3584144266207742283.Spec : Prop :=
  ∀ n, P3584144266207742283.a n = (A129075 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P3584144266207742283.correct : P3584144266207742283.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P3584144266207742283.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A138636, A138636.P18275506092715506513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P17168935532665940980

`(A129072(n+1)+3)/4`
-/

namespace A129075.P17168935532665940980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129072 (n + 1) + 3 : ℚ) / 4

end

end A129075.P17168935532665940980

namespace A129075

/-- `(A129072(n+1)+3)/4` -/
def P17168935532665940980.Spec : Prop :=
  ∀ n, P17168935532665940980.a n = (A129075 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17168935532665940980.correct : P17168935532665940980.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P17168935532665940980.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A129072, A129072.P1710607417791433833.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P13232050209334997769

`3*A113935(n+1)-5`
-/

namespace A129075.P13232050209334997769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A113935 (n + 1) - 5

end

end A129075.P13232050209334997769

namespace A129075

/-- `3*A113935(n+1)-5` -/
def P13232050209334997769.Spec : Prop :=
  ∀ n, P13232050209334997769.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13232050209334997769.correct : P13232050209334997769.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P13232050209334997769.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A113935, A113935.P8490065931569907193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P15398456356850851122

`A129069(n+1)+A008864(n+1)`
-/

namespace A129075.P15398456356850851122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129069 (n + 1) + A008864 (n + 1)

end

end A129075.P15398456356850851122

namespace A129075

/-- `A129069(n+1)+A008864(n+1)` -/
def P15398456356850851122.Spec : Prop :=
  ∀ n, P15398456356850851122.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15398456356850851122.correct : P15398456356850851122.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P15398456356850851122.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A129069, A129069.P1730810587281407252.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P14734494038389271267

`A089241(n+1)+A052147(n+1)`
-/

namespace A129075.P14734494038389271267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089241 (n + 1) + A052147 (n + 1)

end

end A129075.P14734494038389271267

namespace A129075

/-- `A089241(n+1)+A052147(n+1)` -/
def P14734494038389271267.Spec : Prop :=
  ∀ n, P14734494038389271267.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P14734494038389271267.correct : P14734494038389271267.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P14734494038389271267.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A052147, A052147.P15217781913070555828.a, A089241, A089241.P14705987553220613803.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P13702153388315138689

`A139049(n+1)+A037168(n+1)`
-/

namespace A129075.P13702153388315138689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139049 (n + 1) + A037168 (n + 1)

end

end A129075.P13702153388315138689

namespace A129075

/-- `A139049(n+1)+A037168(n+1)` -/
def P13702153388315138689.Spec : Prop :=
  ∀ n, P13702153388315138689.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13702153388315138689.correct : P13702153388315138689.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P13702153388315138689.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A037168, A037168.P225285487484933431.a, A139049, A139049.P7343931796022599555.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P3561707432771413858

`A113935(n+1)+A072055(n+1)`
-/

namespace A129075.P3561707432771413858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1) + A072055 (n + 1)

end

end A129075.P3561707432771413858

namespace A129075

/-- `A113935(n+1)+A072055(n+1)` -/
def P3561707432771413858.Spec : Prop :=
  ∀ n, P3561707432771413858.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3561707432771413858.correct : P3561707432771413858.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P3561707432771413858.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A072055, A072055.P8252801676711237860.a, A113935, A113935.P8490065931569907193.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P15765059444067333862

`A175221(n+1)+A100484(n+1)`
-/

namespace A129075.P15765059444067333862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (n + 1) + A100484 (n + 1)

end

end A129075.P15765059444067333862

namespace A129075

/-- `A175221(n+1)+A100484(n+1)` -/
def P15765059444067333862.Spec : Prop :=
  ∀ n, P15765059444067333862.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15765059444067333862.correct : P15765059444067333862.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P15765059444067333862.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A100484, A100484.P9678625670825099636.a, A175221, A175221.P11226718615464862765.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P12573461691484346611

`A175223(n+1)+A131426(n+1)`
-/

namespace A129075.P12573461691484346611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175223 (n + 1) + A131426 (n + 1)

end

end A129075.P12573461691484346611

namespace A129075

/-- `A175223(n+1)+A131426(n+1)` -/
def P12573461691484346611.Spec : Prop :=
  ∀ n, P12573461691484346611.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12573461691484346611.correct : P12573461691484346611.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P12573461691484346611.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A131426, A131426.P1992533446428371945.a, A175223, A175223.P2338184414980826064.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P13327814489062470978

`A175224(n+1)+A140777(n+1)`
-/

namespace A129075.P13327814489062470978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1) + A140777 (n + 1)

end

end A129075.P13327814489062470978

namespace A129075

/-- `A175224(n+1)+A140777(n+1)` -/
def P13327814489062470978.Spec : Prop :=
  ∀ n, P13327814489062470978.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13327814489062470978.correct : P13327814489062470978.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P13327814489062470978.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A140777, A140777.P12433789027448162273.a, A175224, A175224.P1386793928636688251.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P13830491402966316681

`A129070(n+1)-A008864(n+1)`
-/

namespace A129075.P13830491402966316681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129070 (n + 1) - A008864 (n + 1)

end

end A129075.P13830491402966316681

namespace A129075

/-- `A129070(n+1)-A008864(n+1)` -/
def P13830491402966316681.Spec : Prop :=
  ∀ n, P13830491402966316681.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13830491402966316681.correct : P13830491402966316681.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P13830491402966316681.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A129070, A129070.P1599856947045960151.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P9468972415815607619

`A001750(n+1)-A140777(n+1)`
-/

namespace A129075.P9468972415815607619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001750 (n + 1) - A140777 (n + 1)

end

end A129075.P9468972415815607619

namespace A129075

/-- `A001750(n+1)-A140777(n+1)` -/
def P9468972415815607619.Spec : Prop :=
  ∀ n, P9468972415815607619.a n = A129075 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9468972415815607619.correct : P9468972415815607619.Spec := by
  intro n
  simp only [A129075, Nat.add_sub_cancel, A129075.P9468972415815607619.a, A129075.P13202692514194674557.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A001750, A001750.P4133817528224649628.f1, A001750.P4133817528224649628.a, A140777, A140777.P12433789027448162273.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A129075

/-! ## A129075.P13323853393802562108

`record[3*∑{p}[n+2, #]+4]`
-/

namespace A129075.P13323853393802562108
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (∑ p ∈ Nat.primeFactors (f2 n), p) + 4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129075.P13323853393802562108

namespace A129075

/-- `record[3*∑{p}[n+2, #]+4]` -/
def P13323853393802562108.Spec : Prop :=
  ∀ n, (P13323853393802562108.a n : ℤ) = A129075 (n + 1)

end A129075

/-!
# A129076: a(n) = sigma(sigma(sigma(sigma(n)))), where sigma(n) = sum of divisors of n.

The programs for A129076, the canonical program `A129076.P18074707200360144195` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129076 has offset 1).

The definition of A129076 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A000203(A000203(A000203(n+1))))` (program `A129076.P18074707200360144195`, by `A129076.P18074707200360144195.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129076.P18074707200360144195

`A000203(A000203(A000203(A000203(n+1))))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A129076

/-- `A000203(A000203(A000203(A000203(n+1))))` -/
def P18074707200360144195.Spec : Prop :=
  ∀ n, P18074707200360144195.a n = A129076 (n + 1)

theorem P18074707200360144195.correct : P18074707200360144195.Spec := by
  intro n
  simp only [A129076, Nat.add_sub_cancel]

end A129076

/-! ## A129076.P11764669073400071920

`∑{d}[∑{d}[∑{d}[∑{d}[1+n, #], #], #], #]`
-/

namespace A129076.P11764669073400071920
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f4 n), d

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A129076.P11764669073400071920

namespace A129076

/-- `∑{d}[∑{d}[∑{d}[∑{d}[1+n, #], #], #], #]` -/
def P11764669073400071920.Spec : Prop :=
  ∀ n, (P11764669073400071920.a n : ℤ) = A129076 (n + 1)

end A129076

/-! ## A129076.P1795805474553229665

`∑{d}[A066971(1+n), #]`
-/

namespace A129076.P1795805474553229665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066971 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A129076.P1795805474553229665

namespace A129076

/-- `∑{d}[A066971(1+n), #]` -/
def P1795805474553229665.Spec : Prop :=
  ∀ n, (P1795805474553229665.a n : ℤ) = A129076 (n + 1)

end A129076

/-! ## A129076.P14832235338009474025

`∑{d}[∑{d}[A051027(n+1), #], #]`
-/

namespace A129076.P14832235338009474025
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A129076.P14832235338009474025

namespace A129076

/-- `∑{d}[∑{d}[A051027(n+1), #], #]` -/
def P14832235338009474025.Spec : Prop :=
  ∀ n, (P14832235338009474025.a n : ℤ) = A129076 (n + 1)

end A129076

/-! ## A129076.P529026151062559973

`∑{d}[∑{d}[∑{d}[A000203(n+1), #], #], #]`
-/

namespace A129076.P529026151062559973
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n).natAbs, d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A129076.P529026151062559973

namespace A129076

/-- `∑{d}[∑{d}[∑{d}[A000203(n+1), #], #], #]` -/
def P529026151062559973.Spec : Prop :=
  ∀ n, (P529026151062559973.a n : ℤ) = A129076 (n + 1)

end A129076

/-! ## A129076.P18138212661018570093

`A066971(A000203(n+1))`
-/

namespace A129076.P18138212661018570093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066971 (A000203 (n + 1)).toNat

end

end A129076.P18138212661018570093

namespace A129076

/-- `A066971(A000203(n+1))` -/
def P18138212661018570093.Spec : Prop :=
  ∀ n, P18138212661018570093.a n = A129076 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18138212661018570093.correct : P18138212661018570093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129076] [A129076.P18138212661018570093.a, A129076.P18074707200360144195.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A066971, A066971.P12697853395894653313.a]

end A129076

/-! ## A129076.P13333473934031043273

`A000203(∑{d}[∑{d}[∑{d}[n+1, #], #], #])`
-/

namespace A129076.P13333473934031043273
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), d

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A129076.P13333473934031043273

namespace A129076

/-- `A000203(∑{d}[∑{d}[∑{d}[n+1, #], #], #])` -/
def P13333473934031043273.Spec : Prop :=
  ∀ n, P13333473934031043273.a n = A129076 (n + 1)

end A129076

/-! ## A129076.P14850526608271137596

`A051027(∑{d}[∑{d}[n+1, #], #])`
-/

namespace A129076.P14850526608271137596
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A129076.P14850526608271137596

namespace A129076

/-- `A051027(∑{d}[∑{d}[n+1, #], #])` -/
def P14850526608271137596.Spec : Prop :=
  ∀ n, P14850526608271137596.a n = A129076 (n + 1)

end A129076

/-! ## A129076.P16943139979898386992

`∑{d}[A143348(∑{d}[A143348(n+1), #]), #]`
-/

namespace A129076.P16943139979898386992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143348 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143348 (∑ d ∈ Nat.divisors (f2 n).natAbs, d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A129076.P16943139979898386992

namespace A129076

/-- `∑{d}[A143348(∑{d}[A143348(n+1), #]), #]` -/
def P16943139979898386992.Spec : Prop :=
  ∀ n, (P16943139979898386992.a n : ℤ) = A129076 (n + 1)

end A129076

/-! ## A129076.P756857798534507579

`A324054(A332221(A324054(A332221(n+1))))`
-/

namespace A129076.P756857798534507579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324054 (A332221 (A324054 (A332221 (n + 1)).toNat).toNat).toNat

end

end A129076.P756857798534507579

namespace A129076

/-- `A324054(A332221(A324054(A332221(n+1))))` -/
def P756857798534507579.Spec : Prop :=
  ∀ n, P756857798534507579.a n = A129076 (n + 1)

end A129076

/-!
# A129077: Prime numbers that are the sum of consecutive prime numbers with the final digit 1 (primes in A030430).

The programs for A129077, there is no canonical definition to state claims against.
-/

/-! ## A129077.P2695546548634959180

`p?[∑[p?[5*n+1]]]`
-/

namespace A129077.P2695546548634959180
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A129077.P2695546548634959180

/-! ## A129077.P12398246115767663660

`p?[∑[A030430(n+1)]]`
-/

namespace A129077.P12398246115767663660
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030430 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129077.P12398246115767663660

/-! ## A129077.P14611602184754448399

`p?[∑[A045453(n+2)]]`
-/

namespace A129077.P14611602184754448399
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045453 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129077.P14611602184754448399

/-! ## A129077.P12163168440854094112

`p?[∑[record[A060954(n+1)]]]`
-/

namespace A129077.P12163168440854094112
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060954 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129077.P12163168440854094112

/-! ## A129077.P14238502179665358466

`p?[∑[A000040(A049511(n+1))]]`
-/

namespace A129077.P14238502179665358466
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A049511 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129077.P14238502179665358466

/-!
# A129079: Prime numbers that are the sum of consecutive prime numbers with the final digit 7 (primes in A030432).

The programs for A129079, there is no canonical definition to state claims against.
-/

/-! ## A129079.P8416920390028441358

`p?[∑[p?[5*n+7]]]`
-/

namespace A129079.P8416920390028441358
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 7

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A129079.P8416920390028441358

/-! ## A129079.P1923295986046030514

`p?[∑[A030432(n+1)]]`
-/

namespace A129079.P1923295986046030514
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129079.P1923295986046030514

/-! ## A129079.P10166683017446068150

`p?[∑[A045380(n+2)]]`
-/

namespace A129079.P10166683017446068150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045380 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129079.P10166683017446068150

/-! ## A129079.P10394330731959243006

`p?[∑[A045357(n+3)]]`
-/

namespace A129079.P10394330731959243006
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045357 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129079.P10394330731959243006

/-! ## A129079.P11435510275456516553

`p?[∑[A017353(A102342(n+1))]]`
-/

namespace A129079.P11435510275456516553
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 (A102342 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129079.P11435510275456516553

/-!
# A129080: Expansion of g.f. x*(x^4 - 5*x^3 + 10*x^2 - 12*x + 4)/((1-x)^2*(1 - 3*x + 2*x^2 - x^3)).

The programs for A129080, the canonical program `A129080.P6025520493641084570` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129080 has offset 1).

The definition of A129080 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((4-12x+10x^2-5x^3+x^4)/(1-5x+9x^2-8x^3+4x^4-x^5))` (program `A129080.P6025520493641084570`, by `A129080.P6025520493641084570.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129080.P6025520493641084570

`ogf((4-12x+10x^2-5x^3+x^4)/(1-5x+9x^2-8x^3+4x^4-x^5))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129080

/-- `ogf((4-12x+10x^2-5x^3+x^4)/(1-5x+9x^2-8x^3+4x^4-x^5))` -/
def P6025520493641084570.Spec : Prop :=
  ∀ n, P6025520493641084570.a n = A129080 (n + 1)

theorem P6025520493641084570.correct : P6025520493641084570.Spec := by
  intro n
  simp only [A129080, Nat.add_sub_cancel]

end A129080

/-! ## A129080.P3385067771831719985

`A095263(n+1)+2*(n+1)+1`
-/

namespace A129080.P3385067771831719985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095263 (n + 1) + (2 * (n + 1) : ℤ) + 1

end

end A129080.P3385067771831719985

namespace A129080

/-- `A095263(n+1)+2*(n+1)+1` -/
def P3385067771831719985.Spec : Prop :=
  ∀ n, P3385067771831719985.a n = A129080 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3385067771831719985.correct : P3385067771831719985.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129080, Nat.add_sub_cancel, A129080.P3385067771831719985.a, A129080.P6025520493641084570.a, A095263, A095263.P8832766277265287307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [4, -12, 10, -5, 1] [1, -5, 9, -8, 4, -1] [1] [1, -5, 9, -8, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A129080

/-! ## A129080.P6111295973535751143

`a(n-1)+A095263(n+1)-A095263(n)+2` with `a(0)=4`
-/

namespace A129080.P6111295973535751143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) + A095263 (n + 1) - A095263 n + 2

end

end A129080.P6111295973535751143

namespace A129080

/-- `a(n-1)+A095263(n+1)-A095263(n)+2` -/
def P6111295973535751143.Spec : Prop :=
  ∀ n, P6111295973535751143.a n = A129080 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6111295973535751143.correct : P6111295973535751143.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129080] [A129080.P6111295973535751143.a, A129080.P6025520493641084570.a] [A095263, A095263.P8832766277265287307.a]

end A129080

/-! ## A129080.P6618016253578647504

`∑[A052921(n)+2]+1`
-/

namespace A129080.P6618016253578647504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052921 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129080.P6618016253578647504

namespace A129080

/-- `∑[A052921(n)+2]+1` -/
def P6618016253578647504.Spec : Prop :=
  ∀ n, P6618016253578647504.a n = A129080 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6618016253578647504.correct : P6618016253578647504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129080] [A129080.P6618016253578647504.f1, A129080.P6618016253578647504.a, A129080.P6025520493641084570.a] [A052921, A052921.P10942325696102487285.a]

end A129080

/-! ## A129080.P17959216153834741727

`Δ[A181984(n)+(n+1)²]`
-/

namespace A129080.P17959216153834741727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181984 n + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129080.P17959216153834741727

namespace A129080

/-- `Δ[A181984(n)+(n+1)²]` -/
def P17959216153834741727.Spec : Prop :=
  ∀ n, P17959216153834741727.a n = A129080 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17959216153834741727.correct : P17959216153834741727.Spec := by
  sequence_tactic Tactics.window7_closers_references [A129080] [A129080.P17959216153834741727.f1, A129080.P17959216153834741727.a, A129080.P6025520493641084570.a] [A181984, A181984.P13479675070080437777.a, A034943, A034943.P7979161656748620110.a]

end A129080

/-! ## A129080.P7707533849006779365

`∑[A329244(n+1)+1]+1`
-/

namespace A129080.P7707533849006779365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329244 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129080.P7707533849006779365

namespace A129080

/-- `∑[A329244(n+1)+1]+1` -/
def P7707533849006779365.Spec : Prop :=
  ∀ n, P7707533849006779365.a n = A129080 (n + 1)

end A129080

/-! ## A129080.P8336452846643581455

`A095263(n+1)+2*n+3`
-/

namespace A129080.P8336452846643581455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095263 (n + 1) + (2 * n + 3 : ℤ)

end

end A129080.P8336452846643581455

namespace A129080

/-- `A095263(n+1)+2*n+3` -/
def P8336452846643581455.Spec : Prop :=
  ∀ n, P8336452846643581455.a n = A129080 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8336452846643581455.correct : P8336452846643581455.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129080, Nat.add_sub_cancel, A129080.P8336452846643581455.a, A129080.P6025520493641084570.a, A095263, A095263.P8832766277265287307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [4, -12, 10, -5, 1] [1, -5, 9, -8, 4, -1] [1] [1, -5, 9, -8, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A129080

/-! ## A129080.P17915168720137836121

`∑[∑[A034943(n+1)]+2]+1`
-/

namespace A129080.P17915168720137836121
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129080.P17915168720137836121

namespace A129080

/-- `∑[∑[A034943(n+1)]+2]+1` -/
def P17915168720137836121.Spec : Prop :=
  ∀ n, P17915168720137836121.a n = A129080 (n + 1)

end A129080

/-! ## A129080.P3579414304651033220

`Δ[A034943(n+2)+(n+1)²]`
-/

namespace A129080.P3579414304651033220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034943 (n + 2) + ((n + 1) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129080.P3579414304651033220

namespace A129080

/-- `Δ[A034943(n+2)+(n+1)²]` -/
def P3579414304651033220.Spec : Prop :=
  ∀ n, P3579414304651033220.a n = A129080 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3579414304651033220.correct : P3579414304651033220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A129080, Nat.add_sub_cancel, A129080.P3579414304651033220.f1, A129080.P3579414304651033220.a, A129080.P6025520493641084570.a, A034943, A034943.P7979161656748620110.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [4, -12, 10, -5, 1] [1, -5, 9, -8, 4, -1] [1] [1, -5, 9, -8, 4, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A129080

/-! ## A129080.P17034315083464522752

`A144396(n+1)+A095263(n+1)`
-/

namespace A129080.P17034315083464522752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1) + A095263 (n + 1)

end

end A129080.P17034315083464522752

namespace A129080

/-- `A144396(n+1)+A095263(n+1)` -/
def P17034315083464522752.Spec : Prop :=
  ∀ n, P17034315083464522752.a n = A129080 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17034315083464522752.correct : P17034315083464522752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A129080] [A129080.P17034315083464522752.a, A129080.P6025520493641084570.a] [A095263, A095263.P8832766277265287307.a, A144396, A144396.P18396969748453668116.a]

end A129080

/-! ## A129080.P9326320940347378812

`A031193(n+1)+A134816(A031193(n+1))-n`
-/

namespace A129080.P9326320940347378812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031193 (n + 1) + (A134816 (A031193 (n + 1)).toNat - (n : ℤ))

end

end A129080.P9326320940347378812

namespace A129080

/-- `A031193(n+1)+A134816(A031193(n+1))-n` -/
def P9326320940347378812.Spec : Prop :=
  ∀ n, P9326320940347378812.a n = A129080 (n + 1)

end A129080

/-!
# A129081: Primes appearing in partial sums of A030433 (primes ending in 9).

The programs for A129081, there is no canonical definition to state claims against.
-/

/-! ## A129081.P2520949814741570003

`p?[∑[p?[5*n-1]]]`
-/

namespace A129081.P2520949814741570003
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129081.P2520949814741570003

/-! ## A129081.P10673180356677164178

`p?[∑[or(1, p?[5*n+4])]]`
-/

namespace A129081.P10673180356677164178
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A129081.P10673180356677164178

/-! ## A129081.P4234038563983800180

`p?[∑[A030433(n+1)]]`
-/

namespace A129081.P4234038563983800180
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129081.P4234038563983800180

/-! ## A129081.P16354782473298858872

`p?[∑[A045457(n+2)]]`
-/

namespace A129081.P16354782473298858872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045457 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A129081.P16354782473298858872

/-! ## A129081.P55359812911522143

`∩[∑[A030433(n+1)], A166744(n+1)]`
-/

namespace A129081.P55359812911522143
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030433 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A129081.P55359812911522143

/-!
# A129082: a(n) = numerator of b(n): b(n) = the maximum possible value for a continued fraction whose terms are a permutation of the terms of the simple continued fraction for H(n) = sum{k=1 to n} 1/k, the n-th harmonic number.

The programs for A129082, there is no canonical definition to state claims against.
-/

/-! ## A129082.P5535596795579375485

`record[A323556(∑[n+2])]`
-/

namespace A129082.P5535596795579375485
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323556 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129082.P5535596795579375485

/-!
# A129086: Coefficients of solution to A(x) = (1 + x*A(x)^2) * (1-3*x) / (1-2*x)^2.

The programs for A129086, there is no canonical definition to state claims against.
-/

/-! ## A129086.P13359523943694942707

`Δ[A036234(A360266(n))]`
-/

namespace A129086.P13359523943694942707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036234 (A360266 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129086.P13359523943694942707

/-! ## A129086.P7081439046356409167

`∑[A289494(A019309(n)-A055091(n))]`
-/

namespace A129086.P7081439046356409167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289494 (A019309 n - A055091 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129086.P7081439046356409167

/-! ## A129086.P1589888812256551490

`A346660(n+2)+A346619(A346637(n))`
-/

namespace A129086.P1589888812256551490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346660 (n + 2) + A346619 (A346637 n).toNat

end

end A129086.P1589888812256551490

/-!
# A129088: a(1)=a(2)=1; a(n) = gcd(a(n-1), n) + gcd(a(n-2), n).

The programs for A129088, the canonical program `A129088.P11544619716305229922` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129088 has offset 1).

The definition of A129088 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(a(n-1), n+1)+gcd(a(n-2), n+1)` (program `A129088.P11544619716305229922`, by `A129088.P11544619716305229922.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129088.P11544619716305229922

`gcd(a(n-1), n+1)+gcd(a(n-2), n+1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129088

/-- `gcd(a(n-1), n+1)+gcd(a(n-2), n+1)` -/
def P11544619716305229922.Spec : Prop :=
  ∀ n, (P11544619716305229922.a n : ℤ) = A129088 (n + 1)

theorem P11544619716305229922.correct : P11544619716305229922.Spec := by
  intro n
  simp only [A129088, Nat.add_sub_cancel]

end A129088

/-! ## A129088.P5456690303702136348

`A099427(A004442(n)^A182850(n+1))`
-/

namespace A129088.P5456690303702136348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099427 (SequenceMachineLib.roundAway ((A004442 n : ℚ) ^ (A182850 (n + 1) : ℤ))).toNat

end

end A129088.P5456690303702136348

namespace A129088

/-- `A099427(A004442(n)^A182850(n+1))` -/
def P5456690303702136348.Spec : Prop :=
  ∀ n, P5456690303702136348.a n = A129088 (n + 1)

end A129088

/-! ## A129088.P9789293070887836067

`A305430(A052531(n))-A052531(n)`
-/

namespace A129088.P9789293070887836067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305430 (A052531 n).toNat - A052531 n

end

end A129088.P9789293070887836067

namespace A129088

/-- `A305430(A052531(n))-A052531(n)` -/
def P9789293070887836067.Spec : Prop :=
  ∀ n, P9789293070887836067.a n = A129088 (n + 1)

end A129088

/-! ## A129088.P14633407535469287975

`A305430(A000051(n))%A052531(n)`
-/

namespace A129088.P14633407535469287975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A305430 (A000051 n).toNat) (A052531 n)

end

end A129088.P14633407535469287975

namespace A129088

/-- `A305430(A000051(n))%A052531(n)` -/
def P14633407535469287975.Spec : Prop :=
  ∀ n, P14633407535469287975.a n = A129088 (n + 1)

end A129088

/-! ## A129088.P5677696471542707667

`A088748(A000079(n)-A065331(n+1))`
-/

namespace A129088.P5677696471542707667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088748 (A000079 n - A065331 (n + 1)).toNat

end

end A129088.P5677696471542707667

namespace A129088

/-- `A088748(A000079(n)-A065331(n+1))` -/
def P5677696471542707667.Spec : Prop :=
  ∀ n, P5677696471542707667.a n = A129088 (n + 1)

end A129088

/-!
# A129089: a(0)=a(1)=1. a(n) = gcd(a(n-1), n) + gcd(a(n-2), n).

The programs for A129089, the canonical program `A129089.P6162902330710832439` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129089 has offset 0).

The definition of A129089 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(a(n-1), n)+gcd(a(n-2), n)` (program `A129089.P6162902330710832439`, by `A129089.P6162902330710832439.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129089.P6162902330710832439

`gcd(a(n-1), n)+gcd(a(n-2), n)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129089

/-- `gcd(a(n-1), n)+gcd(a(n-2), n)` -/
def P6162902330710832439.Spec : Prop :=
  ∀ n, (P6162902330710832439.a n : ℤ) = A129089 n

theorem P6162902330710832439.correct : P6162902330710832439.Spec := by
  intro n
  simp only [A129089]

end A129089

/-! ## A129089.P4212490606520595256

`A133457((1-char[1])*A297420(n)²+1)+1`
-/

namespace A129089.P4212490606520595256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133457 ((1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * A297420 n ^ 2 + 1).toNat + 1

end

end A129089.P4212490606520595256

namespace A129089

/-- `A133457((1-char[1])*A297420(n)²+1)+1` -/
def P4212490606520595256.Spec : Prop :=
  ∀ n, P4212490606520595256.a n = A129089 n

end A129089

/-! ## A129089.P457360967388612751

`A263021(A001222(A166974(n²)))`
-/

namespace A129089.P457360967388612751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263021 (A001222 (A166974 (n ^ 2)).toNat).toNat

end

end A129089.P457360967388612751

namespace A129089

/-- `A263021(A001222(A166974(n²)))` -/
def P457360967388612751.Spec : Prop :=
  ∀ n, P457360967388612751.a n = A129089 n

end A129089

/-! ## A129089.P17612069985441632424

`A000455(A000001(n)%A075530(n))`
-/

namespace A129089.P17612069985441632424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000455 (Int.tmod (A000001 n) (A075530 n)).toNat

end

end A129089.P17612069985441632424

namespace A129089

/-- `A000455(A000001(n)%A075530(n))` -/
def P17612069985441632424.Spec : Prop :=
  ∀ n, P17612069985441632424.a n = A129089 n

end A129089

/-! ## A129089.P10371152656452255829

`A010553(gcd(A002283(n), A218127(n)))`
-/

namespace A129089.P10371152656452255829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010553 (Int.gcd (A002283 n) (A218127 n))

end

end A129089.P10371152656452255829

namespace A129089

/-- `A010553(gcd(A002283(n), A218127(n)))` -/
def P10371152656452255829.Spec : Prop :=
  ∀ n, P10371152656452255829.a n = A129089 n

end A129089

/-!
# A129090: a(1)=1; a(n) = gcd(a(n-1), n) + lcm(a(n-1), n).

The programs for A129090, the canonical program `A129090.P9932437820995315512` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129090 has offset 1).

The definition of A129090 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(a(n-1), n+1)+lcm(a(n-1), n+1)` (program `A129090.P9932437820995315512`, by `A129090.P9932437820995315512.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129090.P9932437820995315512

`gcd(a(n-1), n+1)+lcm(a(n-1), n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129090

/-- `gcd(a(n-1), n+1)+lcm(a(n-1), n+1)` -/
def P9932437820995315512.Spec : Prop :=
  ∀ n, (P9932437820995315512.a n : ℤ) = A129090 (n + 1)

theorem P9932437820995315512.correct : P9932437820995315512.Spec := by
  intro n
  simp only [A129090, Nat.add_sub_cancel]

end A129090

/-! ## A129090.P3340887278005507123

`∑[∑[A053575(A182953(n))]]`
-/

namespace A129090.P3340887278005507123
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053575 (A182953 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129090.P3340887278005507123

namespace A129090

/-- `∑[∑[A053575(A182953(n))]]` -/
def P3340887278005507123.Spec : Prop :=
  ∀ n, P3340887278005507123.a n = A129090 (n + 1)

end A129090

/-!
# A129091: a(0)=1; a(n) = gcd(a(n-1), n) + lcm(a(n-1), n).

The programs for A129091, the canonical program `A129091.P18137113462018572486` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A129091 has offset 0).

The definition of A129091 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(a(n-1), n)+lcm(a(n-1), n)` (program `A129091.P18137113462018572486`, by `A129091.P18137113462018572486.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A129091.P18137113462018572486

`gcd(a(n-1), n)+lcm(a(n-1), n)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A129091

/-- `gcd(a(n-1), n)+lcm(a(n-1), n)` -/
def P18137113462018572486.Spec : Prop :=
  ∀ n, (P18137113462018572486.a n : ℤ) = A129091 n

theorem P18137113462018572486.correct : P18137113462018572486.Spec := by
  intro n
  simp only [A129091]

end A129091

/-! ## A129091.P2738935822696567664

`A341744(lcm(n, a(n-1)))` with `a(0)=1`
-/

namespace A129091.P2738935822696567664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A341744 (Int.lcm (n : ℤ) (a (n - 1)))

end

end A129091.P2738935822696567664

namespace A129091

/-- `A341744(lcm(n, a(n-1)))` -/
def P2738935822696567664.Spec : Prop :=
  ∀ n, P2738935822696567664.a n = A129091 n

end A129091

/-!
# A129092: a(n) = A030067(2^n - 1) for n >= 1, where A030067 is the semi-Fibonacci numbers.

The programs for A129092, there is no canonical definition to state claims against.
-/

/-! ## A129092.P12448390782418462003

`A030067(2^(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129092.P12448390782418462003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030067 (2 ^ (n + 1) - 1)

end

end A129092.P12448390782418462003

/-! ## A129092.P17916095873885632888

`A129093(n)+a(n-1)` with `a(0)=1`
-/

namespace A129092.P17916095873885632888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A129093 n + a (n - 1)

end

end A129092.P17916095873885632888

/-! ## A129092.P14168528087859825580

`∑[A129093(n+1)]+1-A129093(n+1)`
-/

namespace A129092.P14168528087859825580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129093 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A129093 (n + 1))

end

end A129092.P14168528087859825580

/-! ## A129092.P2660847036293485591

`∑[A129094(n+1)-A129101(n)]+1`
-/

namespace A129092.P2660847036293485591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129094 (n + 1) - A129101 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A129092.P2660847036293485591

/-! ## A129092.P1683302617225408921

`A030068(2^n)`
-/

namespace A129092.P1683302617225408921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030068 (2 ^ n)

end

end A129092.P1683302617225408921

/-!
# A129093: a(n) = A030067(2^(n+1) - 3) for n>=1, where A030067 is the semi-Fibonacci numbers.

The programs for A129093, there is no canonical definition to state claims against.
-/

/-! ## A129093.P15499789265462365939

`A129092(n+2)-A129092(n+1)`
-/

namespace A129093.P15499789265462365939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129092 (n + 2) - A129092 (n + 1)

end

end A129093.P15499789265462365939

/-! ## A129093.P16320343096217553347

`A030067(2^(n+2)-3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129093.P16320343096217553347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030067 (2 ^ (n + 2) - 3)

end

end A129093.P16320343096217553347

/-! ## A129093.P7102820237190663428

`Δ[A129092(n+1)]`
-/

namespace A129093.P7102820237190663428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129092 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129093.P7102820237190663428

/-! ## A129093.P16119076082643310065

`A129094(n+2)-A129101(n+1)`
-/

namespace A129093.P16119076082643310065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129094 (n + 2) - A129101 (n + 1)

end

end A129093.P16119076082643310065

/-! ## A129093.P15317522383890655773

`A169739(2^n-1)`
-/

namespace A129093.P15317522383890655773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169739 (2 ^ n - 1)

end

end A129093.P15317522383890655773

/-!
# A129094: a(n) = A030067(2^n + 2^(n-1) - 1) for n>=1, where A030067 gives the semi-Fibonacci numbers.

The programs for A129094, there is no canonical definition to state claims against.
-/

/-! ## A129094.P4619736274776297965

`A030067(2^(n+1)+2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129094.P4619736274776297965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030067 (2 ^ (n + 1) + 2 ^ n - 1)

end

end A129094.P4619736274776297965

/-! ## A129094.P8715613704972698945

`A030068(floor(2^(n-1))+2^n)`
-/

namespace A129094.P8715613704972698945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030068 (⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋ + (2 ^ n : ℤ)).toNat

end

end A129094.P8715613704972698945

/-! ## A129094.P5451354409348225683

`∑[A030068(A083329(n))]`
-/

namespace A129094.P5451354409348225683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030068 (A083329 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A129094.P5451354409348225683

/-! ## A129094.P3096036822020868590

`∩[A030068(n+1), ∑[A030067(n+2)]]`
-/

namespace A129094.P3096036822020868590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030068 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030067 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A129094.P3096036822020868590

/-!
# A129095: Semi-Pell numbers: a(n) = a(n/2) (n even), a(n) = 2*a(n-1) + a(n-2) (n odd >1), with a(1) = 1.

The programs for A129095, there is no canonical definition to state claims against.
-/

/-! ## A129095.P15614669331015675054

`A129096(A003602(1+n))`
-/

namespace A129095.P15614669331015675054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129096 (A003602 (1 + n)).toNat

end

end A129095.P15614669331015675054

/-! ## A129095.P15497465333220526922

`Δ[A129096(n+1)/2]`
-/

namespace A129095.P15497465333220526922
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129096 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129095.P15497465333220526922

/-! ## A129095.P729543906738625131

`(A129096(n+2)-A129096(n+1))/2`
-/

namespace A129095.P729543906738625131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129096 (n + 2) - A129096 (n + 1) : ℚ) / 2

end

end A129095.P729543906738625131

/-!
# A129096: A bisection of A129095: a(n) = A129095(2n-1) for n>=1.

The programs for A129096, there is no canonical definition to state claims against.
-/

/-! ## A129096.P17448952310369771463

`A129095(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129096.P17448952310369771463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129095 (2 * n + 1)

end

end A129096.P17448952310369771463

/-! ## A129096.P5591593393006991963

`A129095(2*(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129096.P5591593393006991963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129095 (2 * (n + 1) - 1)

end

end A129096.P5591593393006991963

/-! ## A129096.P1088635529329631833

`record[A129095(n+1)]`
-/

namespace A129096.P1088635529329631833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129095 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129096.P1088635529329631833

/-! ## A129096.P13422032449370419889

`or(A000034(n), A129095(A267872(n)))`
-/

namespace A129096.P13422032449370419889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000034 n) (A129095 (A267872 n).toNat)

end

end A129096.P13422032449370419889

/-!
# A129097: a(n) = A129095(2^n - 1) for n>=1.

The programs for A129097, there is no canonical definition to state claims against.
-/

/-! ## A129097.P5132129103863892415

`A129095(2^(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129097.P5132129103863892415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129095 (2 ^ (n + 1) - 1)

end

end A129097.P5132129103863892415

/-! ## A129097.P13307807525823567633

`A129096(2^n)`
-/

namespace A129097.P13307807525823567633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129096 (2 ^ n)

end

end A129097.P13307807525823567633

/-! ## A129097.P8080774007073414965

`record[A129096(Δ[A178992(n+1)])]`
-/

namespace A129097.P8080774007073414965
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178992 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129096 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129097.P8080774007073414965

/-! ## A129097.P17863864524663752804

`record[root(A129096(n+1), A351168(n+1))]`
-/

namespace A129097.P17863864524663752804
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A129096 (n + 1) : ℝ) ^ (1 / (A351168 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A129097.P17863864524663752804

/-!
# A129098: a(n) = A129095(2^n + 2^(n-1) - 1) for n>=1.

The programs for A129098, there is no canonical definition to state claims against.
-/

/-! ## A129098.P11608466173423338049

`A129095(2^(n+1)+2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129098.P11608466173423338049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129095 (2 ^ (n + 1) + 2 ^ n - 1)

end

end A129098.P11608466173423338049

/-! ## A129098.P18411852588849225444

`A129096(A003945(n))`
-/

namespace A129098.P18411852588849225444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129096 (A003945 n).toNat

end

end A129098.P18411852588849225444

/-!
# A129099: a(n) = Sum_{k=2^(n-1)..2^n-1} A129095(k) for n>=1.

The programs for A129099, there is no canonical definition to state claims against.
-/

/-! ## A129099.P9885787593615883152

`(A129097(n+2)-A129097(n+1))/2`
-/

namespace A129099.P9885787593615883152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129097 (n + 2) - A129097 (n + 1) : ℚ) / 2

end

end A129099.P9885787593615883152

/-! ## A129099.P14777562649323305474

`∑{#}[2^(n+1)-1-2^n, A129095(#+2^n)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A129099.P14777562649323305474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - 1 - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A129095 (k + 2 ^ n)

end

end A129099.P14777562649323305474

/-! ## A129099.P17014323011460462726

`Δ[A129097(n+1)/2]`
-/

namespace A129099.P17014323011460462726
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129097 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129099.P17014323011460462726

/-! ## A129099.P12374231565777312700

`Δ[A129096(2^n)/2]`
-/

namespace A129099.P12374231565777312700
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A129096 (2 ^ n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129099.P12374231565777312700

/-! ## A129099.P13169724361478746022

`Δ[or(1, A129096(A000079(n)))/2]`
-/

namespace A129099.P13169724361478746022
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 1 (A129096 (A000079 n).toNat) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A129099.P13169724361478746022

